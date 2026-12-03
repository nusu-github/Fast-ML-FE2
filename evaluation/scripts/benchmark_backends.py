from __future__ import annotations

import argparse
import statistics as stats
import time
from typing import TYPE_CHECKING, NamedTuple

import numpy as np

from fastmlfe2_eval.estimator import estimate_foreground
from fastmlfe2_eval.metrics import gradient_error, mse_error, sad_error
from fastmlfe2_eval.patterns import list_pattern_families, make_pattern_case

if TYPE_CHECKING:
    from collections.abc import Callable

INV_255 = 1.0 / 255.0
DEFAULT_SIZES = [(1024, 1024), (1536, 1536)]
FP_STRESS_EPSILONS = (1.4e-45, 1e-20, 1e-9, 1e-5, 5e-3, 1e20, 3e38)


def _has_cuda_device() -> bool:
    try:
        import cupy as cp

        return cp.cuda.runtime.getDeviceCount() > 0
    except Exception:
        return False


HAS_CUPY = _has_cuda_device()


class BenchmarkTarget(NamedTuple):
    input_kind: str
    runner: Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]


def run_fastmlfe_backend(
    backend: str,
    *,
    regularization: float = 5e-3,
    gradient_weight: float = 0.1,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        return estimate_foreground(
            image,
            alpha,
            regularization=regularization,
            gradient_weight=gradient_weight,
            backend=backend,
            return_background=True,
        )

    return run


def run_pymatting_ml(
    *,
    regularization: float = 5e-3,
    gradient_weight: float = 0.1,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        from pymatting.foreground.estimate_foreground_ml import estimate_foreground_ml

        return estimate_foreground_ml(
            image,
            alpha,
            regularization=regularization,
            gradient_weight=gradient_weight,
            return_background=True,
        )

    return run


def run_pymatting_ml_cupy(
    *,
    regularization: float = 5e-3,
    gradient_weight: float = 0.1,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        from pymatting.foreground.estimate_foreground_ml_cupy import estimate_foreground_ml_cupy

        return estimate_foreground_ml_cupy(
            image,
            alpha,
            regularization=regularization,
            gradient_weight=gradient_weight,
            return_background=True,
        )

    return run


def run_pymatting_cf(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    from pymatting.foreground.estimate_foreground_cf import estimate_foreground_cf

    return estimate_foreground_cf(image, alpha, return_background=True)


def build_benchmark_targets(
    *,
    include_cf: bool = False,
    regularization: float = 5e-3,
    gradient_weight: float = 0.1,
) -> dict[str, BenchmarkTarget]:
    targets = {
        "cpu": BenchmarkTarget(
            "f32",
            run_fastmlfe_backend(
                "cpu", regularization=regularization, gradient_weight=gradient_weight
            ),
        ),
        "cpu_f64": BenchmarkTarget(
            "f64",
            run_fastmlfe_backend(
                "cpu_f64", regularization=regularization, gradient_weight=gradient_weight
            ),
        ),
        "pymatting_ml": BenchmarkTarget(
            "f32",
            run_pymatting_ml(regularization=regularization, gradient_weight=gradient_weight),
        ),
    }
    if include_cf:
        targets["pymatting_cf"] = BenchmarkTarget("f32", run_pymatting_cf)
    if HAS_CUPY:
        targets["gpu"] = BenchmarkTarget(
            "f32",
            run_fastmlfe_backend(
                "gpu", regularization=regularization, gradient_weight=gradient_weight
            ),
        )
        targets["pymatting_ml_cupy"] = BenchmarkTarget(
            "f32",
            run_pymatting_ml_cupy(regularization=regularization, gradient_weight=gradient_weight),
        )
    return targets


def detect_spike(times: list[float]) -> bool:
    if len(times) < 4:
        return False
    median = stats.median(times)
    q1, _q2, q3 = stats.quantiles(times, n=4)
    iqr = q3 - q1
    return max(times) > median * 1.20 or (iqr > 0.0 and max(times) > q3 + 1.5 * iqr)


def timed_batch(
    image: np.ndarray,
    alpha: np.ndarray,
    name: str,
    runner: Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]],
    repeats: int,
    idle_seconds: int,
) -> tuple[list[float], tuple[np.ndarray, np.ndarray]]:
    runner(image, alpha)
    if idle_seconds > 0:
        print(f"[{name}] warmup complete; idling for {idle_seconds}s...", flush=True)
        time.sleep(idle_seconds)

    def _run_once(tag: str) -> tuple[list[float], tuple[np.ndarray, np.ndarray]]:
        timings: list[float] = []
        first_result: tuple[np.ndarray, np.ndarray] | None = None
        for i in range(repeats):
            t0 = time.perf_counter()
            result = runner(image, alpha)
            elapsed = time.perf_counter() - t0
            timings.append(elapsed)
            if first_result is None:
                first_result = result
            print(f"[{name}] {tag} {i + 1}/{repeats}: {elapsed:.6f}s", flush=True)
        assert first_result is not None
        return timings, first_result

    timings, first_result = _run_once("run")
    if detect_spike(timings):
        print(f"[{name}] spike detected; rerunning batch", flush=True)
        if idle_seconds > 0:
            time.sleep(idle_seconds)
        timings, first_result = _run_once("rerun")
    return timings, first_result


def compare_backend_metrics(
    reference_result: tuple[np.ndarray, np.ndarray],
    candidate_result: tuple[np.ndarray, np.ndarray],
    weights: np.ndarray,
    mask: np.ndarray,
) -> dict[str, float]:
    ref_fg = np.asarray(reference_result[0], dtype=np.float64)
    cand_fg = np.asarray(candidate_result[0], dtype=np.float64)
    return {
        "sad": sad_error(cand_fg, ref_fg, weights, mask),
        "mse": mse_error(cand_fg, ref_fg, weights, mask),
        "grad": gradient_error(cand_fg, ref_fg, weights, mask),
    }


def run_fp_stress(image_f32: np.ndarray, alpha_f32: np.ndarray, gradient_weight: float) -> None:
    print("\n=== IEEE 754 floating-point stress sweep ===", flush=True)
    header = f"{'eps':>10} | {'f32 finite':>10} | {'f32 vs f64 max':>14} | {'pymatting max':>14}"
    print(header, flush=True)
    print("-" * len(header), flush=True)
    for eps in FP_STRESS_EPSILONS:
        f64, _ = estimate_foreground(
            image_f32,
            alpha_f32,
            regularization=eps,
            gradient_weight=gradient_weight,
            backend="cpu_f64",
            return_background=True,
        )
        f32, _ = estimate_foreground(
            image_f32,
            alpha_f32,
            regularization=eps,
            gradient_weight=gradient_weight,
            backend="cpu",
            return_background=True,
        )
        f32_ok = bool(np.all(np.isfinite(f32)))
        f32_err = float(np.max(np.abs(f32.astype(np.float64) - f64))) if f32_ok else float("nan")
        try:
            pm_f, _ = run_pymatting_ml(regularization=eps, gradient_weight=gradient_weight)(
                image_f32, alpha_f32
            )
            pm_err = (
                float(np.max(np.abs(pm_f.astype(np.float64) - f64)))
                if np.all(np.isfinite(pm_f))
                else float("nan")
            )
        except Exception:
            pm_err = float("nan")
        print(f"{eps:>10.2e} | {str(f32_ok):>10} | {f32_err:>14.3e} | {pm_err:>14.3e}", flush=True)


def parse_size(spec: str) -> tuple[int, int]:
    try:
        h_str, w_str = spec.lower().split("x", 1)
        h, w = int(h_str), int(w_str)
    except ValueError as exc:
        msg = f"invalid size spec {spec!r}; expected HxW"
        raise argparse.ArgumentTypeError(msg) from exc
    if h < 1 or w < 1:
        msg = f"size must be positive, got {spec!r}"
        raise argparse.ArgumentTypeError(msg)
    return h, w


class BenchmarkArgumentParser(argparse.ArgumentParser):
    def parse_args(self, args=None, namespace=None):
        parsed = super().parse_args(args, namespace)
        if parsed.size is None:
            parsed.size = list(DEFAULT_SIZES)
        return parsed


def build_parser() -> argparse.ArgumentParser:
    parser = BenchmarkArgumentParser(
        description="Benchmark CPU (f32/f64), PyMatting, and GPU backends."
    )
    parser.add_argument("--size", action="append", type=parse_size, default=None)
    parser.add_argument("--repeats", type=int, default=7)
    parser.add_argument("--idle-seconds", type=int, default=30)
    parser.add_argument(
        "--pattern",
        choices=list_pattern_families(),
        default="centered_vertical_step",
    )
    parser.add_argument("--regularization", type=float, default=5e-3)
    parser.add_argument("--gradient-weight", type=float, default=0.1)
    parser.add_argument("--epsilon", type=float, default=INV_255)
    parser.add_argument("--period", type=int, default=2)
    parser.add_argument("--include-cf", action="store_true")
    parser.add_argument("--fp-stress", action="store_true")
    return parser


def main() -> int:
    args = build_parser().parse_args()
    targets = build_benchmark_targets(
        include_cf=args.include_cf,
        regularization=args.regularization,
        gradient_weight=args.gradient_weight,
    )

    for h, w in args.size:
        print(f"\n=== synthetic pattern {args.pattern} {h}x{w} ===", flush=True)
        kwargs: dict[str, float | int] = {}
        if args.pattern == "saturating_slab":
            kwargs["epsilon"] = args.epsilon
        if args.pattern == "checkerboard":
            kwargs["period"] = args.period
        case = make_pattern_case(args.pattern, h, w, **kwargs)
        image_f32 = np.ascontiguousarray(case.image, dtype=np.float32)
        alpha_f32 = np.ascontiguousarray(case.alpha, dtype=np.float32)
        inputs = {
            "f32": (image_f32, alpha_f32),
            "f64": (image_f32.astype(np.float64), alpha_f32.astype(np.float64)),
        }

        benchmark_times: dict[str, list[float]] = {}
        benchmark_results: dict[str, tuple[np.ndarray, np.ndarray]] = {}
        for name, target in targets.items():
            image, alpha = inputs[target.input_kind]
            try:
                timings, result = timed_batch(
                    image, alpha, name, target.runner, args.repeats, args.idle_seconds
                )
            except Exception as exc:
                print(f"[{name}] benchmark skipped: {exc!r}", flush=True)
                continue
            benchmark_times[name] = timings
            benchmark_results[name] = result
            mean_t = stats.mean(timings)
            med_t = stats.median(timings)
            std_t = stats.pstdev(timings) if len(timings) > 1 else 0.0
            print(f"[{name}] mean={mean_t:.6f}s median={med_t:.6f}s std={std_t:.6f}s", flush=True)

        cpu_result = benchmark_results["cpu"]
        cpu_times = benchmark_times["cpu"]
        for name, result in benchmark_results.items():
            if name == "cpu":
                continue
            metrics = compare_backend_metrics(cpu_result, result, case.weights, case.mask)
            print(
                f"[{name} vs cpu] SAD={metrics['sad']:.8f} "
                f"MSE={metrics['mse']:.8f} GRAD={metrics['grad']:.8f}",
                flush=True,
            )

        for name, timings in benchmark_times.items():
            if name == "cpu":
                continue
            ratio = stats.mean(timings) / stats.mean(cpu_times)
            print(f"[speed] {name}/cpu mean ratio={ratio:.3f}x (>1.0 means slower)", flush=True)

        if args.fp_stress:
            run_fp_stress(image_f32, alpha_f32, args.gradient_weight)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
