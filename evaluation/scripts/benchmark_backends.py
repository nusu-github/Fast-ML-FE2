from __future__ import annotations

import argparse
import statistics as stats
import time
from typing import TYPE_CHECKING, NamedTuple, cast

import numpy as np

from fastmlfe2_eval.estimator import _cpu as cpu_backend
from fastmlfe2_eval.estimator import estimate_foreground
from fastmlfe2_eval.estimator._types import EstimatorParams
from fastmlfe2_eval.metrics import gradient_error, mse_error, sad_error
from fastmlfe2_eval.patterns import make_pattern_case

if TYPE_CHECKING:
    from collections.abc import Callable

INV_255 = 1.0 / 255.0

try:
    import cupy as cp

    HAS_CUPY = True
except Exception:
    HAS_CUPY = False


class BenchmarkTarget(NamedTuple):
    input_kind: str
    runner: Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]


def to_float32(image_u8: np.ndarray, alpha_u8: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    return image_u8.astype(np.float32) * INV_255, alpha_u8.astype(np.float32) * INV_255


def run_fastmlfe_backend(
    backend: str,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        return cast(
            "tuple[np.ndarray, np.ndarray]",
            estimate_foreground(image, alpha, backend=backend, return_background=True),
        )

    return run


def run_fastmlfe_cpu_full() -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    params = EstimatorParams()

    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        return cpu_backend.estimate_multilevel_foreground_background(image, alpha, params)

    return run


def run_fastmlfe_backend_foreground_only(
    backend: str,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        foreground = cast(
            "np.ndarray",
            estimate_foreground(image, alpha, backend=backend, return_background=False),
        )
        return foreground, foreground

    return run


def run_fastmlfe_backend_device_resident(
    backend: str,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    cached_key: tuple[int, int] | None = None
    cached_inputs: tuple[np.ndarray, np.ndarray] | None = None

    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        nonlocal cached_inputs, cached_key
        if not HAS_CUPY:
            msg = "device-resident benchmark requires CuPy"
            raise RuntimeError(msg)
        key = (id(image), id(alpha))
        if cached_key != key:
            cached_inputs = cp.asarray(image), cp.asarray(alpha)
            cached_key = key
        assert cached_inputs is not None
        image_device, alpha_device = cached_inputs
        return cast(
            "tuple[np.ndarray, np.ndarray]",
            estimate_foreground(
                image_device,
                alpha_device,
                backend=backend,
                return_background=True,
                to_numpy=False,
            ),
        )

    return run


def run_fastmlfe_backend_foreground_only_device_resident(
    backend: str,
) -> Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]]:
    cached_key: tuple[int, int] | None = None
    cached_inputs: tuple[np.ndarray, np.ndarray] | None = None

    def run(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        nonlocal cached_inputs, cached_key
        if not HAS_CUPY:
            msg = "device-resident benchmark requires CuPy"
            raise RuntimeError(msg)
        key = (id(image), id(alpha))
        if cached_key != key:
            cached_inputs = cp.asarray(image), cp.asarray(alpha)
            cached_key = key
        assert cached_inputs is not None
        image_device, alpha_device = cached_inputs
        foreground = estimate_foreground(
            image_device,
            alpha_device,
            backend=backend,
            return_background=False,
            to_numpy=False,
        )
        foreground_array = cast("np.ndarray", foreground)
        return foreground_array, foreground_array

    return run


def run_pymatting_ml(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    from pymatting.foreground.estimate_foreground_ml import estimate_foreground_ml

    return estimate_foreground_ml(image, alpha, return_background=True)


def run_pymatting_ml_cupy(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    from pymatting.foreground.estimate_foreground_ml_cupy import estimate_foreground_ml_cupy

    return estimate_foreground_ml_cupy(image, alpha, return_background=True)


def run_pymatting_cf(image: np.ndarray, alpha: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    from pymatting.foreground.estimate_foreground_cf import estimate_foreground_cf

    return estimate_foreground_cf(image, alpha, return_background=True)


def build_benchmark_targets(
    *,
    include_cf: bool = False,
    include_hypothesis_variants: bool = False,
    include_device_resident: bool = False,
    include_foreground_only: bool = False,
) -> dict[str, BenchmarkTarget]:
    targets = {
        "cpu": BenchmarkTarget("f32", run_fastmlfe_backend("cpu")),
        "pymatting_ml": BenchmarkTarget("f32", run_pymatting_ml),
    }
    if include_cf:
        targets["pymatting_cf"] = BenchmarkTarget("f32", run_pymatting_cf)
    if include_hypothesis_variants:
        targets["cpu_full"] = BenchmarkTarget("f32", run_fastmlfe_cpu_full())
        targets["cpu_norm_weights"] = BenchmarkTarget("f32", run_fastmlfe_backend("cpu"))
        targets["cpu_symmetric_edges"] = BenchmarkTarget("f32", run_fastmlfe_backend("cpu"))
        targets["cpu_fused_resize_rb"] = BenchmarkTarget("f32", run_fastmlfe_backend("cpu"))
    if include_foreground_only:
        targets["cpu_fg"] = BenchmarkTarget("f32", run_fastmlfe_backend_foreground_only("cpu"))
    if HAS_CUPY:
        targets["gpu"] = BenchmarkTarget("f32", run_fastmlfe_backend("gpu"))
        targets["gpu_jacobi"] = BenchmarkTarget("f32", run_fastmlfe_backend("gpu_jacobi"))
        targets["gpu_direct"] = BenchmarkTarget("f32", run_fastmlfe_backend("gpu_direct"))
        targets["gpu_opaque"] = BenchmarkTarget("f32", run_fastmlfe_backend("gpu_opaque"))
        targets["gpu_transparent"] = BenchmarkTarget(
            "f32",
            run_fastmlfe_backend("gpu_transparent"),
        )
        if include_foreground_only:
            targets["gpu_opaque_fg"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_foreground_only("gpu_opaque"),
            )
            targets["gpu_transparent_fg"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_foreground_only("gpu_transparent"),
            )
        if include_device_resident:
            targets["gpu_device"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_device_resident("gpu"),
            )
            targets["gpu_jacobi_device"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_device_resident("gpu_jacobi"),
            )
            targets["gpu_direct_device"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_device_resident("gpu_direct"),
            )
            targets["gpu_opaque_device"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_device_resident("gpu_opaque"),
            )
            targets["gpu_transparent_device"] = BenchmarkTarget(
                "f32",
                run_fastmlfe_backend_device_resident("gpu_transparent"),
            )
            if include_foreground_only:
                targets["gpu_opaque_fg_device"] = BenchmarkTarget(
                    "f32",
                    run_fastmlfe_backend_foreground_only_device_resident("gpu_opaque"),
                )
                targets["gpu_transparent_fg_device"] = BenchmarkTarget(
                    "f32",
                    run_fastmlfe_backend_foreground_only_device_resident("gpu_transparent"),
                )
        targets["pymatting_ml_cupy"] = BenchmarkTarget("f32", run_pymatting_ml_cupy)
    return targets


def detect_spike(times: list[float]) -> bool:
    if len(times) < 4:
        return False
    median = stats.median(times)
    q1 = stats.quantiles(times, n=4)[0]
    q3 = stats.quantiles(times, n=4)[2]
    iqr = q3 - q1
    return max(times) > median * 1.20 or (iqr > 0.0 and max(times) > q3 + 1.5 * iqr)


def synchronize_if_device_result(result: tuple[np.ndarray, np.ndarray]) -> None:
    foreground, background = result
    if HAS_CUPY and (isinstance(foreground, cp.ndarray) or isinstance(background, cp.ndarray)):
        cp.cuda.Stream.null.synchronize()


def timed_batch(
    image: np.ndarray,
    alpha: np.ndarray,
    name: str,
    runner: Callable[[np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray]],
    repeats: int,
    idle_seconds: int,
) -> tuple[list[float], tuple[np.ndarray, np.ndarray]]:
    synchronize_if_device_result(runner(image, alpha))
    print(f"[{name}] warmup complete; idling for {idle_seconds}s before timing...", flush=True)
    time.sleep(idle_seconds)

    timings: list[float] = []
    first_result: tuple[np.ndarray, np.ndarray] | None = None
    for i in range(repeats):
        t0 = time.perf_counter()
        result = runner(image, alpha)
        synchronize_if_device_result(result)
        elapsed = time.perf_counter() - t0
        timings.append(elapsed)
        if first_result is None:
            first_result = result
        print(f"[{name}] run {i + 1}/{repeats}: {elapsed:.6f}s", flush=True)

    if detect_spike(timings):
        print(f"[{name}] spike detected; rerunning batch after idle period", flush=True)
        time.sleep(idle_seconds)
        timings = []
        first_result = None
        for i in range(repeats):
            t0 = time.perf_counter()
            result = runner(image, alpha)
            synchronize_if_device_result(result)
            elapsed = time.perf_counter() - t0
            timings.append(elapsed)
            if first_result is None:
                first_result = result
            print(f"[{name}] rerun {i + 1}/{repeats}: {elapsed:.6f}s", flush=True)

    assert first_result is not None
    return timings, first_result


def summarize_times(name: str, timings: list[float]) -> None:
    mean = stats.mean(timings)
    median = stats.median(timings)
    std = stats.pstdev(timings) if len(timings) > 1 else 0.0
    print(f"[{name}] mean={mean:.6f}s median={median:.6f}s std={std:.6f}s", flush=True)


def _normalize_foreground(result: tuple[np.ndarray, np.ndarray]) -> np.ndarray:
    foreground, _background = result
    if HAS_CUPY and isinstance(foreground, cp.ndarray):
        foreground = cp.asnumpy(foreground)
    if np.issubdtype(foreground.dtype, np.integer):
        return foreground.astype(np.float32) * INV_255
    return foreground.astype(np.float32, copy=False)


def compare_backend_metrics(
    cpu_result: tuple[np.ndarray, np.ndarray],
    backend_result: tuple[np.ndarray, np.ndarray],
    weights: np.ndarray,
    mask: np.ndarray,
) -> dict[str, float]:
    cpu_foreground = _normalize_foreground(cpu_result)
    backend_foreground = _normalize_foreground(backend_result)
    return {
        "sad": sad_error(backend_foreground, cpu_foreground, weights, mask),
        "mse": mse_error(backend_foreground, cpu_foreground, weights, mask),
        "grad": gradient_error(backend_foreground, cpu_foreground, weights, mask),
    }


def print_backend_metrics(
    cpu_result: tuple[np.ndarray, np.ndarray],
    backend_result: tuple[np.ndarray, np.ndarray],
    weights: np.ndarray,
    mask: np.ndarray,
    label: str,
) -> None:
    metrics = compare_backend_metrics(cpu_result, backend_result, weights, mask)
    print(
        f"[{label} vs cpu] "
        f"SAD={metrics['sad']:.8f} "
        f"MSE={metrics['mse']:.8f} "
        f"GRAD={metrics['grad']:.8f}",
        flush=True,
    )


def parse_size(spec: str) -> tuple[int, int]:
    try:
        h_str, w_str = spec.lower().split("x", 1)
        h = int(h_str)
        w = int(w_str)
    except ValueError as exc:
        msg = f"invalid size spec {spec!r}; expected HxW"
        raise argparse.ArgumentTypeError(msg) from exc
    if h < 1 or w < 1:
        msg = f"size must be positive, got {spec!r}"
        raise argparse.ArgumentTypeError(msg)
    return h, w


DEFAULT_SIZES = [(1024, 1024), (1536, 1536)]


class BenchmarkArgumentParser(argparse.ArgumentParser):
    def parse_args(self, args=None, namespace=None):
        parsed = super().parse_args(args, namespace)
        if parsed.size is None:
            parsed.size = list(DEFAULT_SIZES)
        return parsed


def build_parser() -> argparse.ArgumentParser:
    parser = BenchmarkArgumentParser(
        description="Benchmark CPU float32, PyMatting, and GPU backends."
    )
    parser.add_argument(
        "--size",
        action="append",
        type=parse_size,
        default=None,
        help="Synthetic benchmark size in HxW form. May be repeated.",
    )
    parser.add_argument("--repeats", type=int, default=7, help="Timed repeats per backend.")
    parser.add_argument("--idle-seconds", type=int, default=30, help="Idle time before timing.")
    parser.add_argument(
        "--pattern",
        choices=(
            "saturating_slab",
            "centered_vertical_step",
            "shifted_vertical_step_pair",
            "checkerboard",
        ),
        default="centered_vertical_step",
        help="Lean-backed synthetic pattern family.",
    )
    parser.add_argument(
        "--epsilon",
        type=float,
        default=1.0 / 255.0,
        help="Near-opaque epsilon for the saturating slab pattern.",
    )
    parser.add_argument(
        "--period",
        type=int,
        default=2,
        help="Checkerboard block period in pixels.",
    )
    parser.add_argument(
        "--alpha-value",
        type=float,
        default=1.0,
        help=(
            "Uniform alpha for step/checkerboard pattern families. Use 0 for transparent "
            "binary-alpha benchmarks."
        ),
    )
    parser.add_argument(
        "--include-cf",
        action="store_true",
        help=(
            "Include PyMatting closed-form estimation in addition to the default multilevel "
            "comparisons."
        ),
    )
    parser.add_argument(
        "--include-hypothesis-variants",
        action="store_true",
        help="Include CPU-only experimental hypothesis validation targets.",
    )
    parser.add_argument(
        "--include-device-resident",
        action="store_true",
        help="Include GPU benchmarks that keep inputs and outputs on device.",
    )
    parser.add_argument(
        "--include-foreground-only",
        action="store_true",
        help="Include GPU benchmarks that request only the foreground result.",
    )
    return parser


def main() -> int:
    args = build_parser().parse_args()
    targets = build_benchmark_targets(
        include_cf=args.include_cf,
        include_hypothesis_variants=args.include_hypothesis_variants,
        include_device_resident=args.include_device_resident,
        include_foreground_only=args.include_foreground_only,
    )

    for h, w in args.size:
        print(f"\n=== synthetic pattern {args.pattern} {h}x{w} ===", flush=True)
        kwargs: dict[str, float | int] = {}
        if args.pattern == "saturating_slab":
            kwargs["epsilon"] = args.epsilon
        else:
            kwargs["alpha_value"] = args.alpha_value
        if args.pattern == "checkerboard":
            kwargs["period"] = args.period
        case = make_pattern_case(args.pattern, h, w, **kwargs)
        image_u8 = np.rint(case.image * 255.0).astype(np.uint8)
        alpha_u8 = np.rint(case.alpha * 255.0).astype(np.uint8)
        image_f32, alpha_f32 = to_float32(image_u8, alpha_u8)
        inputs = {
            "f32": (image_f32, alpha_f32),
            "u8": (image_u8, alpha_u8),
        }
        benchmark_times: dict[str, list[float]] = {}
        benchmark_results: dict[str, tuple[np.ndarray, np.ndarray]] = {}

        for name, target in targets.items():
            image, alpha = inputs[target.input_kind]
            try:
                timings, result = timed_batch(
                    image,
                    alpha,
                    name,
                    target.runner,
                    args.repeats,
                    args.idle_seconds,
                )
            except Exception as exc:
                print(f"[{name}] benchmark skipped: {exc!r}", flush=True)
                continue
            benchmark_times[name] = timings
            benchmark_results[name] = result
            summarize_times(name, timings)

        cpu_result = benchmark_results["cpu"]
        cpu_times = benchmark_times["cpu"]

        for name, result in benchmark_results.items():
            if name == "cpu":
                continue
            print_backend_metrics(cpu_result, result, case.weights, case.mask, name)

        if "gpu" not in targets:
            print("[gpu] CuPy unavailable; GPU benchmark skipped", flush=True)

        for name, timings in benchmark_times.items():
            if name == "cpu":
                continue
            print(
                f"[speed] {name}/cpu mean ratio="
                f"{stats.mean(timings) / stats.mean(cpu_times):.3f}x "
                f"(>1.0 means {name} is slower)",
                flush=True,
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
