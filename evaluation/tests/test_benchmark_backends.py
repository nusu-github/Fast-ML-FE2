from __future__ import annotations

import importlib.util
from pathlib import Path

import numpy as np
import pytest

_SCRIPT_PATH = Path(__file__).resolve().parents[1] / "scripts" / "benchmark_backends.py"
_SPEC = importlib.util.spec_from_file_location("benchmark_backends", _SCRIPT_PATH)
assert _SPEC is not None
assert _SPEC.loader is not None
benchmark_backends = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(benchmark_backends)


def test_explicit_sizes_replace_defaults():
    args = benchmark_backends.build_parser().parse_args(
        ["--size", "64x32", "--size", "128x96", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.size == [(64, 32), (128, 96)]


def test_default_sizes_used_when_omitted():
    args = benchmark_backends.build_parser().parse_args(["--repeats", "1", "--idle-seconds", "0"])

    assert args.size == benchmark_backends.DEFAULT_SIZES


def test_default_pattern_used_when_omitted():
    args = benchmark_backends.build_parser().parse_args(["--repeats", "1", "--idle-seconds", "0"])

    assert args.pattern == "centered_vertical_step"


def test_explicit_pattern_is_parsed():
    args = benchmark_backends.build_parser().parse_args(
        ["--pattern", "checkerboard", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.pattern == "checkerboard"


def test_alpha_value_flag_is_parsed():
    args = benchmark_backends.build_parser().parse_args(
        ["--alpha-value", "0", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.alpha_value == 0.0


def test_compare_backend_metrics_zero_for_identical_foreground():
    foreground = np.zeros((8, 8, 3), dtype=np.float32)
    weights = np.ones((8, 8), dtype=np.float32)
    mask = np.ones((8, 8), dtype=bool)

    metrics = benchmark_backends.compare_backend_metrics(
        (foreground, foreground),
        (foreground, foreground),
        weights,
        mask,
    )

    assert metrics == {"sad": 0.0, "mse": 0.0, "grad": 0.0}


def test_compare_backend_metrics_positive_for_changed_foreground():
    reference = np.zeros((8, 8, 3), dtype=np.float32)
    candidate = np.full((8, 8, 3), 0.25, dtype=np.float32)
    weights = np.ones((8, 8), dtype=np.float32)
    mask = np.ones((8, 8), dtype=bool)

    metrics = benchmark_backends.compare_backend_metrics(
        (reference, reference),
        (candidate, candidate),
        weights,
        mask,
    )

    assert metrics["sad"] > 0.0
    assert metrics["mse"] > 0.0
    assert metrics["grad"] == pytest.approx(0.0, abs=1e-24)


def test_build_benchmark_targets_includes_pymatting_backends():
    targets = benchmark_backends.build_benchmark_targets()

    assert "cpu" in targets
    assert "cpu_u8" not in targets
    assert "cpu_fx_u8" not in targets
    assert "pymatting_ml" in targets
    assert "pymatting_cf" not in targets


def test_build_benchmark_targets_includes_pymatting_cf_when_requested():
    targets = benchmark_backends.build_benchmark_targets(include_cf=True)

    assert "pymatting_cf" in targets


def test_build_benchmark_targets_skips_pymatting_ml_cupy_without_cupy(monkeypatch):
    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", False)

    targets = benchmark_backends.build_benchmark_targets()

    assert "pymatting_ml_cupy" not in targets
    assert "gpu_jacobi" not in targets


def test_build_benchmark_targets_includes_gpu_jacobi_with_cupy(monkeypatch):
    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", True)

    targets = benchmark_backends.build_benchmark_targets()

    assert "gpu" in targets
    assert "gpu_jacobi" in targets
    assert "gpu_direct" in targets
    assert "gpu_opaque" in targets
    assert "gpu_transparent" in targets
    assert "gpu_device" not in targets


def test_build_benchmark_targets_includes_gpu_device_when_requested(monkeypatch):
    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", True)

    targets = benchmark_backends.build_benchmark_targets(include_device_resident=True)

    assert "gpu_device" in targets
    assert "gpu_jacobi_device" in targets
    assert "gpu_direct_device" in targets
    assert "gpu_opaque_device" in targets
    assert "gpu_transparent_device" in targets


def test_build_benchmark_targets_skips_gpu_device_without_cupy(monkeypatch):
    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", False)

    targets = benchmark_backends.build_benchmark_targets(include_device_resident=True)

    assert "gpu_device" not in targets
    assert "gpu_jacobi_device" not in targets
    assert "gpu_direct_device" not in targets
    assert "gpu_opaque_device" not in targets
    assert "gpu_transparent_device" not in targets


def test_device_resident_runner_reuses_uploaded_inputs(monkeypatch):
    image = np.zeros((4, 4, 3), dtype=np.float32)
    alpha = np.zeros((4, 4), dtype=np.float32)
    asarray_calls = 0

    class FakeCP:
        @staticmethod
        def asarray(array):
            nonlocal asarray_calls
            asarray_calls += 1
            return array

    def fake_estimate_foreground(
        image_arg,
        alpha_arg,
        *,
        backend,
        return_background,
        to_numpy,
    ):
        assert image_arg is image
        assert alpha_arg is alpha
        assert backend == "gpu"
        assert return_background is True
        assert to_numpy is False
        return image_arg, image_arg

    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", True)
    monkeypatch.setattr(benchmark_backends, "cp", FakeCP)
    monkeypatch.setattr(benchmark_backends, "estimate_foreground", fake_estimate_foreground)

    runner = benchmark_backends.run_fastmlfe_backend_device_resident("gpu")
    runner(image, alpha)
    runner(image, alpha)

    assert asarray_calls == 2


def test_timed_batch_synchronizes_cupy_results(monkeypatch):
    synchronize_calls = 0

    class FakeArray:
        pass

    class FakeStream:
        @staticmethod
        def synchronize():
            nonlocal synchronize_calls
            synchronize_calls += 1

    class FakeCP:
        ndarray = FakeArray

        class cuda:
            class Stream:
                null = FakeStream()

    def runner(image, alpha):
        return FakeArray(), FakeArray()

    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", True)
    monkeypatch.setattr(benchmark_backends, "cp", FakeCP)
    monkeypatch.setattr(benchmark_backends.time, "sleep", lambda _seconds: None)

    image = np.zeros((1, 1, 3), dtype=np.float32)
    alpha = np.zeros((1, 1), dtype=np.float32)
    benchmark_backends.timed_batch(image, alpha, "fake_gpu", runner, repeats=2, idle_seconds=0)

    assert synchronize_calls == 3


def test_include_cf_flag_is_parsed():
    args = benchmark_backends.build_parser().parse_args(
        ["--include-cf", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.include_cf is True


def test_include_hypothesis_variants_flag_is_parsed():
    args = benchmark_backends.build_parser().parse_args(
        ["--include-hypothesis-variants", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.include_hypothesis_variants is True


def test_hypothesis_variants_include_cpu_full_baseline():
    targets = benchmark_backends.build_benchmark_targets(include_hypothesis_variants=True)

    assert "cpu_full" in targets


def test_cpu_full_runner_calls_full_estimator_directly(monkeypatch):
    image = np.zeros((4, 4, 3), dtype=np.float32)
    alpha = np.ones((4, 4), dtype=np.float32)
    expected = (np.full_like(image, 0.25), np.full_like(image, 0.5))
    calls = 0

    def fake_estimate_multilevel_foreground_background(image_arg, alpha_arg, params):
        nonlocal calls
        calls += 1
        assert image_arg is image
        assert alpha_arg is alpha
        assert isinstance(params, benchmark_backends.EstimatorParams)
        return expected

    def fail_estimate_foreground(*args, **kwargs):
        raise AssertionError("cpu_full benchmark should bypass specialized public API")

    monkeypatch.setattr(
        benchmark_backends.cpu_backend,
        "estimate_multilevel_foreground_background",
        fake_estimate_multilevel_foreground_background,
    )
    monkeypatch.setattr(benchmark_backends, "estimate_foreground", fail_estimate_foreground)

    result = benchmark_backends.run_fastmlfe_cpu_full()(image, alpha)

    assert calls == 1
    assert result is expected


def test_include_device_resident_flag_is_parsed():
    args = benchmark_backends.build_parser().parse_args(
        ["--include-device-resident", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.include_device_resident is True


def test_include_foreground_only_flag_is_parsed():
    args = benchmark_backends.build_parser().parse_args(
        ["--include-foreground-only", "--repeats", "1", "--idle-seconds", "0"]
    )

    assert args.include_foreground_only is True


def test_build_benchmark_targets_includes_foreground_only_when_requested(monkeypatch):
    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", True)

    targets = benchmark_backends.build_benchmark_targets(
        include_device_resident=True,
        include_foreground_only=True,
    )

    assert "cpu_fg" in targets
    assert "gpu_opaque_fg" in targets
    assert "gpu_transparent_fg" in targets
    assert "gpu_opaque_fg_device" in targets
    assert "gpu_transparent_fg_device" in targets


def test_foreground_only_runner_uses_foreground_request(monkeypatch):
    image = np.zeros((4, 4, 3), dtype=np.float32)
    alpha = np.zeros((4, 4), dtype=np.float32)
    foreground = np.ones_like(image)

    def fake_estimate_foreground(
        image_arg,
        alpha_arg,
        *,
        backend,
        return_background,
        to_numpy=True,
    ):
        assert image_arg is image
        assert alpha_arg is alpha
        assert backend == "gpu_transparent"
        assert return_background is False
        assert to_numpy is True
        return foreground

    monkeypatch.setattr(benchmark_backends, "estimate_foreground", fake_estimate_foreground)
    monkeypatch.setattr(
        benchmark_backends.np,
        "zeros_like",
        lambda _array: (_ for _ in ()).throw(
            AssertionError("foreground-only benchmark should not allocate dummy background")
        ),
    )

    result_foreground, result_background = benchmark_backends.run_fastmlfe_backend_foreground_only(
        "gpu_transparent"
    )(image, alpha)

    assert result_foreground is foreground
    assert result_background is foreground


def test_device_resident_foreground_only_runner_uses_device_foreground_request(monkeypatch):
    image = np.zeros((4, 4, 3), dtype=np.float32)
    alpha = np.zeros((4, 4), dtype=np.float32)
    foreground = np.ones_like(image)
    asarray_calls = 0

    class FakeCP:
        @staticmethod
        def asarray(array):
            nonlocal asarray_calls
            asarray_calls += 1
            return array

        @staticmethod
        def zeros_like(array):
            raise AssertionError("foreground-only benchmark should not allocate dummy background")

    def fake_estimate_foreground(
        image_arg,
        alpha_arg,
        *,
        backend,
        return_background,
        to_numpy,
    ):
        assert image_arg is image
        assert alpha_arg is alpha
        assert backend == "gpu_transparent"
        assert return_background is False
        assert to_numpy is False
        return foreground

    monkeypatch.setattr(benchmark_backends, "HAS_CUPY", True)
    monkeypatch.setattr(benchmark_backends, "cp", FakeCP)
    monkeypatch.setattr(benchmark_backends, "estimate_foreground", fake_estimate_foreground)

    runner = benchmark_backends.run_fastmlfe_backend_foreground_only_device_resident(
        "gpu_transparent"
    )
    result_foreground, result_background = runner(image, alpha)
    runner(image, alpha)

    assert asarray_calls == 2
    assert result_foreground is foreground
    assert result_background is foreground


def test_hypothesis_targets_are_cpu_only():
    targets = benchmark_backends.build_benchmark_targets(include_hypothesis_variants=True)

    assert "cpu_norm_weights" in targets
    assert "cpu_symmetric_edges" in targets
    assert "cpu_fused_resize_rb" in targets
    assert "gpu_active_rb" not in targets
