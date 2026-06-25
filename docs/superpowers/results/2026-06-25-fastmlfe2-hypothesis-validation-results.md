# FastMLFE2 Hypothesis Validation Results

## Environment

- Date: 2026-06-25
- CUDA: unavailable for execution in this environment; CuPy import succeeds but the CUDA
  driver is insufficient for runtime use
- Lean command: `lake build`
- Python command:
  `cd /root/Fast-ML-FE2/evaluation && uv run pytest tests/test_hypothesis_validation_cpu.py tests/test_estimator_cpu.py tests/test_benchmark_backends.py -q`

## Commands

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest tests/test_hypothesis_validation_cpu.py tests/test_estimator_cpu.py tests/test_benchmark_backends.py -q
cd /root/Fast-ML-FE2
lake build
cd /root/Fast-ML-FE2/evaluation
uv run python scripts/benchmark_backends.py --include-hypothesis-variants --size 256x256 --repeats 3 --idle-seconds 0
```

## Results

| Target | Size | Mean Seconds | Speedup vs CPU | max_abs_F | max_abs_B | SAD diff | MSE diff | GRAD diff | Status |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| cpu_norm_weights | 256x256 | 0.004256 | 1.059x | 0 | 0 | 0.00000000 | 0.00000000 | 0.00000000 | smoke pass |
| cpu_symmetric_edges | 256x256 | 0.004383 | 1.028x | 0 | 0 | 0.00000000 | 0.00000000 | 0.00000000 | smoke pass |
| cpu_fused_resize_rb | 256x256 | 0.005051 | 0.892x | 0 | 0 | 0.00000000 | 0.00000000 | 0.00000000 | smoke pass |

## Notes

- Baseline CPU mean for this smoke run: 0.004506 seconds.
- Speedup vs CPU is computed as `cpu_mean / target_mean`; these hypothesis targets currently route
  through the baseline CPU runner to validate CLI and results plumbing before dedicated variant
  runners are wired in.
- `gpu` and `pymatting_ml_cupy` were skipped by the benchmark script with
  `cudaErrorInsufficientDriver`; GPU hypothesis 3 was not added.
- `lake build` completed successfully. The build still reports pre-existing Lean linter/style
  warnings in unrelated files.
