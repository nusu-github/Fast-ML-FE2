# FastMLFE2 Hypothesis Validation Results

## Environment

- Date: 2026-06-25
- CUDA: unavailable in this environment
- Lean command:
- Python command:

## Commands

```bash
cd /root/Fast-ML-FE2/evaluation
uv run pytest
uv run python scripts/benchmark_backends.py --include-hypothesis-variants --size 256x256 --repeats 3 --idle-seconds 0
```

## Results

| Target | Size | Mean Seconds | Speedup vs CPU | max_abs_F | max_abs_B | SAD diff | MSE diff | GRAD diff | Status |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| cpu_norm_weights | 256x256 |  |  |  |  |  |  |  | not run |
| cpu_symmetric_edges | 256x256 |  |  |  |  |  |  |  | not run |
| cpu_fused_resize_rb | 256x256 |  |  |  |  |  |  |  | not run |

## Notes

- GPU hypothesis 3 is skipped because CUDA is unavailable.
