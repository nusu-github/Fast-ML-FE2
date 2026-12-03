# Repository Guidelines

## Project Structure & Module Organization

`FastMLFE2.lean` is the umbrella import for the Lean 4 library. The library is organized into
10 compact modules under `FastMLFE2/`:

- **Exact Real Theory**: `LocalEquation.lean`, `MeanResidual.lean`, `Clamping.lean`,
  `Iteration.lean`, `Grid.lean`, and `Multilevel.lean`.
- **IEEE 754 Floating-Point Verification**: `IEEE754/Model.lean`, `IEEE754/Pathologies.lean`,
  and `IEEE754/SafeSolver.lean`.

Project documentation lives in `docs/`. The Python/C++20/CUDA evaluation harness is isolated in
`evaluation/`, with Python package code in `evaluation/src/fastmlfe2_eval`, C++20/nanobind
implementation in `evaluation/cpp`, benchmark scripts in `evaluation/scripts`, and pytest suites
in `evaluation/tests`.

## Build, Test, and Development Commands

- `lake exe cache get`: download Mathlib build artifacts before a fresh build.
- `lake build`: build the Lean library and verify all proofs (0 errors, 0 warnings, 0 `sorry`).
- `lake env lean FastMLFE2/Path/File.lean`: check one Lean file in project context.
- `cd evaluation && uv sync`: install evaluation dependencies and build the C++20 extension.
- `cd evaluation && uv run pytest`: run the Python/C++/IEEE 754 evaluation tests.
- `cd evaluation && uv run ruff check .`: lint Python code using the configured rules.

## Coding Style & Naming Conventions

Lean code follows Mathlib style: 2-space indentation, descriptive theorem names, a 100-character
line limit, `relaxedAutoImplicit = false`, and `weak.linter.mathlibStandardSet = true`. Keep
module names aligned with directory structure and prefer specific imports over broad additions.
Do not change theorem statements, docstrings, or add custom axioms unless intentional and
documented. Python code targets Python 3.10+, uses Ruff with line length 100, and keeps tests
named `test_*.py`.

## Testing Guidelines

For Lean changes, `lake build` is the primary verification gate. Use `lake env lean <file>` for
fast iteration, and always run full `lake build` before finishing. For evaluation changes, add
or update pytest coverage in `evaluation/tests` (including `test_numerical_stability.py` for
floating-point edge cases) and run `uv run pytest`; GPU tests skip automatically when no CUDA
runtime is available.

## Commit & Pull Request Guidelines

Use concise Conventional Commit-style subjects such as `feat:`, `fix:`, `docs:`, or `test:`
with an imperative summary. Pull requests should describe the mathematical or evaluation change,
list the verification commands run, and note any environment-specific skipped tests.

## Agent-Specific Instructions

When working with Lean, search existing Mathlib/project lemmas before writing new proof
machinery. Keep generated scratch files outside the repository root.
