# Repository Guidelines

## Project Structure & Module Organization

`FastMLFE2.lean` is the umbrella import for the Lean library. Source modules live under
`FastMLFE2/`: core semantics in `Core/`, canonical grid and multilevel constructions in
`Canonical/`, assumptions in `Assumptions/`, fixed-point models in `FixedPrecision/`, and
machine-checked results in `Theorems/`. Project documentation is in `docs/`. The Python/C++
evaluation harness is isolated in `evaluation/`, with Python package code in
`evaluation/src/fastmlfe2_eval`, C++ bindings in `evaluation/cpp`, scripts in
`evaluation/scripts`, and pytest tests in `evaluation/tests`.

## Build, Test, and Development Commands

- `lake exe cache get`: download mathlib build artifacts before a fresh build.
- `lake build`: build the Lean library and check all proofs.
- `lake env lean FastMLFE2/Path/File.lean`: check one Lean file in project context.
- `cd evaluation && uv sync`: install evaluation dependencies.
- `cd evaluation && uv run pytest`: run the Python evaluation tests.
- `cd evaluation && uv run ruff check .`: lint Python code using the configured rules.

## Coding Style & Naming Conventions

Lean code follows mathlib style: 2-space indentation, descriptive theorem names, and a
100-character line limit. Keep module names aligned with directory structure and prefer
specific imports over broad additions. Do not change theorem statements, docstrings, or add
axioms unless the change is intentional and documented. Python code targets Python 3.10+,
uses Ruff with line length 100, and should keep tests named `test_*.py`.

## Testing Guidelines

For Lean changes, `lake build` is the primary verification gate. Use
`lake env lean <file>` for fast iteration, but run the full build before submitting proof
changes. For evaluation changes, add or update pytest coverage in `evaluation/tests` and run
`uv run pytest`; include GPU-specific tests only when the required CUDA/CuPy environment is
available.

## Commit & Pull Request Guidelines

Recent commits use concise Conventional Commit-style subjects such as
`feat: add anchored local equation layer`. Prefer `feat:`, `fix:`, `docs:`, or `test:` with
an imperative summary. Pull requests should describe the mathematical or evaluation change,
list the verification commands run, and mention any remaining Lean linter warnings, sorries,
or environment-specific skipped tests.

## Agent-Specific Instructions

When working with Lean, search existing mathlib/project lemmas before writing new proof
machinery. Prefer the Lean LSP MCP tools for goals, diagnostics, and local search when
available. Keep generated scratch files outside the repository root.
