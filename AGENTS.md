## Project

- `include/`, `src/`, `test/`: C++23 AAQDD library, OpenQASM simulator (`prompt`), and GoogleTest suites.
- `Aaqdd/`, `Aaqdd.lean`, `Main.lean`: Lean 4 formalization of the graph algorithms and interval semantics (`doc/FORMALIZATION.md`), plus the optional product-chain artifact (`Aaqdd.Reference`, `aaqdd-cert`).
- `analysis/`: Python 3.13 (`uv`) analysis, benchmarks, plots, and tests of those tools (`analysis/tests/`). Keep AAQDD algorithms and their tests in C++ and reuse the native implementation from Python.
- `doc/`: Theory notes (`doc/main.tex` -> `doc/main.pdf`) and proof map (`doc/FORMALIZATION.md`).
- `paper/`: Research report (`paper/main.tex`) and archived prototype (`paper/prototype.tex`).
- `archives/` and `deliverables/`: Historical material; leave untouched unless asked.

## Commands

- Setup: `git submodule update --init --recursive` and `uv sync --project analysis --locked` (for QASMBench/Python tests); `lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Analysis.SpecialFunctions.Complex.Arg Mathlib.Data.Matrix.Mul Mathlib.LinearAlgebra.Matrix.ConjTranspose Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum` on a fresh Lean checkout.
- C++: `cmake -S . -B build -GNinja -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_COMPILER=clang++ && cmake --build build && ctest --test-dir build --output-on-failure`
- Lean: `lake build && test/replay.sh` (also `lake build Aaqdd.Reference aaqdd-cert && test/replay.sh --reference` when touching the reference artifact)
- Python (from `analysis/`): `uv run ruff format .`, `uv run ruff check .`, `uv run python -m unittest discover -s tests`
- Full verification: `make -C paper verify`

## Code, Lean, and LaTeX

- C++ closing braces have no trailing comments.
- Use the simulator's `double` precision in C++ and built-in `float` in Python. Keep exact arithmetic in Lean.
- Scope boundary: Lean proves exact complex amplitudes, rational Cartesian endpoints, and real polar radii/angles (using a disk sum for two nonzero polar operands, which can widen cancellations). The C++ simulator uses Cartesian binary64 arithmetic and nominal values; machine rounding, pointer ops, and the SWAP-routing planner are outside the Lean theorems.
- Python: run via `uv`. Never use `getattr`, `hasattr`, `__dict__`, `dir`, `try/except` (except `KeyboardInterrupt` for plots/input), `from __future__ import annotations`, or imports inside `if` blocks (top-of-function local imports are fine). Annotate non-inferred types; prefer dataclasses and functions over OOP.
- Lean: keep notations aligned with `doc/` and `src/` (`doc/FORMALIZATION.md`).
- LaTeX: recompile the PDF next to the `.tex` file after edits, keeping aux files out of source directories (`make -C paper pdf`, or `latexmk -pdf -cd -emulate-aux-dir -auxdir="$PWD/build-tex" <file.tex>`).

## Git

- Pull when starting to work and stop immediately on conflicts.
- Format and verify before committing. Make atomic commits with titles starting with a capitalized verb ("Add", "Fix", "Update", ...).
- Commit all repository changes before handing work back; never commit secrets or credentials; only push when explicitly asked.
- You have access to the `gh` CLI.

## Behavior and reporting

- You fully own the code: refactor and extend freely, and run commands proactively unless they risk breaking things.
- Detach/background long-running tasks instead of polling them.
- Keep reports short, plain, and synthetic (avoid overusing bold). Focus on results and design; omit routine mentions of files, commands, types, formatting, tests, or side-effect doc updates unless central or actionable.
