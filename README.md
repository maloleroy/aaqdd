# aaqdd · Certified quantum simulation with additive decision diagrams

aaqdd answers questions about the output of a quantum circuit with a proved error bound. Give the native Lean simulator a circuit, a positive term budget, and a measurement pattern. It returns rational lower and upper Born probabilities. A fully specified basis word also gives an algebraic amplitude and a global Euclidean error radius. [Research report](paper/main.pdf) · [Measurements and raw data](analysis/results/README.md)

## Run a verified circuit

Elan reads the pinned Lean toolchain. From the repository root, build the proofs and executable, then prepare a Bell pair and query its last qubit.

```sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum
lake build
.lake/build/bin/aaqdd-cert 2 2 examples/bell.aaqdd '?1'
```

```text
terms 2
radius 0
probability 1/2 1/2
```

The arguments are `QUBITS BUDGET CIRCUIT_FILE QUERY`. Each circuit line contains a lowercase gate and zero-based indices. The runner accepts `x h s t` and `cx ch cs ct`. For a controlled gate the control comes first. Blank lines and `#` comments are allowed. In a query, the leftmost character corresponds to qubit 0. Quote wildcard patterns in the shell. [Example circuit](examples/bell.aaqdd)

For query `11` on this circuit, the output includes `real 0 1/2` and `imag 0 0`. Each pair `a b` denotes the exact number `a + b√2`. The amplitude is therefore √2/2. Reducing the budget to one allows one branch to be discarded, and the radius becomes positive. All reported probabilities refer to the normalized ideal state, including when the retained terms have lost norm.

## What Lean checks

| Result | Guarantee |
| --- | --- |
| [Circuit evolution](Aaqdd/Certificate.lean) | After every gate the retained vector is within the reported radius of ideal complex evolution. A positive budget B permits at most B retained terms and at most 2B expanded candidates. |
| [Discarded mass](Aaqdd/Gram.lean) | Pairwise overlaps compute the exact squared norm of a group of product chains, including constructive and destructive interference. |
| [Measurements](Aaqdd/Marginal.lean) | Every reported interval encloses the ideal Born probability for the requested pattern, including any number of unspecified sites. |
| [General additive DAG](Aaqdd/Diagram.lean) | Rational rectangle contraction encloses every compatible amplitude. Cutting an oversized suffix preserves all admitted values and satisfies the width budget when the root level fits. |
| [Single-root export](Aaqdd/Export.lean) | On a nonempty register, combine all retained chains into one AAQDD, apply a separate cut budget, and bound every matching ideal amplitude in a single complex rectangle. |

The simulator stores exact coefficients in ℚ(√2, i). A local gate updates one spinor per term. A coherent control can split a term into two. On overflow the simulator keeps the terms with the largest estimated squared norms and adds an upper bound on the discarded vector's norm to the radius. A term cap bounds structural size. Rational coefficient lengths can grow with circuit depth. A large radius can give the full probability interval [0, 1]. The proofs cover the executable kernel and its ideal mathematical specification. Text parsing, native compilation, and the runtime are tested parts of the trust boundary.

Recheck the compiled proofs, axiom audit, and independent CLI integration tests with

```sh
test/replay.sh
uv run python test/certified_cli.py
```

## C++ OpenQASM frontend

The C++23 `prompt` supports a wider gate vocabulary including parameterized rotations. Its numerical mode uses binary64. With reduction disabled, an amplitude rectangle can be a rounded point. Widened runs use a separate unit-norm error bound. The Lean proofs above apply to `aaqdd-cert`. [Frontend scope and corrections to the prototype study](paper/KNOWN_ISSUES.md)

```sh
git submodule update --init --recursive
uv sync --project analysis --locked
cmake -S . -B build -GNinja -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_COMPILER=clang++
cmake --build build
ctest --test-dir build --output-on-failure
./build/prompt
```

Enter one semicolon-terminated statement per line, or pass a QASM file to `prompt`. Gates queue until a query requests the diagram.

```text
qubit[2] q;
@reduce(2);
h q[0];
cx q[0],q[1];
@describe;
@intervals;
```

| Directive | Effect |
| --- | --- |
| `@reduce(N)` | Cap nodes at each nonterminal level after every gate. |
| `@exact` | Disable further automatic reduction. Previously lost information stays abstract. |
| `@intervals` | Print the numerical mode and all amplitude rectangles, up to 16 qubits. |
| `@memory`, `@describe` | Simulate queued gates and report structural bytes or graph statistics. |
| `@build`, `@list`, `@eval`, `@help` | Build the initial diagram, list queued actions, evaluate, or show command help. |

The original theory notes and project deliverables remain in [doc](doc/) and [deliverables](deliverables/). The archived ACM manuscript and raw comparisons are linked from the [research artifact guide](paper/README.md).
