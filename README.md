# aaqdd · Abstract additive quantum decision diagrams

AAQDDs represent quantum state vectors as layered graphs with complex amplitudes on their edges. Outgoing edges on the same side add, and multiple parents can share a child. The C++ OpenQASM interpreter runs circuits on these graphs. Lean checks the mathematical correspondence between the graph algorithms and matrix evolution. [Theory notes](doc/main.pdf)

## Run a circuit in C++

```sh
git submodule update --init --recursive
uv sync --project analysis --locked
cmake -S . -B build -GNinja -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_COMPILER=clang++
cmake --build build
ctest --test-dir build --output-on-failure
./build/prompt
```

Enter one semicolon-terminated statement per line, or pass a QASM file to `prompt`. For example, prepare a Bell state and query its amplitude rectangles.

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
| `@exact` | Disable automatic reduction. Previously widened states stay abstract. |
| `@intervals` | Print the numerical mode and all amplitude rectangles, up to 16 qubits. |
| `@memory`, `@describe` | Simulate queued gates and report structural bytes or graph statistics. |
| `@build`, `@list`, `@eval`, `@help` | Build the initial diagram, list queued actions, evaluate, or show command help. |

## Check the graph proofs in Lean

```sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Data.Matrix.Mul Mathlib.LinearAlgebra.Matrix.ConjTranspose Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
lake build
test/replay.sh
```

| Result | Lean guarantee |
| --- | --- |
| [Graph semantics](Aaqdd/Graph.lean) and [state-vector encoding](Aaqdd/GraphTable.lean) | Each basis word selects a side at every layer. The sum counts each weighted edge occurrence. Encoding a positive-height vector as a prefix trie recovers its coefficients exactly. |
| [Exact gate and circuit correspondence](Aaqdd/GraphGates.lean) | The recursive quadrant rewrite at a consecutive block agrees with mathlib's matrix-vector product, with identity on untouched qubits. This includes the specialized X, phase and nonterminal global-phase rewrites and composition in circuit order. |
| [SWAP routing](Aaqdd/GraphRouting.lean) | Applying a supplied adjacent-SWAP ladder, a local gate, and the reversed ladder gives the corresponding conjugated matrix. Reordering operands permutes both matrix indices. |
| [Exact reductions](Aaqdd/GraphReduction.lean) and [coefficient tables](Aaqdd/CoefficientTable.lean) | Dead-edge pruning and repacking into a shared suffix basis preserve each amplitude rectangle. |
| [Widening reductions](Aaqdd/GraphReduction.lean) and [non-additive chaining](Aaqdd/GraphChain.lean) | Replacing two nodes by a common enclosure widens each coordinate through arbitrary additive parents. The coefficient-wise merge aligns edge occurrences, and chaining yields one node per layer. |
| [Interval gates](Aaqdd/GraphEnclosure.lean) and [gates after widening](Aaqdd/GraphTable.lean) | Direct rewrites enclose every compatible assignment of concrete edge amplitudes and gate entries. Re-encoding the componentwise enclosure as an amplitude trie extends the guarantee to every vector in that enclosure. |
| [Normalized-state fallback](Aaqdd/GraphNorm.lean) | The unit square encloses every amplitude after a circuit of unitary matrices on a normalized state. |

The theorems use exact complex arithmetic and Cartesian boxes with rational endpoints. C++ uses binary64, and its direct simulation reports nominal values. Native rounding, pointer operations, and the operand-to-ladder planner are covered separately from the Lean theorem statements. The earlier Lean product-chain executable remains available as an optional research artifact. [Proof map and scope](doc/FORMALIZATION.md) · [Research artifacts](paper/README.md)
