# aaqdd · Abstract additive quantum decision diagrams

AAQDDs represent quantum state vectors as layered graphs with complex amplitudes on their edges. Outgoing edges on the same side add, and multiple parents can share a child. The C++ OpenQASM interpreter runs circuits on these graphs. Lean checks the mathematical correspondence between the graph algorithms and matrix evolution. [Theory notes](doc/main.pdf)

[Global compression](doc/COMPRESSION.md) studies minimum size under an amplitude error bound and minimum error under per-layer node caps. It includes a small-instance solver for finite coefficient palettes and width bounds for unrestricted additive graphs.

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

## Choose merges in C++

The [root error scorer](doc/MERGING.md) ranks pairs or partitions of one diagram level. Pass `selection::MIN_ROOT_BOUND` to `reduction::max_nodes_per_level` to minimize the estimated upper bound on output widening. Scoring uses the simulator's double precision. The default remains `selection::MIN_IMPRECISION`.

## Measure a graph in C++

The [measurement library](doc/MEASUREMENT.md) accepts patterns such as `1?0` for a partial computational-basis outcome. It computes mass and probability bounds, projects or conditions the state, and bounds the Euclidean error between two graphs without expanding the state vector. Link the `measurement` target and include [measurement.h](include/measurement.h).

## Check the graph proofs in Lean

```sh
lake build
test/replay.sh
```

| Result | Lean guarantee |
| --- | --- |
| [Graph semantics](Aaqdd/Graph.lean) and [state-vector encoding](Aaqdd/GraphTable.lean) | Each basis word selects a side at every layer. The sum counts each weighted edge occurrence. Encoding a positive-height vector as a prefix trie recovers its coefficients exactly. |
| [Measurement](Aaqdd/GraphMeasurement.lean) | Pairwise contraction computes exact marginal masses including interference. A positive-mass projection can be normalized at the root. A Euclidean error bound yields probability bounds. |
| [Exact gate and circuit correspondence](Aaqdd/GraphGates.lean) | The recursive quadrant rewrite at a consecutive block agrees with mathlib's matrix-vector product, with identity on untouched qubits. This includes the specialized X, phase and nonterminal global-phase rewrites and composition in circuit order. |
| [SWAP routing](Aaqdd/GraphRouting.lean) | Applying a supplied adjacent-SWAP ladder, a local gate, and the reversed ladder gives the corresponding conjugated matrix. Reordering operands permutes both matrix indices. |
| [Amplitude domains](Aaqdd/AmplitudeDomain.lean) and [polar arithmetic](Aaqdd/Polar.lean) | Cartesian rectangles and closed polar sectors both satisfy the graph laws. Rectangle addition gives the exact pointwise sum. Sector multiplication gives the exact pointwise product, including across a phase wrap. |
| [Exact reductions](Aaqdd/GraphReduction.lean) and [coefficient tables](Aaqdd/CoefficientTable.lean) | Dead-edge pruning and repacking into a shared suffix basis preserve each evaluated interval in either domain. |
| [Widening reductions](Aaqdd/GraphReduction.lean) and [non-additive chaining](Aaqdd/GraphChain.lean) | Replacing two nodes by a common enclosure widens each coordinate through arbitrary additive parents. The coefficient-wise merge aligns edge occurrences, and chaining yields one node per layer. |
| [Interval gates](Aaqdd/GraphEnclosure.lean) and [gates after widening](Aaqdd/GraphTable.lean) | Successive rewrites enclose the ordered matrix product for every compatible assignment of edge amplitudes and gate entries. Re-encoding the componentwise enclosure as an amplitude trie extends the guarantee to every vector in that enclosure. |
| [Cartesian](Aaqdd/GraphNorm.lean) and [polar](Aaqdd/GraphPolar.lean) normalized-state bounds | The unit square and unit disk each enclose every amplitude after a circuit of unitary matrices on a normalized state. |

See the [proof map and scope](doc/FORMALIZATION.md) for the exact-arithmetic vs. C++ binary64 boundary, and [research artifacts](paper/README.md) for the optional Lean product-chain executable and benchmarks.
