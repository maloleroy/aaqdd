# Scope of the guarantees

## Verified simulator

The model is pure-state unitary evolution from the all-zero basis state. It covers X, H, S, T and one-control versions with distinct operands. It computes final measurement probabilities for basis words and wildcard patterns. Dynamic circuits, noise channels, and arbitrary-angle rotations require additional semantics. The executable and proof share the circuit fold and arithmetic. The reader, compiler, runtime, allocator and hardware are outside the formal model.

The budget counts retained product chains. Before truncation a gate can produce up to twice that many candidates. Exact coefficient sizes and circuit text consume additional storage. The general rectangular DAG has a separate node-width theorem. Neither parameter sets an RSS limit.

The radius adds losses across successive gates. This can erase all information about a queried probability. The fixed rational enclosure for √2 and the upward-rounded norm calculation can introduce slack even when the exact algebraic center is available. The layered benchmark reports the full [0, 1] measurement interval at every tested budget. [Measurements](../analysis/results/README.md)

## Corrections to the archived prototype study

The archived C++ ACM paper and its data describe the implementation at `2bec253`. Two qualifications affect its soundness and memory claims.

1. After the first widening merge, a short-circuited Boolean expression skipped subsequent reducer calls. Merges could also introduce suffix nodes at previously visited levels. The archived measurements identify requested budgets. They cannot establish that small-circuit runs respected those budgets after every gate. The current driver checks each gate and processes oversized levels from the root down.
2. The prototype's Cartesian arithmetic used ordinary floating-point operations. In unmerged mode it reported rounded points and the historical analysis filled an absent error bound with zero. Containment was measured against binary64 Aer vectors with tolerance. These observations do not prove exact real containment. Current C++ output labels its numerical mode, rounds each step in the widened unit-norm calculation upward, and leaves a missing global bound empty in the analysis.

Current C++ runs can repack small diagrams into a dense middle coefficient layer when it fits the cap. Once a larger register widens, the normalized unit box encloses subsequent states with zero midpoint. These changes affect accuracy, timings and retained storage. Reproduce the archived comparisons using their recorded revision. Native pointer ownership, floating-point gate implementations and OpenQASM semantics have regression coverage without a Lean refinement proof.

The historical derivations under `doc/Reduction` include coefficient-wise merge proposals. Under independent-occurrence semantics, two opposite-signed edges to a shared uncertain child may span a nonzero interval. The verified cut contracts the contributions independently before replacing the suffix. [Formal semantics](../Aaqdd/Diagram.lean)
