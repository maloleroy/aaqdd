# Graph proofs and native algorithms

The proofs use the layered graph in [Graph.lean](../Aaqdd/Graph.lean). Each layer has a table of left and right edge lists indexed by node identity. A child identifier is a reference into the next layer. Each row lists finitely many edges. Theorems quantify over the identifier types, so they apply in particular to finite tables and shared nodes.

## Native correspondence

| Theory | Lean | C++ |
| --- | --- | --- |
| Leaf, left/right amplitude sums | `DAG.evalWith`, `DAG.eval`, `DAG.box` | [Diagram::evaluate](../src/diagram.cpp) |
| Encode a concrete state vector | `from_state_vector_exact` | [Diagram::from_state_vector](../src/diagram.cpp) |
| General local gate | `transformRows_correct`, `Instruction.correct` | [transformed and apply_gate_matrix](../src/gateappliers.cpp) |
| X, phase, global phase | `flip_correct`, `phase_correct`, `globalPhase_correct` | [apply_x, apply_phase and apply_gphase](../src/gateappliers.cpp) |
| Routed gate | `routed_gate_correct`, `permuted_mulVec` | [apply_gate_to_qubits and reorder_basis_index](../src/gateappliers.cpp) |
| Componentwise enclosure and shared-node replacement | `DAG.radiusBox_sound`, `redirect_sound`, `forceMerge_sound` | [Diagram::enclosure and replace_nodes_at_height](../src/diagram.cpp), [force_merge](../src/reduction.cpp) |
| Preserve evaluated coefficients | `DAG.prune_exact`, `repack_exact` | [cut_dead_branches and CoefficientTable](../src/reduction.cpp) |
| Enclose a circuit after large-state widening | `unitaryCircuit_enclosed` | [enclose_normalized_state](../src/reduction.cpp), [QasmContext::simulate](../src/qasm/context.cpp) |

The gate proof splits the matrix sum by input side. The graph rewrite independently constructs one edge list per quadrant and recurses on child rows. At scalar blocks it scales the incoming coefficient and reuses the suffix. Additive contraction moves the matrix sum through each unchanged ancestor. The matrix specification uses explicit Kronecker deltas to hold the prefix and suffix fixed. The circuit theorem multiplies the resulting embedded matrices in execution order.

The widening proof orders amplitude rectangles by inclusion at each coordinate. It replaces each incoming edge individually, so redirection can preserve two contributions even when both edges now point to the same node. A finite sequence of such steps preserves inclusion by transitivity. The alternative coefficient-wise merge in the notes uses an explicit matching of edge occurrences. Two weights of opposite sign pointing to a child enclosed by `[-1,1]` demonstrate why summing the weights first can collapse a rectangle incorrectly.

## Interval semantics and scope

A compatible edge assignment fixes the same concrete coefficient whenever the evaluation visits a shared edge. With such an assignment and compatible gate entries, `applyBox_sound` proves containment by following the exact graph rewrite and using the rectangle arithmetic at every step. The coordinatewise product of output boxes forgets correlations. Its contents can exceed the set of compatible edge assignments, so the direct interval theorem alone cannot transport that product through a gate. The theory notes give a two-component example. `gate_after_widening` proves a sufficient remedy by re-encoding the component boxes as independent edge coefficients, at potentially exponential cost. The native large-state path uses unitarity and the unit square.

The checked statements concern formulas over exact numbers. Native regression tests compare the C++ rewrites and reductions against these semantics on selected inputs. A machine-level refinement would have to account for native ownership, caches, floating-point gate constants and sums, the routing planner, and the budget loop. In particular, the gate theorem for a supplied ladder gives its conjugated matrix, and the merge theorem applies to any selected pair. The respective planner and budget guarantees are separate properties. The proofs focus on Cartesian boxes. The historical polar, centering, and error-estimation proposals under `doc/` have separate proof obligations.

`lake build` checks the graph theorem library. `test/replay.sh` replays each proof module with Lean's checker and audits the main statements for additional axioms. [Proof audit](../test/Proofs.lean)
