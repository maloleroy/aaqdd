# Graph proofs and native algorithms

The proofs use the layered graph in [Graph.lean](../Aaqdd/Graph.lean). Each layer has a table of left and right edge lists indexed by node identity. A child identifier is a reference into the next layer. Each row lists finitely many edges. Theorems quantify over the identifier types, so they apply in particular to finite tables and shared nodes.

## Native correspondence

| Theory | Lean | C++ |
| --- | --- | --- |
| Leaf, left/right amplitude sums | `DAG.evalWith`, `DAG.eval`, `DAG.box` | [Diagram::evaluate](../src/diagram.cpp) |
| Encode a concrete state vector | `from_state_vector_exact` | [Diagram::from_state_vector](../src/diagram.cpp) |
| Computational-basis measurement | `DAG.project_box`, `DAG.gram_correct`, `DAG.gram_distance`, `DAG.marginal_correct`, `DAG.postselect_normalized`, `probability_bounds` | [measurement](../src/measurement.cpp) |
| Polar product, enclosing sum and cover | `Polar.mul_exact`, `Sector.normalizedProduct_exact`, `Polar.add_holds`, `Polar.hull_sound` | [polar interval arithmetic](../src/absi/polar.cpp) |
| General local gate | `transformRows_correct`, `Instruction.correct` | [transformed and apply_gate_matrix](../src/gateappliers.cpp) |
| X, phase, global phase | `flip_correct`, `phase_correct`, `globalPhase_correct` | [apply_x, apply_phase and apply_gphase](../src/gateappliers.cpp) |
| Routed gate | `routed_gate_correct`, `permuted_mulVec` | [apply_gate_to_qubits and reorder_basis_index](../src/gateappliers.cpp) |
| Componentwise enclosure and shared-node replacement | `DAG.radiusBox_sound`, `redirect_sound`, `forceMerge_sound` | [Diagram::enclosure and replace_nodes_at_height](../src/diagram.cpp), [force_merge](../src/reduction.cpp) |
| Bound the increase at the root of a Cartesian merge | `Box.movement_criterion`, `redirect_error`, `forceMerge_error`, `forceMerge_distance` | [Quantitative graph proofs](../Aaqdd/GraphMerge.lean) for the uniform merge |
| Tighten a merge or transport its error | `sideMerge_bounds`, `total_movement` | [GraphMerge](../Aaqdd/GraphMerge.lean) proves containment for separate left and right boxes and exact propagation of endpoint movements through rows with point weights. |
| Preserve evaluated coefficients | `DAG.prune_exact`, `repack_exact` | [cut_dead_branches and CoefficientTable](../src/reduction.cpp) |
| Enclose a circuit after large-state widening | `unitaryCircuit_enclosed` | [enclose_normalized_state](../src/reduction.cpp), [QasmContext::simulate](../src/qasm/context.cpp) |
| Bound the error of one point after exact unitary evolution | `unitaryCircuit_distance` | [GraphNorm](../Aaqdd/GraphNorm.lean) bounds each final amplitude using the sum of initial squared error bounds. |

The gate proof splits the matrix sum by input side. The graph rewrite independently constructs one edge list per quadrant and recurses on child rows. At scalar blocks it scales the incoming coefficient and reuses the suffix. Additive contraction moves the matrix sum through each unchanged ancestor. The matrix specification uses explicit Kronecker deltas to hold the prefix and suffix fixed. The circuit theorem multiplies the resulting embedded matrices in execution order.

The widening proof orders the represented sets of complex amplitudes by inclusion at each coordinate. It replaces each incoming edge individually, so redirection can preserve two contributions even when both edges now point to the same node. A finite sequence of such steps preserves inclusion by transitivity. The alternative coefficient-wise merge in the notes uses an explicit matching of edge occurrences. Two weights of opposite sign pointing to a child enclosed by `[-1,1]` demonstrate why summing the weights first can collapse a rectangle incorrectly.

## Global width bounds

For a fixed bit order, [GraphCompression.lean](../Aaqdd/GraphCompression.lean) counts internal table sizes from root to terminal, excluding both endpoints. Each cut puts the read bits in a row index and the remaining bits in a column index. `Compression.ranks_le_widths` bounds all these row ranks by the corresponding table sizes. `Compression.realize_ranks` realizes them simultaneously with complex weights. Both apply to additive rows with sharing. Zero ranks permit empty tables.

For Cartesian boxes, `Compression.approximate_ranks` selects one point on every edge. If all output points lie within a given distance of the requested amplitudes, the resulting vector obeys that same distance bound and every cut constraint simultaneously. At zero error, `Compression.zero_error_ranks` gives the rank bound on the requested vector itself.

When the boxes also contain the target, [`Compression.midpoint_ranks`](../Aaqdd/GraphMidpoint.lean) improves the distance bound by a factor $1-2^{-n}$ at height $n$. After evaluating the edge midpoints, each coordinate lies at least a fraction $2^{-n}$ of the corresponding output interval's length from either endpoint. The rank statements concern exact complex weights. They leave edge minimization and the search over positive-error enclosures outside Lean.

## Interval semantics and scope

The graph lemmas quantify over an amplitude domain. Its membership predicate interprets each interval as a set of complex values. Addition and multiplication enclose pointwise arithmetic and preserve inclusion. The hull encloses both operands. Both instances prove these laws, including the identities used in pruning and repacking and the associative, commutative sum used to align edge occurrences. [Domain laws and Cartesian instance](../Aaqdd/AmplitudeDomain.lean) · [Polar instance](../Aaqdd/Polar.lean)

| Representation | Arithmetic used by the graph |
| --- | --- |
| Cartesian rectangle $[a,c]+i[b,d]$ | Rational real and imaginary endpoints. Addition gives the exact pointwise sum (`Box.add_exact`). Multiplication encloses the real and imaginary parts of the complex product. The hull takes coordinatewise extrema. |
| Closed polar sector | Real nonnegative radii and lifted angles in radians. Multiplication gives the exact pointwise product. Wrapping the start or capping a full turn preserves membership. The hull chooses an enclosing arc across the phase cut. Adding the zero singleton returns the other operand. Two nonzero operands give the disk of radius equal to the sum of the outer radii. |

A compatible assignment fixes the same concrete coefficient on every visit to a shared edge. Given such an assignment and compatible gate entries, `applyBox_sound` encloses the exact matrix image for one gate. `intervalCircuit_sound` carries the concrete witnesses through a list of local block rewrites and encloses their ordered matrix product. Each gate may have its own size and location. Both results apply to rectangles and sectors. [Interval gate and circuit proofs](../Aaqdd/GraphEnclosure.lean)

Taking the coordinatewise product of evaluated intervals forgets correlations. After a widening, `gate_after_widening` covers every vector in that product by re-encoding the components as independent edge coefficients, at potentially exponential cost. For a unitary circuit and input squared norm at most one, Lean also proves a uniform enclosure by the Cartesian unit square or the polar unit disk. The native large-state path uses the square. [Re-encoding theorem](../Aaqdd/GraphTable.lean) · [Cartesian bound](../Aaqdd/GraphNorm.lean) · [Polar bound](../Aaqdd/GraphPolar.lean)

The C++ polar interval API measures angles in half-turns. Its `enclosing_sum` implements the disk formula. For example, two point operands $1$ and $-1$ give a disk of radius $2$. The standalone `operator+` also provides a scalar shortcut when both operands are singleton real values. The graph's associativity proof uses `enclosing_sum`. The OpenQASM simulator uses Cartesian intervals. [Polar implementation](../src/absi/polar.cpp) · [Simulator interval type](../include/absi.h)

The [merge selection note](MERGING.md) develops the error criterion, a fast bound for all pairs, exact search on a single cut and guarantees for later gates.

The checked statements use exact arithmetic. Native tests exercise binary64 operations, graph ownership, the routing planner, and the budget loop. The route theorem takes a supplied ladder and the merge theorem permits any selected pair. The Cartesian error proof bounds each new amplitude's distance to the old rectangle at the same word. It uses a uniform additive budget for each replaced node and propagates the budgets through every ancestor. Centering and other error-estimation proposals in the notes have separate proof obligations.

[GraphMeasurement.lean](../Aaqdd/GraphMeasurement.lean) checks the general additive graph's projected amplitudes and Gram recurrence. It also checks probability bounds from a supplied final Euclidean error. The [measurement note](MEASUREMENT.md) separately derives the Cartesian graph error recurrence, conditional interval scaling and operation counts.

`lake build` checks the graph theorem library. `test/replay.sh` replays each proof module with Lean's checker and audits the main statements for additional axioms. [Proof audit](../test/Proofs.lean)
