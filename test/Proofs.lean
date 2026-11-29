import Aaqdd

-- Reject proof placeholders and additional axioms in the graph correspondence.
/-- info: 'Aaqdd.Graph.from_state_vector_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.from_state_vector_exact

/-- info: 'Aaqdd.Graph.transformRows_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.transformRows_correct

/-- info: 'Aaqdd.Graph.Instruction.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.Instruction.correct

/-- info: 'Aaqdd.Graph.circuit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.circuit_correct

/-- info: 'Aaqdd.Graph.routed_gate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.routed_gate_correct

/-- info: 'Aaqdd.Graph.DAG.eval_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.DAG.eval_contains

/-- info: 'Aaqdd.Graph.applyBox_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.applyBox_sound

/-- info: 'Aaqdd.Graph.gate_after_widening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.gate_after_widening

/-- info: 'Aaqdd.Graph.DAG.prune_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.DAG.prune_exact

/-- info: 'Aaqdd.Graph.repack_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.repack_exact

/-- info: 'Aaqdd.Graph.DAG.radiusBox_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.DAG.radiusBox_sound

/-- info: 'Aaqdd.Graph.redirect_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.redirect_sound

/-- info: 'Aaqdd.Graph.alignedMerge_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.alignedMerge_sound

/-- info: 'Aaqdd.Graph.forceMerge_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.forceMerge_sound

/-- info: 'Aaqdd.Graph.DAG.chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.DAG.chain_sound

/-- info: 'Aaqdd.Graph.unitaryCircuit_enclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aaqdd.Graph.unitaryCircuit_enclosed
