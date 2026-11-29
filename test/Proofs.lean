import Coto

/-- info: 'Coto.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.run_sound

/-- info: 'Coto.query_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.query_sound

/-- info: 'Coto.probability_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.probability_sound

/-- info: 'Coto.run_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.run_width

/-- info: 'Coto.Diagram.DAG.reduce_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.Diagram.DAG.reduce_width

/-- info: 'Coto.Diagram.DAG.bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.Diagram.DAG.bounds_sound

/-- info: 'Coto.Diagram.DAG.reduce_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.Diagram.DAG.reduce_sound

/-- info: 'Coto.Diagram.encoded_term_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.Diagram.encoded_term_sound

/-- info: 'Coto.gramMass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.gramMass_spec


/-- info: 'Coto.marginal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.marginal_sound

/-- info: 'Coto.expansion_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.expansion_size

namespace Regression
open Coto Coto.Diagram

-- Two edges of opposite sign share an uncertain suffix. Independent choices
-- permit the endpoints -2 and +2 even though the coefficients add to zero.
private def realBox (lo hi : Rat) : Rect := ⟨⟨lo, hi⟩, .point 0⟩
private def shared : DAG 2 1 :=
  let tail : DAG 1 2 := .cut #v[(realBox (-1) 1, Rect.zero), (Rect.zero, Rect.zero)]
  .layer #v[([(Rect.one, (0 : Fin 2)), (realBox (-1) (-1), 0)], [])] tail

#guard ((shared.reduce 1).bounds (fun _ => some false))[0] == realBox (-2) 2
#guard ((shared.reduce 1).bounds (fun _ => some true))[0] == Rect.zero

-- Two coherent, opposite vectors cancel exactly in a discarded batch.
private def plus : Chain 1 := #v[⟨.one, .one⟩]
private def minus : Chain 1 := #v[⟨Amp.one.neg, Amp.one.neg⟩]
#guard discardCost [plus, minus] == 0
end Regression

/-- info: 'Coto.Diagram.amplitudeBox_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Coto.Diagram.amplitudeBox_sound

namespace Regression
open Coto Coto.Diagram
private def bell := run 2 2 [.single .h 0, .ctrl .x 0 1 (by decide)]
#guard amplitudeBox bell 2 (fun i => some (i == 1)) == Rect.zero
#guard ((encodeSum bell.terms).reduce 1).width == 1
end Regression
