module
public import Aaqdd.GraphEnclosure
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.Linarith

/-! After a lossy merge, the normalized-state enclosure can use unitarity
without choosing compatible labels for the widened graph. -/
@[expose] public section
namespace Aaqdd.Graph
open scoped BigOperators
noncomputable section

def mass (v : Word n → ℂ) : ℝ := ∑ x, ‖v x‖^2

open Classical in
theorem mass_mulVec [DecidableEq (Word n)] (U : Gate n) (h : U.conjTranspose * U = 1) (v : Word n → ℂ) :
    mass (U.mulVec v) = mass v := by
  have gram (w : Word n → ℂ) : ((mass w : ℝ) : ℂ) = dotProduct (star w) w := by
    simp [mass, dotProduct, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [gram, gram, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h,
    Matrix.vecMul_one]

open Classical in
theorem mass_circuit [DecidableEq (Word n)] (gs : List (Instruction n)) (v : Word n → ℂ)
    (hu : ∀ g ∈ gs, g.matrix.conjTranspose * g.matrix = 1) :
    mass ((circuitMatrix gs).mulVec v) = mass v := by
  induction gs generalizing v with
  | nil => simp [circuitMatrix]
  | cons g gs ih =>
    have hh := mass_mulVec g.matrix (hu g (by simp)) v
    have hrest := ih (g.matrix.mulVec v) (fun l hl => hu l (by simp [hl]))
    simpa only [circuitMatrix, List.foldr_cons, Matrix.mulVec_mulVec] using hrest.trans hh

open Classical in
/-- Evolve any one point of a widened diagram by exact unitary gates.
The sum of its initial squared error bounds controls each final amplitude. -/
theorem unitaryCircuit_distance [DecidableEq (Word n)]
    (gs : List (Instruction n)) (v a : Word n → ℂ)
    (hu : ∀ g ∈ gs, g.matrix.conjTranspose * g.matrix = 1)
    (bound : Word n → ℝ) (hb : ∀ y, ‖a y - v y‖^2 ≤ bound y) (x : Word n) :
    ‖(circuitMatrix gs).mulVec a x - (circuitMatrix gs).mulVec v x‖^2 ≤ ∑ y, bound y := by
  have hl : mass ((circuitMatrix gs).mulVec (a - v)) ≤ ∑ y, bound y := by
    rw [mass_circuit gs _ hu]
    exact Finset.sum_le_sum (fun y _ => hb y)
  rw [Matrix.mulVec_sub] at hl
  exact le_trans (Finset.single_le_sum (f := fun y =>
    ‖(circuitMatrix gs).mulVec a y - (circuitMatrix gs).mulVec v y‖^2)
    (fun y _ => sq_nonneg _) (Finset.mem_univ x)) hl

def unitBox : Box := ⟨⟨⟨-1,1⟩,⟨-1,1⟩⟩, 0, by norm_num [Rect.Holds, Span.Holds]⟩

theorem normalized_enclosure_of (b : D) [AmplitudeDomain D]
    (unit : ∀ z : ℂ, ‖z‖ ≤ 1 → AmplitudeDomain.Holds b z)
    (v : Word (n+1) → ℂ) (hv : mass v ≤ 1) (x : Word (n+1)) :
    AmplitudeDomain.Holds ((uniform n b).box x ()) (v x) := by
  have hs : ‖v x‖^2 ≤ mass v := Finset.single_le_sum
    (f := fun y => ‖v y‖^2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  have hm : ‖v x‖ ≤ 1 := by nlinarith [hs.trans hv]
  rw [uniform_box]
  exact unit _ hm

theorem unitBox_sound (z : ℂ) (hm : ‖z‖ ≤ 1) : unitBox.Holds z := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hm)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hm)
  simpa [Box.Holds, unitBox, Rect.Holds, Span.Holds] using And.intro hr hi

theorem normalized_enclosure (v : Word (n+1) → ℂ) (hv : mass v ≤ 1) (x : Word (n+1)) :
    ((uniform n unitBox).box x ()).Holds (v x) := normalized_enclosure_of unitBox unitBox_sound v hv x

open Classical in
theorem unitaryCircuit_enclosed_of (b : D) [AmplitudeDomain D]
    (unit : ∀ z : ℂ, ‖z‖ ≤ 1 → AmplitudeDomain.Holds b z)
    (gs : List (Instruction (n+1))) (v : Word (n+1) → ℂ)
    (hu : ∀ g ∈ gs, g.matrix.conjTranspose * g.matrix = 1) (hv : mass v ≤ 1) (x : Word (n+1)) :
    AmplitudeDomain.Holds ((uniform n b).box x ()) ((circuitMatrix gs).mulVec v x) := by
  exact normalized_enclosure_of b unit _ ((mass_circuit gs v hu).le.trans hv) x

open Classical in
theorem unitaryCircuit_enclosed (gs : List (Instruction (n+1))) (v : Word (n+1) → ℂ)
    (hu : ∀ g ∈ gs, g.matrix.conjTranspose * g.matrix = 1) (hv : mass v ≤ 1) (x : Word (n+1)) :
    ((uniform n unitBox).box x ()).Holds ((circuitMatrix gs).mulVec v x) :=
  unitaryCircuit_enclosed_of unitBox unitBox_sound gs v hu hv x

end
end Aaqdd.Graph
