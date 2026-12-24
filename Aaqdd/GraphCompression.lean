module
public import Aaqdd.GraphEnclosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Widths for additive diagrams in a fixed bit order. Successive row spaces
give the simultaneous minimum over exact complex diagrams. They also give
a necessary condition on every diagram with bounded enclosure error. -/
@[expose] public section
namespace Aaqdd.Graph
noncomputable section

/-- Count child tables between the root and terminal layers, in reading order.
Unreachable slots count too. The root and the terminal need no budget here. -/
inductive Widths {A : Type} : {n : ℕ} → {I : Type} → DAG A n I → List ℕ → Prop
  | last (row : Rows A I J) : Widths (.layer row .leaf) []
  | next [Fintype J] (row : Rows A I J) {d : DAG A (n+1) J} {ws}
      (h : Widths d ws) : Widths (.layer row d) (Fintype.card J :: ws)

theorem Widths.map {d : DAG A n I} (h : Widths d ws) (f : A → B) :
    Widths (d.mapWeights f) ws := by
  induction h with
  | last => exact .last _
  | next _ _ ih => exact .next _ ih

namespace Compression
open Submodule Module

/-- Move the next qubit into the row index of a table of suffixes. -/
def splitRows (v : I → Word (n+1) → ℂ) : I × Bool → Word n → ℂ :=
  fun (i,b) x => v i (b,x)

abbrev space (v : I → Word n → ℂ) := span ℂ (Set.range v)

/-- Ranks of the successive prefix/suffix matrices, excluding the trivial cuts. -/
def ranks : {n : ℕ} → {I : Type} → (I → Word (n+1) → ℂ) → List ℕ
  | 0, _, _ => []
  | n+1, _, v => finrank ℂ (space (splitRows v)) :: ranks (n := n) (splitRows v)

private theorem half_mem {v : I → Word (n+1) → ℂ} {f : Word (n+1) → ℂ}
    (h : f ∈ space v) (b : Bool) : (fun x => f (b,x)) ∈ space (splitRows v) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact subset_span ⟨(i,b),rfl⟩
  | zero => exact zero_mem _
  | add _ _ _ _ hf hg => exact add_mem hf hg
  | smul a _ _ hf => exact smul_mem _ a hf

private theorem row_mem (v : J → Word n → ℂ) (es : Edges ℂ J) :
    (fun x => dot 0 (·+·) (·*·) (fun j => v j x) es) ∈ space v := by
  induction es with
  | nil => exact zero_mem _
  | cons e _ ih =>
    obtain ⟨w,j⟩ := e
    have hj : v j ∈ space v := subset_span ⟨j,rfl⟩
    exact add_mem (smul_mem _ w hj) ih

/-- If the evaluated nodes span the requested vectors, every internal table
must be at least as wide as the corresponding cut rank. -/
theorem ranks_le_widths {v : K → Word (n+1) → ℂ} {d : DAG ℂ (n+1) I}
    (hd : Widths d ws) (h : ∀ k, v k ∈ space (fun i x => d.eval x i)) :
    List.Forall₂ (· ≤ ·) (ranks v) ws := by
  induction n generalizing I K ws with
  | zero => cases hd; exact .nil
  | succ n ih =>
    cases hd with
    | @next J _ _ _ row d ws hd =>
      have step : ∀ k, splitRows v k ∈ space (fun j x => d.eval x j) := by
        rintro ⟨k,b⟩
        have sub : space (splitRows (fun i x => (DAG.layer row d).eval x i)) ≤
            space (fun j x => d.eval x j) := by
          apply span_le.mpr
          rintro _ ⟨⟨i,a⟩,rfl⟩
          exact row_mem (fun j x => d.eval x j) (row i a)
        exact sub (half_mem (h k) b)
      have sub : space (splitRows v) ≤ space (fun j x => d.eval x j) := by
        apply span_le.mpr
        rintro _ ⟨k,rfl⟩
        exact step k
      exact .cons ((finrank_mono sub).trans (finrank_range_le_card _)) (ih hd step)

private theorem dot_basis [Fintype J] (c v : J → ℂ) :
    dot 0 (·+·) (·*·) v (Finset.univ.toList.map fun j => (c j,j)) =
      ∑ j, c j * v j := by
  classical
  have aux (l : List J) :
      dot 0 (·+·) (·*·) v (l.map fun j => (c j,j)) = (l.map fun j => c j * v j).sum := by
    induction l <;> simp [dot, *]
  rw [aux, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

/-- At each step a basis of the next suffix space suffices for all parent
rows simultaneously. The zero space gives an empty internal table. -/
private theorem realize (v : K → Word (n+1) → ℂ) (u : I → Word (n+1) → ℂ)
    (h : ∀ i, u i ∈ space v) :
    ∃ d : DAG ℂ (n+1) I, Widths d (ranks v) ∧ ∀ x i, d.eval x i = u i x := by
  induction n generalizing I K with
  | zero =>
    refine ⟨.layer (fun i b => [(u i (b,()),())]) .leaf, .last _, ?_⟩
    rintro ⟨b,⟨⟩⟩ i
    simp [DAG.eval, DAG.evalWith, dot]
  | succ n ih =>
    let S := space (splitRows v)
    let B := finBasis ℂ S
    let r (i : I) (b : Bool) : S := ⟨fun x => u i (b,x), half_mem (h i) b⟩
    obtain ⟨d,hd,he⟩ := ih (splitRows v) (fun j => (B j).val) (fun j => (B j).property)
    let row := fun i b => Finset.univ.toList.map fun j => (B.repr (r i b) j,j)
    refine ⟨.layer row d, ?_, ?_⟩
    · simpa only [Fintype.card_fin, ranks] using Widths.next row hd
    · rintro ⟨b,x⟩ i
      change dot 0 (·+·) (·*·) (d.eval x) (row i b) = _
      unfold row
      rw [dot_basis]
      have eq := congrArg (fun y : S => y.val x) (B.sum_repr (r i b))
      simpa only [he, coe_sum, Finset.sum_apply, coe_smul, Pi.smul_apply, smul_eq_mul] using eq

/-- The cut rank profile is realized by a single graph over complex weights. -/
theorem realize_ranks (v : I → Word (n+1) → ℂ) :
    ∃ d : DAG ℂ (n+1) I, Widths d (ranks v) ∧ ∀ x i, d.eval x i = v i x :=
  realize v v (fun i => subset_span ⟨i,rfl⟩)

private def choosePoint (a : Box) : Entry Box :=
  ⟨a, a.property.choose, a.property.choose_spec⟩

private theorem forget_points (d : DAG Box n I) :
    (d.mapWeights choosePoint).mapWeights Entry.box = d := by
  induction d with
  | leaf => rfl
  | layer row d ih =>
    simp [DAG.mapWeights, mapEdges, List.map_map, choosePoint, Function.comp_def, ih]

/-- Every bounded-error box graph carries a single point evaluation obeying
all the cut constraints at once. The estimate uses the distance to the
specified vector, even when it is off center. -/
theorem approximate_ranks {d : DAG Box (n+1) I} (hd : Widths d ws)
    (i : I) (ψ : Word (n+1) → ℂ) (ε : ℝ)
    (bound : ∀ x z, (d.box x i).Holds z → ‖z - ψ x‖ ≤ ε) :
    ∃ v : Word (n+1) → ℂ, (∀ x, ‖v x - ψ x‖ ≤ ε) ∧
      List.Forall₂ (· ≤ ·) (ranks (fun _ : Unit => v)) ws := by
  let g := d.mapWeights choosePoint
  refine ⟨fun x => (g.mapWeights Entry.value).eval x i, ?_,
    ranks_le_widths ((hd.map choosePoint).map Entry.value) (fun _ => subset_span ⟨i,rfl⟩)⟩
  intro x
  apply bound
  have h := g.eval_contains x i
  rw [show g.mapWeights Entry.box = d from forget_points d] at h
  exact h

theorem zero_error_ranks {d : DAG Box (n+1) I} (hd : Widths d ws)
    (i : I) (ψ : Word (n+1) → ℂ)
    (bound : ∀ x z, (d.box x i).Holds z → ‖z - ψ x‖ ≤ 0) :
    List.Forall₂ (· ≤ ·) (ranks (fun _ : Unit => ψ)) ws := by
  obtain ⟨v,hv,hr⟩ := approximate_ranks hd i ψ 0 bound
  have h : v = ψ := by
    funext x
    simpa [sub_eq_zero] using hv x
  rwa [h] at hr

end Compression
end
end Aaqdd.Graph
