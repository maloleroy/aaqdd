module
public import Aaqdd.Probability

@[expose] public section
namespace Aaqdd

def Compatible (m : Outcome n) (x : Bits n) := ∀ i, m i = none ∨ m i = some (x i)

noncomputable def projectOutcome (m : Outcome n) (v : Ket n) : Ket n := by
  classical exact WithLp.toLp 2 fun x => if Compatible m x then v x else 0

private theorem restricted_site (s : Spin) (m : Option Bool) (b : Bool) :
    ((s.restrict m).atBit b).val =
      if m = none ∨ m = some b then (s.atBit b).val else 0 := by
  cases m with
  | none => simp [Spin.restrict]
  | some v => cases v <;> cases b <;> simp [Spin.restrict, Spin.atBit]

theorem Chain.restrict_spec (p : Chain n) (m : Outcome n) :
    (p.restrict m).ket = projectOutcome m p.ket := by
  classical
  apply PiLp.ext; intro x
  simp [ket, restrict, projectOutcome, restricted_site]
  by_cases h : Compatible m x
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl (fun j _ => ite_eq_left (h j))
  · simp [h]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem restrict_sum (ps : List (Chain n)) (m : Outcome n) :
    ketSum (ps.map (·.restrict m)) = projectOutcome m (ketSum ps) := by
  classical
  induction ps with
  | nil => apply PiLp.ext; intro x; simp [projectOutcome]
  | cons p ps ih =>
    apply PiLp.ext; intro x
    simp [Chain.restrict_spec, ih, projectOutcome, apply_ite₂ (· + ·)]

theorem project_contracts (m : Outcome n) (v : Ket n) : ‖projectOutcome m v‖ ≤ ‖v‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, projectOutcome]
  apply Finset.sum_le_sum
  intro x _
  split <;> simp

theorem marginal_sound (n budget : Nat) (gs : List (Gate n)) (m : Outcome n) :
    let bounds := (run n budget gs).marginal m
    let prob := ‖projectOutcome m (ideal n gs)‖^2
    (bounds.1 : ℝ) ≤ prob ∧ prob ≤ (bounds.2 : ℝ) := by
  classical
  dsimp only
  unfold State.marginal
  split
  · rename_i h
    have he : ∀ i, m i = none := by simpa using h
    have hproj (v : Ket n) : projectOutcome m v = v := by
      apply PiLp.ext; intro x
      simp [projectOutcome, Compatible, he]
    simp [hproj, ideal_normalized]
  · let center := ketSum (run n budget gs).terms
    have hm := gramMass_spec ((run n budget gs).terms.map (·.restrict m))
    rw [restrict_sum] at hm
    apply massBounds_sound _ _ rfl (norm_nonneg _) (norm_nonneg _)
      ((project_contracts _ _).trans (ideal_normalized n gs).le) hm
    have hd : projectOutcome m (ideal n gs) - projectOutcome m center =
        projectOutcome m (ideal n gs - center) := by
      apply PiLp.ext; intro x
      by_cases h : Compatible m x <;> simp [projectOutcome, h]
    exact (abs_norm_sub_norm_le ..).trans (hd ▸
      (project_contracts m (ideal n gs - center)).trans (run_sound ..))

end Aaqdd
