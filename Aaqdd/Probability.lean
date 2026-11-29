module
public import Aaqdd.Certificate

@[expose] public section
namespace Aaqdd

theorem ideal_normalized (n : Nat) (gs : List (Gate n)) : ‖ideal n gs‖ = 1 := by
  have hu (l : List (Gate n)) (v : Ket n) :
      ‖l.foldl (fun w g => g.onKet w) v‖ = ‖v‖ := by
    induction l generalizing v with
    | nil => rfl
    | cons g l ih => exact (ih (g.onKet v)).trans (g.isometry v)
  rw [ideal, hu, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  classical
  have eq (x : Bits n) : zeroBits x ↔ x = fun _ => false := ⟨funext, fun h i => congrFun h i⟩
  simp [ground, eq, apply_ite (fun z : ℂ => ‖z‖^2)]

theorem massBounds_sound {a b r : ℝ} (mass : Quad) (radius : ℚ)
    (hradius : r = radius) (ha : 0 ≤ a) (hb : 0 ≤ b) (hnorm : a ≤ 1)
    (hmass : mass.val = b ^ 2) (hdiff : |a - b| ≤ r) :
    ((massBounds mass radius).1 : ℝ) ≤ a^2 ∧ a^2 ≤ ((massBounds mass radius).2 : ℝ) := by
  subst r
  have hr := (abs_nonneg _).trans hdiff
  have hab := abs_le.mp hdiff
  have hm := mass.le_upper
  have hl := mass.neg.le_upper
  rw [Quad.val_neg, hmass] at hl
  rw [hmass] at hm
  have hu := sqrtUpper_spec b hb _ hm
  have sumBound : a + b ≤ 2 * (sqrtUpper mass.upper : ℝ) + radius := by linarith
  have error := mul_le_mul hdiff sumBound (add_nonneg ha hb) hr
  rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul, mul_comm (a-b), ← sq_sub_sq] at error
  have he := abs_le.mp error
  simp only [massBounds, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one,
    Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, max_le_iff, le_min_iff]
  exact ⟨⟨sq_nonneg _, by linarith⟩, ⟨by nlinarith, by linarith⟩⟩

theorem probability_sound (n budget : Nat) (gs : List (Gate n)) (x : Bits n) :
    let s := run n budget gs
    let bounds := probabilityBounds (s.amplitude x) s.radius
    (bounds.1 : ℝ) ≤ ‖ideal n gs x‖^2 ∧ ‖ideal n gs x‖^2 ≤ (bounds.2 : ℝ) := by
  apply massBounds_sound _ _ rfl (norm_nonneg _) (norm_nonneg _)
    ((PiLp.norm_apply_le (ideal n gs) x).trans (ideal_normalized n gs).le) (Amp.val_mass _)
  exact (abs_norm_sub_norm_le ..).trans (query_sound ..)
end Aaqdd
