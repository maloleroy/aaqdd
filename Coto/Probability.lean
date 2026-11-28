module
public import Coto.Certificate

@[expose] public section
namespace Coto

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

theorem probability_sound (n budget : Nat) (gs : List (Gate n)) (x : Bits n) :
    let s := run n budget gs
    let bounds := probabilityBounds (s.amplitude x) s.radius
    (bounds.1 : ℝ) ≤ ‖ideal n gs x‖^2 ∧ ‖ideal n gs x‖^2 ≤ (bounds.2 : ℝ) := by
  let c := (run n budget gs).amplitude x
  let r : ℝ := (run n budget gs).radius
  let a := ideal n gs x
  have herr : ‖a - c.val‖ ≤ r := query_sound ..
  have hr : 0 ≤ r := (norm_nonneg _).trans herr
  have hdiff := (abs_norm_sub_norm_le a c.val).trans herr
  have hab := abs_le.mp hdiff
  have hnorm : ‖a‖ ≤ 1 := (PiLp.norm_apply_le (ideal n gs) x).trans (ideal_normalized n gs).le
  have hm := c.mass.le_upper
  have hl := c.mass.neg.le_upper
  rw [Quad.val_neg, Amp.val_mass] at hl
  rw [Amp.val_mass] at hm
  have hu := sqrtUpper_spec ‖c.val‖ (norm_nonneg _) _ hm
  have sumBound : ‖a‖ + ‖c.val‖ ≤ 2 * (sqrtUpper c.mass.upper : ℝ) + r := by linarith
  have error := mul_le_mul (show |‖a‖-‖c.val‖| ≤ r from hdiff) sumBound
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hr
  rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg c.val)), ← abs_mul,
    mul_comm (‖a‖ - ‖c.val‖), ← sq_sub_sq] at error
  have he := abs_le.mp error
  change (((probabilityBounds c (run n budget gs).radius).1 : ℚ) : ℝ) ≤ ‖a‖ ^ 2 ∧ _
  simp only [probabilityBounds, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one,
    Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, max_le_iff, le_min_iff]
  change (_ ∧ _) ∧ ‖a‖^2 ≤ 1 ∧ ‖a‖^2 ≤ (c.mass.upper : ℝ) + (2 * _ + r) * r
  exact ⟨⟨sq_nonneg _, by linarith⟩, ⟨by nlinarith [norm_nonneg a], by linarith⟩⟩
end Coto
