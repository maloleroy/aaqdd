module

public import Aaqdd.Arithmetic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Exact executable coefficients for Clifford+T circuits. The real embedding is
used only in propositions. Numerators and denominators have arbitrary precision. -/
@[expose] public section
namespace Aaqdd

namespace Quad
noncomputable def val (x : Quad) : ℝ := x.a + x.b * Real.sqrt 2

@[simp] theorem val_zero : zero.val = 0 := by simp [zero, val]
@[simp] theorem val_one : one.val = 1 := by simp [one, val]
@[simp] theorem val_add (x y) : (add x y).val = x.val + y.val := by
  simp [add, val]; ring
@[simp] theorem val_neg (x) : (neg x).val = -x.val := by simp [neg, val]; ring
@[simp] theorem val_mul (x y) : (mul x y).val = x.val * y.val := by
  simp [mul, val]
  linear_combination -(x.b : ℝ) * y.b * (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))
@[simp] theorem val_halfRoot (x) : (halfRoot x).val = x.val * (Real.sqrt 2 / 2) := by
  simp [halfRoot, val]
  linear_combination -(x.b : ℝ) / 2 * (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))

theorem le_upper (x : Quad) : x.val ≤ x.upper := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h₀ := Real.sqrt_nonneg (2:ℝ)
  have hlo : 1414213562373 / 1000000000000 ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) h₀).mp
    rw [hs]; norm_num
  have hhi : Real.sqrt 2 ≤ 1414213562374 / 1000000000000 := by
    apply (sq_le_sq₀ h₀ (by norm_num)).mp
    rw [hs]; norm_num
  unfold upper val
  split <;> rename_i hb <;> push_cast
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hhi (show 0 ≤ (x.b : ℝ) by exact_mod_cast hb))
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonpos_left hlo (show (x.b : ℝ) ≤ 0 by exact_mod_cast le_of_not_ge hb))
end Quad

namespace Amp
noncomputable def val (x : Amp) : ℂ := ⟨x.re.val, x.im.val⟩
noncomputable def hCoeff : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

@[simp] theorem val_zero : zero.val = 0 := by apply Complex.ext <;> simp [zero, val]
@[simp] theorem val_one : one.val = 1 := by apply Complex.ext <;> simp [one, val]
@[simp] theorem val_add (x y) : (add x y).val = x.val + y.val := by apply Complex.ext <;> simp [add, val]
@[simp] theorem val_neg (x) : (neg x).val = -x.val := by apply Complex.ext <;> simp [neg, val]
@[simp] theorem val_mul (x y) : (mul x y).val = x.val * y.val := by
  apply Complex.ext <;> simp [mul, val, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
@[simp] theorem val_conj (x) : (conj x).val = star x.val := by
  apply Complex.ext <;> simp [conj, val]
@[simp] theorem val_timesI (x) : (timesI x).val = Complex.I * x.val := by
  apply Complex.ext <;> simp [timesI, val, Complex.mul_re, Complex.mul_im]
@[simp] theorem val_halfRoot (x) : (halfRoot x).val = hCoeff * x.val := by
  apply Complex.ext <;> simp [halfRoot, val, hCoeff, mul_comm]
@[simp] theorem val_mass (x : Amp) : x.mass.val = ‖x.val‖ ^ 2 := by
  simp [mass, Complex.sq_norm, Complex.normSq_apply, val]

end Amp
end Aaqdd
