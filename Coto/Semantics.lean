module
public import Coto.Scalar
public import Coto.Kernel

@[expose] public section
namespace Coto

abbrev Ket n := EuclideanSpace ℂ (Bits n)
noncomputable def Chain.ket (p : Chain n) : Ket n :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (p[i].atBit (x i)).val

private theorem val_fold_mul (l : List Amp) :
    (l.foldr Amp.mul .one).val = (l.map Amp.val).prod := by induction l <;> simp_all
private theorem val_fold_mass (l : List Quad) :
    (l.foldr Quad.mul .one).val = (l.map Quad.val).prod := by induction l <;> simp_all

theorem Chain.amplitude_spec (p : Chain n) (x : Bits n) :
    (p.amplitude x).val = p.ket x := by
  simp [amplitude, val_fold_mul, ket, List.map_ofFn, List.prod_ofFn, Function.comp_def]

theorem Chain.mass_spec (p : Chain n) : p.mass.val = ‖p.ket‖ ^ 2 := by
  classical
  simp only [mass, val_fold_mass, List.map_ofFn, Function.comp_apply, Quad.val_add,
    Amp.val_mass, List.prod_ofFn, EuclideanSpace.norm_sq_eq, ket,
    norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => ‖(p[i].atBit b).val‖^2)]
  simp [Spin.atBit, add_comm]

private theorem ceilRoot_bound (k : Nat) :
    k ≤ (if k.sqrt*k.sqrt = k then k.sqrt else k.sqrt+1)^2 := by
  split
  · rename_i h; exact le_of_eq (by simpa [pow_two] using h.symm)
  · exact (Nat.lt_succ_sqrt' k).le

theorem sqrtUpper_spec (x : ℝ) (hx : 0 ≤ x) (q : ℚ) (h : x ^ 2 ≤ q) :
    x ≤ (sqrtUpper q : ℝ) := by
  let scale : Nat := 2^40
  let k := (q * (scale^2 : Nat)).ceil.toNat
  let r := if k.sqrt*k.sqrt = k then k.sqrt else k.sqrt+1
  have hr : k ≤ r^2 := ceilRoot_bound k
  have hk : q * (scale^2 : Nat) ≤ (k : ℚ) := by
    calc
      _ ≤ (((q * (scale^2 : Nat)).ceil : ℤ) : ℚ) := Rat.le_ceil
      _ ≤ _ := by exact_mod_cast Int.self_le_toNat _
  have hk' : (q : ℝ) * (scale : ℝ)^2 ≤ (r : ℝ)^2 := by
    exact_mod_cast hk.trans (by exact_mod_cast hr : (k:ℚ) ≤ (r:ℚ)^2)
  change x ≤ (((r : ℚ) / scale : ℚ) : ℝ)
  push_cast
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply (le_div_iff₀ hs).2
  apply (sq_le_sq₀ (mul_nonneg hx hs.le) (Nat.cast_nonneg r)).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hk'

theorem Chain.norm_le_cost (p : Chain n) : ‖p.ket‖ ≤ (p.cost : ℝ) :=
  sqrtUpper_spec _ (norm_nonneg _) _ (p.mass_spec ▸ p.mass.le_upper)

noncomputable def Local.mix (g : Local) (a b : ℂ) (bit : Bool) : ℂ :=
  match g, bit with
  | .x, false => b
  | .x, true => a
  | .h, false => Amp.hCoeff * (a + b)
  | .h, true => Amp.hCoeff * (a - b)
  | .s, false | .t, false => a
  | .s, true => Complex.I * b
  | .t, true => Amp.hCoeff * (b + Complex.I * b)

theorem Local.apply_spec (g : Local) (p : Spin) (b : Bool) :
    ((g.apply p).atBit b).val = g.mix p.lo.val p.hi.val b := by
  cases g <;> cases b <;> simp [Local.apply, Spin.atBit, mix, sub_eq_add_neg]

theorem Local.mix_sub (g : Local) (a b c d : ℂ) (v : Bool) :
    g.mix (a-c) (b-d) v = g.mix a b v - g.mix c d v := by
  cases g <;> cases v <;> simp [mix] <;> ring

theorem Local.mix_scale (g : Local) (k a b : ℂ) (v : Bool) :
    g.mix (k*a) (k*b) v = k * g.mix a b v := by
  cases g <;> cases v <;> simp [mix] <;> ring

private theorem norm_hCoeff : ‖Amp.hCoeff‖ ^ 2 = 1/2 := by
  unfold Amp.hCoeff
  rw [ Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem Local.mix_energy (g : Local) (a b : ℂ) :
    ‖g.mix a b false‖^2 + ‖g.mix a b true‖^2 = ‖a‖^2 + ‖b‖^2 := by
  cases g <;> simp only [mix, norm_mul, mul_pow, norm_hCoeff] <;> simp [Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- The ideal gate action on the full complex state vector. -/
noncomputable def Local.onKet (g : Local) (i : Fin n) (v : Ket n) (x : Bits n) : ℂ :=
  g.mix (v (Function.update x i false)) (v (Function.update x i true)) (x i)

noncomputable def Gate.onKet (g : Gate n) (v : Ket n) : Ket n :=
  WithLp.toLp 2 fun x => match g with
    | .single op t => op.onKet t v x
    | .ctrl op c t _ => if x c then op.onKet t v x else v x

private def flipAt (i : Fin n) (x : Bits n) : Bits n := Function.update x i (!(x i))

private theorem flip_involutive (i : Fin n) : Function.Involutive (flipAt i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flipAt, Function.update, h]

private theorem energy_sum {i : Fin n} {v w : Ket n}
    (h : ∀ x, ‖w x‖^2 + ‖w (flipAt i x)‖^2 = ‖v x‖^2 + ‖v (flipAt i x)‖^2) :
    ‖w‖ = ‖v‖ := by
  classical
  let e := (flip_involutive i).toPerm (flipAt i)
  have reindex (f : Bits n → ℝ) : ∑ x, f (flipAt i x) = ∑ x, f x := Equiv.sum_comp e f
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h x)
  simp only [Finset.sum_add_distrib] at hh
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  linarith [reindex (fun x => ‖w x‖^2), reindex (fun x => ‖v x‖^2)]

private theorem local_energy (op : Local) (i : Fin n) (v : Ket n) (x : Bits n) :
    ‖op.onKet i v x‖^2 + ‖op.onKet i v (flipAt i x)‖^2 =
      ‖v x‖^2 + ‖v (flipAt i x)‖^2 := by
  have h := op.mix_energy (v (Function.update x i false)) (v (Function.update x i true))
  cases hx : x i <;> have he := Function.update_eq_self i x <;> rw [hx] at he <;>
    simp [Local.onKet, flipAt, hx, Function.update_idem, he] at * <;> linarith

theorem Gate.isometry (g : Gate n) (v : Ket n) : ‖g.onKet v‖ = ‖v‖ := by
  cases g with
  | single op i => exact energy_sum (local_energy op i v)
  | ctrl op c i ne =>
    apply energy_sum (i := i)
    intro x
    cases h : x c <;> simp [onKet, flipAt, Function.update_of_ne ne, h]
    exact local_energy op i v x

theorem Gate.onKet_sub (g : Gate n) (u v : Ket n) :
    g.onKet (u-v) = g.onKet u - g.onKet v := by
  apply PiLp.ext; intro x
  cases g with
  | single op i => exact op.mix_sub .. 
  | ctrl op c i _ => cases h : x c <;> simp [onKet, Local.onKet, h, Local.mix_sub]

end Coto
