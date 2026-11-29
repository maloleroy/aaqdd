module
public import Aaqdd.Semantics

/-! Factorization of the Hilbert inner product and coherent discarded mass. -/
@[expose] public section
namespace Aaqdd
open scoped InnerProductSpace

noncomputable def ketSum (l : List (Chain n)) : Ket n := (l.map Chain.ket).sum

@[simp] theorem ketSum_nil : ketSum ([] : List (Chain n)) = 0 := rfl
@[simp] theorem ketSum_cons (p : Chain n) (ps) : ketSum (p :: ps) = p.ket + ketSum ps := rfl

theorem Chain.overlap_spec (p q : Chain n) :
    (p.overlap q).val = inner ℂ p.ket q.ket := by
  classical
  rw [PiLp.inner_apply]
  simp only [overlap, val_fold_mul, List.map_ofFn, Function.comp_apply, Amp.val_add,
    Amp.val_mul, Amp.val_conj, List.prod_ofFn, ket, RCLike.inner_apply]
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    ((q[i].atBit b).val) * (starRingEnd ℂ) ((p[i].atBit b).val))]
  simp [Spin.atBit, add_comm, mul_comm]

private theorem sum_cross (p : Chain n) (ps : List (Chain n)) :
    ((ps.map fun q => (p.overlap q).re).foldr Quad.add .zero).val =
      (inner ℂ p.ket (ketSum ps)).re := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.foldr_cons, Quad.val_add, ketSum_cons, inner_add_right,
      Complex.add_re, ih]
    exact congrArg (fun z : ℂ => z.re + (inner ℂ p.ket (ketSum qs)).re) (p.overlap_spec q)

theorem gramMass_spec (ps : List (Chain n)) : (gramMass ps).val = ‖ketSum ps‖^2 := by
  induction ps with
  | nil => simp [gramMass]
  | cons p ps ih =>
    simp [gramMass, sum_cross, Chain.mass_spec, norm_add_sq (𝕜 := ℂ), ih]
    ring
end Aaqdd
