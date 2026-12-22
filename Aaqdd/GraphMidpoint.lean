module
public import Aaqdd.GraphCompression
public import Mathlib.Tactic.Linarith

/-! A sharper cut obstruction. Evaluating all edge midpoints keeps a fraction
of each output span in reserve at either end, even through additive sharing. -/
@[expose] public section
namespace Aaqdd.Graph.Compression
noncomputable section

private def mid (s : Span) : ℝ := ((s.lo : ℝ) + s.hi) / 2

/-- In a nondegenerate interval, the point is at least 1/q of the way
from either end. At the leaf q = 1 and both endpoints coincide. -/
private def Core (q : ℝ) (s : Span) (x : ℝ) : Prop :=
  s.Holds x ∧ (q-1)*s.lo + s.hi ≤ q*x ∧ q*x ≤ (q-1)*s.hi + s.lo

private theorem core_add {q x y a b} (ha : Core q a x) (hb : Core q b y) :
    Core q (a.add b) (x+y) := by
  refine ⟨Span.add_holds ha.1 hb.1, ?_⟩
  simp only [Span.add, Rat.cast_add]
  constructor
  · linarith only [ha.2.1, hb.2.1]
  · linarith only [ha.2.2, hb.2.2]

private theorem core_neg {q x a} (ha : Core q a x) : Core q a.neg (-x) := by
  refine ⟨Span.neg_holds ha.1, ?_⟩
  simp only [Span.neg, Rat.cast_neg]
  constructor <;> linarith only [ha.2.1, ha.2.2]

private theorem reserve {q x y s} (h : Core q s x) (hy : s.Holds y) :
    (q-1)*s.lo ≤ q*x-y ∧ q*x-y ≤ (q-1)*s.hi := by
  constructor <;> linarith only [h.2.1, h.2.2, hy.1, hy.2]

private theorem core_mul {q : ℝ} (hq : 1 ≤ q) {a b : Span}
    (ha : (a.lo : ℝ) ≤ a.hi) {x} (hb : Core q b x) :
    Core (q*2) (a.mul b) (mid a * x) := by
  have hm : a.Holds (mid a) := by unfold Span.Holds mid; constructor <;> linarith
  refine ⟨Span.mul_holds hm hb.1, ?_⟩
  let c := a.mul b
  have corner {u v : ℝ} (hu : a.Holds u) (hv : b.Holds v) :
      (q*2-1)*c.lo + u*v ≤ q*2*(mid a*x) ∧ q*2*(mid a*x) ≤ (q*2-1)*c.hi + u*v := by
    have h' : a.Holds (2*mid a-u) := by
      unfold Span.Holds mid
      constructor <;> linarith only [hu.1, hu.2]
    have ⟨hlo,hhi⟩ : c.Holds ((2*mid a-u)*x) := Span.mul_holds h' hb.1
    have hq0 : 0 ≤ q := by linarith
    have ht := reserve hb hv
    have hmul : (q-1)*c.lo ≤ u*(q*x-v) ∧ u*(q*x-v) ≤ (q-1)*c.hi := by
      rcases eq_or_lt_of_le hq with he | h
      · rw [← he] at ht ⊢
        have : x-v = 0 := by linarith only [ht.1, ht.2]
        simp [this]
      have hp := sub_pos.mpr h
      have hy : b.Holds ((q*x-v)/(q-1)) :=
        ⟨(le_div_iff₀ hp).mpr (by linarith only [ht.1]),
         (div_le_iff₀ hp).mpr (by linarith only [ht.2])⟩
      have hh : c.Holds (u*(q*x-v)/(q-1)) := by
        rw [mul_div_assoc]; exact Span.mul_holds hu hy
      constructor
      · simpa only [mul_comm (q-1)] using (le_div_iff₀ hp).mp hh.1
      · simpa only [mul_comm (q-1)] using (div_le_iff₀ hp).mp hh.2
    constructor
    · linarith only [hmul.1, mul_le_mul_of_nonneg_left hlo hq0]
    · linarith only [hmul.2, mul_le_mul_of_nonneg_left hhi hq0]
  have al : a.Holds a.lo := ⟨le_rfl, ha⟩
  have au : a.Holds a.hi := ⟨ha,le_rfl⟩
  have bl : b.Holds b.lo := ⟨le_rfl, hb.1.1.trans hb.1.2⟩
  have bu : b.Holds b.hi := ⟨hb.1.1.trans hb.1.2,le_rfl⟩
  constructor
  · rw [← le_sub_iff_add_le']
    simp only [Span.mul, Span.hull, Span.point, Rat.cast_max, Rat.cast_mul, max_le_iff]
    exact ⟨⟨le_sub_iff_add_le'.mpr (corner al bl).1, le_sub_iff_add_le'.mpr (corner al bu).1⟩,
      le_sub_iff_add_le'.mpr (corner au bl).1, le_sub_iff_add_le'.mpr (corner au bu).1⟩
  · rw [← sub_le_iff_le_add']
    simp only [Span.mul, Span.hull, Span.point, Rat.cast_min, Rat.cast_mul, le_min_iff]
    exact ⟨⟨sub_le_iff_le_add'.mpr (corner al bl).2, sub_le_iff_le_add'.mpr (corner al bu).2⟩,
      sub_le_iff_le_add'.mpr (corner au bl).2, sub_le_iff_le_add'.mpr (corner au bu).2⟩

/-- Use the same point coefficient at every visit to a shared edge. -/
private def midpoint (b : Box) : ℂ := ⟨mid b.val.re, mid b.val.im⟩

private def Centered (q : ℝ) (b : Box) (z : ℂ) : Prop :=
  Core q b.val.re z.re ∧ Core q b.val.im z.im

private theorem dot_centered {q : ℝ} (hq : 1 ≤ q) {b : J → Box} {v : J → ℂ}
    (h : ∀ j, Centered q (b j) (v j)) (es : Edges Box J) :
    Centered (q*2) (total b es) (dot 0 (·+·) (·*·) v (mapEdges midpoint es)) := by
  induction es with
  | nil =>
    change Centered (q*2) Box.zero 0
    simp [Centered, Core, Span.Holds, Box.zero, Rect.zero, Span.point]
  | cons e _ ih =>
    obtain ⟨w,j⟩ := e
    obtain ⟨_,hr,hi⟩ := w.property
    have hr' := hr.1.trans hr.2
    have hi' := hi.1.trans hi.2
    have hw : Centered (q*2) (w.mul (b j)) (midpoint w * v j) := by
      constructor
      · rw [Complex.mul_re, sub_eq_add_neg]
        exact core_add (core_mul hq hr' (h j).1) (core_neg (core_mul hq hi' (h j).2))
      · rw [Complex.mul_im]
        exact core_add (core_mul hq hr' (h j).2) (core_mul hq hi' (h j).1)
    exact ⟨core_add hw.1 ih.1, core_add hw.2 ih.2⟩

private theorem eval_centered (d : DAG Box n I) (x : Word n) (i : I) :
    Centered (2^n) (d.box x i) ((d.mapWeights midpoint).eval x i) := by
  induction d with
  | leaf =>
    change Centered (2^0) Box.one 1
    simp [Centered, Core, Span.Holds, Box.one, Rect.one, Span.point]
  | layer row d ih =>
    rw [pow_succ]
    exact dot_centered (one_le_pow₀ (by norm_num)) (ih x.2) (row i x.1)

private theorem centered_bound {q : ℝ} (hq : 1 < q) {b : Box} {v ψ : ℂ} {ε : ℝ}
    (h : Centered q b v) (hp : b.Holds ψ)
    (bound : ∀ z, b.Holds z → ‖z-ψ‖ ≤ ε) : q * ‖v-ψ‖ ≤ (q-1)*ε := by
  have hq' := sub_pos.mpr hq
  have aux {a : Span} {x y : ℝ} (hc : Core q a x) (hy : a.Holds y) :
      a.Holds ((q*x-y)/(q-1)) := by
    have ht := reserve hc hy
    exact ⟨(le_div_iff₀ hq').mpr (by linarith only [ht.1]),
           (div_le_iff₀ hq').mpr (by linarith only [ht.2])⟩
  let z : ℂ := ⟨(q*v.re-ψ.re)/(q-1), (q*v.im-ψ.im)/(q-1)⟩
  have hz : b.Holds z := ⟨aux h.1 hp.1, aux h.2 hp.2⟩
  have eq : q • (v-ψ) = (q-1) • (z-ψ) := by
    have scale (x y : ℝ) : q*(x-y) = (q-1)*((q*x-y)/(q-1)-y) := by
      rw [mul_sub (q-1), mul_div_cancel₀ _ hq'.ne']
      ring
    apply Complex.ext
    · simpa only [Complex.smul_re, smul_eq_mul, Complex.sub_re, z] using scale v.re ψ.re
    · simpa only [Complex.smul_im, smul_eq_mul, Complex.sub_im, z] using scale v.im ψ.im
  have hh := congrArg norm eq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ q),
    Real.norm_of_nonneg hq'.le] at hh
  exact hh.le.trans (mul_le_mul_of_nonneg_left (bound z hz) hq'.le)

/-- Every sound Cartesian diagram of height h > 0 admits a point vector of the
same cut widths with distance at most (1 - 2⁻ʰ) times its worst enclosure error. -/
theorem midpoint_ranks {d : DAG Box (n+1) I} (hd : Widths d ws)
    (i : I) (ψ : Word (n+1) → ℂ) (ε : ℝ)
    (sound : ∀ x, (d.box x i).Holds (ψ x))
    (bound : ∀ x z, (d.box x i).Holds z → ‖z - ψ x‖ ≤ ε) :
    ∃ v : Word (n+1) → ℂ, (∀ x, 2^(n+1) * ‖v x - ψ x‖ ≤ (2^(n+1)-1)*ε) ∧
      List.Forall₂ (· ≤ ·) (ranks (fun _ : Unit => v)) ws := by
  refine ⟨fun x => (d.mapWeights midpoint).eval x i, ?_,
    ranks_le_widths (hd.map midpoint) (fun _ => Submodule.subset_span ⟨i,rfl⟩)⟩
  exact fun x => centered_bound (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
    (eval_centered d x i) (sound x) (bound x)

end
end Aaqdd.Graph.Compression
