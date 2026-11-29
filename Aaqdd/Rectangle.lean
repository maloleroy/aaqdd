module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum

/-! Exact rational endpoints enclosing arbitrary complex numbers. -/
@[expose] public section
namespace Aaqdd
structure Span where
  lo : ℚ
  hi : ℚ
deriving Inhabited, DecidableEq, Repr

namespace Span
def Holds (s : Span) (x : ℝ) : Prop := s.lo ≤ x ∧ x ≤ s.hi
def point (x : ℚ) : Span := ⟨x,x⟩
def hull (a b : Span) : Span := ⟨min a.lo b.lo, max a.hi b.hi⟩
def add (a b : Span) : Span := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Span) : Span := ⟨-a.hi, -a.lo⟩
def mul (a b : Span) : Span :=
  ((point (a.lo*b.lo)).hull (point (a.lo*b.hi))).hull
    ((point (a.hi*b.lo)).hull (point (a.hi*b.hi)))

theorem point_holds (x : ℚ) : (point x).Holds x := ⟨le_rfl, le_rfl⟩
theorem hull_left {a b : Span} (h : a.Holds x) : (a.hull b).Holds x := by
  simp only [Holds, hull, Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_left ..).trans h.1, h.2.trans (le_max_left ..)⟩
theorem hull_right {a b : Span} (h : b.Holds x) : (a.hull b).Holds x := by
  simp only [Holds, hull, Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_right ..).trans h.1, h.2.trans (le_max_right ..)⟩
theorem add_holds {a b : Span} (hx : a.Holds x) (hy : b.Holds y) : (a.add b).Holds (x+y) := by
  simpa [Holds, add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem neg_holds {a : Span} (h : a.Holds x) : a.neg.Holds (-x) := by
  simpa [Holds, neg] using And.intro h.2 h.1

private theorem between {s : Span} {a x b k : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : s.Holds (a*k)) (hb : s.Holds (b*k)) : s.Holds (x*k) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hax hk),
      (mul_le_mul_of_nonneg_right hxb hk).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hxb hk),
      (mul_le_mul_of_nonpos_right hax hk).trans ha.2⟩

theorem mul_holds {a b : Span} (hx : a.Holds x) (hy : b.Holds y) : (a.mul b).Holds (x*y) := by
  apply between hx.1 hx.2
  all_goals rw [mul_comm]; apply between hy.1 hy.2
  all_goals rw [mul_comm, ← Rat.cast_mul]
  · exact hull_left (hull_left (point_holds _))
  · exact hull_left (hull_right (point_holds _))
  · exact hull_right (hull_left (point_holds _))
  · exact hull_right (hull_right (point_holds _))
end Span

structure Rect where
  re : Span
  im : Span
deriving Inhabited, DecidableEq, Repr

namespace Rect
def Holds (b : Rect) (z : ℂ) := b.re.Holds z.re ∧ b.im.Holds z.im
def zero : Rect := ⟨.point 0, .point 0⟩
def one : Rect := ⟨.point 1, .point 0⟩
def hull (a b : Rect) : Rect := ⟨a.re.hull b.re, a.im.hull b.im⟩
def add (a b : Rect) : Rect := ⟨a.re.add b.re, a.im.add b.im⟩
def mul (a b : Rect) : Rect :=
  ⟨(a.re.mul b.re).add (a.im.mul b.im).neg, (a.re.mul b.im).add (a.im.mul b.re)⟩

theorem holds_zero : zero.Holds 0 := by simp [Holds, zero, Span.Holds, Span.point]
theorem holds_one : one.Holds 1 := by simp [Holds, one, Span.Holds, Span.point]
theorem hull_left {a b : Rect} (h : a.Holds z) : (a.hull b).Holds z :=
  ⟨Span.hull_left h.1, Span.hull_left h.2⟩
theorem hull_right {a b : Rect} (h : b.Holds z) : (a.hull b).Holds z :=
  ⟨Span.hull_right h.1, Span.hull_right h.2⟩
theorem add_holds {a b : Rect} (hx : a.Holds x) (hy : b.Holds y) : (a.add b).Holds (x+y) :=
  ⟨Span.add_holds hx.1 hy.1, Span.add_holds hx.2 hy.2⟩
theorem mul_holds {a b : Rect} (hx : a.Holds x) (hy : b.Holds y) : (a.mul b).Holds (x*y) := by
  constructor
  rotate_left
  · simpa [mul, Complex.mul_im, mul_comm] using Span.add_holds (Span.mul_holds hx.1 hy.2) (Span.mul_holds hx.2 hy.1)
  simpa [mul, Complex.mul_re, sub_eq_add_neg] using
    Span.add_holds (Span.mul_holds hx.1 hy.1) (Span.neg_holds (Span.mul_holds hx.2 hy.2))
end Rect
end Aaqdd
