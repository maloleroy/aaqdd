module
public import Aaqdd.Rectangle

/-! The information order on nonempty Cartesian amplitude boxes.
Smaller boxes carry more information. Multiplication uses the four corners of
each real interval product, including when an endpoint is negative. -/
@[expose] public section
namespace Aaqdd.Span

def Inside (a b : Span) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

theorem inside_trans {a b c : Span} (h : a.Inside b) (k : b.Inside c) : a.Inside c :=
  ⟨k.1.trans h.1, h.2.trans k.2⟩

theorem inside_hull_left (a b : Span) : a.Inside (a.hull b) :=
  ⟨min_le_left .., le_max_left ..⟩

theorem inside_hull_right (a b : Span) : b.Inside (a.hull b) :=
  ⟨min_le_right .., le_max_right ..⟩

theorem hull_inside {a b c : Span} (h : a.Inside c) (k : b.Inside c) : (a.hull b).Inside c :=
  ⟨le_min h.1 k.1, max_le h.2 k.2⟩

theorem add_inside {a b c d : Span} (h : a.Inside b) (k : c.Inside d) :
    (a.add c).Inside (b.add d) := ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem neg_inside {a b : Span} (h : a.Inside b) : a.neg.Inside b.neg :=
  ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem mul_inside {a b c d : Span} (ha : a.lo ≤ a.hi) (hc : c.lo ≤ c.hi)
    (h : a.Inside b) (k : c.Inside d) : (a.mul c).Inside (b.mul d) := by
  have corner (x y : ℚ) (hx : b.lo ≤ x ∧ x ≤ b.hi) (hy : d.lo ≤ y ∧ y ≤ d.hi) :
      (point (x*y)).Inside (b.mul d) := by
    have bx : b.Holds x := by unfold Holds; exact_mod_cast hx
    have dy : d.Holds y := by unfold Holds; exact_mod_cast hy
    have hh := mul_holds bx dy
    unfold Holds at hh
    change (b.mul d).lo ≤ x*y ∧ x*y ≤ (b.mul d).hi
    exact_mod_cast hh
  apply hull_inside <;> apply hull_inside
  all_goals apply corner <;> first
    | exact ⟨h.1, ha.trans h.2⟩ | exact ⟨h.1.trans ha, h.2⟩
    | exact ⟨k.1, hc.trans k.2⟩ | exact ⟨k.1.trans hc, k.2⟩

end Aaqdd.Span

namespace Aaqdd

/-- A rectangle with ordered endpoints. A witness also gives real and imaginary
endpoint consistency for every result of interval arithmetic. -/
def Box := {r : Rect // ∃ z, r.Holds z}

namespace Box
def Holds (b : Box) (z : ℂ) := b.val.Holds z
def Inside (a b : Box) := a.val.re.Inside b.val.re ∧ a.val.im.Inside b.val.im
instance : LE Box := ⟨Inside⟩

theorem refl (a : Box) : a ≤ a := ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
theorem trans {a b c : Box} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  ⟨Span.inside_trans h.1 k.1, Span.inside_trans h.2 k.2⟩

theorem holds_of_le {a b : Box} (h : a ≤ b) (ha : a.Holds z) : b.Holds z := by
  obtain ⟨⟨rl,ru⟩,il,iu⟩ := h
  obtain ⟨⟨hr,hr'⟩,hi,hi'⟩ := ha
  exact ⟨⟨(Rat.cast_le.mpr rl).trans hr, hr'.trans (Rat.cast_le.mpr ru)⟩,
    (Rat.cast_le.mpr il).trans hi, hi'.trans (Rat.cast_le.mpr iu)⟩

private theorem valid (a : Box) :
    a.val.re.lo ≤ a.val.re.hi ∧ a.val.im.lo ≤ a.val.im.hi := by
  obtain ⟨z, ⟨hr,hr'⟩,hi,hi'⟩ := a.property
  exact ⟨Rat.cast_le.mp (hr.trans hr'), Rat.cast_le.mp (hi.trans hi')⟩

theorem le_iff_holds (a b : Box) : a ≤ b ↔ ∀ z, a.Holds z → b.Holds z := by
  constructor
  · exact fun h _ => holds_of_le h
  · intro h
    obtain ⟨hre, him⟩ := a.valid
    have lo : a.Holds ⟨a.val.re.lo, a.val.im.lo⟩ :=
      ⟨⟨le_rfl, Rat.cast_le.mpr hre⟩, le_rfl, Rat.cast_le.mpr him⟩
    have hi : a.Holds ⟨a.val.re.hi, a.val.im.hi⟩ :=
      ⟨⟨Rat.cast_le.mpr hre, le_rfl⟩, Rat.cast_le.mpr him, le_rfl⟩
    exact ⟨⟨Rat.cast_le.mp (h _ lo).1.1, Rat.cast_le.mp (h _ hi).1.2⟩,
      Rat.cast_le.mp (h _ lo).2.1, Rat.cast_le.mp (h _ hi).2.2⟩

def zero : Box := ⟨.zero, 0, Rect.holds_zero⟩
def one : Box := ⟨.one, 1, Rect.holds_one⟩
def hull (a b : Box) : Box :=
  ⟨a.val.hull b.val, a.property.imp fun _ h => Rect.hull_left h⟩
def add (a b : Box) : Box :=
  ⟨a.val.add b.val, by obtain ⟨x,h⟩ := a.property; obtain ⟨y,k⟩ := b.property
                       exact ⟨x+y, Rect.add_holds h k⟩⟩
def mul (a b : Box) : Box :=
  ⟨a.val.mul b.val, by obtain ⟨x,h⟩ := a.property; obtain ⟨y,k⟩ := b.property
                       exact ⟨x*y, Rect.mul_holds h k⟩⟩

theorem le_hull_left (a b : Box) : a ≤ a.hull b :=
  ⟨Span.inside_hull_left .., Span.inside_hull_left ..⟩
theorem le_hull_right (a b : Box) : b ≤ a.hull b :=
  ⟨Span.inside_hull_right .., Span.inside_hull_right ..⟩
theorem hull_le {a b c : Box} (h : a ≤ c) (k : b ≤ c) : a.hull b ≤ c :=
  ⟨Span.hull_inside h.1 k.1, Span.hull_inside h.2 k.2⟩
theorem add_mono {a b c d : Box} (h : a ≤ b) (k : c ≤ d) : a.add c ≤ b.add d :=
  ⟨Span.add_inside h.1 k.1, Span.add_inside h.2 k.2⟩
/-- Coordinatewise addition realizes every point of the output rectangle. -/
theorem add_exact (a b : Box) (z : ℂ) :
    (a.add b).Holds z ↔ ∃ x y, a.Holds x ∧ b.Holds y ∧ x+y = z := by
  constructor
  · intro hz
    have split {u v : Span} {t : ℝ} (hu : u.lo ≤ u.hi) (hv : v.lo ≤ v.hi) (ht : (u.add v).Holds t) :
        ∃ x, u.Holds x ∧ ∃ y, v.Holds y ∧ x+y = t := by
      apply (Set.mem_add (s := Set.Icc (u.lo : ℝ) u.hi) (t := Set.Icc (v.lo : ℝ) v.hi)).mp
      rw [Set.Icc_add_Icc (Rat.cast_le.mpr hu) (Rat.cast_le.mpr hv)]
      simpa only [Span.Holds, Span.add, Rat.cast_add, Set.mem_Icc] using ht
    obtain ⟨xr,hxr,yr,hyr,hr⟩ := split a.valid.1 b.valid.1 hz.1
    obtain ⟨xi,hxi,yi,hyi,hi⟩ := split a.valid.2 b.valid.2 hz.2
    exact ⟨⟨xr,xi⟩,⟨yr,yi⟩,⟨hxr,hxi⟩,⟨hyr,hyi⟩,Complex.ext hr hi⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact Rect.add_holds hx hy

theorem add_assoc (a b c : Box) : (a.add b).add c = a.add (b.add c) := by
  apply Subtype.ext
  simp [add, Rect.add, Span.add, _root_.add_assoc]

theorem add_comm (a b : Box) : a.add b = b.add a := by
  apply Subtype.ext
  simp [add, Rect.add, Span.add, _root_.add_comm]

theorem mul_mono {a b c d : Box} (h : a ≤ b) (k : c ≤ d) : a.mul c ≤ b.mul d :=
  ⟨Span.add_inside (Span.mul_inside a.valid.1 c.valid.1 h.1 k.1)
      (Span.neg_inside (Span.mul_inside a.valid.2 c.valid.2 h.2 k.2)),
   Span.add_inside (Span.mul_inside a.valid.1 c.valid.2 h.1 k.2)
      (Span.mul_inside a.valid.2 c.valid.1 h.2 k.1)⟩

@[simp] theorem zero_add (a : Box) : zero.add a = a := by
  apply Subtype.ext; simp [add, zero, Rect.add, Rect.zero, Span.add, Span.point]
@[simp] theorem add_zero (a : Box) : a.add zero = a := by
  apply Subtype.ext; simp [add, zero, Rect.add, Rect.zero, Span.add, Span.point]
@[simp] theorem zero_mul (a : Box) : zero.mul a = zero := by
  apply Subtype.ext; simp [mul, zero, Rect.mul, Rect.zero, Span.mul, Span.add, Span.neg, Span.point, Span.hull]
@[simp] theorem mul_zero (a : Box) : a.mul zero = zero := by
  apply Subtype.ext; simp [mul, zero, Rect.mul, Rect.zero, Span.mul, Span.add, Span.neg, Span.point, Span.hull]
@[simp] theorem mul_one (a : Box) : a.mul one = a := by
  have ⟨hr,hi⟩ := a.valid
  apply Subtype.ext
  simp [mul, one, Rect.mul, Rect.one, Span.mul, Span.add, Span.neg, Span.point, Span.hull,
    min_eq_left hr, max_eq_right hr, min_eq_left hi, max_eq_right hi]

@[simp] theorem one_mul (a : Box) : Box.one.mul a = a := by
  obtain ⟨r,⟨z,h⟩⟩ := a
  have hr := Rat.cast_le.mp (h.1.1.trans h.1.2)
  have hi := Rat.cast_le.mp (h.2.1.trans h.2.2)
  apply Subtype.ext
  simp [Box.mul, Box.one, Rect.mul, Rect.one, Span.mul, Span.add, Span.neg, Span.point,
    Span.hull, min_eq_left hr, max_eq_right hr, min_eq_left hi, max_eq_right hi]

end Box
end Aaqdd
