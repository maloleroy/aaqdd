module
public import Aaqdd.BoxOrder

/-! Laws used by the graph algorithms. Inclusion compares the sets of concrete
amplitudes. A merge needs an enclosing hull, which need not be the least one. -/
@[expose] public section
namespace Aaqdd

class AmplitudeDomain (D : Type) extends LE D where
  Holds : D → ℂ → Prop
  le_iff_holds (a b : D) : a ≤ b ↔ ∀ z, Holds a z → Holds b z
  zero : D
  one : D
  add : D → D → D
  mul : D → D → D
  hull : D → D → D
  holds_zero : ∀ {z}, Holds zero z ↔ z = 0
  holds_one : Holds one 1
  add_holds : ∀ {a b x y}, Holds a x → Holds b y → Holds (add a b) (x+y)
  mul_holds : ∀ {a b x y}, Holds a x → Holds b y → Holds (mul a b) (x*y)
  add_mono : ∀ {a b c d}, a ≤ b → c ≤ d → add a c ≤ add b d
  mul_mono : ∀ {a b c d}, a ≤ b → c ≤ d → mul a c ≤ mul b d
  le_hull_left (a b) : a ≤ hull a b
  le_hull_right (a b) : b ≤ hull a b
  hull_self (a) : hull a a = a
  add_assoc (a b c) : add (add a b) c = add a (add b c)
  add_comm (a b) : add a b = add b a
  zero_add (a) : add zero a = a
  add_zero (a) : add a zero = a
  zero_mul (a) : mul zero a = zero
  mul_zero (a) : mul a zero = zero
  one_mul (a) : mul one a = a
  mul_one (a) : mul a one = a

namespace AmplitudeDomain
variable {D : Type} [AmplitudeDomain D]
theorem refl (a : D) : a ≤ a := (le_iff_holds ..).2 (fun _ => id)
theorem trans {a b c : D} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  (le_iff_holds ..).2 fun z hz => (le_iff_holds ..).1 k z ((le_iff_holds ..).1 h z hz)
end AmplitudeDomain

attribute [simp] AmplitudeDomain.zero_add AmplitudeDomain.add_zero AmplitudeDomain.zero_mul
  AmplitudeDomain.mul_zero AmplitudeDomain.one_mul AmplitudeDomain.mul_one AmplitudeDomain.hull_self

instance : AmplitudeDomain Box where
  le := Box.Inside
  Holds := Box.Holds
  le_iff_holds := Box.le_iff_holds
  zero := Box.zero
  one := Box.one
  add := Box.add
  mul := Box.mul
  hull := Box.hull
  holds_zero := by
    intro z
    constructor
    · intro h
      simp [Box.Holds, Box.zero, Rect.Holds, Rect.zero, Span.Holds, Span.point] at h
      exact Complex.ext (le_antisymm h.1.2 h.1.1) (le_antisymm h.2.2 h.2.1)
    · rintro rfl; exact Rect.holds_zero
  holds_one := Rect.holds_one
  add_holds := Rect.add_holds
  mul_holds := Rect.mul_holds
  add_mono := Box.add_mono
  mul_mono := Box.mul_mono
  le_hull_left := Box.le_hull_left
  le_hull_right := Box.le_hull_right
  hull_self := by intro a; apply Subtype.ext; simp [Box.hull, Rect.hull, Span.hull]
  add_assoc := Box.add_assoc
  add_comm := Box.add_comm
  zero_add := Box.zero_add
  add_zero := Box.add_zero
  zero_mul := Box.zero_mul
  mul_zero := Box.mul_zero
  one_mul := Box.one_mul
  mul_one := Box.mul_one
end Aaqdd
