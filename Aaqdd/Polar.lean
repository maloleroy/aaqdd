module
public import Aaqdd.AmplitudeDomain
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Closed annular sectors. Angles are real lifts in radians. Their exponential
image handles branch crossings and intervals spanning one or more full turns. -/
@[expose] public section
namespace Aaqdd
noncomputable section

structure Sector where
  inner : ℝ
  outer : ℝ
  start : ℝ
  stop : ℝ
  nonneg : 0 ≤ inner
  radial : inner ≤ outer
  positive : 0 < outer
  angular : start ≤ stop

namespace Sector
def atPolar (r t : ℝ) : ℂ := (r : ℂ) * Complex.exp (t * Complex.I)
def Holds (s : Sector) (z : ℂ) :=
  ∃ r ∈ Set.Icc s.inner s.outer, ∃ t ∈ Set.Icc s.start s.stop, atPolar r t = z

theorem norm_atPolar {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖atPolar r t‖ = r := by
  simp [atPolar, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem mul_atPolar (r t u v : ℝ) :
    atPolar r t * atPolar u v = atPolar (r*u) (t+v) := by
  simp only [atPolar, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

def product (a b : Sector) : Sector :=
  ⟨a.inner*b.inner, a.outer*b.outer, a.start+b.start, a.stop+b.stop,
   mul_nonneg a.nonneg b.nonneg, mul_le_mul a.radial b.radial b.nonneg a.positive.le,
   mul_pos a.positive b.positive, add_le_add a.angular b.angular⟩

/-- Every radius in the output occurs, including the zero-radius endpoint. -/
private theorem split_radius (a b : Sector) {r : ℝ}
    (hr : r ∈ Set.Icc (a.inner*b.inner) (a.outer*b.outer)) :
    ∃ x ∈ Set.Icc a.inner a.outer, ∃ y ∈ Set.Icc b.inner b.outer, x*y = r := by
  by_cases h : r ≤ a.outer*b.inner
  · by_cases hb : b.inner = 0
    · have he : r = 0 := le_antisymm (by simpa [hb] using h) (by simpa [hb] using hr.1)
      exact ⟨a.inner, ⟨le_rfl,a.radial⟩, b.inner, ⟨le_rfl,b.radial⟩, by simp [hb,he]⟩
    · have hp := lt_of_le_of_ne b.nonneg (Ne.symm hb)
      exact ⟨r/b.inner, ⟨(le_div_iff₀ hp).2 hr.1, (div_le_iff₀ hp).2 h⟩,
        b.inner, ⟨le_rfl,b.radial⟩, div_mul_cancel₀ _ hb⟩
  · refine ⟨a.outer, ⟨a.radial,le_rfl⟩, r/a.outer, ⟨?_,?_⟩, ?_⟩
    · apply (le_div_iff₀ a.positive).2; simpa [mul_comm] using (le_of_not_ge h)
    · apply (div_le_iff₀ a.positive).2; simpa [mul_comm] using hr.2
    · field_simp [a.positive.ne']

theorem product_exact (a b : Sector) (z : ℂ) :
    (product a b).Holds z ↔ ∃ x y, a.Holds x ∧ b.Holds y ∧ x*y = z := by
  constructor
  · rintro ⟨r,hr,t,ht,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := split_radius a b hr
    change a.start+b.start ≤ t ∧ t ≤ a.stop+b.stop at ht
    let s := max a.start (t-b.stop)
    have ha : s ∈ Set.Icc a.start a.stop :=
      ⟨le_max_left .., max_le a.angular (by linarith [ht.2])⟩
    have hb : t-s ∈ Set.Icc b.start b.stop := by
      have hs : s ≤ t-b.start := max_le (by linarith [ht.1]) (by linarith [b.angular])
      exact ⟨by linarith, by linarith [show t-b.stop ≤ s from le_max_right ..]⟩
    exact ⟨_,_,⟨u,hu,s,ha,rfl⟩,⟨v,hv,t-s,hb,rfl⟩, by rw [mul_atPolar]; congr 1; ring⟩
  · rintro ⟨_,_,⟨u,hu,s,hs,rfl⟩,⟨v,hv,t,ht,rfl⟩,rfl⟩
    exact ⟨u*v, ⟨mul_le_mul hu.1 hv.1 b.nonneg (a.nonneg.trans hu.1),
      mul_le_mul hu.2 hv.2 (b.nonneg.trans hv.1) a.positive.le⟩,
      s+t, ⟨add_le_add hs.1 ht.1, add_le_add hs.2 ht.2⟩, (mul_atPolar ..).symm⟩

theorem norm_le {a : Sector} (h : a.Holds z) : ‖z‖ ≤ a.outer := by
  obtain ⟨r,hr,t,_,rfl⟩ := h
  simpa [norm_atPolar (a.nonneg.trans hr.1)] using hr.2

def rim (a : Sector) := atPolar a.outer a.start
theorem holds_rim (a : Sector) : a.Holds a.rim :=
  ⟨_, ⟨a.radial,le_rfl⟩, _, ⟨le_rfl,a.angular⟩, rfl⟩

/-- The closed disk of strictly positive radius. -/
def disk (r : ℝ) (h : 0 < r) : Sector :=
  ⟨0,r,-Real.pi,Real.pi,le_rfl,h.le,h,by linarith [Real.pi_pos]⟩

theorem disk_holds {h : 0 < r} : (disk r h).Holds z ↔ ‖z‖ ≤ r :=
  ⟨norm_le, fun hz => ⟨_, ⟨norm_nonneg _,hz⟩,_, ⟨(Complex.neg_pi_lt_arg _).le,
    Complex.arg_le_pi _⟩, Complex.norm_mul_exp_arg_mul_I _⟩⟩
/-- Moving an angular lift through any number of turns leaves its image unchanged. -/
theorem atPolar_sub_turns (r t : ℝ) (n : ℤ) :
    atPolar r (t - n • (2*Real.pi)) = atPolar r t := by
  simp only [atPolar, Complex.ofReal_sub, Complex.ofReal_zsmul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_mul_I_periodic.sub_zsmul_eq]

private theorem atPolar_toIcoMod (r t origin : ℝ) :
    atPolar r (toIcoMod Real.two_pi_pos origin t) = atPolar r t := by
  have he := self_sub_toIcoMod Real.two_pi_pos origin t
  rw [show toIcoMod Real.two_pi_pos origin t = t - toIcoDiv Real.two_pi_pos origin t • (2*Real.pi)
    by linarith]
  apply atPolar_sub_turns

def rebase (a : Sector) (origin : ℝ) : Sector :=
  let start := toIcoMod Real.two_pi_pos origin a.start
  {a with start, stop := start + (a.stop-a.start), angular := by linarith [a.angular]}

theorem rebase_exact (a : Sector) (origin : ℝ) (z : ℂ) :
    (a.rebase origin).Holds z ↔ a.Holds z := by
  let n := toIcoDiv Real.two_pi_pos origin a.start
  have he := self_sub_toIcoMod Real.two_pi_pos origin a.start
  change a.start - toIcoMod Real.two_pi_pos origin a.start = n • (2*Real.pi) at he
  constructor
  · rintro ⟨r,hr,t,⟨hl,hu⟩,rfl⟩
    dsimp [rebase] at hl hu
    refine ⟨r,hr,t+n • (2*Real.pi),⟨by linarith,by linarith⟩,?_⟩
    simpa using (atPolar_sub_turns r (t+n • (2*Real.pi)) n).symm
  · rintro ⟨r,hr,t,⟨hl,hu⟩,rfl⟩
    refine ⟨r,hr,t-n • (2*Real.pi),⟨?_,?_⟩,atPolar_sub_turns ..⟩ <;>
      dsimp [rebase] <;> linarith

/-- Capping the angular width at one full turn preserves the entire sector. -/
def cap (a : Sector) : Sector :=
  {a with
    stop := min a.stop (a.start+2*Real.pi)
    angular := le_min a.angular (by linarith [Real.pi_pos])}

theorem cap_exact (a : Sector) (z : ℂ) : a.cap.Holds z ↔ a.Holds z := by
  constructor
  · rintro ⟨r,hr,t,⟨hl,hu⟩,rfl⟩
    exact ⟨r,hr,t,⟨hl,hu.trans (min_le_left ..)⟩,rfl⟩
  · rintro ⟨r,hr,t,⟨hl,hu⟩,rfl⟩
    by_cases h : a.stop ≤ a.start + 2*Real.pi
    · exact ⟨r,hr,t,⟨hl,le_min hu (hu.trans h)⟩,rfl⟩
    · let v := toIcoMod Real.two_pi_pos a.start t
      have hv := toIcoMod_mem_Ico Real.two_pi_pos a.start t
      refine ⟨r,hr,v,⟨hv.1,le_min (hv.2.le.trans (le_of_not_ge h)) hv.2.le⟩,?_⟩
      exact atPolar_toIcoMod ..

/-- A full turn describes the entire radial shell at any starting angle. -/
theorem fullTurn_holds (a : Sector) (full : a.start + 2*Real.pi ≤ a.stop) (z : ℂ) :
    a.Holds z ↔ ‖z‖ ∈ Set.Icc a.inner a.outer := by
  constructor
  · rintro ⟨r,hr,t,_,rfl⟩
    simpa only [norm_atPolar (a.nonneg.trans hr.1)] using hr
  · intro hr
    let t := toIcoMod Real.two_pi_pos a.start z.arg
    have ht := toIcoMod_mem_Ico Real.two_pi_pos a.start z.arg
    exact ⟨‖z‖,hr,t,⟨ht.1,ht.2.le.trans full⟩,
      (atPolar_toIcoMod ..).trans (Complex.norm_mul_exp_arg_mul_I z)⟩

/-- Exact-real interpretation of the native start-and-width normal form. -/
def normalize (a : Sector) : Sector :=
  if a.start + 2*Real.pi ≤ a.stop then
    {a with start := 0, stop := 2*Real.pi, angular := Real.two_pi_pos.le}
  else a.rebase 0

theorem normalize_exact (a : Sector) (z : ℂ) : a.normalize.Holds z ↔ a.Holds z := by
  unfold normalize
  split
  next h =>
    exact (fullTurn_holds _ (by simp) z).trans (fullTurn_holds a h z).symm
  next => exact rebase_exact ..

theorem normalizedProduct_exact (a b : Sector) (z : ℂ) :
    (a.product b).normalize.Holds z ↔ ∃ x y, a.Holds x ∧ b.Holds y ∧ x*y = z :=
  (normalize_exact ..).trans (product_exact ..)

/-- Candidate cover that starts at the first sector. -/
def coverFrom (a b : Sector) : Sector :=
  let b' := b.rebase a.start
  { inner := min a.inner b.inner, outer := max a.outer b.outer,
    start := a.start, stop := max a.stop b'.stop,
    nonneg := le_min a.nonneg b.nonneg,
    radial := (min_le_left ..).trans (a.radial.trans (le_max_left ..)),
    positive := a.positive.trans_le (le_max_left ..),
    angular := a.angular.trans (le_max_left ..) }

theorem coverFrom_sound (a b : Sector) :
    (∀ z, a.Holds z → (coverFrom a b).Holds z) ∧
    (∀ z, b.Holds z → (coverFrom a b).Holds z) := by
  constructor
  · rintro _ ⟨r,hr,t,ht,rfl⟩
    exact ⟨r,⟨(min_le_left ..).trans hr.1,hr.2.trans (le_max_left ..)⟩,
      t,⟨ht.1,ht.2.trans (le_max_left ..)⟩,rfl⟩
  · intro z hz
    obtain ⟨r,hr,t,ht,rfl⟩ := (rebase_exact b a.start z).2 hz
    exact ⟨r,⟨(min_le_right ..).trans hr.1,hr.2.trans (le_max_right ..)⟩,
      t,⟨(toIcoMod_mem_Ico Real.two_pi_pos a.start b.start).1.trans ht.1,
        ht.2.trans (le_max_right ..)⟩,rfl⟩
end Sector

/-- A separate zero constructor canonicalizes every radius-zero sector. -/
inductive Polar where
  | zero
  | sector (data : Sector)

namespace Polar
def Holds : Polar → ℂ → Prop
  | .zero, z => z = 0
  | .sector a, z => a.Holds z

def one : Polar := .sector ⟨1,1,0,0,by norm_num,le_rfl,by norm_num,le_rfl⟩

open Classical in
/-- Polar point for an arbitrary concrete amplitude. Choosing the principal
argument only constructs the point. Membership uses the full exponential image. -/
def point (z : ℂ) : Polar :=
  if h : z = 0 then .zero else
  .sector ⟨‖z‖,‖z‖,z.arg,z.arg,norm_nonneg _,le_rfl,norm_pos_iff.mpr h,le_rfl⟩

@[simp] theorem point_exact (w z : ℂ) : (point w).Holds z ↔ z = w := by
  unfold point
  split
  next h => subst w; rfl
  next =>
    change (∃ r ∈ Set.Icc ‖w‖ ‖w‖, ∃ t ∈ Set.Icc w.arg w.arg, Sector.atPolar r t = z) ↔ _
    simp [Sector.atPolar, Complex.norm_mul_exp_arg_mul_I, eq_comm]

def mul : Polar → Polar → Polar
  | .sector a, .sector b => .sector (a.product b)
  | _, _ => .zero

theorem inhabited_value (a : Polar) : ∃ x, a.Holds x := by
  cases a with
  | zero => exact ⟨0,rfl⟩
  | sector a => exact ⟨_,a.holds_rim⟩

theorem mul_exact (a b : Polar) (z : ℂ) :
    (mul a b).Holds z ↔ ∃ x y, a.Holds x ∧ b.Holds y ∧ x*y = z := by
  cases a with
  | zero =>
    obtain ⟨y,hy⟩ := inhabited_value b
    change z = 0 ↔ ∃ x y, x = 0 ∧ b.Holds y ∧ x*y = z
    constructor
    · rintro rfl; exact ⟨0,y,rfl,hy,zero_mul _⟩
    · rintro ⟨_,_,rfl,_,rfl⟩; simp
  | sector a =>
    cases b with
    | zero =>
      change z = 0 ↔ ∃ x y, a.Holds x ∧ y = 0 ∧ x*y = z
      constructor
      · rintro rfl; exact ⟨_,0,a.holds_rim,rfl,mul_zero _⟩
      · rintro ⟨_,_,_,rfl,rfl⟩; simp
    | sector b => exact Sector.product_exact ..

/-- Addition of two nonzero operands uses a full-angle disk. Its radius is the
sum of the outer radii. Zero is exact on both sides. -/
def add : Polar → Polar → Polar
  | .zero, b => b
  | a, .zero => a
  | .sector a, .sector b => .sector (.disk _ (add_pos a.positive b.positive))

def outer : Polar → ℝ
  | .zero => 0
  | .sector a => a.outer

theorem norm_le {a : Polar} (h : a.Holds z) : ‖z‖ ≤ a.outer := by
  cases a with
  | zero => obtain rfl := h; simp [outer]
  | sector a => exact a.norm_le h

def Included (a b : Polar) := ∀ z, a.Holds z → b.Holds z

private theorem outer_mono {a b : Polar} (h : Included a b) : a.outer ≤ b.outer := by
  cases a with
  | zero => exact (norm_nonneg _).trans (norm_le (h 0 rfl))
  | sector a =>
    simpa [Sector.rim, Sector.norm_atPolar a.positive.le, outer] using norm_le (h _ a.holds_rim)

private theorem sector_not_le_zero (a : Sector) : ¬Included (.sector a) .zero := by
  intro h
  exact (not_le_of_gt a.positive) (outer_mono h)

theorem add_holds {a b : Polar} (hx : a.Holds x) (hy : b.Holds y) : (add a b).Holds (x+y) := by
  cases a with
  | zero => obtain rfl := hx; simpa [add] using hy
  | sector a =>
    cases b with
    | zero => obtain rfl := hy; simpa [add] using hx
    | sector b => exact Sector.disk_holds.mpr ((norm_add_le ..).trans (add_le_add (norm_le hx) (norm_le hy)))

theorem add_mono {a b c d : Polar} (h : Included a b) (k : Included c d) :
    Included (add a c) (add b d) := by
  cases b with
  | zero =>
    cases a with
    | zero => exact k
    | sector a => exact (sector_not_le_zero a h).elim
  | sector b =>
    cases d with
    | zero =>
      cases c with
      | zero => cases a <;> exact h
      | sector c => exact (sector_not_le_zero c k).elim
    | sector d =>
      intro z hz
      apply Sector.disk_holds.mpr
      have ho : (add a c).outer = a.outer + c.outer := by cases a <;> cases c <;> simp [add,outer,Sector.disk]
      exact (norm_le hz).trans (ho ▸ add_le_add (outer_mono h) (outer_mono k))

open Classical in
/-- Try a cover starting at either operand. Either candidate encloses the
union across the branch cut. Keep the shorter one and cap it at a full turn. -/
def hull : Polar → Polar → Polar
  | .zero, .zero => .zero
  | .zero, .sector a | .sector a, .zero =>
    .sector {a with inner := 0, nonneg := le_rfl, radial := a.positive.le}
  | .sector a, .sector b =>
    if a = b then .sector a else
      let ab := a.coverFrom b
      let ba := b.coverFrom a
      .sector (if ab.stop-ab.start ≤ ba.stop-ba.start then ab.cap else ba.cap)

theorem hull_sound (a b : Polar) : Included a (hull a b) ∧ Included b (hull a b) := by
  have withZero (s : Sector) : Included .zero (hull .zero (.sector s)) ∧
      Included (.sector s) (hull .zero (.sector s)) := by
    constructor
    · rintro _ rfl
      exact ⟨0, ⟨le_rfl,s.positive.le⟩, s.start, ⟨le_rfl,s.angular⟩, by simp [Sector.atPolar]⟩
    · rintro _ ⟨r,hr,t,ht,rfl⟩
      exact ⟨r,⟨s.nonneg.trans hr.1,hr.2⟩,t,ht,rfl⟩
  cases a with
  | zero => cases b with
            | zero => exact ⟨fun _ => id, fun _ => id⟩
            | sector b => exact withZero b
  | sector a =>
    cases b with
    | zero => exact (withZero a).symm
    | sector b =>
      simp only [hull]
      split
      next he => subst b; exact ⟨fun _ => id,fun _ => id⟩
      next =>
        split
        · exact ⟨fun z hz => (Sector.cap_exact ..).2 ((Sector.coverFrom_sound a b).1 z hz),
                 fun z hz => (Sector.cap_exact ..).2 ((Sector.coverFrom_sound a b).2 z hz)⟩
        · exact ⟨fun z hz => (Sector.cap_exact ..).2 ((Sector.coverFrom_sound b a).2 z hz),
                 fun z hz => (Sector.cap_exact ..).2 ((Sector.coverFrom_sound b a).1 z hz)⟩

instance : AmplitudeDomain Polar where
  le := Included
  Holds := Holds
  le_iff_holds := fun _ _ => Iff.rfl
  zero := zero
  one := one
  add := add
  mul := mul
  hull := hull
  holds_zero := Iff.rfl
  holds_one := ⟨1,⟨le_rfl,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,by simp [Sector.atPolar]⟩
  add_holds := add_holds
  mul_holds := fun {a b x y} hx hy => (mul_exact ..).2 ⟨x,y,hx,hy,rfl⟩
  add_mono := add_mono
  mul_mono := by
    intro a b c d h k z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (mul_exact ..).1 hz
    exact (mul_exact ..).2 ⟨x,y,h _ hx,k _ hy,rfl⟩
  le_hull_left := fun a b => (hull_sound a b).1
  le_hull_right := fun a b => (hull_sound a b).2
  hull_self := by intro a; cases a <;> simp [hull]
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [add,Sector.disk,add_assoc]
  add_comm := by intro a b; cases a <;> cases b <;> simp [add,Sector.disk,add_comm]
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  one_mul := by intro a; cases a <;> simp [one,mul,Sector.product]
  mul_one := by intro a; cases a <;> simp [one,mul,Sector.product]
end Polar
end
end Aaqdd
