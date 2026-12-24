module
public import Aaqdd.GraphReduction

/-! Quantitative loss from redirecting shared nodes. The budget of a node is
an additive rectangle covering its four outward endpoint movements. -/
@[expose] public section
namespace Aaqdd

private theorem Span.mul_add_inside (a x y : Span)
    (ha : a.lo ≤ a.hi) (hx : x.lo ≤ x.hi) (hy : y.lo ≤ y.hi) :
    (a.mul (x.add y)).Inside ((a.mul x).add (a.mul y)) := by
  have corner (r s t : ℚ) (hr : a.lo ≤ r ∧ r ≤ a.hi)
      (hs : x.lo ≤ s ∧ s ≤ x.hi) (ht : y.lo ≤ t ∧ t ≤ y.hi) :
      (point (r * (s + t))).Inside ((a.mul x).add (a.mul y)) := by
    have ar : a.Holds r := by unfold Holds; exact_mod_cast hr
    have xs : x.Holds s := by unfold Holds; exact_mod_cast hs
    have yt : y.Holds t := by unfold Holds; exact_mod_cast ht
    have hh := add_holds (mul_holds ar xs) (mul_holds ar yt)
    unfold Holds at hh
    unfold Inside point
    rw [mul_add]
    exact_mod_cast hh
  apply hull_inside <;> apply hull_inside
  all_goals apply corner <;> first
    | exact ⟨le_rfl, ha⟩ | exact ⟨ha, le_rfl⟩
    | exact ⟨le_rfl, hx⟩ | exact ⟨hx, le_rfl⟩
    | exact ⟨le_rfl, hy⟩ | exact ⟨hy, le_rfl⟩

private theorem Span.point_mul_add {a x y : Span} (ha : a.lo = a.hi)
    (hx : x.lo ≤ x.hi) (hy : y.lo ≤ y.hi) :
    a.mul (x.add y) = (a.mul x).add (a.mul y) := by
  have pair := add_le_add hx hy
  simp only [Span.mul, Span.hull, Span.point, Span.add, ha, min_self, max_self]
  rcases le_total 0 a.hi with h | h
  · simp only [min_eq_left (mul_le_mul_of_nonneg_left hx h),
      min_eq_left (mul_le_mul_of_nonneg_left hy h),
      min_eq_left (mul_le_mul_of_nonneg_left pair h),
      max_eq_right (mul_le_mul_of_nonneg_left hx h),
      max_eq_right (mul_le_mul_of_nonneg_left hy h),
      max_eq_right (mul_le_mul_of_nonneg_left pair h)]
    simp only [mul_add]
  · simp only [min_eq_right (mul_le_mul_of_nonpos_left hx h),
      min_eq_right (mul_le_mul_of_nonpos_left hy h),
      min_eq_right (mul_le_mul_of_nonpos_left pair h),
      max_eq_left (mul_le_mul_of_nonpos_left hx h),
      max_eq_left (mul_le_mul_of_nonpos_left hy h),
      max_eq_left (mul_le_mul_of_nonpos_left pair h)]
    simp only [mul_add]

namespace Box

private theorem span_mix (r s t u : Span) : (r.add s).add (t.add u) = (r.add t).add (s.add u) := by
  simp [Span.add, add_add_add_comm]

private theorem span_neg_add (r s : Span) : (r.add s).neg = r.neg.add s.neg := by
  simp [Span.neg, Span.add, _root_.add_comm]

/-- Using the same interval multiplier twice can only enlarge the product. -/
theorem mul_add_le (a x y : Box) : a.mul (x.add y) ≤ (a.mul x).add (a.mul y) := by
  change Inside _ _
  simp only [Inside, mul, add, Rect.mul, Rect.add]
  constructor
  · rw [span_mix, ← span_neg_add]
    exact Span.add_inside
      (Span.mul_add_inside _ _ _ (valid a).1 (valid x).1 (valid y).1)
      (Span.neg_inside (Span.mul_add_inside _ _ _ (valid a).2 (valid x).2 (valid y).2))
  · rw [span_mix]
    exact Span.add_inside
      (Span.mul_add_inside _ _ _ (valid a).1 (valid x).2 (valid y).2)
      (Span.mul_add_inside _ _ _ (valid a).2 (valid x).1 (valid y).1)

def IsPoint (a : Box) : Prop := a.val.re.lo = a.val.re.hi ∧ a.val.im.lo = a.val.im.hi

/-- Singleton complex coefficients distribute over box addition, including
non-axis-aligned rotations. -/
theorem point_mul_add {a : Box} (h : a.IsPoint) (x y : Box) :
    a.mul (x.add y) = (a.mul x).add (a.mul y) := by
  apply Subtype.ext
  simp only [mul, add, Rect.mul, Rect.add,
    Span.point_mul_add h.1 x.valid.1 y.valid.1, Span.point_mul_add h.2 x.valid.2 y.valid.2,
    Span.point_mul_add h.1 x.valid.2 y.valid.2, Span.point_mul_add h.2 x.valid.1 y.valid.1,
    span_neg_add]
  exact congrArg₂ Rect.mk (span_mix ..) (span_mix ..)

/-- Exact outward endpoint movements for a nested pair, expressed as a box
containing zero. Unlike ordinary interval subtraction this vanishes for a=b. -/
def movement (a b : Box) (h : a ≤ b) : Box :=
  ⟨⟨⟨b.val.re.lo - a.val.re.lo, b.val.re.hi - a.val.re.hi⟩,
     ⟨b.val.im.lo - a.val.im.lo, b.val.im.hi - a.val.im.hi⟩⟩,
    0, by
      simp only [Rect.Holds, Span.Holds, Complex.zero_re, Complex.zero_im]
      exact_mod_cast And.intro
        (And.intro (sub_nonpos.mpr h.1.1) (sub_nonneg.mpr h.1.2))
        (And.intro (sub_nonpos.mpr h.2.1) (sub_nonneg.mpr h.2.2))⟩

theorem movement_le {a b d : Box} (h : a ≤ b) :
    movement a b h ≤ d ↔ b ≤ a.add d := by
  change Inside _ _ ↔ Inside _ _
  simp only [Inside, movement, add, Rect.add, Span.Inside, Span.add,
    le_sub_iff_add_le, sub_le_iff_le_add, _root_.add_comm]

theorem movement_eq {a b d : Box} (h : a ≤ b) :
    movement a b h = d ↔ b = a.add d := by
  constructor
  · rintro rfl
    apply Subtype.ext
    simp [movement, add, Rect.add, Span.add]
  · intro hb
    subst b
    apply Subtype.ext
    simp [movement, add, Rect.add, Span.add]

/-- Ordinary rectangle subtraction, useful when only a uniform enclosure of
the old node is available. -/
def difference (b a : Box) : Box :=
  b.add ⟨⟨a.val.re.neg, a.val.im.neg⟩, by
    obtain ⟨z,h,k⟩ := a.property
    exact ⟨-z, Span.neg_holds h, Span.neg_holds k⟩⟩

theorem le_add_difference {x a : Box} (b : Box) (h : x ≤ a) :
    b ≤ x.add (b.difference a) := by
  apply (le_iff_holds ..).mpr
  intro z hz
  obtain ⟨w, hw⟩ := x.property
  have ha := holds_of_le h hw
  exact (add_exact ..).mpr ⟨w,z + -w,hw,
    Rect.add_holds hz (show Rect.Holds ⟨a.val.re.neg, a.val.im.neg⟩ (-w) from
      ⟨Span.neg_holds ha.1, Span.neg_holds ha.2⟩), by simp [_root_.add_comm w]⟩

/-- Squared distance of the farthest corner from zero. -/
def radiusSq (a : Box) : ℚ :=
  max (-a.val.re.lo) a.val.re.hi ^ 2 + max (-a.val.im.lo) a.val.im.hi ^ 2

theorem distance_of_le_add {a b d : Box} (h : b ≤ a.add d) {z : ℂ} (hz : b.Holds z) :
    ∃ y, a.Holds y ∧ ‖z-y‖^2 ≤ (d.radiusSq : ℝ) := by
  have part (s : Span) (x : ℝ) (hx : s.Holds x) :
      x^2 ≤ ((max (-s.lo) s.hi : ℚ) : ℝ)^2 := by
    rw [Rat.cast_max, Rat.cast_neg, ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨neg_le.mp ((neg_le_neg hx.1).trans (le_max_left ..)), hx.2.trans (le_max_right ..)⟩) 2
  obtain ⟨y,e,hy,he,rfl⟩ := (add_exact ..).mp (holds_of_le h hz)
  refine ⟨y,hy,?_⟩
  rw [add_sub_cancel_left, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq,
    radiusSq, Rat.cast_add, Rat.cast_pow, Rat.cast_pow]
  exact add_le_add (part _ _ he.1) (part _ _ he.2)

/-- For nested boxes the bound using exact endpoint movements is sharp.
This tests squared directed Hausdorff distance against any real threshold. -/
theorem movement_criterion {a b : Box} (h : a ≤ b) (t : ℝ) :
    ((movement a b h).radiusSq : ℝ) ≤ t ↔
      ∀ z, b.Holds z → ∃ y, a.Holds y ∧ ‖z-y‖^2 ≤ t := by
  constructor
  · intro ht z hz
    obtain ⟨y,hy,he⟩ := distance_of_le_add ((movement_le h).mp (refl _)) hz
    exact ⟨y,hy,he.trans ht⟩
  intro ht
  have far (u v : Span) (hu : u.Inside v) (hv : (v.lo : ℝ) ≤ v.hi) :
      ∃ x, v.Holds x ∧ ∀ y, u.Holds y →
        (max (-((v.lo : ℝ) - u.lo)) ((v.hi : ℝ) - u.hi))^2 ≤ (x-y)^2 := by
    rcases le_total ((v.hi : ℝ) - u.hi) (-((v.lo : ℝ) - u.lo)) with l | l
    · refine ⟨v.lo, ⟨le_rfl, hv⟩, ?_⟩
      intro y hy
      rw [max_eq_left l, ← neg_sq ((v.lo : ℝ) - y)]
      exact pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr (Rat.cast_le.mpr hu.1)))
        (neg_le_neg (sub_le_sub_left hy.1 _)) 2
    · refine ⟨v.hi, ⟨hv, le_rfl⟩, ?_⟩
      intro y hy
      rw [max_eq_right l]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Rat.cast_le.mpr hu.2))
        (sub_le_sub_left hy.2 _) 2
  obtain ⟨_,hr,hi⟩ := b.property
  obtain ⟨r,rr,er⟩ := far _ _ h.1 (hr.1.trans hr.2)
  obtain ⟨i,ri,ei⟩ := far _ _ h.2 (hi.1.trans hi.2)
  obtain ⟨y,hy,he⟩ := ht ⟨r,i⟩ ⟨rr,ri⟩
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at he
  apply le_trans _ he
  simp only [radiusSq, movement, Rat.cast_add, Rat.cast_pow, Rat.cast_max, Rat.cast_neg, Rat.cast_sub]
  exact add_le_add (er _ hy.1) (ei _ hy.2)

end Box

namespace Graph

private theorem mix (r s t u : Box) : (r.add s).add (t.add u) = (r.add t).add (s.add u) := by
  rw [← Box.add_assoc, Box.add_assoc r, Box.add_comm s t, ← Box.add_assoc, Box.add_assoc _ s]

/-- Exact changes of the four faces through any row of point coefficients.
The row can be an additive parent or a matrix row acting on amplitude boxes
after a merge. The same suffix must be used for all terms of a parent. -/
theorem total_movement (es : Edges Box J) (hw : ∀ e ∈ es, e.1.IsPoint)
    {x y : J → Box} (h : ∀ j, x j ≤ y j) :
    Box.movement _ _ (total_mono es h) =
      total (fun j => Box.movement _ _ (h j)) es := by
  apply (Box.movement_eq _).mpr
  induction es with
  | nil => exact (Box.zero_add _).symm
  | cons e es ih =>
    obtain ⟨w,j⟩ := e
    have pt : w.IsPoint := hw (w,j) (by simp)
    change (w.mul (y j)).add (total y es) =
      ((w.mul (x j)).add (total x es)).add
        ((w.mul (Box.movement _ _ (h j))).add (total _ es))
    have step := (Box.movement_eq (h j)).mp rfl
    rw [congrArg w.mul step, Box.point_mul_add pt, ih (fun e he => hw e (by simp [he])), mix]

/-- In the look-up `d j`, use one additive budget per child. Sum all
occurrences on the chosen side and bound the two sides by a hull. -/
def rowBudget (row : Rows Box I J) (d : J → Box) (i : I) : Box :=
  (total d (row i false)).hull (total d (row i true))

def Prefix.budget : Prefix Box p I J → (J → Box) → I → Box
  | .hole, d => d
  | .layer row rest, d => rowBudget row (rest.budget d)

private theorem row_error (row : Rows Box I J) (f : J → K)
    {x : J → Box} {y : K → Box} {d : J → Box}
    (h : ∀ j, y (f j) ≤ (x j).add (d j)) (b : Bool) (i : I) :
    total y ((row i b).map fun (w,j) => (w,f j)) ≤
      (total x (row i b)).add (rowBudget row d i) := by
  apply Box.trans (b := (total x (row i b)).add (total d (row i b)))
  · generalize row i b = es
    induction es with
    | nil =>
      change Box.zero ≤ Box.zero.add Box.zero
      rw [Box.zero_add]
      exact Box.refl _
    | cons e es ih =>
      obtain ⟨w,j⟩ := e
      have step := Box.trans (Box.mul_mono (Box.refl w) (h j)) (Box.mul_add_le w (x j) (d j))
      have hh := Box.add_mono step ih
      rw [mix] at hh
      exact hh
  · apply Box.add_mono (Box.refl _)
    cases b
    · exact Box.le_hull_left ..
    · exact Box.le_hull_right ..

theorem Prefix.error (ctx : Prefix Box p I J) (x y : DAG Box n J) (d : J → Box)
    (h : ∀ w j, y.box w j ≤ (x.box w j).add (d j)) (w : Word (n+p)) (i : I) :
    (ctx.plug y).box w i ≤ ((ctx.plug x).box w i).add (ctx.budget d i) := by
  induction ctx with
  | hole => exact h w i
  | layer row rest ih =>
    obtain ⟨b,w⟩ := w
    have hh := row_error row id (x := (rest.plug x).box w) (y := (rest.plug y).box w)
      (d := rest.budget d) (ih x y d h w) b i
    simp only [List.map_id_fun', id_eq] at hh
    exact hh

/-- A bound for *any* replacement, given additive local error enclosures.
There is no assumption of unique parents, unique destinations or point weights. -/
theorem redirect_error (ctx : Prefix Box p R I) (row : Rows Box I J)
    (old : DAG Box n J) (new : DAG Box n K) (f : J → K) (d : J → Box)
    (h : ∀ x j, new.box x (f j) ≤ (old.box x j).add (d j))
    (w : Word ((n+1)+p)) (r : R) :
    (ctx.plug (redirect row f new)).box w r ≤
      ((ctx.plug (.layer row old)).box w r).add (ctx.budget (rowBudget row d) r) := by
  apply ctx.error
  intro ⟨b,x⟩ i
  exact row_error row f (h x) b i

/-- Uniform replacement minus the old radius enclosure. Unaffected nodes
have zero local budget, even for wide input intervals. -/
def pairBudget [DecidableEq J] (d : DAG Box n J) (a b j : J) : Box :=
  if j = a ∨ j = b then
    ((d.radiusBox a).hull (d.radiusBox b)).difference (d.radiusBox j)
  else Box.zero

/-- The four outward endpoint movements at the root of the actual uniform
merge fit in a box computed without enumerating words. -/
theorem forceMerge_error [DecidableEq J] (ctx : Prefix Box p R I) (row : Rows Box I J)
    (d : DAG Box (n+1) J) (a b : J) (w : Word ((n+2)+p)) (r : R) :
    Box.movement _ _ (forceMerge_sound ctx row d a b w r) ≤
      ctx.budget (rowBudget row (pairBudget d a b)) r := by
  apply (Box.movement_le _).mpr
  apply redirect_error
  intro x j
  rw [parallel_box]
  unfold mergeIndex pairBudget
  split
  · simp only [Sum.elim_inr, uniform_box]
    exact Box.le_add_difference _ (d.radiusBox_sound x j)
  · simp only [Sum.elim_inl, Box.add_zero]
    exact Box.refl _

theorem forceMerge_distance [DecidableEq J] (ctx : Prefix Box p R I) (row : Rows Box I J)
    (d : DAG Box (n+1) J) (a b : J) (w : Word ((n+2)+p)) (r : R) {z : ℂ}
    (hz : ((ctx.plug (redirect row (mergeIndex a b)
      (parallel d (uniform n ((d.radiusBox a).hull (d.radiusBox b)))))).box w r).Holds z) :
    ∃ y, ((ctx.plug (.layer row d)).box w r).Holds y ∧
      ‖z-y‖^2 ≤ ((ctx.budget (rowBudget row (pairBudget d a b)) r).radiusSq : ℝ) :=
  Box.distance_of_le_add ((Box.movement_le _).mp (forceMerge_error ctx row d a b w r)) hz

/-- Use the same all-ones tail as the uniform merge but choose the box on
each side independently. -/
def sideMerge (row : Rows Box J K) (d : DAG Box n K) (a b : J) : DAG Box (n+1) Unit :=
  .layer (fun _ q => [((total d.radiusBox (row a q)).hull (total d.radiusBox (row b q)), ())])
    (ones n)

/-- After redirection and at every root word, the per-side merge is sound
and at least as precise as the uniform merge. -/
theorem sideMerge_bounds [DecidableEq J] (ctx : Prefix Box p R I) (parents : Rows Box I J)
    (row : Rows Box J K) (d : DAG Box n K) (a b : J) (w : Word ((n+2)+p)) (r : R) :
    let old := DAG.layer row d
    let mid := parallel old (sideMerge row d a b)
    let large := parallel old (uniform n ((old.radiusBox a).hull (old.radiusBox b)))
    let lift e := (ctx.plug (redirect parents (mergeIndex a b) e)).box w r
    (ctx.plug (.layer parents old)).box w r ≤ lift mid ∧ lift mid ≤ lift large := by
  intro old mid large lift
  have localBox (q : Bool) (x : Word n) :
      (sideMerge row d a b).box (q,x) () =
        (total d.radiusBox (row a q)).hull (total d.radiusBox (row b q)) := by
    change Box.add (Box.mul _ ((ones n).box x ())) Box.zero = _
    rw [ones_box, Box.add_zero]
    exact Box.mul_one _
  have small (q : Bool) (x : Word n) (j : J) :
      old.box (q,x) j ≤ total d.radiusBox (row j q) := by
    let same := DAG.layer (fun i (_ : Bool) => row i q) d
    have h := same.radiusBox_sound (q,x) j
    change old.box (q,x) j ≤ AmplitudeDomain.hull (total d.radiusBox (row j q))
      (total d.radiusBox (row j q)) at h
    rw [AmplitudeDomain.hull_self] at h
    exact h
  have big (q : Bool) (j : J) : total d.radiusBox (row j q) ≤ old.radiusBox j := by
    cases q
    · exact Box.le_hull_left ..
    · exact Box.le_hull_right ..
  constructor
  · apply redirect_sound
    intro ⟨q,x⟩ j
    unfold mid
    rw [parallel_box]
    unfold mergeIndex
    split
    next h =>
      simp only [Sum.elim_inr, localBox]
      apply Box.trans (small q x j)
      rcases h with rfl | rfl
      · exact Box.le_hull_left ..
      · exact Box.le_hull_right ..
    next => exact Box.refl _
  · apply ctx.monotone
    let above := Prefix.layer
      (fun i q => (parents i q).map fun (w,j) => (w,mergeIndex a b j)) .hole
    apply above.monotone mid large
    intro ⟨q,x⟩ j
    unfold mid large
    rw [parallel_box, parallel_box]
    rcases j with j | u
    · exact Box.refl _
    · cases u
      simp only [Sum.elim_inr, localBox, uniform_box]
      exact Box.hull_le (Box.trans (big q a) (Box.le_hull_left _ (old.radiusBox b)))
        (Box.trans (big q b) (Box.le_hull_right (old.radiusBox a) _))

end Graph
end Aaqdd
