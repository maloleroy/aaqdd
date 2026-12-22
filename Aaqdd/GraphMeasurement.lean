module
public import Aaqdd.GraphNorm

/-! Masked computational-basis measurement on general additive graphs. -/
@[expose] public section
namespace Aaqdd.Graph
noncomputable section

/-- Most significant bit first. A missing bit is a wildcard. -/
@[reducible] def Pattern : Nat → Type
  | 0 => Unit
  | n+1 => Option Bool × Pattern n

def allows (m : Option Bool) (b : Bool) : Bool := m.isNone || m == some b

def Pattern.accepts : {n : Nat} → Pattern n → Word n → Bool
  | 0, _, _ => true
  | _+1, (m,p), (b,x) => allows m b && accepts p x

/-- Drop entire sides without altering the row identifiers of shared nodes. -/
def DAG.project : DAG A n I → Pattern n → DAG A n I
  | .leaf, _ => .leaf
  | .layer row d, (m,p) =>
    .layer (fun i b => if allows m b then row i b else []) (d.project p)

private theorem dot_empty_value (z : A) (add mul : A → A → A)
    (ha : add z z = z) (hm : ∀ a, mul a z = z) (es : Edges A J) :
    dot z add mul (fun _ => z) es = z := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨_,_⟩ := e; simp only [dot, hm, ih, ha]

private theorem project_evalWith (z o : A) (add mul : A → A → A)
    (ha : add z z = z) (hm : ∀ a, mul a z = z)
    (d : DAG A n I) (p : Pattern n) (x : Word n) (i : I) :
    (d.project p).evalWith z o add mul x i =
      if p.accepts x then d.evalWith z o add mul x i else z := by
  induction d with
  | leaf => simp [DAG.project, DAG.evalWith, Pattern.accepts]
  | layer row d ih =>
    obtain ⟨m,p⟩ := p
    obtain ⟨b,x⟩ := x
    have h := funext (ih p x)
    cases hb : allows m b <;> cases hx : p.accepts x <;>
      simp [DAG.project, DAG.evalWith, Pattern.accepts, hb, hx, h,
        dot_empty_value z add mul ha hm, dot]

theorem DAG.project_eval (d : DAG ℂ n I) (p : Pattern n) (x : Word n) (i : I) :
    (d.project p).eval x i = if p.accepts x then d.eval x i else 0 :=
  project_evalWith 0 1 (·+·) (·*·) (add_zero _) mul_zero d p x i

/-- Projection preserves the entire coordinatewise enclosure, including after widening. -/
theorem DAG.project_box [AmplitudeDomain D] (d : DAG D n I) (p : Pattern n) (x : Word n) (i : I) :
    (d.project p).box x i = if p.accepts x then d.box x i else AmplitudeDomain.zero :=
  project_evalWith _ _ _ _ (AmplitudeDomain.add_zero _) AmplitudeDomain.mul_zero d p x i

private abbrev contract {J : Type} := @dot ℂ J 0 (·+·) (·*·)

/-- Every ordered pair of occurrences contributes, even for equal children. -/
def pairRows (g : J → J → ℂ) : Edges ℂ J → Edges ℂ J → ℂ
  | [], _ => 0
  | (w,j)::es, fs => star w * dot 0 (·+·) (·*·) (g j) fs + pairRows g es fs

/-- The suffix Gram matrix indexed by pairs of rows. -/
def DAG.gram : DAG ℂ n I → I → I → ℂ
  | .leaf, _, _ => 1
  | .layer row d, i, j =>
    pairRows d.gram (row i false) (row j false) + pairRows d.gram (row i true) (row j true)

private theorem contract_overlap [Fintype W] (v : W → J → ℂ) (i : J) (es : Edges ℂ J) :
    contract (fun j => ∑ x, star (v x i) * v x j) es =
      ∑ x, star (v x i) * contract (v x) es := by
  induction es with
  | nil => simp [dot]
  | cons e es ih =>
    obtain ⟨w,j⟩ := e
    simp only [dot, ih, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

private theorem pairRows_correct [Fintype W] (v : W → J → ℂ) (es fs : Edges ℂ J) :
    pairRows (fun i j => ∑ x, star (v x i) * v x j) es fs =
      ∑ x, star (contract (v x) es) * contract (v x) fs := by
  induction es with
  | nil => simp [pairRows, dot]
  | cons e es ih =>
    obtain ⟨w,j⟩ := e
    simp only [pairRows, dot, contract_overlap, ih, Finset.mul_sum, star_add, star_mul,
      add_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

theorem DAG.gram_correct (d : DAG ℂ n I) (i j : I) :
    d.gram i j = ∑ x, star (d.eval x i) * d.eval x j := by
  induction d with
  | leaf => simp [DAG.gram, DAG.evalWith, Word]
  | @layer I J n row d ih =>
    have h : d.gram = fun i j => ∑ x, star (d.eval x i) * d.eval x j :=
      funext fun i => funext (ih i)
    rw [DAG.gram, h, pairRows_correct, pairRows_correct]
    change _ = ∑ x : Bool × Word n, star ((DAG.layer row d).eval x i) * (DAG.layer row d).eval x j
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

/-- Compare two roots before and after a compression step. -/
theorem DAG.gram_distance (d : DAG ℂ n I) (i j : I) :
    (d.gram i i).re + (d.gram j j).re - 2 * (d.gram i j).re =
      mass (fun x => d.eval x i - d.eval x j) := by
  simp only [gram_correct, Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, mass]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

def restrictTo (s : Word n → Bool) (v : Word n → ℂ) : Word n → ℂ :=
  fun x => if s x then v x else 0

def DAG.marginal (d : DAG ℂ n I) (p : Pattern n) (i : I) : ℝ := ((d.project p).gram i i).re

theorem DAG.marginal_correct (d : DAG ℂ n I) (p : Pattern n) (i : I) :
    d.marginal p i = mass (restrictTo p.accepts (fun x => d.eval x i)) := by
  have h : (d.project p).gram i i = (mass fun x => (d.project p).eval x i : ℂ) := by
    rw [gram_correct]
    simp [mass, Complex.conj_mul']
  rw [marginal, h, Complex.ofReal_re]
  simp only [mass, project_eval, restrictTo]

/-- Divide the projected graph by its norm. A proof of positivity is required. -/
def DAG.postselect (d : DAG ℂ (n+1) I) (p : Pattern (n+1)) (i : I)
    (_ : 0 < d.marginal p i) : DAG ℂ (n+1) I :=
  globalPhase ((Real.sqrt (d.marginal p i))⁻¹ : ℝ) (d.project p)

theorem DAG.postselect_eval (d : DAG ℂ (n+1) I) (p : Pattern (n+1)) (i : I)
    (hp : 0 < d.marginal p i) (x : Word (n+1)) :
    (d.postselect p i hp).eval x i =
      ((Real.sqrt (d.marginal p i))⁻¹ : ℝ) * restrictTo p.accepts (fun y => d.eval y i) x := by
  classical
  simpa [scalarMatrix, Matrix.smul_mulVec, project_eval, restrictTo, postselect] using
    congrFun (globalPhase_correct ((Real.sqrt (d.marginal p i))⁻¹ : ℝ) (d.project p) i) x

theorem DAG.postselect_normalized (d : DAG ℂ (n+1) I) (p : Pattern (n+1)) (i : I)
    (hp : 0 < d.marginal p i) : mass (fun x => (d.postselect p i hp).eval x i) = 1 := by
  simp only [mass, postselect_eval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt hp.le,
    ← Finset.mul_sum]
  change (d.marginal p i)⁻¹ * mass (restrictTo p.accepts (fun x => d.eval x i)) = 1
  rw [← marginal_correct, inv_mul_cancel₀ hp.ne']

private theorem mass_nonneg (v : Word n → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem DAG.marginal_zero_iff (d : DAG ℂ n I) (p : Pattern n) (i : I) :
    d.marginal p i = 0 ↔ ∀ x, p.accepts x = true → d.eval x i = 0 := by
  rw [marginal_correct]
  constructor
  · intro hm x hx
    have h : ‖restrictTo p.accepts (fun y => d.eval y i) x‖^2 ≤
        mass (restrictTo p.accepts (fun y => d.eval y i)) :=
      Finset.single_le_sum (f := fun z => ‖restrictTo p.accepts (fun y => d.eval y i) z‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    rw [hm] at h
    simpa [restrictTo, hx] using le_antisymm h (sq_nonneg _)
  · intro h
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : p.accepts x = true <;> simp [restrictTo, hx, h]

theorem mass_partition (s : Word n → Bool) (v : Word n → ℂ) :
    mass (restrictTo s v) + mass (restrictTo (fun x => !s x) v) = mass v := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : s x <;> simp [restrictTo, h]

private theorem mass_reverse_triangle (u v : Word n → ℂ) :
    (Real.sqrt (mass u) - Real.sqrt (mass v))^2 ≤ mass (fun x => u x - v x) := by
  have h : (∑ x, (‖u x‖^2 + ‖v x‖^2 - 2 * (‖u x‖ * ‖v x‖))) ≤
      mass (fun x => u x - v x) := by
    apply Finset.sum_le_sum
    intro x _
    have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (abs_norm_sub_norm_le (u x) (v x))
    rw [sq_abs] at hh
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  rw [sub_sq, Real.sq_sqrt (mass_nonneg _), Real.sq_sqrt (mass_nonneg _)]
  unfold mass at *
  linarith

def lowerMass (m r : ℝ) := (max 0 (Real.sqrt m - r))^2
def upperMass (m r : ℝ) := (Real.sqrt m + r)^2

/-- Convert a final L2 error into observable bounds without assuming the
approximation is normalized. The selector can also be the rejected event. -/
theorem projected_mass_bounds (s : Word n → Bool) (u v : Word n → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (err : mass (fun x => u x - v x) ≤ r^2) :
    lowerMass (mass (restrictTo s v)) r ≤ mass (restrictTo s u) ∧
      mass (restrictTo s u) ≤ upperMass (mass (restrictTo s v)) r := by
  have h := mass_reverse_triangle (restrictTo s u) (restrictTo s v)
  have hproj : mass (fun x => restrictTo s u x - restrictTo s v x) ≤
      mass (fun x => u x - v x) := by
    apply Finset.sum_le_sum
    intro x _
    cases hx : s x <;> simp [restrictTo, hx]
  have hc := h.trans (hproj.trans err)
  rw [← sq_abs (Real.sqrt (mass (restrictTo s u)) - _)] at hc
  have hd := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hr).mp hc)
  have hu := Real.sqrt_nonneg (mass (restrictTo s u))
  have hv := Real.sqrt_nonneg (mass (restrictTo s v))
  constructor
  · unfold lowerMass
    rw [← Real.sq_sqrt (mass_nonneg (restrictTo s u))]
    exact (sq_le_sq₀ (le_max_left ..) hu).mpr (max_le hu (by linarith))
  · unfold upperMass
    rw [← Real.sq_sqrt (mass_nonneg (restrictTo s u))]
    exact (sq_le_sq₀ hu (add_nonneg hv hr)).mpr (by linarith)

/-- Normalization permits intersection with the complementary event. -/
theorem probability_bounds (s : Word n → Bool) (u v : Word n → ℂ) {r : ℝ}
    (unit : mass u = 1) (hr : 0 ≤ r) (err : mass (fun x => u x - v x) ≤ r^2) :
    let m := mass (restrictTo s v)
    let c := mass (restrictTo (fun x => !s x) v)
    let p := mass (restrictTo s u)
    max (lowerMass m r) (1 - upperMass c r) ≤ p ∧
      p ≤ min (upperMass m r) (1 - lowerMass c r) := by
  have h := projected_mass_bounds s u v hr err
  have k := projected_mass_bounds (fun x => !s x) u v hr err
  have hu := (mass_partition s u).trans unit
  exact ⟨max_le h.1 (by linarith), le_min h.2 (by linarith)⟩

end
end Aaqdd.Graph
