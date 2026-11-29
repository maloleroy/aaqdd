module
public import Aaqdd.Graph

/-! The quadrant rewrite of doc/gates.tex and src/gateappliers.cpp.
The specification uses mathlib matrices. The construction acts only on edges. -/
@[expose] public section
namespace Aaqdd.Graph
open scoped BigOperators
noncomputable section

abbrev Square (F : Type) (k : Nat) := Matrix (Word k) (Word k) F
abbrev Gate := Square ℂ
abbrev Skip (F : Type) := {k : Nat} → Square F k → Bool

/-- Matrix entries may themselves be enclosures. Skipping a quadrant requires
every represented concrete entry of that quadrant to vanish. -/
structure Interpretation (F : Type) where
  value : F → ℂ
  skip : Skip F
  sound : ∀ {k} (B : Square F k), skip B = true → ∀ x y, value (B x y) = 0

def exactEntries : Interpretation ℂ := by
  classical exact ⟨id, fun M => decide (M = 0), fun M h x y => by
    have hz : M = 0 := of_decide_eq_true h
    simp [hz]⟩

def quadrant (M : Square F (k+1)) (out input : Bool) : Square F k :=
  fun x y => M (out,x) (input,y)

/-- The list contributed by one input side to one output side. A zero block
contributes no edges. All surviving edges retain their multiplicities. -/
def emit (skip : Skip F) (M : Square F k) (edge : A × J → A × K)
    (es : Edges A J) : Edges A K :=
  if skip M then [] else es.map edge

/-- Each tagged child records the matrix quadrant to apply to that child.
At a scalar block the original suffix is reused and only the weight changes. -/
def transformBy (skip : Skip F) (scale : F → A → A) (s : Nat) : (k : Nat) → {I R : Type} → (R → I) →
    (R → Square F (k+1)) → DAG A (s+(k+1)) I → DAG A (s+(k+1)) R
  | 0, _, _, root, M, .layer row d =>
    .layer (fun r out =>
      let part := fun b => emit skip (quadrant (M r) out b)
        (fun (w,j) => (scale (M r (out,()) (b,())) w,j)) (row (root r) b)
      part false ++ part true) d
  | k+1, _, R, root, M, .layer (J := J) row d =>
    let part := fun r out b => emit skip (quadrant (M r) out b)
      (fun (w,j) => (w, ((r,out,b),j))) (row (root r) b)
    .layer (fun r out => part r out false ++ part r out true)
      (transformBy skip scale s k (R := (R × Bool × Bool) × J) Prod.snd
        (fun ((r,out,b),_) => quadrant (M r) out b) d)

private abbrev contract {J : Type} := @dot ℂ J 0 (·+·) (·*·)

private theorem dot_append (v : J → ℂ) (a b : Edges ℂ J) :
    contract v (a ++ b) = contract v a + contract v b := by
  induction a with
  | nil => simp [dot]
  | cons e a ih => obtain ⟨w,j⟩ := e; simp [dot, ih, add_assoc]

private theorem dot_scale (v : J → ℂ) (c : ℂ) (e : Edges ℂ J) :
    contract v (e.map fun (w,j) => (c*w,j)) = c * contract v e := by
  induction e with
  | nil => simp [dot]
  | cons a e ih => obtain ⟨w,j⟩ := a; simp [dot, ih, mul_add, mul_assoc]

private theorem dot_scalar_emit (P : Interpretation F) (M : Square F 1) (v : J → ℂ) (out b : Bool) (e : Edges ℂ J) :
    contract v (emit P.skip (quadrant (k := 0) M out b)
      (fun (w,j) => (P.value (M (out,()) (b,())) * w,j)) e) =
    P.value (M (out,()) (b,())) * contract v e := by
  classical
  unfold emit
  split
  next h =>
    have hz := P.sound _ h () ()
    change P.value (M (out,()) (b,())) = 0 at hz
    simp [hz, dot]
  next => exact dot_scale ..

private theorem dot_mix [Fintype T] (v : K → ℂ) (tag : J → K)
    (m : T → ℂ) (u : T → J → ℂ)
    (h : ∀ j, v (tag j) = ∑ y, m y * u y j) (e : Edges ℂ J) :
    contract v (e.map fun (w,j) => (w,tag j)) = ∑ y, m y * contract (u y) e := by
  induction e with
  | nil => simp [dot]
  | cons a e ih =>
    obtain ⟨w,j⟩ := a
    simp only [List.map_cons, dot, h, ih, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring

private theorem dot_block_emit (P : Interpretation F) (B : Square F k) (x : Word k) (v : K → ℂ) (tag : J → K)
    (u : Word k → J → ℂ)
    (h : ∀ j, v (tag j) = ∑ y, P.value (B x y) * u y j) (es : Edges ℂ J) :
    contract v (emit P.skip B (fun (w,j) => (w,tag j)) es) =
      ∑ y, P.value (B x y) * contract (u y) es := by
  classical
  unfold emit
  split
  next hz => simp [P.sound _ hz, dot]
  next => exact dot_mix _ _ _ _ h es

private theorem sum_word_succ (f : Word (k+1) → ℂ) :
    ∑ y, f y = (∑ y : Word k, f (false,y)) + ∑ y : Word k, f (true,y) := by
  change ∑ y : Bool × Word k, f y = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- The structural rewrite at a boundary equals a dense matrix-vector product
for every suffix and every source row, including empty and repeated edges. -/
theorem transformBy_correct (P : Interpretation F) (s k : Nat) {I R : Type}
    (root : R → I) (M : R → Square F (k+1))
    (d : DAG ℂ (s+(k+1)) I) (r : R) (x : Word (k+1)) (z : Word s) :
    (transformBy P.skip (fun c w => P.value c * w) s k root M d).eval (x.join z) r =
      (((M r).map P.value).mulVec fun y => d.eval (y.join z) (root r)) x := by
  induction k generalizing I R with
  | zero =>
    cases d with
    | layer row d =>
      obtain ⟨out,⟨⟩⟩ := x
      simp only [transformBy, Word.join, DAG.eval, DAG.evalWith, dot_append, dot_scalar_emit,
        Matrix.mulVec, dotProduct]
      rw [sum_word_succ]
      simp
  | succ k ih =>
    cases d with
    | layer row d =>
      obtain ⟨out,x⟩ := x
      simp only [transformBy, Word.join, DAG.eval, DAG.evalWith, dot_append,
        Matrix.mulVec, dotProduct]
      rw [sum_word_succ]
      congr 1
      all_goals
        apply dot_block_emit P (quadrant _ _ _) x _ _ (fun y => d.eval (y.join z))
        intro j
        apply ih

abbrev transformRows := @transformBy ℂ ℂ exactEntries.skip (·*·)

theorem transformRows_correct (s k : Nat) {I R : Type} (root : R → I) (M : R → Gate (k+1))
    (d : DAG ℂ (s+(k+1)) I) (r : R) (x : Word (k+1)) (z : Word s) :
    (transformRows s k root M d).eval (x.join z) r =
      ((M r).mulVec fun y => d.eval (y.join z) (root r)) x :=
  transformBy_correct exactEntries s k root M d r x z

/-- The matrix of a gate with identity on its prefix and suffix. The two
Kronecker deltas make the qubit ordering explicit. -/
def embedded (p s : Nat) (M : Gate k) : Gate ((s+k)+p) := by
  classical
  exact fun x y =>
    let (a,u) := Word.split p x
    let (b,v) := Word.split p y
    let (i,z) := Word.split k u
    let (j,t) := Word.split k v
    if a = b then (if z = t then M i j else 0) else 0

private theorem sum_join (f : Word (s+p) → ℂ) :
    ∑ x, f x = ∑ a : Word p, ∑ z : Word s, f (a.join z) := by
  let e : Word p × Word s ≃ Word (s+p) :=
    ⟨fun (a,z) => a.join z, Word.split p, fun ⟨_,_⟩ => Word.split_join .., Word.join_split⟩
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem embedded_mulVec (M : Gate k) (v : Word ((s+k)+p) → ℂ)
    (a : Word p) (x : Word k) (z : Word s) :
    ((embedded p s M).mulVec v) (a.join (x.join z)) =
      (M.mulVec fun y => v (a.join (y.join z))) x := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_join (p := p)]
  simp only [embedded, Word.split_join, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_join (p := k)]
  simp

/-- Any correct local rule can be applied simultaneously below arbitrary additive
parents. Linearity interchanges the finite matrix sum with each parent edge sum. -/
theorem atDepth_correct (M : Gate k) (f : {J : Type} → DAG ℂ (s+k) J → DAG ℂ (s+k) J)
    (hf : ∀ {J} (d : DAG ℂ (s+k) J) i (x : Word k) (z : Word s),
      (f d).eval (x.join z) i = (M.mulVec fun y => d.eval (y.join z) i) x)
    (d : DAG ℂ ((s+k)+p) I) (i : I) :
    (fun w => (atDepth f p d).eval w i) = (embedded p s M).mulVec (fun w => d.eval w i) := by
  have slice (q : Nat) {J : Type} (g : DAG ℂ ((s+k)+q) J) (j : J)
      (a : Word q) (x : Word k) (z : Word s) :
      (atDepth f q g).eval (a.join (x.join z)) j =
        (M.mulVec fun y => g.eval (a.join (y.join z)) j) x := by
    induction q generalizing J with
    | zero => exact hf g j x z
    | succ q ih =>
      cases g with
      | layer row g =>
        obtain ⟨b,a⟩ := a
        simp only [atDepth, Word.join, DAG.eval, DAG.evalWith, Matrix.mulVec, dotProduct]
        simpa using dot_mix
          ((atDepth f q g).eval (a.join (x.join z))) id (M x)
          (fun y => g.eval (a.join (y.join z))) (fun t => ih g t a) (row j b)
  funext w
  obtain ⟨a,u, rfl⟩ : ∃ a u, w = Word.join (p := p) a u :=
    ⟨_, _, (Word.join_split w).symm⟩
  obtain ⟨x,z, rfl⟩ : ∃ x z, u = Word.join (p := k) x z :=
    ⟨_, _, (Word.join_split u).symm⟩
  rw [embedded_mulVec]
  exact slice ..

/-- Native specialized X swaps the two entire edge lists. -/
def flip : DAG ℂ (s+1) I → DAG ℂ (s+1) I
  | .layer row d => .layer (fun i b => row i (!b)) d

def pauliX : Gate 1 := fun (b,_) (c,_) => if b = c then 0 else 1

theorem flip_correct (d : DAG ℂ (s+1) I) (i : I) (x : Word 1) (z : Word s) :
    (flip d).eval (x.join z) i = (pauliX.mulVec fun y => d.eval (y.join z) i) x := by
  cases d with
  | layer row d =>
    obtain ⟨b,⟨⟩⟩ := x
    cases b <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, pauliX, flip, Word.join, DAG.evalWith]

/-- Native phase multiplies only right-hand edge weights. -/
def phase (c : ℂ) : DAG ℂ (s+1) I → DAG ℂ (s+1) I
  | .layer row d => .layer (fun i b => if b then (row i true).map
      (fun (w,j) => (c*w,j)) else row i false) d

def phaseMatrix (c : ℂ) : Gate 1 :=
  fun (b,_) (a,_) => if b = a then (if b then c else 1) else 0

theorem phase_correct (c : ℂ) (d : DAG ℂ (s+1) I) (i : I) (x : Word 1) (z : Word s) :
    (phase c d).eval (x.join z) i =
      ((phaseMatrix c).mulVec fun y => d.eval (y.join z) i) x := by
  cases d with
  | layer row d =>
    obtain ⟨b,⟨⟩⟩ := x
    cases b <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, phaseMatrix, phase, Word.join,
      DAG.evalWith, dot_scale]

/-- A global phase on a nonterminal root scales every outgoing edge once. -/
def globalPhase (c : ℂ) : DAG ℂ (s+1) I → DAG ℂ (s+1) I
  | .layer row d => .layer (fun i b => (row i b).map (fun (w,j) => (c*w,j))) d

open Classical in
def scalarMatrix (c : ℂ) : Gate n := c • (1 : Gate n)

theorem globalPhase_correct (c : ℂ) (d : DAG ℂ (s+1) I) (i : I) :
    (fun w => (globalPhase c d).eval w i) = (scalarMatrix c).mulVec (fun w => d.eval w i) := by
  classical
  cases d with
  | layer row d =>
    funext ⟨b,x⟩
    simp [globalPhase, DAG.evalWith, scalarMatrix, dot_scale, Matrix.smul_mulVec]

inductive Instruction : Nat → Type
  | block (p k s : Nat) (M : Gate (k+1)) : Instruction ((s+(k+1))+p)
  | global (s : Nat) (c : ℂ) : Instruction (s+1)
  | x (p s : Nat) : Instruction ((s+1)+p)
  | diagonal (p s : Nat) (c : ℂ) : Instruction ((s+1)+p)

def Instruction.rewrite : Instruction n → DAG ℂ n I → DAG ℂ n I
  | .block p k s M => atDepth (transformRows s k id (fun _ => M)) p
  | .global _ c => globalPhase c
  | .x p _ => atDepth flip p
  | .diagonal p _ c => atDepth (phase c) p

def Instruction.matrix : Instruction n → Gate n
  | .block p _ s M => embedded p s M
  | .global _ c => scalarMatrix c
  | .x p s => embedded p s pauliX
  | .diagonal p s c => embedded p s (phaseMatrix c)

theorem Instruction.correct (g : Instruction n) (d : DAG ℂ n I) (i : I) :
    (fun w => (g.rewrite d).eval w i) = g.matrix.mulVec (fun w => d.eval w i) := by
  cases g with
  | block p k s M =>
    exact atDepth_correct M _ (fun d j => transformRows_correct s k id (fun _ => M) d j) d i
  | global _ c => exact globalPhase_correct c d i
  | x => exact atDepth_correct _ _ flip_correct d i
  | diagonal _ _ c => exact atDepth_correct _ _ (phase_correct c) d i

/-- Gates are listed in execution order. The last matrix acts on the left. -/
def circuitMatrix : List (Instruction n) → Gate n := by
  classical exact List.foldr (fun g acc => acc * g.matrix) 1

theorem circuit_correct (gs : List (Instruction n)) (d : DAG ℂ n I) (i : I) :
    (fun w => (gs.foldl (fun graph g => g.rewrite graph) d).eval w i) =
      (circuitMatrix gs).mulVec (fun w => d.eval w i) := by
  classical
  induction gs generalizing d with
  | nil => simp [circuitMatrix]
  | cons g gs ih =>
    rw [List.foldl_cons, ih, g.correct, Matrix.mulVec_mulVec]
    rfl

end
end Aaqdd.Graph
