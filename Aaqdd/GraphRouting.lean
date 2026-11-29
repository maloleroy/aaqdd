module
public import Aaqdd.GraphGates

/-! Semantic correctness of routing a gate through an adjacent-SWAP ladder.
All permutations below act on basis words, including the order of gate operands. -/
@[expose] public section
namespace Aaqdd.Graph
noncomputable section

def swapPair : Word 2 → Word 2
  | (a,b,()) => (b,a,())

def swapMatrix : Gate 2 := fun x y => if swapPair x = y then 1 else 0

theorem swapMatrix_mulVec (v : Word 2 → ℂ) (x : Word 2) :
    swapMatrix.mulVec v x = v (swapPair x) := by
  simp [Matrix.mulVec, dotProduct, swapMatrix, ite_mul]

inductive Exchange : Nat → Type
  | adjacent (p s : Nat) : Exchange ((s+2)+p)

def Exchange.gate : Exchange n → Instruction n
  | .adjacent p s => .block p 1 s swapMatrix

def Exchange.word : Exchange n → Word n → Word n
  | .adjacent p _, w =>
    let (a,u) := Word.split p w
    let (x,z) := Word.split 2 u
    a.join ((swapPair x).join z)

private theorem swapPair_twice (x : Word 2) : swapPair (swapPair x) = x := by
  obtain ⟨a,b,⟨⟩⟩ := x; rfl

theorem Exchange.word_twice (e : Exchange n) (w : Word n) : e.word (e.word w) = w := by
  cases e with
  | adjacent p s => simp [word, swapPair_twice, Word.join_split]

def Exchange.perm (e : Exchange n) : Word n ≃ Word n :=
  ⟨e.word, e.word, e.word_twice, e.word_twice⟩

theorem Exchange.correct (e : Exchange n) (d : DAG ℂ n I) (i : I) (w : Word n) :
    (e.gate.rewrite d).eval w i = d.eval (e.word w) i := by
  rw [congrFun (Instruction.correct e.gate d i) w]
  cases e with
  | adjacent p s =>
    obtain ⟨a,u, rfl⟩ : ∃ a u, w = Word.join (p := p) a u := ⟨_, _, (Word.join_split w).symm⟩
    obtain ⟨x,z, rfl⟩ : ∃ x z, u = Word.join (p := 2) x z := ⟨_, _, (Word.join_split u).symm⟩
    simp [gate, Instruction.matrix, embedded_mulVec, word]
    exact swapMatrix_mulVec _ _

/-- Output coordinates look up input coordinates through these permutations. -/
def routePerm : List (Exchange n) → Word n ≃ Word n
  | [] => Equiv.refl _
  | e::es => (routePerm es).trans e.perm

def route (es : List (Exchange n)) (d : DAG ℂ n I) : DAG ℂ n I :=
  es.foldl (fun g e => e.gate.rewrite g) d

theorem route_correct (es : List (Exchange n)) (d : DAG ℂ n I) (w : Word n) (i : I) :
    (route es d).eval w i = d.eval (routePerm es w) i := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (e.correct ..)

private theorem routePerm_append (a b : List (Exchange n)) :
    routePerm (a ++ b) = (routePerm b).trans (routePerm a) := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [routePerm, ih, Equiv.trans_assoc]

theorem reverse_route (es : List (Exchange n)) : routePerm es.reverse = (routePerm es).symm := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [routePerm, routePerm_append, ih]; rfl

/-- Reordering the operands permutes both the row and the column of their gate
matrix. The same identity transports a local matrix back to the original wires. -/
theorem permuted_mulVec (e : Word n ≃ Word n) (M : Gate n) (v : Word n → ℂ) (w : Word n) :
    (M.submatrix e e).mulVec v w = M.mulVec (fun y => v (e.symm y)) (e w) := by
  simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using
    e.sum_comp (fun y => M (e w) y * v (e.symm y))

theorem routed_gate_correct (es : List (Exchange n)) (g : Instruction n) (d : DAG ℂ n I)
    (w : Word n) (i : I) :
    (route es.reverse (g.rewrite (route es d))).eval w i =
      (g.matrix.submatrix (routePerm es).symm (routePerm es).symm).mulVec (fun x => d.eval x i) w := by
  rw [route_correct, reverse_route, congrFun (g.correct _ _) _, permuted_mulVec]
  simp [route_correct]

end
end Aaqdd.Graph
