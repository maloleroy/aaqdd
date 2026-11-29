module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-! Semantics of a layered additive decision diagram. Node identifiers name rows
of a layer. Repeated edges and references to shared children are significant. -/
@[expose] public section
namespace Aaqdd.Graph

/-- Most significant qubit first, as in the native graph's left/right traversal. -/
@[reducible] def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

instance wordFinite (n) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact @instFintypeProd _ _ inferInstance ih

def Word.join : {p s : Nat} → Word p → Word s → Word (s+p)
  | 0, _, _, y => y
  | p+1, _, (b,x), y => (b, join (p := p) x y)

def Word.split : (p : Nat) → {s : Nat} → Word (s+p) → Word p × Word s
  | 0, _, x => ((), x)
  | p+1, _, (b,x) => let (u,v) := split p x; ((b,u),v)

@[simp] theorem Word.split_join (x : Word p) (y : Word s) :
    split p (join x y) = (x,y) := by
  induction p with
  | zero => cases x; rfl
  | succ p ih => obtain ⟨b,x⟩ := x; simp [join, split, ih]

@[simp] theorem Word.join_split (x : Word (s+p)) :
    join (split p x).1 (split p x).2 = x := by
  induction p with
  | zero => rfl
  | succ p ih => obtain ⟨b,x⟩ := x; simp [join, split, ih]

abbrev Edges (A J : Type) := List (A × J)
abbrev Rows (A I J : Type) := I → Bool → Edges A J

inductive DAG (A : Type) : Nat → Type → Type 1
  | leaf : DAG A 0 I
  | layer (rows : Rows A I J) (children : DAG A n J) : DAG A (n+1) I

/-- Row contraction with the arithmetic of the chosen amplitude domain. -/
def dot (zero : A) (add mul : A → A → A) (v : J → A) : Edges A J → A
  | [] => zero
  | (w,j)::es => add (mul w (v j)) (dot zero add mul v es)

def DAG.evalWith (zero one : A) (add mul : A → A → A) :
    DAG A n I → Word n → I → A
  | .leaf, _, _ => one
  | .layer row d, (b,x), i => dot zero add mul (d.evalWith zero one add mul x) (row i b)

noncomputable abbrev DAG.eval (d : DAG ℂ n I) := d.evalWith 0 1 (·+·) (·*·)

/-- Apply a row rewrite to all nodes at depth p. Identifiers above and at the
interface stay valid, even when many parents point to the same rewritten row. -/
def atDepth (f : {J : Type} → DAG A h J → DAG A h J) :
    (p : Nat) → DAG A (h+p) I → DAG A (h+p) I
  | 0, d => f d
  | p+1, .layer row d => .layer row (atDepth f p d)

end Aaqdd.Graph
