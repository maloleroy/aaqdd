module
public import Aaqdd.GraphReduction

/-! A total version of the non-additive chaining and zip construction in
doc/Reduction/aqdd.tex. Missing children carry zero on that branch. -/
@[expose] public section
namespace Aaqdd.Graph
variable {D : Type} [AmplitudeDomain D]

/-- One node per layer, with a shared suffix on its two outgoing sides. -/
inductive Chain (D : Type) : Nat → Type
  | leaf : Chain D 0
  | step (weight : Bool → D) (tail : Chain D n) : Chain D (n+1)

def Chain.graph : Chain D n → DAG D n Unit
  | .leaf => .leaf
  | .step weight tail => .layer (fun _ b => [(weight b,())]) tail.graph

def Chain.zip : Chain D n → Chain D n → Chain D n
  | .leaf, .leaf => .leaf
  | .step a u, .step b v => .step (fun q => AmplitudeDomain.hull (a q) (b q)) (u.zip v)

@[simp] theorem Chain.zip_self (a : Chain D n) : a.zip a = a := by
  induction a with
  | leaf => rfl
  | step w u ih =>
    simp [zip, ih]

theorem Chain.zip_sound (a b : Chain D n) (x : Word n) :
    a.graph.box x () ≤ (a.zip b).graph.box x () ∧ b.graph.box x () ≤ (a.zip b).graph.box x () := by
  induction a with
  | leaf => cases b; exact ⟨AmplitudeDomain.refl _, AmplitudeDomain.refl _⟩
  | step w u ih =>
    cases b with
    | step w' v =>
      obtain ⟨q,x⟩ := x
      simp only [graph, zip, DAG.box, DAG.evalWith, dot, AmplitudeDomain.add_zero]
      exact ⟨AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_left ..) (ih v x).1,
        AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_right ..) (ih v x).2⟩

def Chain.ones : (n : Nat) → Chain D n
  | 0 => .leaf
  | n+1 => .step (fun _ => AmplitudeDomain.one) (ones n)

def combineChildren : Option (Chain D n) → Option (Chain D n) → Chain D n
  | some u, some v => u.zip v
  | some u, none => u
  | none, some v => v
  | none, none => .ones n

private theorem combine_sound (child : Bool → Option (Chain D n)) (q : Bool)
    (h : child q = some c) (x : Word n) :
    c.graph.box x () ≤ (combineChildren (child false) (child true)).graph.box x () := by
  cases q with
  | false =>
    rw [h]
    cases child true with
    | none => exact AmplitudeDomain.refl _
    | some v => exact (Chain.zip_sound c v x).1
  | true =>
    rw [h]
    cases child false with
    | none => exact AmplitudeDomain.refl _
    | some u => exact (Chain.zip_sound u c x).2

def DAG.Unary : DAG A n I → Prop
  | .leaf => True
  | .layer row d => (∀ i b, (row i b).length ≤ 1) ∧ d.Unary

/-- Chain the two children recursively and zip their shared suffixes. -/
def DAG.chain : (d : DAG D n I) → d.Unary → I → Chain D n
  | .leaf, _, _ => .leaf
  | .layer row d, h, i =>
    let next := fun q => ((row i q).head?).map fun e => d.chain h.2 e.2
    .step (fun q => ((row i q).head?.map Prod.fst).getD AmplitudeDomain.zero)
      (combineChildren (next false) (next true))

theorem DAG.chain_sound (d : DAG D n I) (h : d.Unary) (x : Word n) (i : I) :
    d.box x i ≤ (d.chain h i).graph.box x () := by
  induction d with
  | leaf => exact AmplitudeDomain.refl _
  | layer row d ih =>
    obtain ⟨q,x⟩ := x
    let next := fun b => (row i b).head?.map fun e => d.chain h.2 e.2
    change total _ (row i q) ≤ total _ [(_,())]
    simp only [dot, AmplitudeDomain.add_zero]
    cases he : row i q with
    | nil => simp [dot, AmplitudeDomain.refl]
    | cons e es =>
      obtain ⟨w,j⟩ := e
      have hu := h.1 i q
      simp [he] at hu
      subst es
      have hn : next q = some (d.chain h.2 j) := by simp [next, he]
      simpa [he, dot] using AmplitudeDomain.mul_mono (AmplitudeDomain.refl w)
        (AmplitudeDomain.trans (ih h.2 x j) (combine_sound next q hn x))

end Aaqdd.Graph
