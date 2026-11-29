module
public import Aaqdd.GraphReduction

/-! A total version of the non-additive chaining and zip construction in
doc/Reduction/aqdd.tex. Missing children carry zero on that branch. -/
@[expose] public section
namespace Aaqdd.Graph

/-- One node per layer, with a shared suffix on its two outgoing sides. -/
inductive Chain : Nat → Type
  | leaf : Chain 0
  | step (weight : Bool → Box) (tail : Chain n) : Chain (n+1)

def Chain.graph : Chain n → DAG Box n Unit
  | .leaf => .leaf
  | .step weight tail => .layer (fun _ b => [(weight b,())]) tail.graph

def Chain.zip : Chain n → Chain n → Chain n
  | .leaf, .leaf => .leaf
  | .step a u, .step b v => .step (fun q => (a q).hull (b q)) (u.zip v)

@[simp] theorem Chain.zip_self (a : Chain n) : a.zip a = a := by
  induction a with
  | leaf => rfl
  | step w u ih =>
    have idem (b : Box) : b.hull b = b := by
      apply Subtype.ext
      simp [Box.hull, Rect.hull, Span.hull]
    simp [zip, ih, idem]

theorem Chain.zip_sound (a b : Chain n) (x : Word n) :
    a.graph.box x () ≤ (a.zip b).graph.box x () ∧ b.graph.box x () ≤ (a.zip b).graph.box x () := by
  induction a with
  | leaf => cases b; exact ⟨Box.refl _, Box.refl _⟩
  | step w u ih =>
    cases b with
    | step w' v =>
      obtain ⟨q,x⟩ := x
      simp only [graph, zip, DAG.box, DAG.evalWith, dot, Box.add_zero]
      exact ⟨Box.mul_mono (Box.le_hull_left ..) (ih v x).1,
        Box.mul_mono (Box.le_hull_right ..) (ih v x).2⟩

def Chain.ones : (n : Nat) → Chain n
  | 0 => .leaf
  | n+1 => .step (fun _ => Box.one) (ones n)

def combineChildren : Option (Chain n) → Option (Chain n) → Chain n
  | some u, some v => u.zip v
  | some u, none => u
  | none, some v => v
  | none, none => .ones n

private theorem combine_sound (child : Bool → Option (Chain n)) (q : Bool)
    (h : child q = some c) (x : Word n) :
    c.graph.box x () ≤ (combineChildren (child false) (child true)).graph.box x () := by
  cases q with
  | false =>
    rw [h]
    cases child true with
    | none => exact Box.refl _
    | some v => exact (Chain.zip_sound c v x).1
  | true =>
    rw [h]
    cases child false with
    | none => exact Box.refl _
    | some u => exact (Chain.zip_sound u c x).2

def DAG.Unary : DAG A n I → Prop
  | .leaf => True
  | .layer row d => (∀ i b, (row i b).length ≤ 1) ∧ d.Unary

/-- Chain the two children recursively and zip their shared suffixes. -/
def DAG.chain : (d : DAG Box n I) → d.Unary → I → Chain n
  | .leaf, _, _ => .leaf
  | .layer row d, h, i =>
    let next := fun q => ((row i q).head?).map fun e => d.chain h.2 e.2
    .step (fun q => ((row i q).head?.map Prod.fst).getD Box.zero)
      (combineChildren (next false) (next true))

theorem DAG.chain_sound (d : DAG Box n I) (h : d.Unary) (x : Word n) (i : I) :
    d.box x i ≤ (d.chain h i).graph.box x () := by
  induction d with
  | leaf => exact Box.refl _
  | layer row d ih =>
    obtain ⟨q,x⟩ := x
    let next := fun b => (row i b).head?.map fun e => d.chain h.2 e.2
    change total _ (row i q) ≤ total _ [(_,())]
    simp only [dot, Box.add_zero]
    cases he : row i q with
    | nil => simp [dot, Box.refl]
    | cons e es =>
      obtain ⟨w,j⟩ := e
      have hu := h.1 i q
      simp [he] at hu
      subst es
      have hn : next q = some (d.chain h.2 j) := by simp [next, he]
      simpa [he, dot] using Box.mul_mono (Box.refl w)
        (Box.trans (ih h.2 x j) (combine_sound next q hn x))

end Aaqdd.Graph
