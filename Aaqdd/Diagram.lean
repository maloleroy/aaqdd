module
public import Aaqdd.Rectangle
public import Aaqdd.Kernel

/-! A layered AAQDD with checked child indices and arbitrary additive edge lists.
A cut stores separate rectangles for the two branches of each surviving node. -/
@[expose] public section
namespace Aaqdd
namespace Diagram

abbrev Edges k := List (Rect × Fin k)
abbrev Row k := Edges k × Edges k

inductive DAG : Nat → Nat → Type
  | leaf : DAG 0 1
  | layer (rows : Vector (Row k) w) (children : DAG n k) : DAG (n+1) w
  | cut (rows : Vector (Rect × Rect) w) : DAG (n+1) w

def side (p : α × α) (b : Bool) := if b then p.2 else p.1

/-- Independent choices at repeated edges give componentwise collecting semantics. -/
inductive SumAt {k} (child : Fin k → ℂ → Prop) : Edges k → ℂ → Prop
  | nil : SumAt child [] 0
  | cons {a i z v es tail} : a.Holds z → child i v → SumAt child es tail →
      SumAt child ((a,i)::es) (z*v + tail)

def DAG.Meaning : DAG n w → Bits n → Fin w → ℂ → Prop
  | .leaf, _, _, z => z = 1
  | .cut rs, x, i, z => (side rs[i] (x 0)).Holds z
  | .layer rs d, x, i, z =>
    SumAt (d.Meaning (fun j => x j.succ)) (side rs[i] (x 0)) z

def dot (table : Vector Rect k) (es : Edges k) : Rect :=
  es.foldr (fun (a,i) tail => (a.mul table[i]).add tail) Rect.zero

def pick (mask : Option Bool) (lo hi : Unit → Rect) : Rect :=
  match mask with
  | some false => lo ()
  | some true => hi ()
  | none => (lo ()).hull (hi ())

abbrev Mask n := Fin n → Option Bool
def Matches (m : Mask n) (x : Bits n) := ∀ i, m i = none ∨ m i = some (x i)

/-- One bottom-up contraction. A wildcard joins both branches at its level. -/
def DAG.bounds : DAG n w → Mask n → Vector Rect w
  | .leaf, _ => Vector.replicate 1 Rect.one
  | .cut rs, m => rs.map fun (lo,hi) => pick (m 0) (fun _ => lo) (fun _ => hi)
  | .layer rs d, m =>
    let table := d.bounds (fun j => m j.succ)
    rs.map fun (lo,hi) => pick (m 0) (fun _ => dot table lo) (fun _ => dot table hi)

private theorem dot_sound {table : Vector Rect k} {child : Fin k → ℂ → Prop}
    (h : ∀ i v, child i v → table[i].Holds v) (hs : SumAt child es z) :
    (dot table es).Holds z := by
  induction hs with
  | nil => exact Rect.holds_zero
  | cons ha hv _ ih => exact Rect.add_holds (Rect.mul_holds ha (h _ _ hv)) ih

private theorem pick_sound {m : Option Bool} {b : Bool} {lo hi : Unit → Rect}
    (hm : m = none ∨ m = some b) (h : (side (lo (), hi ()) b).Holds z) :
    (pick m lo hi).Holds z := by
  rcases hm with rfl | rfl <;> cases b
  · exact Rect.hull_left h
  · exact Rect.hull_right h
  · exact h
  · exact h

theorem DAG.bounds_sound (d : DAG n w) (m : Mask n) (x : Bits n) (hm : Matches m x)
    (i : Fin w) (z : ℂ) (hz : d.Meaning x i z) : (d.bounds m)[i].Holds z := by
  induction d generalizing z with
  | leaf => obtain rfl := hz; simpa [bounds] using Rect.holds_one
  | cut rs => simp [bounds]; exact pick_sound (hm 0) hz
  | layer rs d ih =>
    simp [bounds]
    apply pick_sound (hm 0)
    have hd := dot_sound (fun j v hv =>
      ih _ _ (fun a => hm a.succ) j v hv) hz
    cases e : x 0 <;> simpa [side, e] using hd

/-- Preserve the prefix up to the first oversized child level. Summarize each
incoming row and side separately, retaining all contributions and their signs. -/
def DAG.reduce (budget : Nat) : DAG n w → DAG n w
  | .leaf => .leaf
  | .cut rs => .cut rs
  | .layer (k := k) rs d =>
    if k ≤ budget then .layer rs (d.reduce budget) else
      let table := d.bounds (fun _ => none)
      .cut (rs.map fun (lo,hi) => (dot table lo, dot table hi))

private theorem SumAt.mono {a b : Fin k → ℂ → Prop} (h : ∀ i z, a i z → b i z)
    (hs : SumAt a es z) : SumAt b es z := by
  induction hs with
  | nil => exact .nil
  | cons ha hv _ ih => exact .cons ha (h _ _ hv) ih

theorem DAG.reduce_sound (d : DAG n w) (budget : Nat) (x : Bits n) (i : Fin w) (z : ℂ)
    (hz : d.Meaning x i z) : (d.reduce budget).Meaning x i z := by
  induction d generalizing z with
  | leaf => exact hz
  | cut => exact hz
  | layer rs d ih =>
    simp only [reduce]
    split
    · exact SumAt.mono (fun j v hv => ih _ j v hv) hz
    · simp [Meaning]
      have hd := dot_sound (fun j v hv =>
        d.bounds_sound (fun _ => none) _ (fun _ => Or.inl rfl) j v hv) hz
      cases e : x 0 <;> simpa [side, e] using hd

def DAG.width : DAG n w → Nat
  | .leaf => 1
  | .cut _ => w
  | .layer _ d => max w d.width

theorem DAG.reduce_width (d : DAG n w) (hw : w ≤ budget) :
    (d.reduce budget).width ≤ budget := by
  induction d with
  | leaf => exact hw
  | cut => exact hw
  | layer rs d ih =>
    simp only [reduce]; split
    · exact max_le hw (ih ‹_›)
    · exact hw

end Diagram
end Aaqdd
