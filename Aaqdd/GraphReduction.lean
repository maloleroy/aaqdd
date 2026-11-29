module
public import Aaqdd.Graph
public import Aaqdd.BoxOrder

/-! Exact pruning and widening on the same additive graphs as the gate rules.
The order here compares the actual evaluated Cartesian rectangles at every word. -/
@[expose] public section
namespace Aaqdd.Graph

abbrev DAG.box (d : DAG Box n I) := d.evalWith Box.zero Box.one Box.add Box.mul

abbrev total {J} := @dot Box J Box.zero Box.add Box.mul

private theorem total_map (es : Edges Box J) (f : J → K) (u : K → Box) :
    total u (es.map fun (w,j) => (w,f j)) = total (fun j => u (f j)) es := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨_,_⟩ := e; simp [dot, ih]

private theorem total_mono (es : Edges Box J) {u v : J → Box} (h : ∀ j, u j ≤ v j) :
    total u es ≤ total v es := by
  induction es with
  | nil => exact Box.refl _
  | cons e es ih => exact Box.add_mono (Box.mul_mono (Box.refl _) (h e.2)) ih

private theorem total_perm (v : J → Box) {a b : Edges Box J} (h : a.Perm b) :
    total v a = total v b := by
  induction h with
  | nil => rfl
  | cons e _ ih => obtain ⟨w,j⟩ := e; simp [dot, ih]
  | swap a b es =>
    obtain ⟨u,i⟩ := a
    obtain ⟨w,j⟩ := b
    simp only [dot, ← Box.add_assoc]
    rw [Box.add_comm (w.mul (v j)) (u.mul (v i))]
  | trans _ _ ab bc => exact ab.trans bc

/-- Prefix above the parents whose pointers will be redirected. -/
inductive Prefix (A : Type) : Nat → Type → Type → Type 1
  | hole : Prefix A 0 I I
  | layer (row : Rows A I J) (rest : Prefix A p J K) : Prefix A (p+1) I K

def Prefix.plug : Prefix A p I J → DAG A n J → DAG A (n+p) I
  | .hole, d => d
  | .layer row rest, d => .layer row (rest.plug d)

theorem Prefix.monotone (ctx : Prefix Box p I J) (a b : DAG Box n J)
    (h : ∀ x j, a.box x j ≤ b.box x j) (w : Word (n+p)) (i : I) :
    (ctx.plug a).box w i ≤ (ctx.plug b).box w i := by
  induction ctx with
  | hole => exact h w i
  | layer row rest ih => exact total_mono _ (fun j => ih a b h w.2 j)

/-- Redirect each edge individually. Opposite incoming coefficients must retain
their two contributions even if both pointers now designate the same node. -/
def redirect (row : Rows A I J) (f : J → K) (replacement : DAG A n K) : DAG A (n+1) I :=
  .layer (fun i b => (row i b).map (fun (w,j) => (w,f j))) replacement

/-- The merging theorem of doc/Reduction/foundation.tex, including all ancestors. -/
theorem redirect_sound (ctx : Prefix Box p R I) (row : Rows Box I J)
    (old : DAG Box n J) (new : DAG Box n K) (f : J → K)
    (h : ∀ x j, old.box x j ≤ new.box x (f j)) (w : Word ((n+1)+p)) (r : R) :
    (ctx.plug (.layer row old)).box w r ≤ (ctx.plug (redirect row f new)).box w r := by
  apply ctx.monotone
  intro ⟨b,x⟩ i
  change total _ _ ≤ total _ _
  rw [total_map]
  exact total_mono _ (h x)

/-- Global enclosure from the notes, computed once per row of a layer. -/
def DAG.radiusBox : DAG Box n I → I → Box
  | .leaf, _ => Box.one
  | .layer row d, i =>
    (total d.radiusBox (row i false)).hull (total d.radiusBox (row i true))

theorem DAG.radiusBox_sound (d : DAG Box n I) (x : Word n) (i : I) :
    d.box x i ≤ d.radiusBox i := by
  induction d with
  | leaf => exact Box.refl _
  | layer row d ih =>
    obtain ⟨b,x⟩ := x
    cases b
    · exact Box.trans (total_mono _ (ih x)) (Box.le_hull_left ..)
    · exact Box.trans (total_mono _ (ih x)) (Box.le_hull_right ..)

def ones : (n : Nat) → DAG Box n Unit
  | 0 => .leaf
  | n+1 => .layer (fun _ _ => [(Box.one,())]) (ones n)

@[simp] theorem ones_box (x : Word n) : (ones n).box x () = Box.one := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [ones, DAG.evalWith, dot, ih]

/-- Shared all-ones suffix and one interval on each branch, as in force_merge. -/
noncomputable def uniform (n : Nat) (b : Box) : DAG Box (n+1) Unit := by
  classical exact .layer (fun _ _ => if b = Box.zero then [] else [(b,())]) (ones n)

@[simp] theorem uniform_box (b : Box) (x : Word (n+1)) : (uniform n b).box x () = b := by
  classical
  obtain ⟨q,x⟩ := x
  change total _ (if b = Box.zero then [] else _) = _
  split
  next h => exact h.symm
  next => simp [dot, ones_box]

/-- Put two row tables at the same height into a common namespace. -/
def parallel : DAG A n I → DAG A n J → DAG A n (I ⊕ J)
  | .leaf, .leaf => .leaf
  | .layer l d, .layer r e => .layer (fun i b => match i with
    | .inl a => (l a b).map fun (w,j) => (w,.inl j)
    | .inr a => (r a b).map fun (w,j) => (w,.inr j)) (parallel d e)

theorem parallel_box (d : DAG Box n I) (e : DAG Box n J) (x : Word n) (i : I ⊕ J) :
    (parallel d e).box x i = i.elim (d.box x) (e.box x) := by
  induction d generalizing J with
  | leaf => cases e; cases i <;> rfl
  | layer row d ih =>
    cases e with
    | layer row' e =>
      obtain ⟨b,x⟩ := x
      cases i <;> simp [parallel, DAG.evalWith, total_map, ih e x]

def mergeIndex [DecidableEq J] (a b j : J) : J ⊕ Unit :=
  if j = a ∨ j = b then .inr () else .inl j

/-- Merge two selected positive-height rows into one fresh node and keep the
remaining rows. The theorem is independent of the heuristic choosing the pair. -/
theorem forceMerge_sound [DecidableEq J] (ctx : Prefix Box p R I) (row : Rows Box I J)
    (d : DAG Box (n+1) J) (a b : J) (w : Word ((n+2)+p)) (r : R) :
    (ctx.plug (.layer row d)).box w r ≤
      (ctx.plug (redirect row (mergeIndex a b)
        (parallel d (uniform n ((d.radiusBox a).hull (d.radiusBox b)))))).box w r := by
  apply redirect_sound
  intro x j
  rw [parallel_box]
  unfold mergeIndex
  split
  next h =>
    simp only [Sum.elim_inr, uniform_box]
    rcases h with rfl | rfl
    · exact Box.trans (d.radiusBox_sound ..) (Box.le_hull_left ..)
    · exact Box.trans (d.radiusBox_sound ..) (Box.le_hull_right ..)
  next => exact Box.refl _

/-- An empty internal row represents zero. A terminal row represents one. -/
def DAG.dead : DAG A n I → I → Bool
  | .leaf, _ => false
  | .layer row _, i => (row i false).isEmpty && (row i true).isEmpty

private theorem dead_box (d : DAG Box n I) (i : I) (h : d.dead i = true) (x : Word n) :
    d.box x i = Box.zero := by
  cases d with
  | leaf => contradiction
  | layer row d =>
    simp [DAG.dead] at h
    obtain ⟨b,x⟩ := x
    cases b <;> simp [DAG.evalWith, h, dot]

/-- Bottom-up dead-branch deletion. Pruning a child can make another row empty. -/
def DAG.prune : DAG A n I → DAG A n I
  | .leaf => .leaf
  | .layer row d =>
    let e := d.prune
    .layer (fun i b => (row i b).filter fun edge => !e.dead edge.2) e

private theorem total_prune (d : DAG Box n J) (x : Word n) (es : Edges Box J) :
    total (d.box x) (es.filter fun e => !d.dead e.2) = total (d.box x) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨w,j⟩ := e
    cases h : d.dead j
    · simp [h, dot, ih]
    · simp [h, dot, ih, dead_box d j h]

theorem DAG.prune_exact (d : DAG Box n I) (x : Word n) (i : I) :
    d.prune.box x i = d.box x i := by
  induction d with
  | leaf => rfl
  | layer row d ih =>
    obtain ⟨b,x⟩ := x
    change total _ _ = total _ _
    rw [total_prune, show d.prune.box x = d.box x from funext (ih x)]

/-- An alignment matches individual occurrences of an edge to the same child.
A repeated child identifier may occupy several slots. -/
inductive Slot (J : Type)
  | both (a b : Box) (child : J)
  | left (a : Box) (child : J)
  | right (b : Box) (child : J)

def Slot.operand (right : Bool) : Slot J → Option (Box × J)
  | .both a b j => some (if right then b else a,j)
  | .left a j => if right then none else some (a,j)
  | .right b j => if right then some (b,j) else none

def Slot.joined : Slot J → Box × J
  | .both a b j => (a.hull b,j)
  | .left a j => (a.hull Box.zero,j)
  | .right b j => (Box.zero.hull b,j)

theorem aligned_join_sound (slots : List (Slot J)) (right : Bool) (v : J → Box) :
    total v (slots.filterMap (Slot.operand right)) ≤ total v (slots.map Slot.joined) := by
  induction slots with
  | nil => exact Box.refl _
  | cons slot slots ih =>
    cases slot with
    | both a b j =>
      cases right
      · exact Box.add_mono (Box.mul_mono (Box.le_hull_left a b) (Box.refl (v j))) ih
      · exact Box.add_mono (Box.mul_mono (Box.le_hull_right a b) (Box.refl (v j))) ih
    | left a j =>
      cases right
      · exact Box.add_mono (Box.mul_mono (Box.le_hull_left a _) (Box.refl (v j))) ih
      · simp only [List.filterMap_cons, Slot.operand, List.map_cons, Slot.joined, dot, ite_true]
        simpa using Box.add_mono (Box.mul_mono (Box.le_hull_right a Box.zero) (Box.refl (v j))) ih
    | right b j =>
      cases right
      · simp only [List.filterMap_cons, Slot.operand, List.map_cons, Slot.joined, dot, Bool.false_eq_true, ite_false]
        simpa using Box.add_mono (Box.mul_mono (Box.le_hull_left Box.zero b) (Box.refl (v j))) ih
      · exact Box.add_mono (Box.mul_mono (Box.le_hull_right _ b) (Box.refl (v j))) ih

/-- Coefficient-wise force merge from doc/Reduction/aaqdd.tex. Supplying an
alignment on each side states exactly which edge occurrences are paired. -/
theorem alignedMerge_sound [DecidableEq J] (ctx : Prefix Box p R I) (parents : Rows Box I J)
    (row : Rows Box J K) (d : DAG Box n K) (a b : J) (slots : Bool → List (Slot K))
    (ha : ∀ q, (row a q).Perm ((slots q).filterMap (Slot.operand false)))
    (hb : ∀ q, (row b q).Perm ((slots q).filterMap (Slot.operand true)))
    (w : Word ((n+2)+p)) (r : R) :
    (ctx.plug (.layer parents (.layer row d))).box w r ≤
      (ctx.plug (redirect parents (mergeIndex a b)
        (.layer (fun j q => j.elim (fun i => row i q) (fun _ => (slots q).map Slot.joined)) d))).box w r := by
  apply redirect_sound
  intro ⟨q,x⟩ j
  unfold mergeIndex
  split
  next h =>
    change total _ (row j q) ≤ total _ _
    rcases h with rfl | rfl
    · rw [total_perm _ (ha q)]; apply aligned_join_sound
    · rw [total_perm _ (hb q)]; apply aligned_join_sound
  next => exact Box.refl _

end Aaqdd.Graph
