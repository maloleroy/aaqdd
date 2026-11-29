module
public import Aaqdd.Graph
public import Aaqdd.AmplitudeDomain

/-! Exact pruning and widening on the same additive graphs as the gate rules.
The order compares the evaluated amplitude enclosures at every word. -/
@[expose] public section
namespace Aaqdd.Graph
variable {D : Type} [AmplitudeDomain D]

abbrev DAG.box (d : DAG D n I) := d.evalWith AmplitudeDomain.zero AmplitudeDomain.one AmplitudeDomain.add AmplitudeDomain.mul

abbrev total {J} := @dot D J AmplitudeDomain.zero AmplitudeDomain.add AmplitudeDomain.mul

private theorem total_map (es : Edges D J) (f : J → K) (u : K → D) :
    total u (es.map fun (w,j) => (w,f j)) = total (fun j => u (f j)) es := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨_,_⟩ := e; simp [dot, ih]

private theorem total_mono (es : Edges D J) {u v : J → D} (h : ∀ j, u j ≤ v j) :
    total u es ≤ total v es := by
  induction es with
  | nil => exact AmplitudeDomain.refl _
  | cons e es ih => exact AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.refl _) (h e.2)) ih

private theorem total_perm (v : J → D) {a b : Edges D J} (h : a.Perm b) :
    total v a = total v b := by
  induction h with
  | nil => rfl
  | cons e _ ih => obtain ⟨w,j⟩ := e; simp [dot, ih]
  | swap a b es =>
    obtain ⟨u,i⟩ := a
    obtain ⟨w,j⟩ := b
    simp only [dot, ← AmplitudeDomain.add_assoc]
    rw [AmplitudeDomain.add_comm (AmplitudeDomain.mul w (v j)) (AmplitudeDomain.mul u (v i))]
  | trans _ _ ab bc => exact ab.trans bc

/-- Prefix above the parents whose pointers will be redirected. -/
inductive Prefix (A : Type) : Nat → Type → Type → Type 1
  | hole : Prefix A 0 I I
  | layer (row : Rows A I J) (rest : Prefix A p J K) : Prefix A (p+1) I K

def Prefix.plug : Prefix A p I J → DAG A n J → DAG A (n+p) I
  | .hole, d => d
  | .layer row rest, d => .layer row (rest.plug d)

theorem Prefix.monotone (ctx : Prefix D p I J) (a b : DAG D n J)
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
theorem redirect_sound (ctx : Prefix D p R I) (row : Rows D I J)
    (old : DAG D n J) (new : DAG D n K) (f : J → K)
    (h : ∀ x j, old.box x j ≤ new.box x (f j)) (w : Word ((n+1)+p)) (r : R) :
    (ctx.plug (.layer row old)).box w r ≤ (ctx.plug (redirect row f new)).box w r := by
  apply ctx.monotone
  intro ⟨b,x⟩ i
  change total _ _ ≤ total _ _
  rw [total_map]
  exact total_mono _ (h x)

/-- Global enclosure from the notes, computed once per row of a layer. -/
def DAG.radiusBox : DAG D n I → I → D
  | .leaf, _ => AmplitudeDomain.one
  | .layer row d, i =>
    AmplitudeDomain.hull (total d.radiusBox (row i false)) (total d.radiusBox (row i true))

theorem DAG.radiusBox_sound (d : DAG D n I) (x : Word n) (i : I) :
    d.box x i ≤ d.radiusBox i := by
  induction d with
  | leaf => exact AmplitudeDomain.refl _
  | layer row d ih =>
    obtain ⟨b,x⟩ := x
    cases b
    · exact AmplitudeDomain.trans (total_mono _ (ih x)) (AmplitudeDomain.le_hull_left ..)
    · exact AmplitudeDomain.trans (total_mono _ (ih x)) (AmplitudeDomain.le_hull_right ..)

def ones : (n : Nat) → DAG D n Unit
  | 0 => .leaf
  | n+1 => .layer (fun _ _ => [(AmplitudeDomain.one,())]) (ones n)

@[simp] theorem ones_box (x : Word n) : (ones (D := D) n).box x () = AmplitudeDomain.one := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [ones, DAG.evalWith, dot, ih]

/-- Shared all-ones suffix and one interval on each branch, as in force_merge. -/
noncomputable def uniform (n : Nat) (b : D) : DAG D (n+1) Unit := by
  classical exact .layer (fun _ _ => if b = AmplitudeDomain.zero then [] else [(b,())]) (ones n)

@[simp] theorem uniform_box (b : D) (x : Word (n+1)) : (uniform n b).box x () = b := by
  classical
  obtain ⟨q,x⟩ := x
  change total _ (if b = AmplitudeDomain.zero then [] else _) = _
  split
  next h => exact h.symm
  next => simp [dot, ones_box]

/-- Put two row tables at the same height into a common namespace. -/
def parallel : DAG A n I → DAG A n J → DAG A n (I ⊕ J)
  | .leaf, .leaf => .leaf
  | .layer l d, .layer r e => .layer (fun i b => match i with
    | .inl a => (l a b).map fun (w,j) => (w,.inl j)
    | .inr a => (r a b).map fun (w,j) => (w,.inr j)) (parallel d e)

theorem parallel_box (d : DAG D n I) (e : DAG D n J) (x : Word n) (i : I ⊕ J) :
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
theorem forceMerge_sound [DecidableEq J] (ctx : Prefix D p R I) (row : Rows D I J)
    (d : DAG D (n+1) J) (a b : J) (w : Word ((n+2)+p)) (r : R) :
    (ctx.plug (.layer row d)).box w r ≤
      (ctx.plug (redirect row (mergeIndex a b)
        (parallel d (uniform n (AmplitudeDomain.hull (d.radiusBox a) (d.radiusBox b)))))).box w r := by
  apply redirect_sound
  intro x j
  rw [parallel_box]
  unfold mergeIndex
  split
  next h =>
    simp only [Sum.elim_inr, uniform_box]
    rcases h with rfl | rfl
    · exact AmplitudeDomain.trans (d.radiusBox_sound ..) (AmplitudeDomain.le_hull_left ..)
    · exact AmplitudeDomain.trans (d.radiusBox_sound ..) (AmplitudeDomain.le_hull_right ..)
  next => exact AmplitudeDomain.refl _

/-- An empty internal row represents zero. A terminal row represents one. -/
def DAG.dead : DAG A n I → I → Bool
  | .leaf, _ => false
  | .layer row _, i => (row i false).isEmpty && (row i true).isEmpty

private theorem dead_box (d : DAG D n I) (i : I) (h : d.dead i = true) (x : Word n) :
    d.box x i = AmplitudeDomain.zero := by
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

private theorem total_prune (d : DAG D n J) (x : Word n) (es : Edges D J) :
    total (d.box x) (es.filter fun e => !d.dead e.2) = total (d.box x) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨w,j⟩ := e
    cases h : d.dead j
    · simp [h, dot, ih]
    · simp [h, dot, ih, dead_box d j h]

theorem DAG.prune_exact (d : DAG D n I) (x : Word n) (i : I) :
    d.prune.box x i = d.box x i := by
  induction d with
  | leaf => rfl
  | layer row d ih =>
    obtain ⟨b,x⟩ := x
    change total _ _ = total _ _
    rw [total_prune, show d.prune.box x = d.box x from funext (ih x)]

/-- An alignment matches individual occurrences of an edge to the same child.
A repeated child identifier may occupy several slots. -/
inductive Slot (J : Type) (D : Type := Box)
  | both (a b : D) (child : J)
  | left (a : D) (child : J)
  | right (b : D) (child : J)

def Slot.operand (right : Bool) : Slot J D → Option (D × J)
  | .both a b j => some (if right then b else a,j)
  | .left a j => if right then none else some (a,j)
  | .right b j => if right then some (b,j) else none

def Slot.joined : Slot J D → D × J
  | .both a b j => (AmplitudeDomain.hull a b,j)
  | .left a j => (AmplitudeDomain.hull a AmplitudeDomain.zero,j)
  | .right b j => (AmplitudeDomain.hull AmplitudeDomain.zero b,j)

theorem aligned_join_sound (slots : List (Slot J D)) (right : Bool) (v : J → D) :
    total v (slots.filterMap (Slot.operand right)) ≤ total v (slots.map Slot.joined) := by
  induction slots with
  | nil => exact AmplitudeDomain.refl _
  | cons slot slots ih =>
    cases slot with
    | both a b j =>
      cases right
      · exact AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_left a b) (AmplitudeDomain.refl (v j))) ih
      · exact AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_right a b) (AmplitudeDomain.refl (v j))) ih
    | left a j =>
      cases right
      · exact AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_left a _) (AmplitudeDomain.refl (v j))) ih
      · simp only [List.filterMap_cons, Slot.operand, List.map_cons, Slot.joined, dot, ite_true]
        simpa using AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_right a AmplitudeDomain.zero) (AmplitudeDomain.refl (v j))) ih
    | right b j =>
      cases right
      · simp only [List.filterMap_cons, Slot.operand, List.map_cons, Slot.joined, dot, Bool.false_eq_true, ite_false]
        simpa using AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_left AmplitudeDomain.zero b) (AmplitudeDomain.refl (v j))) ih
      · exact AmplitudeDomain.add_mono (AmplitudeDomain.mul_mono (AmplitudeDomain.le_hull_right _ b) (AmplitudeDomain.refl (v j))) ih

/-- Coefficient-wise force merge from doc/Reduction/aaqdd.tex. Supplying an
alignment on each side states exactly which edge occurrences are paired. -/
theorem alignedMerge_sound [DecidableEq J] (ctx : Prefix D p R I) (parents : Rows D I J)
    (row : Rows D J K) (d : DAG D n K) (a b : J) (slots : Bool → List (Slot K D))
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
  next => exact AmplitudeDomain.refl _

end Aaqdd.Graph
