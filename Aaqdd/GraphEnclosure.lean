module
public import Aaqdd.GraphGates
public import Aaqdd.GraphReduction

/-! A compatible choice fixes one complex amplitude inside each edge box.
The interval rewrite must contain matrix evolution for every such choice. -/
@[expose] public section
namespace Aaqdd.Graph
variable {D : Type} [AmplitudeDomain D]
noncomputable section

def mapEdges (f : A → B) (es : Edges A J) : Edges B J := es.map fun (w,j) => (f w,j)

def DAG.mapWeights (f : A → B) : DAG A n I → DAG B n I
  | .leaf => .leaf
  | .layer row d => .layer (fun i b => mapEdges f (row i b)) (d.mapWeights f)

private theorem map_emit (f : A → B) (g : F → G) (src : Skip F) (dst : Skip G)
    (skip : ∀ {k} (m : Square F k), dst (m.map g) = src m)
    (m : Square F k) (edge : A × J → A × K) (edge' : B × J → B × K)
    (comm : ∀ w j, (f (edge (w,j)).1, (edge (w,j)).2) = edge' (f w,j)) (es : Edges A J) :
    mapEdges f (emit src m edge es) = emit dst (m.map g) edge' (mapEdges f es) := by
  simp only [emit, skip]
  split
  · rfl
  · simp only [mapEdges, List.map_map]
    apply List.map_congr_left
    intro ⟨w,j⟩ _
    exact comm w j

/-- Relabelling rows and matrix entries commutes with the block construction. -/
theorem transformBy_map (f : A → B) (g : F → G) (src : Skip F) (dst : Skip G)
    (skip : ∀ {k} (m : Square F k), dst (m.map g) = src m)
    (scale : F → A → A) (scale' : G → B → B)
    (mul : ∀ c w, f (scale c w) = scale' (g c) (f w))
    (s k : Nat) {I R : Type} (root : R → I) (M : R → Square F (k+1)) (d : DAG A (s+(k+1)) I) :
    (transformBy src scale s k root M d).mapWeights f =
      transformBy dst scale' s k root (fun r => (M r).map g) (d.mapWeights f) := by
  induction k generalizing I R with
  | zero =>
    cases d with
    | layer row d =>
      simp only [transformBy, DAG.mapWeights]
      congr 1
      funext r out
      unfold mapEdges
      rw [List.map_append]
      congr 1 <;> apply map_emit f g src dst skip <;> intro w j <;> simp [mul]
  | succ k ih =>
    cases d with
    | layer row d =>
      simp only [transformBy, DAG.mapWeights]
      congr 1
      · funext r out
        unfold mapEdges
        rw [List.map_append]
        congr 1 <;> apply map_emit f g src dst skip <;> intros <;> rfl
      · apply ih

/-- An exact edge or matrix coefficient together with its containing interval. -/
structure Entry (D : Type := Box) [AmplitudeDomain D] where
  box : D
  value : ℂ
  valid : AmplitudeDomain.Holds box value

def Entry.times (a b : Entry D) : Entry D :=
  ⟨AmplitudeDomain.mul a.box b.box, a.value*b.value, AmplitudeDomain.mul_holds a.valid b.valid⟩

private theorem dot_contains (es : Edges (Entry D) J) (v : J → ℂ) (b : J → D)
    (h : ∀ j, AmplitudeDomain.Holds (b j) (v j)) :
    AmplitudeDomain.Holds (total b (mapEdges Entry.box es))
      (dot 0 (·+·) (·*·) v (mapEdges Entry.value es)) := by
  induction es with
  | nil => exact AmplitudeDomain.holds_zero.mpr rfl
  | cons e es ih => exact AmplitudeDomain.add_holds (AmplitudeDomain.mul_holds e.1.valid (h e.2)) ih

theorem DAG.eval_contains (d : DAG (Entry D) n I) (x : Word n) (i : I) :
    AmplitudeDomain.Holds ((d.mapWeights Entry.box).box x i) ((d.mapWeights Entry.value).eval x i) := by
  induction d with
  | leaf => exact AmplitudeDomain.holds_one
  | layer row d ih => exact dot_contains _ _ _ (ih x.2)

def zeroBoxes : Skip D := by
  classical exact fun m => decide (∀ x y, m x y = AmplitudeDomain.zero)

def entryModel : Interpretation (Entry D) where
  value := Entry.value
  skip := fun m => zeroBoxes (m.map Entry.box)
  sound := by
    classical
    intro k m hz x y
    have h := (of_decide_eq_true hz : ∀ i j, (m i j).box = AmplitudeDomain.zero) x y
    have hv := (m x y).valid
    rw [h] at hv
    exact AmplitudeDomain.holds_zero.mp hv

/-- The output depends only on interval data. Matrix entries and graph edges
can include irrational concrete amplitudes. -/
def applyBox (p s k : Nat) (M : Square D (k+1)) :
    DAG D ((s+(k+1))+p) I → DAG D ((s+(k+1))+p) I :=
  atDepth (transformBy zeroBoxes AmplitudeDomain.mul s k id (fun _ => M)) p

private theorem atDepth_map (f : A → B) (src : {J : Type} → DAG A h J → DAG A h J)
    (dst : {J : Type} → DAG B h J → DAG B h J)
    (comm : ∀ {J} (d : DAG A h J), (src d).mapWeights f = dst (d.mapWeights f))
    (p : Nat) (d : DAG A (h+p) I) :
    (atDepth src p d).mapWeights f = atDepth dst p (d.mapWeights f) := by
  induction p generalizing I with
  | zero => exact comm d
  | succ p ih => cases d; simp only [atDepth, DAG.mapWeights, ih]

/-- Keep a concrete witness on each edge as successive gates rewrite the graph. -/
private def applyEntries (p s k : Nat) (M : Square (Entry D) (k+1)) :
    DAG (Entry D) ((s+(k+1))+p) I → DAG (Entry D) ((s+(k+1))+p) I :=
  atDepth (transformBy entryModel.skip Entry.times s k id (fun _ => M)) p

private theorem applyEntries_boxes (M : Square (Entry D) (k+1)) (d : DAG (Entry D) ((s+(k+1))+p) I) :
    (applyEntries p s k M d).mapWeights Entry.box = applyBox p s k (M.map Entry.box) (d.mapWeights Entry.box) :=
  atDepth_map _ _ _ (fun a => transformBy_map Entry.box Entry.box entryModel.skip zeroBoxes (fun _ => rfl)
    Entry.times AmplitudeDomain.mul (fun _ _ => rfl) s k id (fun _ => M) a) p d

private theorem applyEntries_values (M : Square (Entry D) (k+1)) (d : DAG (Entry D) ((s+(k+1))+p) I) (i : I) :
    (fun w => ((applyEntries p s k M d).mapWeights Entry.value).eval w i) =
      (embedded p s (M.map Entry.value)).mulVec (fun w => (d.mapWeights Entry.value).eval w i) := by
  have exacts : (applyEntries p s k M d).mapWeights Entry.value = atDepth
      (transformBy entryModel.skip (fun c w => c.value*w) s k id (fun _ => M)) p (d.mapWeights Entry.value) :=
    atDepth_map _ _ _ (fun a => transformBy_map Entry.value id _ _ (fun _ => rfl)
      _ _ (fun _ _ => rfl) s k id (fun _ => M) a) p d
  rw [exacts]
  exact atDepth_correct (M.map Entry.value) _
    (fun a j => transformBy_correct entryModel s k id (fun _ => M) a j) (d.mapWeights Entry.value) i

theorem applyBox_sound (M : Square (Entry D) (k+1)) (d : DAG (Entry D) ((s+(k+1))+p) I)
    (x : Word ((s+(k+1))+p)) (i : I) :
    AmplitudeDomain.Holds ((applyBox p s k (M.map Entry.box) (d.mapWeights Entry.box)).box x i)
      (((embedded p s (M.map Entry.value)).mulVec (fun w => (d.mapWeights Entry.value).eval w i)) x) := by
  rw [← applyEntries_boxes, ← applyEntries_values]
  exact (applyEntries p s k M d).eval_contains x i

/-- A local gate with an arbitrary matrix coefficient type. The type records
the total register width, so a circuit may mix gate sizes and locations. -/
inductive GateBlock (A : Type) : Nat → Type where
  | block (p k s : Nat) (M : Square A (k+1)) : GateBlock A ((s+(k+1))+p)

def GateBlock.bounds : GateBlock (Entry D) n → DAG D n I → DAG D n I
  | .block p k s M => applyBox p s k (M.map Entry.box)

def GateBlock.concrete : GateBlock (Entry D) n → Instruction n
  | .block p k s M => .block p k s (M.map Entry.value)

/-- Directly composing structural interval gates encloses the ordered matrix
product for every compatible assignment. Intermediate edges carry their witnesses. -/
theorem intervalCircuit_sound (gs : List (GateBlock (Entry D) n)) (d : DAG (Entry D) n I)
    (x : Word n) (i : I) :
    AmplitudeDomain.Holds ((gs.foldl (fun a g => g.bounds a) (d.mapWeights Entry.box)).box x i)
      ((circuitMatrix (gs.map GateBlock.concrete)).mulVec (fun w => (d.mapWeights Entry.value).eval w i) x) := by
  classical
  induction gs generalizing d with
  | nil => simpa [circuitMatrix] using d.eval_contains x i
  | cons g gs ih =>
    cases g with
    | block p k s M =>
      have h := ih (applyEntries p s k M d)
      rw [applyEntries_boxes, applyEntries_values, Matrix.mulVec_mulVec] at h
      exact h

end
end Aaqdd.Graph
