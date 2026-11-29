module
public import Aaqdd.GraphEnclosure

/-! Recover independent amplitude choices by rebuilding the prefix trie.
This gives a precise, potentially exponential fallback after any widening. -/
@[expose] public section
namespace Aaqdd.Graph
variable {D : Type} [AmplitudeDomain D]
noncomputable section

/-- The prefix trie of Diagram::from_state_vector. At height zero its only
representable amplitude is one. At positive height the last edge stores the
coefficient, with one independent edge position for each basis word. -/
def fromTable (one : A) (skip : A → Bool) : (n : Nat) → {I : Type} →
    (I → Word n → A) → DAG A n I
  | 0, _, _ => .leaf
  | 1, _, v => .layer (fun i b => let a := v i (b,()); if skip a then [] else [(a,())]) .leaf
  | n+2, I, v => .layer (fun i b => [(one,(i,b))])
      (fromTable one skip (n+1) (I := I × Bool) (fun (i,b) x => v i (b,x)))

private theorem fromTable_eval (f : A → B) (one : A) (skip : A → Bool)
    (z u : B) (add mul : B → B → B) (hu : f one = u)
    (az : ∀ b, add b z = b) (lm : ∀ b, mul u b = b) (rm : ∀ b, mul b u = b)
    (hz : ∀ a, skip a = true → f a = z) (n : Nat) (hn : 0 < n)
    (v : I → Word n → A) (x : Word n) (i : I) :
    (((fromTable one skip n v).mapWeights f).evalWith z u add mul x i) = f (v i x) := by
  induction n generalizing I with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨b,⟨⟩⟩ := x
      simp only [fromTable, DAG.mapWeights, DAG.evalWith]
      split
      next h => exact (hz _ h).symm
      next => simp [mapEdges, dot, rm, az]
    | succ n =>
      obtain ⟨b,x⟩ := x
      simp only [fromTable, DAG.mapWeights, DAG.evalWith, mapEdges, List.map_cons, List.map_nil,
        dot, hu, az, lm]
      apply ih (by omega)

def complexZero (c : ℂ) : Bool := by classical exact decide (c = 0)

theorem from_state_vector_exact (v : I → Word (n+1) → ℂ) (i : I) (x : Word (n+1)) :
    (fromTable 1 complexZero (n+1) v).eval x i = v i x := by
  have hid {h J} (d : DAG ℂ h J) : d.mapWeights id = d := by
    induction d with
    | leaf => rfl
    | layer row d ih => simp [DAG.mapWeights, mapEdges, ih]
  rw [← hid (fromTable ..)]
  apply fromTable_eval id 1 complexZero 0 1 (·+·) (·*·) rfl add_zero one_mul mul_one _ _ (by omega)
  intro a h
  simpa [complexZero] using h

def omitZeroBox (a : D) : Bool := by classical exact decide (a = AmplitudeDomain.zero)

private def oneEntry : Entry D := ⟨AmplitudeDomain.one, 1, AmplitudeDomain.holds_one⟩

private theorem table_boxes (v : I → Word n → Entry D) :
    (fromTable oneEntry (fun a => omitZeroBox a.box) n v).mapWeights Entry.box =
      fromTable AmplitudeDomain.one omitZeroBox n (fun i w => (v i w).box) := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simp only [fromTable, DAG.mapWeights]
      congr 1
      funext i b
      split <;> rfl
    | succ n =>
      simp only [fromTable, DAG.mapWeights]
      congr 1
      apply ih

private theorem table_values (v : I → Word n → Entry D) (hn : 0 < n) (i : I) (w : Word n) :
    ((fromTable oneEntry (fun a => omitZeroBox a.box) n v).mapWeights Entry.value).eval w i =
      (v i w).value := by
  apply fromTable_eval Entry.value oneEntry (fun a => omitZeroBox a.box) 0 1 (·+·) (·*·)
    rfl add_zero one_mul mul_one _ _ hn
  intro a h
  have zero : a.box = AmplitudeDomain.zero := by simpa [omitZeroBox] using h
  have hv := a.valid
  rw [zero] at hv
  exact AmplitudeDomain.holds_zero.mp hv

/-- Componentwise soundness for *any* vector in the evaluated input boxes.
Reification gives each coordinate its own coefficient, so it accepts the
output of forceMerge_sound even when shared-edge choices have been forgotten. -/
theorem gate_after_widening (d : DAG D ((s+(k+1))+p) I) (M : Square (Entry D) (k+1))
    (v : I → Word ((s+(k+1))+p) → ℂ) (hv : ∀ i w, AmplitudeDomain.Holds (d.box w i) (v i w))
    (x : Word ((s+(k+1))+p)) (i : I) :
    AmplitudeDomain.Holds ((applyBox p s k (M.map Entry.box)
      (fromTable AmplitudeDomain.one omitZeroBox _ (fun j w => d.box w j))).box x i)
      (((embedded p s (M.map Entry.value)).mulVec (v i)) x) := by
  let choices j w : Entry D := ⟨d.box w j, v j w, hv j w⟩
  have h := applyBox_sound M (fromTable oneEntry (fun a => omitZeroBox a.box) _ choices) x i
  rw [table_boxes] at h
  simpa only [table_values choices (by omega)] using h

end
end Aaqdd.Graph
