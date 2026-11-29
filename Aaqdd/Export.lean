module
public import Aaqdd.Encoding

/-! Export a coherent sum to a single-root AAQDD. A second, independent budget
controls the exported DAG. A masked result encloses every matching ideal amplitude. -/
@[expose] public section
namespace Aaqdd.Diagram

structure Suffix (n terms : Nat) where
  width : Nat
  graph : DAG n width
  row : Fin terms → Fin width

def suffixes : (n : Nat) → (Fin w → Fin n → Spin) → Suffix n w
  | 0, _ => ⟨1, .leaf, fun _ => 0⟩
  | n+1, p => ⟨w, chains n p, id⟩

private theorem suffix_meaning (n : Nat) (p : Fin w → Fin n → Spin) (x : Bits n) (i : Fin w) :
    (suffixes n p).graph.Meaning x ((suffixes n p).row i) (∏ j, ((p i j).atBit (x j)).val) := by
  cases n with
  | zero => simp [suffixes, DAG.Meaning]
  | succ n => exact chains_meaning n p x i

def rootEdges (p : Fin w → Spin) (row : Fin w → Fin k) (bit : Bool) : Edges k :=
  List.ofFn fun i => (rectOf ((p i).atBit bit), row i)

def encodeSum (terms : List (Chain (n+1))) : DAG (n+1) 1 :=
  let ps : Vector _ terms.length := ⟨terms.toArray, by simp⟩
  let tail := suffixes n (fun (i : Fin terms.length) j => ps[i][j.succ])
  let edges := rootEdges (fun (i : Fin terms.length) => ps[i][0]) tail.row
  .layer #v[(edges false, edges true)] tail.graph

private theorem root_sum {child : Fin k → ℂ → Prop} (p : Fin w → Spin) (row : Fin w → Fin k)
    (v : Fin w → ℂ) (hv : ∀ i, child (row i) (v i)) (bit : Bool) :
    SumAt child (rootEdges p row bit) (∑ i, ((p i).atBit bit).val * v i) := by
  have aux (is : List (Fin w)) :
      SumAt child (is.map fun i => (rectOf ((p i).atBit bit), row i))
        ((is.map fun i => ((p i).atBit bit).val * v i).sum) := by
    induction is with
    | nil => exact .nil
    | cons i is ih => exact .cons (rectOf_sound _) (hv i) ih
  simpa [rootEdges, ← List.ofFn_eq_map, List.sum_ofFn] using aux (List.finRange w)

private theorem sum_eval (ps : List (Chain n)) (x : Bits n) :
    (ps.map (fun q => Chain.ket q x)).sum = ketSum ps x := by
  induction ps with
  | nil => rfl
  | cons q qs ih => simp [ih]

theorem encodeSum_sound (terms : List (Chain (n+1))) (x : Bits (n+1)) :
    (encodeSum terms).Meaning x 0 (ketSum terms x) := by
  let w := terms.length
  let p (i : Fin w) : Chain (n+1) := terms[i]
  let tails (i : Fin w) (j : Fin n) := (p i)[j.succ]
  let v (i : Fin w) := ∏ j : Fin n, ((tails i j).atBit (x j.succ)).val
  have hv (i : Fin w) := suffix_meaning n tails (fun j => x j.succ) i
  have h := root_sum (fun i => (p i)[0]) (suffixes n tails).row v hv (x 0)
  have sumEq : ketSum terms x = ∑ i : Fin w, ((p i)[0].atBit (x 0)).val * v i := by
    rw [← sum_eval, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [w]
    · intro i h₁ h₂
      simp [Chain.ket, p, v, tails, Fin.prod_univ_succ]
  rw [sumEq]
  cases hx : x 0 <;> simpa [encodeSum, DAG.Meaning, side, hx, tails, p, w] using h

def errorBox (r : Rat) : Rect := ⟨⟨-r,r⟩,⟨-r,r⟩⟩

/-- One complex rectangle for all basis amplitudes satisfying the mask. -/
def amplitudeBox (s : State (n+1)) (cutBudget : Nat) (m : Mask (n+1)) : Rect :=
  (((encodeSum s.terms).reduce cutBudget).bounds m)[0].add (errorBox s.radius)

theorem amplitudeBox_sound (gs : List (Gate (n+1))) (budget cutBudget : Nat)
    (m : Mask (n+1)) (x : Bits (n+1)) (h : Matches m x) :
    (amplitudeBox (run (n+1) budget gs) cutBudget m).Holds (ideal (n+1) gs x) := by
  let s := run (n+1) budget gs
  let a := ideal (n+1) gs x
  let c := ketSum s.terms x
  have hc := DAG.bounds_sound _ m x h 0 c (DAG.reduce_sound _ cutBudget x 0 c (encodeSum_sound ..))
  have hd : ‖a-c‖ ≤ (s.radius : ℝ) := by
    simpa [a, c, s, State.amplitude_spec] using query_sound (n+1) budget gs x
  have he : (errorBox s.radius).Holds (a-c) := by
    have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
    have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
    simpa [errorBox, Rect.Holds, Span.Holds] using And.intro hr hi
  simpa [amplitudeBox, a, c, s] using Rect.add_holds hc he

end Aaqdd.Diagram
