module
public import Aaqdd.Diagram
public import Aaqdd.Certificate

/-! Embedding the nonempty-register product-chain representation into the
general additive DAG. Each term occupies one row at each level. -/
@[expose] public section
namespace Aaqdd
namespace Diagram

def spanOf (x : Quad) : Span := ⟨-x.neg.upper, x.upper⟩
def rectOf (z : Amp) : Rect := ⟨spanOf z.re, spanOf z.im⟩

theorem spanOf_sound (x : Quad) : (spanOf x).Holds x.val := by
  have h := x.neg.le_upper
  rw [Quad.val_neg] at h
  exact ⟨by simpa [spanOf] using neg_le.mp h, x.le_upper⟩

theorem rectOf_sound (z : Amp) : (rectOf z).Holds z.val :=
  ⟨spanOf_sound _, spanOf_sound _⟩

/-- Rows are numbered by term. Paired edges share one suffix row. -/
def chains : (h : Nat) → (Fin w → Fin (h+1) → Spin) → DAG (h+1) w
  | 0, p => .cut (Vector.ofFn fun i => (rectOf (p i 0).lo, rectOf (p i 0).hi))
  | h+1, p =>
    .layer (Vector.ofFn fun i => ([(rectOf (p i 0).lo,i)], [(rectOf (p i 0).hi,i)]))
      (chains h (fun i j => p i j.succ))

theorem chains_meaning (h : Nat) (p : Fin w → Fin (h+1) → Spin) (x : Bits (h+1)) (i : Fin w) :
    (chains h p).Meaning x i (∏ j, ((p i j).atBit (x j)).val) := by
  induction h with
  | zero =>
    simp [chains, DAG.Meaning]
    cases x 0 <;> exact rectOf_sound _
  | succ h ih =>
    rw [Fin.prod_univ_succ]
    simp [chains, DAG.Meaning]
    have tail := ih (fun i j => p i j.succ) (fun j => x j.succ)
    have edge (a : Amp) := SumAt.cons (rectOf_sound a) tail SumAt.nil
    cases e : x 0 <;> simpa [side, Spin.atBit] using edge _

theorem chains_width (h : Nat) (p : Fin w → Fin (h+1) → Spin) : (chains h p).width = w := by
  induction h with
  | zero => rfl
  | succ h ih => simp [chains, DAG.width, ih]

/-- Every concrete term survives a general-DAG budget cut and a masked query. -/
theorem encoded_term_sound (ps : Vector (Chain (h+1)) w) (budget : Nat)
    (mask : Mask (h+1)) (x : Bits (h+1)) (hx : Matches mask x) (i : Fin w) :
    (((chains h (fun (i : Fin w) (j : Fin (h+1)) => ps[i][j])).reduce budget).bounds mask)[i].Holds
      ((ps[i].amplitude x).val) := by
  rw [Chain.amplitude_spec]
  apply DAG.bounds_sound _ _ _ hx
  apply DAG.reduce_sound
  exact chains_meaning ..

end Diagram
end Aaqdd
