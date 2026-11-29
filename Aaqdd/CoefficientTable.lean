module
public import Aaqdd.GraphReduction

/-! A prefix trie, one coefficient layer, and a shared dictionary of suffix
basis vectors. This is the small-register repacking in src/reduction.cpp. -/
@[expose] public section
namespace Aaqdd.Graph
variable {D : Type} [AmplitudeDomain D]
noncomputable section
open Classical in
/-- At each step the one surviving edge consumes a matching suffix bit. -/
def basis : (s : Nat) → DAG D s (Word s)
  | 0 => .leaf
  | s+1 => .layer (fun (b,t) q => if b = q then [(AmplitudeDomain.one,t)] else []) (basis s)

open Classical in
theorem basis_box (u x : Word s) : (basis (D := D) s).box x u = if u = x then AmplitudeDomain.one else AmplitudeDomain.zero := by
  induction s with
  | zero => cases u; cases x; simp [basis, DAG.evalWith]
  | succ s ih =>
    obtain ⟨b,u⟩ := u
    obtain ⟨q,x⟩ := x
    by_cases h : b = q <;> by_cases hx : u = x <;>
      simp [DAG.evalWith, basis, h, hx, ih, dot]

open Classical in
/-- At the middle layer each nonzero coefficient points to its basis suffix. -/
def coefficients (v : Word s → D) : List (Word s) → Edges D (Word s)
  | [] => []
  | t::ts => if v t = AmplitudeDomain.zero then coefficients v ts else (v t,t)::coefficients v ts

open Classical in
private theorem coefficients_box (v : Word s → D) (x : Word s) (words : List (Word s))
    (hn : words.Nodup) :
    total ((basis s).box x) (coefficients v words) = if x ∈ words then v x else AmplitudeDomain.zero := by
  induction words with
  | nil => simp [coefficients, dot]
  | cons a words ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp hn
    by_cases ha : a = x
    · subst a
      by_cases hz : v x = AmplitudeDomain.zero <;>
        simp [coefficients, hz, dot, basis_box, ih tail, fresh, List.mem_cons]
    · have hx := Ne.symm ha
      by_cases hz : v a = AmplitudeDomain.zero <;>
        simp [coefficients, hz, dot, basis_box, ha, hx, ih tail, List.mem_cons]

/-- p qubits in the prefix trie, one middle bit, and s in the suffix dictionary.
The parameter v is the amplitude table of each root. -/
def pack (s : Nat) : (p : Nat) → {I : Type} →
    (I → Word ((s+1)+p) → D) → DAG D ((s+1)+p) I
  | 0, _, v => .layer (fun i b => coefficients (fun t => v i (b,t)) Finset.univ.toList) (basis s)
  | p+1, I, v => .layer (fun i b => [(AmplitudeDomain.one,(i,b))])
      (pack s p (I := I × Bool) (fun (i,b) t => v i (b,t)))

theorem pack_exact (s p : Nat) (v : I → Word ((s+1)+p) → D) (x : Word ((s+1)+p)) (i : I) :
    (pack s p v).box x i = v i x := by
  induction p generalizing I with
  | zero =>
    obtain ⟨b,t⟩ := x
    change total _ _ = _
    simpa using coefficients_box (fun u => v i (b,u)) t Finset.univ.toList Finset.univ.nodup_toList
  | succ p ih =>
    obtain ⟨b,t⟩ := x
    simp [pack, DAG.evalWith, dot, ih]

theorem repack_exact (d : DAG D ((s+1)+p) I) (x : Word ((s+1)+p)) (i : I) :
    (pack s p (fun j u => d.box u j)).box x i = d.box x i := pack_exact ..

end
end Aaqdd.Graph
