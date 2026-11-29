module
public import Aaqdd.Polar
public import Aaqdd.GraphNorm

@[expose] public section
namespace Aaqdd.Graph
noncomputable section

/-- Polar normalized-state fallback after componentwise widening. -/
def unitDisk : Polar := .sector (Sector.disk 1 zero_lt_one)

open Classical in
theorem polar_unitaryCircuit_enclosed (gs : List (Instruction (n+1))) (v : Word (n+1) → ℂ)
    (hu : ∀ g ∈ gs, g.matrix.conjTranspose * g.matrix = 1) (hv : mass v ≤ 1) (x : Word (n+1)) :
    ((uniform n unitDisk).box x ()).Holds ((circuitMatrix gs).mulVec v x) :=
  unitaryCircuit_enclosed_of unitDisk (fun _ => Sector.disk_holds.mpr) gs v hu hv x

end
end Aaqdd.Graph
