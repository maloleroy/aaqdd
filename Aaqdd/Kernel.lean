module
public import Aaqdd.Arithmetic

/-! A sum of product chains. Each site has two weighted edges to the same
suffix. Only a coherent control on a superposition needs an additive split. -/
@[expose] public section
namespace Aaqdd

structure Spin where
  lo : Amp
  hi : Amp
deriving Inhabited, Repr

def Spin.atBit (p : Spin) (b : Bool) := if b then p.hi else p.lo
def Spin.ground : Spin := ⟨.one, .zero⟩
abbrev Chain n := Vector Spin n
abbrev Bits n := Fin n → Bool

inductive Local | x | h | s | t
deriving Repr, BEq

def Local.apply : Local → Spin → Spin
  | .x, p => ⟨p.hi, p.lo⟩
  | .h, p => ⟨(p.lo.add p.hi).halfRoot, (p.lo.add p.hi.neg).halfRoot⟩
  | .s, p => ⟨p.lo, p.hi.timesI⟩
  | .t, p => ⟨p.lo, (p.hi.add p.hi.timesI).halfRoot⟩

inductive Gate (n : Nat)
  | single (g : Local) (target : Fin n)
  | ctrl (g : Local) (control target : Fin n) (distinct : control ≠ target)

def Chain.act (p : Chain n) (g : Local) (i : Fin n) : Chain n :=
  p.set i (g.apply p[i])

def Chain.project (p : Chain n) (i : Fin n) (b : Bool) : Chain n :=
  p.set i (if b then ⟨.zero, p[i].hi⟩ else ⟨p[i].lo, .zero⟩)

def Gate.expand (g : Gate n) (p : Chain n) : List (Chain n) :=
  match g with
  | .single op i => [p.act op i]
  | .ctrl op c t _ =>
    if p[c].hi = .zero then [p]
    else if p[c].lo = .zero then [p.act op t]
    else [p.project c false, (p.project c true).act op t]

def Chain.amplitude (p : Chain n) (bits : Bits n) : Amp :=
  (List.ofFn fun i => p[i].atBit (bits i)).foldr Amp.mul .one

def Chain.mass (p : Chain n) : Quad :=
  (List.ofFn fun i : Fin n => (p[i].lo.mass).add p[i].hi.mass).foldr Quad.mul .one

/-- Ceiling square root on a 2⁻⁴⁰ grid. Exact squares on the grid stay exact. -/
def sqrtUpper (q : Rat) : Rat :=
  let scale : Nat := 2^40
  let k := (q * (scale^2 : Nat)).ceil.toNat
  let s := k.sqrt
  ((if s*s = k then s else s+1 : Nat) : Rat) / scale

def Chain.cost (p : Chain n) : Rat := sqrtUpper p.mass.upper

/-- Inner product by independent two-component contractions at each site. -/
def Chain.overlap (p q : Chain n) : Amp :=
  (List.ofFn fun i : Fin n =>
    (p[i].lo.conj.mul q[i].lo).add (p[i].hi.conj.mul q[i].hi)).foldr Amp.mul .one

/-- Squared norm of a coherent sum, including the cross terms once per pair. -/
def gramMass : List (Chain n) → Quad
  | [] => .zero
  | p :: ps =>
    let cross := (ps.map fun q => (p.overlap q).re).foldr Quad.add .zero
    (p.mass.add (cross.add cross)).add (gramMass ps)

def discardCost : List (Chain n) → Rat
  | [] => 0
  | [p] => p.cost
  | ps => min (ps.map Chain.cost).sum (sqrtUpper (gramMass ps).upper)

structure State (n : Nat) where
  terms : List (Chain n)
  radius : Rat

def State.initial (n : Nat) : State n := ⟨[Vector.replicate n Spin.ground], 0⟩

/-- Rank only on overflow. Cache each squared norm bound before sorting. -/
def prioritize (budget : Nat) (terms : List (Chain n)) : List (Chain n) :=
  if terms.length ≤ budget then terms else
    let scored := terms.map fun p => (p.mass.upper, p)
    (scored.mergeSort (fun a b => a.1 ≥ b.1)).map Prod.snd

def State.step (budget : Nat) (s : State n) (g : Gate n) : State n :=
  let expanded := s.terms.flatMap g.expand
  let (kept, lost) := (prioritize budget expanded).splitAt budget
  ⟨kept, s.radius + discardCost lost⟩

def run (n budget : Nat) (circuit : List (Gate n)) : State n :=
  circuit.foldl (State.step budget) (State.initial n)

def State.amplitude (s : State n) (bits : Bits n) : Amp :=
  (s.terms.map (·.amplitude bits)).foldr Amp.add .zero

/-- Rational bounds for the Born probability of a queried basis word. -/
def massBounds (mass : Quad) (radius : Rat) : Rat × Rat :=
  let delta := (2 * sqrtUpper mass.upper + radius) * radius
  (max 0 (-mass.neg.upper - delta), min 1 (mass.upper + delta))

def probabilityBounds (center : Amp) := massBounds center.mass

abbrev Outcome n := Fin n → Option Bool

def Spin.restrict (p : Spin) : Option Bool → Spin
  | none => p
  | some false => ⟨p.lo, .zero⟩
  | some true => ⟨.zero, p.hi⟩

def Chain.restrict (p : Chain n) (m : Outcome n) : Chain n :=
  Vector.ofFn fun i => p[i].restrict (m i)

/-- Marginalize all unspecified sites using product overlaps. -/
def State.marginal (s : State n) (m : Outcome n) : Rat × Rat :=
  if (List.ofFn m).all Option.isNone then (1, 1)
  else massBounds (gramMass (s.terms.map (·.restrict m))) s.radius

end Aaqdd
