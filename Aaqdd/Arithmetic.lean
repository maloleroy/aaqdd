module
public import Std

@[expose] public section
namespace Aaqdd

structure Quad where
  a : Rat
  b : Rat
deriving Repr, DecidableEq, Inhabited

namespace Quad

def zero : Quad := ⟨0, 0⟩
def one : Quad := ⟨1, 0⟩
def add (x y : Quad) : Quad := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Quad) : Quad := ⟨-x.a, -x.b⟩
def mul (x y : Quad) : Quad :=
  ⟨x.a*y.a + 2*x.b*y.b, x.a*y.b + x.b*y.a⟩
/-- Multiplication by 1/√2. -/
def halfRoot (x : Quad) : Quad := ⟨x.b, x.a / 2⟩
/-- Rational outward bound, exact on rationals. -/
def upper (x : Quad) : Rat :=
  let lower : Rat := 1414213562373 / 1000000000000
  let higher : Rat := 1414213562374 / 1000000000000
  x.a + x.b * (if 0 ≤ x.b then higher else lower)

end Quad

structure Amp where
  re : Quad
  im : Quad
deriving Repr, DecidableEq, Inhabited

namespace Amp
def zero : Amp := ⟨.zero, .zero⟩
def one : Amp := ⟨.one, .zero⟩
def add (x y : Amp) : Amp := ⟨x.re.add y.re, x.im.add y.im⟩
def neg (x : Amp) : Amp := ⟨x.re.neg, x.im.neg⟩
def mul (x y : Amp) : Amp :=
  ⟨(x.re.mul y.re).add (x.im.mul y.im).neg, (x.re.mul y.im).add (x.im.mul y.re)⟩
def conj (x : Amp) : Amp := ⟨x.re, x.im.neg⟩
def timesI (x : Amp) : Amp := ⟨x.im.neg, x.re⟩
def halfRoot (x : Amp) : Amp := ⟨x.re.halfRoot, x.im.halfRoot⟩
def mass (x : Amp) : Quad := (x.re.mul x.re).add (x.im.mul x.im)
end Amp
end Aaqdd
