import Aaqdd.Kernel

open Aaqdd

private def index (n : Nat) (s : String) : Except String (Fin n) := do
  let some i := s.toNat? | throw s!"invalid qubit index '{s}'"
  if h : i < n then return ⟨i,h⟩ else throw s!"qubit {i} outside register of size {n}"

private def localOp : String → Except String Local
  | "x" => .ok .x
  | "h" => .ok .h
  | "s" => .ok .s
  | "t" => .ok .t
  | op => .error s!"unknown gate '{op}'"

private def parseGate (n : Nat) : List String → Except String (Gate n)
  | [op,t] => return .single (← localOp op) (← index n t)
  | [name,c,t] => do
    unless name.startsWith "c" do throw "controlled gate must start with c"
    let op ← localOp (name.drop 1).toString
    let c ← index n c
    let t ← index n t
    if h : c ≠ t then return .ctrl op c t h else throw "control and target coincide"
  | _ => .error "expected a gate followed by its qubit indices"

private inductive Query (n : Nat)
  | basis (bits : Bits n)
  | marginal (outcome : Outcome n)

private def parseQuery (n : Nat) (query : String) : Except String (Query n) := do
  let chars := query.toList.toArray
  if h : chars.size = n then
    let bits : Vector Char n := ⟨chars, h⟩
    unless chars.all (fun c => c == '0' || c == '1' || c == '?') do
      throw "query accepts 0, 1, and ?"
    if chars.contains '?' then
      return .marginal fun i => if bits[i] == '?' then none else some (bits[i] == '1')
    return .basis fun i => bits[i] == '1'
  else throw s!"query must have exactly {n} characters in qubit order"

private def simulate (n budget : Nat) (source : String) : Except String (State n) := do
  let mut circuit := #[]
  for (line, number) in source.splitOn "\n" |>.zipIdx do
    let instruction := line.takeWhile (· != '#')
    let fields := (instruction.toString.splitToList Char.isWhitespace).filter (!·.isEmpty)
    unless fields.isEmpty do
      let g ← (parseGate n fields).mapError (fun e => s!"line {number+1}: {e}")
      circuit := circuit.push g
  return run n budget circuit.toList

private def usage := "usage: aaqdd-cert QUBITS POSITIVE_BUDGET CIRCUIT_FILE QUERY_BITS"

def main (args : List String) : IO UInt32 := do
  let [n,b,file,query] := args | IO.eprintln usage; return 2
  let (some n, some b) := (n.toNat?, b.toNat?) | IO.eprintln usage; return 2
  if b == 0 then IO.eprintln usage; return 2
  let query ← match parseQuery n query with
    | .ok result => pure (some result)
    | .error message => IO.eprintln message; pure none
  let some query := query | return 2
  let source ← IO.FS.readFile file
  match simulate n b source with
  | .error message => IO.eprintln message; return 2
  | .ok s =>
    IO.println s!"terms {s.terms.length}"
    IO.println s!"radius {s.radius}"
    let bounds ← match query with
      | .basis bits => do
        let z := s.amplitude bits
        IO.println s!"real {z.re.a} {z.re.b}"
        IO.println s!"imag {z.im.a} {z.im.b}"
        pure (probabilityBounds z s.radius)
      | .marginal outcome => pure (s.marginal outcome)
    IO.println s!"probability {bounds.1} {bounds.2}"
    return 0
