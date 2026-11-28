import Coto.Kernel

open Coto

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

private def simulate (n budget : Nat) (source query : String) : Except String (State n × Amp) := do
  let bits := query.toList.toArray
  unless bits.size = n && bits.all (fun c => c == '0' || c == '1') do
    throw s!"query must have exactly {n} binary digits in qubit order"
  let mut state := State.initial n
  for (line, number) in source.splitOn "\n" |>.zipIdx do
    let instruction := line.takeWhile (· != '#')
    let fields := (instruction.toString.splitToList Char.isWhitespace).filter (!·.isEmpty)
    unless fields.isEmpty do
      let g ← (parseGate n fields).mapError (fun e => s!"line {number+1}: {e}")
      state := state.step budget g
  return (state, state.amplitude (fun i => bits[i.val]! == '1'))

private def usage := "usage: coto-cert QUBITS POSITIVE_BUDGET CIRCUIT_FILE QUERY_BITS"

def main (args : List String) : IO UInt32 := do
  let [n,b,file,query] := args | IO.eprintln usage; return 2
  let (some n, some b) := (n.toNat?, b.toNat?) | IO.eprintln usage; return 2
  if b == 0 then IO.eprintln usage; return 2
  let source ← IO.FS.readFile file
  match simulate n b source query with
  | .error message => IO.eprintln message; return 2
  | .ok (s, z) =>
    IO.println s!"terms {s.terms.length}"
    IO.println s!"radius {s.radius}"
    IO.println s!"real {z.re.a} {z.re.b}"
    IO.println s!"imag {z.im.a} {z.im.b}"
    let (lo, hi) := probabilityBounds z s.radius
    IO.println s!"probability {lo} {hi}"
    return 0
