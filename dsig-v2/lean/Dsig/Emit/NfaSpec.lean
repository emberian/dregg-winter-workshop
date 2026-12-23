import Dsig.Emit.NfaAbsenceSlab
import Dsig.Emit.TurboShake

/-! # User NFA specs for `dsig-emit nfa`

A plain-text NFA, compiled by the same `nfaAbsenceCircuit` as the built-in instances, for words of at most
`2^log_rows` letters (`log_rows ≥ 6`, whole words of 64 positions):

```
nfa v1
states <n>
alphabet <σ>
log_rows <logRows>
init <q> <q> ...
accept <q> <q> ...
edge <q> <x> <r>
...
```

Blank lines and lines starting with `#` are ignored; `init`/`accept` may repeat. -/
namespace Dsig.Emit.NfaSlab

open Dsig.Automata
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

structure NfaSpec where
  states : Nat
  alphabet : Nat
  logRows : Nat
  init : List Nat
  accept : List Nat
  edges : List (Nat × Nat × Nat)
  deriving Repr

def NfaSpec.toNfa (s : NfaSpec) : Nfa (Fin s.alphabet) s.states where
  init q := s.init.contains q.val
  accept q := s.accept.contains q.val
  edge q x r := s.edges.contains (q.val, x.val, r.val)

private def nats (ws : List String) : Except String (List Nat) :=
  ws.mapM fun w => match w.toNat? with
    | some v => pure v
    | none => throw s!"not a number: {w}"

private def one (key : String) (ws : List String) : Except String Nat := do
  match ← nats ws with
  | [v] => pure v
  | _ => throw s!"{key} takes one number"

def parseNfaSpec (text : String) : Except String NfaSpec := do
  let words (l : String) : List String :=
    ((String.ofList (l.toList.map fun c => if c = '\t' ∨ c = '\r' then ' ' else c)).splitOn " ").filter (· ≠ "")
  let lines := (text.splitOn "\n").filter fun l => match words l with
    | [] => false
    | w :: _ => !w.startsWith "#"
  match lines with
  | header :: body =>
    unless words header == ["nfa", "v1"] do throw "first line must be `nfa v1`"
    let mut s : NfaSpec := ⟨0, 0, 0, [], [], []⟩
    let mut seen : List String := []
    for l in body do
      match words l with
      | "states" :: ws => s := { s with states := ← one "states" ws }; seen := "states" :: seen
      | "alphabet" :: ws => s := { s with alphabet := ← one "alphabet" ws }; seen := "alphabet" :: seen
      | "log_rows" :: ws => s := { s with logRows := ← one "log_rows" ws }; seen := "log_rows" :: seen
      | "init" :: ws => s := { s with init := s.init ++ (← nats ws) }
      | "accept" :: ws => s := { s with accept := s.accept ++ (← nats ws) }
      | "edge" :: ws =>
        match ← nats ws with
        | [q, x, r] => s := { s with edges := s.edges ++ [(q, x, r)] }
        | _ => throw s!"edge takes three numbers: {l}"
      | _ => throw s!"unrecognised line: {l}"
    for key in ["states", "alphabet", "log_rows"] do
      unless seen.contains key do throw s!"missing {key}"
    unless 6 ≤ s.logRows ∧ s.logRows ≤ 20 do throw "log_rows must be in 6 .. 20"
    unless 1 ≤ s.states ∧ 1 ≤ s.alphabet do throw "states and alphabet must be positive"
    unless s.init.all (· < s.states) ∧ s.accept.all (· < s.states) do throw "state out of range"
    unless s.edges.all fun (q, x, r) => q < s.states ∧ x < s.alphabet ∧ r < s.states do
      throw "edge out of range"
    pure s
  | [] => throw "empty spec"

def NfaSpec.circuit (s : NfaSpec) : SlabCircuit :=
  nfaAbsenceCircuit s.toNfa (2 ^ (s.logRows - 6))

/-- The circuit's `SLBC` bytes and their pin, in hex: the 50-byte digest a loaded circuit has in Rust
(`LoadedSlabCircuit::digest50`: `TurboSHAKE256` under domain `0x22`). -/
def NfaSpec.artifact (s : NfaSpec) : ByteArray × String :=
  let bytes := encodeSlabCircuitSlbc s.circuit
  let hex (b : UInt8) : String :=
    let d (n : Nat) : String := String.singleton (Nat.digitChar n)
    d (b.toNat / 16) ++ d (b.toNat % 16)
  (bytes, String.join ((Dsig.Emit.turboShake256 bytes 0x22 50).toList.map hex))

/-- The built-in `akiaNfa` written as a spec compiles to the same circuit. -/
def akiaSpecText : String :=
  "nfa v1\nstates 9\nalphabet 5\nlog_rows 7\ninit 0\naccept 8\n" ++
  String.join (((List.range 9).flatMap fun q => (List.range 5).flatMap fun x =>
    (List.range 9).filterMap fun r =>
      if akiaNfa.edge ⟨q % 9, Nat.mod_lt _ (by decide)⟩ ⟨x % 5, Nat.mod_lt _ (by decide)⟩
          ⟨r % 9, Nat.mod_lt _ (by decide)⟩
      then some s!"edge {q} {x} {r}\n" else none))

#guard match parseNfaSpec akiaSpecText with
  | .ok s => decide (s.circuit = nfaAkiaCircuit)
  | .error _ => false

end Dsig.Emit.NfaSlab
