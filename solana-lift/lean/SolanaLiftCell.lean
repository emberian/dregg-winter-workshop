import SolanaLift.Compile.Cells
import SolanaLift.Compile.Principal
import Trjitt.Lcnf.Elf

/-!
# `solana-lift-cell`: the Solana programs of the cell classes and of the principal registry, and
the voice's test vectors

`solana-lift-cell <class> <registry> <out.elf>` runs trjitt's `compileToElf` on the program of
the class named `<class>` (`voiceCell`, `capCell`, `escrowCell` of `SolanaLift.Compile.Cells`)
for the principal registry's program at the address `<registry>`, writes the ELF to `out.elf`,
and writes `stepBound` of the loaded program in decimal (or `none` when its control-flow graph
has a cycle) on one line to `out.elf.stepbound`. `solana-lift-cell registry <root> <out.elf>`
does the same for the registry's program `Principal.regProgram` with its root account at
`<root>`. An address is its 32 bytes in 64 hex digits; `Addr.a` is the little-endian word of
bytes `0 .. 7`.

`solana-lift-cell vectors voice <cell> <first> <second> <slot> <out>` writes test vectors
computed by `Voice.step` itself for the cell account at the address `<cell>`, two registered
principals with the words `<first>` and `<second>`, and the Clock at slot `<slot>`: one line
per case, five fields separated by `;`:

    <name>;<9 state words>;<15 call words>;<step>;<program>

words in decimal separated by spaces. `<step>` is `none` (the tag names no operation) or the ten
cell words `Result.cells` (the state after, then the refusal code). `<program>` is what the
cell's program does with the call: `ok`, `code 1` when the step is `none`, or `code 18` when the
step leaves an open cell whose name is not the cell account's address (`cellPost`). Every call
is one a cell's program takes past `cellPre`: `caller` is a principal's word, `actor = caller`,
`floor = 0`, `ceil = 2^64 - 1`, `co = 0`, `era` the slot. Open states and opening calls name the
cell by its address. The cases cover every operation accepted, every refusal reason of
`Voice.Why` that some operation can give, an open naming another cell, and two tags naming no
operation. `dreggference/crates/voice-cell-rs/tests/lean_sbpf_voice_litesvm.rs` runs the ELFs on
each line in the Solana runtime and compares the cell with the line.
-/

namespace SolanaLiftCell

open PanZk.Bushel PanZk.Bushel.Kit
open Trjitt.Lcnf
open SolanaLift.Compile.Bushel

/-! ## Arguments -/

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- An address from its 32 bytes in 64 hex digits: word `i` is bytes `8 i .. 8 i + 7`,
    little-endian. -/
def parseAddr (s : String) : IO Addr := do
  let ds ← match s.toList.mapM hexDigit? with
    | some ds => pure ds.toArray
    | none => throw <| IO.userError s!"address {s}: not hex"
  unless ds.size == 64 do throw <| IO.userError s!"address {s}: {ds.size} hex digits, not 64"
  let byte (i : Nat) : Nat := 16 * ds[2 * i]! + ds[2 * i + 1]!
  let word (k : Nat) : UInt64 :=
    UInt64.ofNat <| (List.range 8).foldr (fun j acc => acc * 256 + byte (8 * k + j)) 0
  pure ⟨word 0, word 1, word 2, word 3⟩

def parseWord (what s : String) : IO W :=
  match s.toNat? with
  | some n => if n < 2 ^ 64 then pure (BitVec.ofNat 64 n)
      else throw <| IO.userError s!"{what} {s}: not a 64-bit word"
  | none => throw <| IO.userError s!"{what} {s}: not a decimal number"

/-! ## Programs -/

/-- A program by name: its signature (for the summary line) and its `LcnfFun` for an address. -/
structure Prog where
  sg : ProgSig
  fn : Addr → LcnfFun

/-- The cell classes, compiled for the registry's address. -/
def classes : List (String × Prog) :=
  [ ("voice", ⟨Voice.sg, voiceCell⟩), ("cap", ⟨Cap.sg, capCell⟩),
    ("escrow", ⟨Escrow.sg, escrowCell⟩) ]

def compileCmd (name : String) (p : Prog) (addr : Addr) (path : String) : IO UInt32 := do
  match compileToElf (p.fn addr) with
  | .error e => throw <| IO.userError s!"compileToElf {name}: {repr e}"
  | .ok out =>
    -- `hframe` of `cell_bpfExecute` and `register_bpfExecute`.
    unless frameWords (p.fn addr) == 0 do
      throw <| IO.userError s!"{name}: the compiler keeps {frameWords (p.fn addr)} words in the stack frame"
    IO.FS.writeBinFile path out.elf
    let bound := match stepBound out.prog with
      | some b => s!"{b}"
      | none => "none"
    IO.FS.writeFile (path ++ ".stepbound") (bound ++ "\n")
    IO.println s!"{name}: {out.elf.size} bytes, {out.prog.numSlots} slots, {p.sg.nargs} argument words, {p.sg.ncells} cells, stepBound {bound} -> {path}, {path}.stepbound"
    pure 0

/-! ## The voice's vectors -/

namespace VoiceVec
open PanZk.Bushel.Voice

def w (n : Nat) : W := BitVec.ofNat 64 n

/-- What a vector is computed for: the cell account's address, the words of two registered
    principals and the Clock's slot. -/
structure Ctx where
  cell : Addr
  first : W
  second : W
  slot : W

/-- A name whose first four words are an address and the other three zero. -/
def addrName (x : Addr) : Name :=
  ⟨w x.a.toNat, w x.b.toNat, w x.c.toNat, w x.d.toNat, 0, 0, 0⟩

/-- The call `cellPre` admits from the principal `caller`: its own grant, no second signer, at
    the Clock's slot; operands `ops`, then zeros. -/
def call (x : Ctx) (tag caller seq : W) (ops : List W) : Call :=
  let p (i : Nat) := ops.getD i 0
  ⟨tag, caller, caller, 0, maxW, x.slot, seq, 0, p 0, p 1, p 2, p 3, p 4, p 5, p 6⟩

def nameOps (n : Name) : List W := [n.a, n.b, n.c, n.d, n.e, n.f, n.g]

def cases (x : Ctx) : List (String × St × Call) :=
  let me := addrName x.cell
  let elsewhere := addrName { x.cell with a := x.cell.a ^^^ 1 }
  let open5 : St := ⟨w 5, x.first, me⟩
  let vacant : St := ⟨0, 0, Name.zero⟩
  let full : St := ⟨maxW, x.first, me⟩
  let c := call x
  [ ("open", vacant, c 0 x.first 0 (nameOps me)),
    ("open by the second principal", vacant, c 0 x.second 0 (nameOps me)),
    ("open naming another cell", vacant, c 0 x.first 0 (nameOps elsewhere)),
    ("open on an open cell", open5, c 0 x.first 0 (nameOps me)),
    ("open signed at a sequence number", vacant, c 0 x.first 1 (nameOps me)),
    ("open with the zero name", vacant, c 0 x.first 0 []),
    ("say", open5, c 1 x.first 5 [w 11, w 12]),
    ("say on a vacant cell", vacant, c 1 x.first 0 [w 11, w 12]),
    ("say at a stale sequence number", open5, c 1 x.first 4 [w 11, w 12]),
    ("say at the last sequence number", full, c 1 x.first maxW [w 11, w 12]),
    ("say by another caller", open5, c 1 x.second 5 [w 11, w 12]),
    ("pass", open5, c 2 x.first 5 [x.second]),
    ("pass to the zero principal", open5, c 2 x.first 5 []),
    ("pass by another caller", open5, c 2 x.second 5 [x.second]),
    ("pass on a vacant cell", vacant, c 2 x.first 0 [x.second]),
    ("tag 3", open5, c 3 x.first 5 [w 11, w 12]),
    ("tag 2^64 - 1", open5, c maxW x.first 5 [w 11, w 12]) ]

/-- What the cell's program does after `cellPre` passes: `reject` aborts with code `1`; an
    accepted call is checked by `cellPost`, which unless the sequence word is zero requires the
    name to be the cell account's address. -/
def program (x : Ctx) : Option Result → String
  | none => s!"code {rejectCode}"
  | some r => if r.st.seq != 0 && r.st.self != addrName x.cell then "code 18" else "ok"

def words (ws : List W) : String := String.intercalate " " (ws.map fun x => toString x.toNat)

def line (x : Ctx) (c : String × St × Call) : String :=
  let (name, s, k) := c
  let r := step k s
  let res := match r with
    | none => "none"
    | some r => words r.cells
  s!"{name};{words s.cells};{words k.words};{res};{program x r}"

end VoiceVec

def vectorsCmd (cls cell first second slot path : String) : IO UInt32 := do
  if cls != "voice" then
    throw <| IO.userError s!"vectors: only the voice class has vectors, not {cls}"
  let x : VoiceVec.Ctx := ⟨← parseAddr cell, ← parseWord "principal" first,
    ← parseWord "principal" second, ← parseWord "slot" slot⟩
  let cs := VoiceVec.cases x
  IO.FS.writeFile path (String.intercalate "\n" (cs.map (VoiceVec.line x)) ++ "\n")
  IO.println s!"voice vectors: {cs.length} cases -> {path}"
  pure 0

def usage : String :=
  "usage: solana-lift-cell <voice|cap|escrow> <registry program address, 64 hex digits> <out.elf>\n" ++
  "       solana-lift-cell registry <root account address, 64 hex digits> <out.elf>\n" ++
  "       solana-lift-cell vectors voice <cell address> <principal word> <second principal word> <slot> <out>"

end SolanaLiftCell

open SolanaLiftCell in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors", cls, cell, first, second, slot, path] => vectorsCmd cls cell first second slot path
  | ["registry", root, path] =>
    compileCmd "registry" ⟨SolanaLift.Compile.Principal.regSg,
      SolanaLift.Compile.Principal.regProgram⟩ (← parseAddr root) path
  | [name, reg, path] =>
    match classes.lookup name with
    | some p => compileCmd name p (← parseAddr reg) path
    | none => IO.eprintln usage; pure 2
  | _ => IO.eprintln usage; pure 2
