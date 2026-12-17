import SolanaLift.Compile.Bushel
import Trjitt.Lcnf.Elf
import PanZk.Bushel.Voice
import PanZk.Bushel.Cap
import PanZk.Bushel.EscrowProg

/-!
# `solana-lift-cell`: the Solana program of a cell class, and the voice's test vectors

`solana-lift-cell <class> <out.elf>` runs trjitt's `compileToElf` on
`SolanaLift.Compile.Bushel.cellProgram sg k p` for the class named `<class>` (`voice`, `cap`,
`escrow`), with `sg`, the number `k` of state words and the operation table `p` taken from the
class's own module, writes the ELF to `out.elf`, and writes `stepBound` of the loaded program in
decimal (or `none` when its control-flow graph has a cycle) on one line to `out.elf.stepbound`.

`solana-lift-cell vectors voice <out>` writes test vectors computed by `Voice.step` itself: one
line per case, four fields separated by `;`:

    <name>;<9 state words>;<15 call words>;<result>

words in decimal separated by spaces, `<result>` either `none` (the tag names no operation) or the
ten cell words `Result.cells` (the state after, then the refusal code). The cases cover every
operation accepted, every refusal reason of `Voice.Why` that some operation can give, and tags
naming no operation. `dreggference/crates/voice-cell-rs/tests/lean_sbpf_voice_litesvm.rs` runs
the ELF on each line in the Solana runtime and compares its cell with the line.
-/

namespace SolanaLiftCell

open PanZk.Bushel PanZk.Bushel.Kit
open Trjitt.Lcnf
open SolanaLift.Compile.Bushel

/-- A class: its signature, its number of state words and its operation table. -/
structure Cls where
  sg : ProgSig
  k : Nat
  prog : BushelProg

/-- The classes by name. The number of state words is the length of a state's cells. -/
def classes : List (String × Cls) :=
  [ ("voice", ⟨Voice.sg, (Voice.St.ofFn fun _ => 0).cells.length, Voice.voiceProg⟩),
    ("cap", ⟨Cap.sg, (Cap.St.ofFn fun _ => 0).cells.length, Cap.capProg⟩),
    ("escrow", ⟨Escrow.sg, (Escrow.St.ofFn fun _ => 0).cells.length, Escrow.escrowProg⟩) ]

def findClass (name : String) : IO Cls :=
  match classes.lookup name with
  | some c => pure c
  | none => throw <| IO.userError
      s!"unknown class {name}; known: {String.intercalate ", " (classes.map Prod.fst)}"

def compileCmd (name path : String) : IO UInt32 := do
  let c ← findClass name
  match compileToElf (cellProgram c.sg c.k c.prog) with
  | .error e => throw <| IO.userError s!"compileToElf {name}: {repr e}"
  | .ok out =>
    IO.FS.writeBinFile path out.elf
    let bound := match stepBound out.prog with
      | some b => s!"{b}"
      | none => "none"
    IO.FS.writeFile (path ++ ".stepbound") (bound ++ "\n")
    IO.println s!"{name}: {out.elf.size} bytes, {out.prog.numSlots} slots, {c.sg.nargs} argument words, {c.sg.ncells} cells ({c.k} state), stepBound {bound} -> {path}, {path}.stepbound"
    pure 0

/-! ## The voice's vectors -/

namespace VoiceVec
open PanZk.Bushel.Voice

def w (n : Nat) : W := BitVec.ofNat 64 n

/-- A state from its sequence number, voice and the first word of its name. -/
def st (seq voice a : W) : St := ⟨seq, voice, ⟨a, 0, 0, 0, 0, 0, 0⟩⟩

/-- A call from its tag, caller, sequence number and first two operand words; the other context
    words are fixed nonzero values the step does not read. -/
def call (tag caller seq p0 p1 : W) : Call :=
  ⟨tag, caller, w 0xac7, w 3, w 9, w 2, seq, w 0xc0, p0, p1, w 0, w 0, w 0, w 0, w 0⟩

def voiceKey : W := w 0x5eed
def other : W := w 0xbeef
def nameA : W := w 0x4e414d45

/-- An open cell at sequence number 5. -/
def open5 : St := st (w 5) voiceKey nameA
def vacant : St := st (w 0) (w 0) (w 0)
def full : St := st maxW voiceKey nameA

def cases : List (String × St × Call) :=
  [ ("open", vacant, call (w 0) voiceKey (w 0) nameA (w 0)),
    ("open, name in the second word", vacant, call (w 0) other (w 0) (w 0) (w 7)),
    ("open on an open cell", open5, call (w 0) voiceKey (w 0) nameA (w 0)),
    ("open signed at a sequence number", vacant, call (w 0) voiceKey (w 1) nameA (w 0)),
    ("open with the zero name", vacant, call (w 0) voiceKey (w 0) (w 0) (w 0)),
    ("say", open5, call (w 1) voiceKey (w 5) (w 11) (w 12)),
    ("say on a vacant cell", vacant, call (w 1) voiceKey (w 0) (w 11) (w 12)),
    ("say at a stale sequence number", open5, call (w 1) voiceKey (w 4) (w 11) (w 12)),
    ("say at the last sequence number", full, call (w 1) voiceKey maxW (w 11) (w 12)),
    ("say by another caller", open5, call (w 1) other (w 5) (w 11) (w 12)),
    ("pass", open5, call (w 2) voiceKey (w 5) other (w 0)),
    ("pass to the zero principal", open5, call (w 2) voiceKey (w 5) (w 0) (w 0)),
    ("pass by another caller", open5, call (w 2) other (w 5) other (w 0)),
    ("pass on a vacant cell", vacant, call (w 2) voiceKey (w 0) other (w 0)),
    ("tag 3", open5, call (w 3) voiceKey (w 5) (w 11) (w 12)),
    ("tag 2^64 - 1", open5, call maxW voiceKey (w 5) (w 11) (w 12)) ]

def words (ws : List W) : String := String.intercalate " " (ws.map fun x => toString x.toNat)

def line (c : String × St × Call) : String :=
  let (name, s, k) := c
  let res := match step k s with
    | none => "none"
    | some r => words r.cells
  s!"{name};{words s.cells};{words k.words};{res}"

end VoiceVec

def vectorsCmd (cls path : String) : IO UInt32 := do
  if cls != "voice" then
    throw <| IO.userError s!"vectors: only the voice class has vectors, not {cls}"
  let text := String.intercalate "\n" (VoiceVec.cases.map VoiceVec.line) ++ "\n"
  IO.FS.writeFile path text
  IO.println s!"voice vectors: {VoiceVec.cases.length} cases -> {path}"
  pure 0

def usage : String :=
  "usage: solana-lift-cell <voice|cap|escrow> <out.elf>\n" ++
  "       solana-lift-cell vectors voice <out>"

end SolanaLiftCell

open SolanaLiftCell in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors", cls, path] => vectorsCmd cls path
  | [name, path] => compileCmd name path
  | _ => IO.eprintln usage; pure 2
