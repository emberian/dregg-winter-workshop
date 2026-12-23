-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold

/-!
# The programs an L1 program runs to check a batch's proof

A transparent proof of the step book is a list of words, which the transcript absorbs, and the openings of its table. L1
replays the transcript over the words, runs the verifier of each coprocessor and of the claim batch on the absorbed and the
drawn words, and checks the opening. Those verifiers are the straight-line programs (`TransparentRun.VOp F`) that
`TransparentEmit` compiles to regions of a parent book when `F` is `bin320`; here they are written as they are, one step
after another, for a proof over `bin320` (five words a value) or over `bin192` (three). What a program checks of its
streams is `TransparentRun.accepts` in that field.

The verifier is of whatever book the shape is of, so long as its coprocessors are among `TransparentEmit.families`. The book that
checks `.zolean` certificates is such a one, and L1 checks a treasury's admission by it (`SolanaSquaredBook/L1Vault`).

`panzk-zkvm` `solana_squared::l1` reads the file, makes the key L1 holds out of it, and checks that the key's program and
these are one function.
-/

namespace PanZk.Zkvm.SolanaSquared.L1

open PanZk.Zkvm.TransparentRun
open Dsig.BinField

set_option autoImplicit false

def u8 (b : ByteArray) (n : Nat) : ByteArray := b.push n.toUInt8
def u32 (b : ByteArray) (n : Nat) : ByteArray := (List.range 4).foldl (fun b i => u8 b (n >>> (8 * i))) b
def u64 (b : ByteArray) (n : Nat) : ByteArray := (List.range 8).foldl (fun b i => u8 b (n >>> (8 * i))) b

variable {F : ChallengeField}

/-- A field value: whether it is one, and its `F.words` words when it is not. -/
def ext (b : ByteArray) (x : F.E) : ByteArray :=
  if x = 1 then u8 b 1 else
    x.val.foldl (fun b limb => u64 b limb.val) (u8 b 0)

def op (b : ByteArray) : VOp F → ByteArray
  | .input s off => u32 (u8 (u8 b 0) s) off
  | .const c => ext (u8 b 1) c
  | .lin c ts => ts.foldl (fun b (i, k) => ext (u32 b i) k) (u32 (ext (u8 b 2) c) ts.length)
  | .mul x y => u32 (u32 (u8 b 3) x) y
  | .zero x => u32 (u8 b 4) x
  | .word s off w => u64 (u32 (u8 (u8 b 5) s) off) w.toNat

/-- A structured operation: its kind, its steps, its parameters, and the values it reads and leaves. -/
def mark (b : ByteArray) (m : TransparentVm.Mark) : ByteArray :=
  let list (b : ByteArray) (put : ByteArray → Nat → ByteArray) (l : List Nat) := l.foldl put (u32 b l.length)
  list (list (list (u32 (u32 (u8 b m.kind) m.first) m.last) u64 m.params) u32 m.args) u32 m.outs

/-- `verifier.vops` of proofs over `F`, from the shape of a batch over `F` in `dir`. The number of steps, and of each its
first absorbed word, one past its last, its operations and which of them are structured ones; the header's step, which L1 has from the receiver, is not
among them. Then of each varying statement word its places in the header and in the wiring run, and the exports word its
bits are from. -/
def emit (F : ChallengeField) (dir : String) : IO Unit := do
  let { verifier := B, places, bitsAt, .. } ← Fold.shape F dir
  let steps := B.steps.filter (·.name != "header")
  let mut b := u32 ByteArray.empty steps.length
  for s in steps do
    b := u32 (u32 (u32 b s.first) s.last) s.prog.length
    b := s.prog.foldl op b
    b := s.marks.foldl mark (u32 b s.marks.length)
  b := u32 b places.wiring.length
  for ((i, w), j) in places.wiring.zipIdx do
    b := u32 (u32 (u32 b (places.header + i)) w) (bitsAt + TransparentVm.exportWords F * 64 * j)
  IO.FS.writeBinFile s!"{dir}/verifier.vops" b
  IO.println s!"{steps.length} steps over {F.bits} bits, {(steps.map (·.prog.length)).sum} operations, {b.size} bytes"

/-- `ssq-l1-emit <dir> [192|320]`: the programs of proofs over the field of that many bits, `320` when none is named. A
room's shape over `GF(2^192)` is in a directory of its own, since its transcript is another. -/
def main (args : List String) : IO Unit :=
  match args with
  | [dir] | [dir, "320"] => emit bin320 dir
  | [dir, "192"] => emit bin192 dir
  | _ => throw (IO.userError "usage: ssq-l1-emit <dir> [192|320]")

#assert_std_axioms op emit main

end PanZk.Zkvm.SolanaSquared.L1
