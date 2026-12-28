-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleLeafWires
import PanZk.Zkvm.CycleSpan
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.Transparent320Opening

/-! # Emitting the leaf of the cycle that checks a batch's proof

`cycle-leaf-emit <shape dir>..` reads what `record_cycle_leaf` writes of a room's proof over `GF(2^320)`, builds the programs of
its verifier (`SolanaSquared.Fold.shape` and the opening's) and writes beside it `leaf.spg`, the rows and links of the leaf, and
`leaf.sps`, its transcript and where a prover finds the words, each as words of variable length (`short`). `cycle-leaf-emit --programs <dir>` writes the programs of a tree of
such leaves (`CycleSpan`). -/

namespace PanZk.Zkvm.CycleLeafEmit

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.CycleLeafWires
open PanZk.Zkvm.TransparentOpeningPlan (Shape Layout)
open PanZk.Zkvm.TransparentOpeningNative
open Dsig.BinField

set_option autoImplicit false

local instance (n : Nat) : OfNat bin320.E n := ChallengeField.instOfNatE bin320 n

/-! ## The opening's places in the canopy encoding over five words a value

`TransparentOpeningNative.layout` reads a digest of `F.words + 1` words as two values that overlap in all but two words, and a node's
address as one value. Here a digest is the value of its first five words and its last word alone, and an address three words
alone: a word alone is an eighth of a cell. -/

/-- The words of stream 3 that are read alone beside those of `TransparentOpeningNative.aliases`: of a node's sponge the last word
of each child, the address and the last word of the digest, and of a leaf's the last word of the digest. -/
def lone (sh : Shape) : Array Nat := Id.run do
  let mut out := #[]
  let mut at_ := 0
  for (blocks, dom) in sponges bin320 sh do
    let n := blocks.sum
    out := out ++ (if dom == 0x1B then #[at_ + 5, at_ + 11, at_ + 12, at_ + 13, at_ + 14, at_ + n + 5] else #[at_ + n + 5])
    at_ := at_ + n + 17
  return out

def aliases (sh : Shape) : List (Option Nat) :=
  TransparentOpeningNative.aliases bin320 sh ++ (lone sh).toList.flatMap (alone bin320)

def rest (sh : Shape) (p : Places) : TransparentOpeningWhole.Rest bin320 :=
  let first := (TransparentOpeningNative.aliases bin320 sh).length
  let index : Std.HashMap Nat Nat := (lone sh).zipIdx.foldl (fun m (w, i) => m.insert w (first + 5 * i)) {}
  -- Word `w` of stream 3 alone. A word that is not listed is read past the stream's end, which the wiring refuses.
  let word (w : Nat) : TransparentOpeningQueries.At := (5, index.getD w (2 ^ 40))
  let half (w v : Nat) : TransparentOpeningQueries.At := if v = 0 then (3, w) else word (w + 5)
  let L0 : Layout bin320 := layout sh p
  let L : Layout bin320 := { L0 with
    leaf := fun q s v => half (leafOff bin320 sh q s + symWords bin320 sh s + 1) v
    left := fun q s l v => half (nodeOff bin320 sh q s l) v
    right := fun q s l v => half (nodeOff bin320 sh q s l + 6) v
    dig := fun q s l v => half (nodeOff bin320 sh q s l + 15) v
    nodeAddr := fun q s l =>
      let a := nodeOff bin320 sh q s l + 12
      [(word a, bin320.base s, 0), (word (a + 1), bin320.base (l + 1), 0), (word (a + 2), 0, 1)] }
  { TransparentOpeningPlan.rest sh L Transparent320.dual320 4 0 with
    ties := (List.range sh.folds.length).flatMap fun s =>
      ((List.range (sh.canopy - 1)).flatMap fun d' => (List.range (2 ^ (sh.canopy - (d' + 2)))).flatMap fun i =>
        (List.range 2).flatMap fun v =>
          [(half (canopyOff bin320 sh s (d' + 2) i) v, half (canopyOff bin320 sh s (d' + 1) (2 * i) + 15) v),
           (half (canopyOff bin320 sh s (d' + 2) i + 6) v, half (canopyOff bin320 sh s (d' + 1) (2 * i + 1) + 15) v)]) ++
      (List.range 2).map fun v => ((3, canopyOff bin320 sh s sh.canopy 0 + 15 + v), (0, p.root s + v))
    picks := picks (F := bin320) sh p
    consts := (List.range sh.folds.length).flatMap fun s => (List.range sh.canopy).flatMap fun d' =>
      (List.range (2 ^ (sh.canopy - (d' + 1)))).flatMap fun i =>
        let a := canopyOff bin320 sh s (d' + 1) i + 12
        [(word a, bin320.base s), (word (a + 1), bin320.base (sh.height s - sh.canopy + d' + 1)), (word (a + 2), bin320.base i)] }

def openingShape (dir : String) : IO Shape := do
  let shape := TransparentEmit.rows (← IO.FS.readFile s!"{dir}/shape.txt")
  let line := fun (key : String) => match TransparentEmit.shapeLine shape [key] with
    | some ns => pure ns
    | none => throw (IO.userError s!"shape.txt: no {key} line of numbers")
  let one := fun (key : String) => do
    match ← line key with
    | [n] => pure n
    | _ => throw (IO.userError s!"shape.txt: {key} takes one number")
  let sh : Shape := ⟨← line "opening_folds", ← one "opening_final_vars", ← one "opening_log_inv_rate", ← one "opening_queries",
    ← one "opening_grinding_bits", ← one "opening_canopy_depth", 2⟩
  unless (← one "opening_digest_words") == bin320.words + 1 do throw (IO.userError "shape.txt: a digest is six words")
  unless !sh.folds.isEmpty && sh.folds.all (0 < ·) && (List.range sh.folds.length).all (fun s => sh.canopy ≤ sh.height s) &&
      0 < sh.queries && 0 < sh.canopy && sh.placeBits < 64 do
    throw (IO.userError "shape.txt: an opening has a stage, a query, trees no lower than their canopy, and places of fewer than 64 bits")
  return sh

open SolanaSquared.Fold in
/-- The words of a batch's statement that its leaf states, in the order of a span: the instance, the roots before and after, and the
outputs. Where the run left its result and its fuel are the proof's own, and the other words are the same in every statement. -/
def spanOf (words : Nat) : List Nat :=
  List.range' instAt 4 ++ List.range' preAt 4 ++ List.range' settledAt 4 ++ List.range' outsAt (words - outsAt)

/-- **The child of the shape in `dir`.** -/
def childOf (dir : String) : IO Child := do
  let { verifier, places, words, bitsAt } ← SolanaSquared.Fold.shape bin320 dir
  let sh ← openingShape dir
  let start := verifier.openStart
  let runs := verifier.steps.map (·.prog)
  -- The values the opening is given come after every word of the exports that a run reads, from a multiple of 25 on.
  let read := runs.foldl (fun n p => p.foldl (fun n op => match op with | .input 2 off => max n (off + 5) | _ => n) n) 0
  let given := (read + 24) / 25 * 25
  let p := Transparent320.places sh verifier.rootPos start.cur.apos start.cur.sblocks given
  let op := ((TransparentOpeningWhole.openingWholeProg ⟨sh.folds, verifier.rootLen, sh.final⟩ (rest sh p) start.cur.sblocks
    verifier.claimVars verifier.claimOff).run { cur := start.cur, epos := start.epos }).2
  unless op.cur.apos == verifier.close.cur.apos && op.cur.sblocks == verifier.close.cur.sblocks do
    throw (IO.userError s!"the opening ends at {repr op.cur}, the transcript at {repr verifier.close.cur}")
  unless op.calls == verifier.allCalls.drop start.ncalls do
    throw (IO.userError "the opening's duplex calls are not the native verifier's")
  return {
    progs := runs ++ [op.prog], calls := verifier.allCalls, sponges := sponges bin320 sh, aliases := aliases sh
    lanes := start.cur.apos, wiring := places.wiring.map fun (i, w) => (places.header + i, w)
    bits := (List.range (64 * (SolanaSquared.Fold.varying words).length)).map (bitsAt + 6 * ·) ++
      (List.range (sh.placeBits * drawnWords bin320 sh)).map (given + 5 * ·)
    stated := (spanOf words).map (places.header + ·), trees := sh.folds.length }

/-- A word in as many bytes as it needs: seven bits a byte, the low ones first, the top bit set on all but the last. Most of a
leaf's words are small, and it has millions. -/
def short (b : ByteArray) (w : UInt64) : ByteArray :=
  let rec go : Nat → ByteArray → UInt64 → ByteArray
    | 0, b, _ => b
    | n + 1, b, w => if w < 128 then b.push w.toUInt8 else go n (b.push (w ||| 128).toUInt8) (w >>> 7)
  go 10 b w

/-- `SCL1`. -/
def magic : Nat := 0x314c4353

def evWords : Ev → List Nat
  | .absorb b n => [0, b, n]
  | .word w => [1, w.toNat, 0]
  | .draw b n => [2, b, n]
  | .close => [3, 0, 0]

def Leaf.words (l : Leaf) (state : Nat) : List Nat :=
  [magic, state, l.instances, l.slots.2, l.events.size] ++ l.events.toList.flatMap evWords ++
    l.fills.size :: l.fills.toList.flatMap (fun (w, s, o, n) => [w, s, o, n]) ++
    l.sponges.size :: l.sponges.toList.flatMap fun s => [s.at_, s.words, s.dom, s.inst, s.stride]

def emit (dir : String) : IO Unit := do
  let c ← childOf dir
  for (n, i) in (CycleLeafRows.cellsOf c.progs).zipIdx do IO.println s!"  program {i}: {n} cells"
  match leafOf c with
  | .error e => throw (IO.userError s!"{dir}: {e}")
  | .ok l =>
    IO.FS.writeBinFile s!"{dir}/leaf.spg" (l.piece.words.foldl short .empty)
    IO.FS.writeBinFile s!"{dir}/leaf.sps" ((Leaf.words l c.stated.length).foldl (fun b w => short b w.toUInt64) .empty)
    IO.println s!"{dir}: {c.progs.length} programs, {l.slots} slots, {l.rows} field rows, {l.wordRows} word rows, {l.links} link rules, {c.calls.length} calls, {l.instances} instances for {l.sponges.size} sponges, {c.stated.length} words of state"

/-- The programs of a tree of spans, to `dir`. -/
def emitPrograms (dir : String) : IO Unit := do
  IO.FS.writeBinFile s!"{dir}/cycle_span_join.wprg" (WordCompile.encodeWordCircuitWprg CycleSpan.joinSpan)
  IO.FS.writeBinFile s!"{dir}/cycle_span_join.ports" (CycleSpan.joinPorts.foldl (fun b p => b ++ CycleJournal.encodePort p) .empty)
  IO.FS.writeBinFile s!"{dir}/cycle_span_keep.wprg" (WordCompile.encodeWordCircuitWprg CycleSpan.keepSpan)

def main : List String → IO Unit
  | "--programs" :: dir :: [] => emitPrograms dir
  | dirs => dirs.forM emit

end PanZk.Zkvm.CycleLeafEmit

def main (args : List String) : IO Unit := PanZk.Zkvm.CycleLeafEmit.main args
