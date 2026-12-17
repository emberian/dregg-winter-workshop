-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingPropose

/-!
# `s03-hiding-check`: the S03 hiding checker on one packet's tape

    lake exe s03-hiding-check <tape file>

reads the tape `p3_native_hiding::tests::s03_tape_at_a_fixed_seed` writes
(the verifier's coins of one S03 packet and its 44 statement words), computes
a plan with the proposer of P3HidingPropose.lean, and evaluates each check of
`P3HidingRun.planChecks` at the tabulated spare words, printing its result and
time. The last line is the conjunction, which `acceptsPlan_checks` proves
equal to `acceptsPlan`; when it is `true`, `s03_hiding_checked` gives hiding
at that tape. The exit code is 0 on acceptance and 1 otherwise.

A tape that carries `kernel` lines (the screen's kernel vectors, 512 coefficient
words each) gives the plan those vectors, each paired with every lane vector;
without them the proposer takes its own.

The tape lists the wiring point as the screen orders it, the share coin last;
the checker's `v` has the share coin first. The mask basis is the screen's:
bit `k` of a mask field weighs the element whose coordinate `k / 64` is
`X^(k % 64)`.
-/
namespace Dreggference.Evm.P3HidingRunMain
open Dsig.Piop CommRingOps Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingPlan Dreggference.Evm.P3HidingRun
open Dreggference.Evm.P3HidingPropose

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

def hex (s : String) : Nat := s.foldl (fun n c => 16 * n + hexVal c) 0

def fieldOf (ws : List String) : F :=
  limbs (GF2_64.ofNat (hex (ws.getD 0 ""))) (GF2_64.ofNat (hex (ws.getD 1 "")))
    (GF2_64.ofNat (hex (ws.getD 2 "")))

/-- The values of one packet's tape. -/
structure Tape where
  u : Array F := #[]
  gamma : F := zero
  eta : F := zero
  v : Array F := #[]
  ood : Array (F × Nat) := #[]
  selected : Array Nat := #[]
  low : Array F := #[]
  depth : Nat := 0
  pub : Array (BitVec 64) := #[]
  /-- The screen's kernel vectors, when the tape carries them: 512 words each. -/
  kernels : Array KRow := #[]

def readLine (t : Tape) (line : String) : Tape :=
  match (line.splitOn " ").filter (· ≠ "") with
  | "u" :: ws => { t with u := t.u.push (fieldOf ws) }
  | "gamma" :: ws => { t with gamma := fieldOf ws }
  | "eta" :: ws => { t with eta := fieldOf ws }
  | "v" :: ws => { t with v := t.v.push (fieldOf ws) }
  | ["ood", a, b, c, n] => { t with ood := t.ood.push (fieldOf [a, b, c], n.toNat!) }
  | ["selected", i] => { t with selected := t.selected.push i.toNat! }
  | "low" :: ws => { t with low := t.low.push (fieldOf ws) }
  | ["depth", d] => { t with depth := d.toNat! }
  | ["pub", w] => { t with pub := t.pub.push (BitVec.ofNat 64 (hex w)) }
  | "kernel" :: ws => { t with kernels := t.kernels.push (ws.toArray.map fun x => GF2_64.ofNat (hex x)) }
  | _ => t

/-- The screen's mask basis. -/
def maskBasis (k : Nat) : F :=
  let x := GF2_64.ofNat (2 ^ (k % 64))
  if k < 64 then limbs x zero zero
  else if k < 128 then limbs zero x zero
  else if k < 192 then limbs zero zero x
  else zero

/-- Print a line and flush it, so a long run shows its progress. -/
def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- Run a pure computation inside `IO`, so that the clock reads around it. -/
def timed {α : Type} (label : String) (f : Unit → α) : IO α := do
  let t0 ← IO.monoMsNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  say s!"{label}: {t1 - t0} ms"
  pure a

def run (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let t := (text.splitOn "\n").foldl readLine {}
  say s!"tape {path}: u {t.u.size}, v {t.v.size}, ood {t.ood.size}, selected {t.selected.size}, low {t.low.size}, depth {t.depth}, pub {t.pub.size}"
  let u := t.u.toList
  let v := t.v.back?.getD zero :: (t.v.toList.take 22)
  let ood := t.ood.toList
  let selected := t.selected.toList
  let low := t.low.toList
  let pub := t.pub.toList
  let free ← timed "spare words" fun _ => s03FreeArr pub
  say s!"spare words {(free.toList.filter id).length}, spare blocks {(spareBlocks free).size}"
  let hs ← timed "proposer: high side" fun _ => highSide free v ood selected
  say s!"high rows {hs.rows}, rank {hs.rank}, kernel column {hs.column}"
  let (lows, lowFull) ← timed "proposer: low side" fun _ => lowSide free low
  say s!"every block has low rank 3: {lowFull}"
  let es ← timed "proposer: lane vectors" fun _ => laneVectors low
  say s!"lane vectors {es.length}, generators {64 * es.length}"
  let ds := if t.kernels.isEmpty then #[hs.d] else t.kernels
  say s!"kernel vectors {ds.size} ({if t.kernels.isEmpty then "the proposer's own" else "from the tape"})"
  let pl0 := basePlan hs ds lows es
  let cols ← timed "proposer: generator columns" fun _ => columns pl0 maskBasis pub u t.gamma t.eta v
  let (s, rank) ← timed "proposer: GF(2) elimination" fun _ => solveBits cols (192 * 43)
  say s!"wire rank {rank} of {192 * 43}"
  let pl := withSolve pl0 s
  let mut all := true
  for c in planChecks pl (readFree free) maskBasis pub u t.gamma t.eta v ood selected low do
    let r ← timed s!"check {c.1}" c.2
    say s!"  {c.1} = {r}"
    all := all && r
  say s!"acceptsPlan = {all}"
  pure (if all then 0 else 1)

end Dreggference.Evm.P3HidingRunMain

def main (args : List String) : IO UInt32 :=
  match args with
  | [path] => Dreggference.Evm.P3HidingRunMain.run path
  | _ => do
    IO.eprintln "usage: s03-hiding-check <tape file>"
    pure 2
