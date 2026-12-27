-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHiding
import PanZk.Zkvm.LastProofHashing
import PanZk.Zkvm.TransparentMachineChild

/-! # The UniformPlan opening of a ZKU1 child

There is one ring-switched evaluation. The folded bank is a word claim,
not a second lane array. Its value contributes η·v to sigma and its sparse
multilinear extension contributes η·W to the terminal weight. We reuse
the native canopy, query, fold, column and grinding checks. -/

namespace PanZk.Zkvm.TransparentHiding

open Dsig.BinField
open PanZk.Zkvm.TransparentVm
open TransparentOpeningRounds TransparentOpeningClaim TransparentOpeningWeight
open TransparentOpeningWhole TransparentOpeningFoldSteps TransparentOpeningBits
open TransparentOpeningQueries (queriesSteps)
open TransparentOpeningPlan (Shape)
open TransparentMults (Parse)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

/-- `UniformPlan::code_point`. The six lane coordinates stay low, the row
moves before the column. -/
def codePoint (f0 : Nat) (z : List V) : List V :=
  z.take 6 ++ z.drop (z.length-f0) ++ (z.drop 6).take (z.length-6-f0)

/-- Each pad has three consecutive limbs in the bank. The layout supplies
each limb's code index. In the field basis their weights are 1,Y,Y². -/
def bankWeight (indices : Array Nat) (q : H) (rs : List V) : M V := do
  let halves ← TransparentWiring.halves rs
  let ts ← q.terms.mapM fun (slot, coeff) => do
    let ws ← (List.range 3).mapM fun i => do
      let x ← halves.at (indices.getD (3*slot+i) 0)
      return (x, bin192.limb i 1)
    mul coeff (← lin 0 ws)
  sum ts

/-- `skipOf` checks the low positions up to `placeBits`. Above them a
given value packs three bits at the same position, one from each drawn
word. In the first triple only the first word is the grinding word.
Its bit is zero exactly for the four values 0, Y, Y² and Y+Y². -/
def grindHigh (sh : Shape) (bits : List (BitsAt bin192)) : M Unit := do
  let some first := bits.head? | return ()
  let y := bin192.limb 1 1
  let z := bin192.limb 2 1
  for x in ← readL (first.high.take (sh.grind-sh.placeBits)) do
    let a ← mul x (← lin y [(x,1)])
    let b ← mul (← lin z [(x,1)]) (← lin (y+z) [(x,1)])
    assertZero (← mul a b)

/-- `verify_inner` with both claims, immediately after the bank fold. -/
def opening (sh : Shape) (root g : Nat) (z : List V) (v : V) (indices : Array Nat) (q : H) : M Unit := do
  let cur := (← get).cur
  let R := LastProofSteps.openingRest sh root 4 cur.apos cur.sblocks g
  let xs ← recv 64
  let (η,α) ← challenge2
  let l ← lanesSteps (z.take 6) xs
  assertEq (l.getD 0 0) v
  let sigma ← startSteps R.colS R.colAt α
  let start ← add sigma (← mul η q.c)
  let c ← TransparentOpeningRounds.stagesSteps 4 sh.folds start
  let cs ← recv (2^sh.final)
  let high ← recv1
  let (tail, last) ← verifyQuadRounds c sh.final
  let rs ← (List.range (z.length-6)).mapM fun t => value (.input 1 (17*(cur.sblocks+1+t)))
  let w ← weightSteps R.tc α (z.drop 6) rs
  let weight ← add w (← mul η (← bankWeight indices q rs))
  let e ← monoSteps tail cs
  assertEq last (← mul (e.getD 0 0) weight)
  if sh.grind == 0 then absorbConst 0 else
    let _ ← absorbFree 1
  let _ ← drawWords (1+R.queries)
  allBitsSteps R.bits
  grindHigh sh R.bits
  queriesSteps cs high R.qs
  tiesSteps R.ties
  constsSteps R.consts
  picksSteps R.picks

structure Circuit where
  header : List Nat
  start : Nat
  publicWords : Nat
  contextBytes : Nat
  prod : Rows
  linear : Rows
  wiring : TransparentWiring.Wiring
  runs : List Nat
  tiling : List TransparentClosing.TSeg
  bank : Array Nat
  sh : Shape

def Circuit.context (c : Circuit) := c.start + c.publicWords + 1
def Circuit.contextWords (c : Circuit) := (c.contextBytes + 7)/8
def Circuit.stated (c : Circuit) := List.range' c.start c.publicWords ++ List.range' c.context c.contextWords

/-- For a partial context word constrain its unused bytes. A single load
spans three words ending at that word, including earlier header words if
necessary. -/
def checkPadding (c : Circuit) : M Unit := do
  if c.contextBytes % 8 != 0 then
    let off := c.context + c.contextWords - 3
    let index := c.publicWords * 64
    let a ← wordBits index 64
    let b ← wordBits (index+64) 64
    let d ← wordBits (index+128) (8*(c.contextBytes%8))
    checkPacked off [a,b,d] 0

def program (c : Circuit) : M (Nat × List (Nat × Nat) × Nat) := do
  let root := c.header.length-4
  TransparentEmit.headerProg c.header fun i => i ≥ root || c.stated.contains i
  let bits ← publicBits c.start c.publicWords c.header
  checkPadding c
  let (word, qs, base) ← wordRun c.prod c.linear c.wiring.bitVars
  let (wires, checks, batchBase, ties) ← wireRun c.wiring c.runs bits base c.start
  let nc := 6 + c.sh.folds.sum + c.sh.final
  let (r, v, residual) ← batch (word :: wires) batchBase nc c.tiling
  let bank ← foldBank (qs ++ checks ++ [residual])
  let lanes := (← get).cur.apos
  let bitsCount := 64*c.publicWords + (if c.contextBytes%8 == 0 then 0 else 128 + 8*(c.contextBytes%8))
  let g := TransparentMachine.upTo 25 (4*bitsCount-1)
  opening c.sh root g (codePoint (c.sh.folds.headD 0) r) v c.bank bank
  return (lanes,ties,3*(batchBase+2*nc))

def parseAll {α : Type} (p : Parse α) (xs : List Nat) : Option α := do
  let (a, []) ← p.run xs | none
  return a

/-- Parse only the explicit single segment shape. Every value in the
wiring is free precisely once and is tied to a public word. -/
def parseCircuitFor (width : Nat) (sh : Shape) (lines : List (List String)) : Option Circuit := do
  let line := fun k => TransparentEmit.shapeLine lines [k]
  let [start, publicWords, contextBytes] ← line "statement" | none
  let header ← line "binding"
  let runs ← line "runs"
  let wiring ← parseAll TransparentWiring.wiring (← line "wiring")
  let (n, nc, tiling) ← parseAll readTiling (← line "tiling")
  let bank := (← line "bank").toArray
  guard (6 ≤ n && n ≤ 40 && nc ≤ 40 && nc == 6+sh.folds.sum+sh.final)
  guard (wiring.ok && wiring.bitVars == n && wiring.segs == [(0,n)])
  guard (wiring.equal.isEmpty && wiring.fixed.isEmpty && wiring.wordCopies.isEmpty &&
    wiring.subwordCopies.isEmpty && wiring.subwordFixed.isEmpty && wiring.stridedCopies.isEmpty && wiring.stridedZeros.isEmpty)
  guard (runs.all (· > 0) && runs.sum == publicWords)
  let (one, slices) := places runs
  guard (one.length == wiring.fixedWords.length && slices.map List.length == wiring.slices.map (·.values.length))
  guard (start ≥ width && start+publicWords+1+(contextBytes+7)/8 + width + 2 == header.length &&
    header.getD (start-1) 0 == publicWords && header.getD (start+publicWords) 0 == contextBytes &&
    header.all (· < 2^64))
  guard (bank.all (· < 2^(nc-6)))
  let prod ← parseAll (readRows (2^(n-6))) (← line "products")
  let linear ← parseAll (readRows (2^(n-6))) (← line "linear")
  return { header, start, publicWords, contextBytes, prod, linear, wiring, runs, tiling, bank, sh }

def parseCircuit := parseCircuitFor 3

/-- The duplex schedule is computed by the programs themselves. -/
def childOf (dir : String) : IO TransparentMachine.Child := do
  let sh ← LastProofSteps.openingShape dir
  let lines := TransparentEmit.rows (← IO.FS.readFile s!"{dir}/shape.txt")
  let some c := parseCircuit sh lines | throw (IO.userError "invalid hiding slab shape")
  let ((lanes, wiring, nw), st) := build {} (program c)
  unless nw == c.bank.size do throw (IO.userError s!"bank has {c.bank.size} words, expected {nw}")
  let some seg := TransparentMachine.lower 2 st.prog | throw (IO.userError "hiding program has no lowering")
  let exports := seg.loads.foldl (fun n l => match l with
    | .word 2 i => max n (i+3)
    | _ => n) 0
  return {
    calls := st.calls, segs := [seg], lanes, wiring, stated := c.stated, exports
    sponges := TransparentOpeningNative.sponges bin192 sh
    aliases := TransparentOpeningNative.aliases bin192 sh }

end PanZk.Zkvm.TransparentHiding
