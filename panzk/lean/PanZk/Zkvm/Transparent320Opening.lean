-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.HidingRows
import PanZk.Zkvm.Transparent320Bank
import PanZk.Zkvm.TransparentHidingOpening

/-! # The wallet's merged ZKU1 opening as a static verifier

Only the witness expands. Every query follows a complete addressed path
to the six transcript words (a depth-zero canopy). The two overlapping
five-word windows cover the digest. Each node's three-word address has
its own zero-extended load so it never consumes two words of the hash.
No count, sibling, challenge or path from a proof enters the key. -/

namespace PanZk.Zkvm.Transparent320

open Dsig.BinField
open TransparentVm TransparentOpeningRounds TransparentOpeningClaim TransparentOpeningWeight
open TransparentOpeningPlan TransparentOpeningBits TransparentOpeningNative
open TransparentOpeningQueries (queriesSteps)
open TransparentHiding (Circuit)

set_option autoImplicit false

local instance (n : Nat) : OfNat bin320.E n := ChallengeField.instOfNatE bin320 n

def dual320 : List (List bin320.E) :=
  (List.range 5).map fun b => (Dsig.Spine.BinPcsVerify.dualYFrob b).map fun m =>
    bin320.ofLimbs ((List.range 5).map fun i => (m >>> i) % 2)

def nodeCount (sh : Shape) (s : Nat) := ((List.range s).map sh.height).sum

def addressBase (sh : Shape) (q s l : Nat) :=
  5 * (sh.queries * aliasCount bin320 sh + q * nodeCount sh sh.folds.length + nodeCount sh s + l)

def aliases320 (sh : Shape) : List (Option Nat) :=
  aliases bin320 sh ++ (List.range sh.queries).flatMap fun q =>
    (List.range sh.folds.length).flatMap fun s => (List.range (sh.height s)).flatMap fun l =>
      let a := nodeOff bin320 sh q s l + 12
      [some a, some (a+1), some (a+2), none, none]

def places (sh : Shape) (root a b g : Nat) : Places where
  drawn := 17 * (b + 1 + sh.folds.sum + sh.final)
  coin t := 17 * (b + 1 + t)
  given i := g + 5*i
  root s := if s = 0 then root else a + 320 + stagesWords 5 6 (sh.folds.take s)
  alias := 5

def layout320 (sh : Shape) (p : Places) : Layout bin320 :=
  { layout sh p with
    bit i k := (2, p.given (64*i+k))
    nodeAddr q s l := [((5, addressBase sh q s l), bin320.ofLimbs [s,l+1,0], bin320.limb 2 1)] }

/-- Decompose all 64 bits. The final window overlaps the preceding one
if necessary, so no load reads beyond the last drawn word. Omitting the
low grinding bits forces them to zero even above the tree height. -/
def bits320 (sh : Shape) (L : Layout bin320) (j : Nat) : BitsAt bin320 :=
  let start := min (5*j) (sh.queries+1-5)
  let skip := fun i => if start+i = 0 then sh.grind else 0
  { word := L.drawn + start
    low := (List.range 5).map fun i => (List.range' (skip i) (64-skip i)).map (L.bit (start+i))
    slot := (List.range 5).map fun i => bin320.limb i (2 ^ skip i)
    high := [], xc := bin320.base 2, top := 0 }

def rest320 (sh : Shape) (p : Places) : TransparentOpeningWhole.Rest bin320 :=
  let L := layout320 sh p
  { TransparentOpeningPlan.rest sh L dual320 4 0 with
    bits := (List.range ((sh.queries + 5)/5)).map (bits320 sh L) }

def laneCoins : VM bin320 (List V × V × V) := do
  let xs ← recv 64
  let (η, α) ← challenge2
  return (xs, η, α)

def paths320 (sh : Shape) (p : Places) (cs : List V) (high : V) : VM bin320 Unit := do
  let R := rest320 sh p
  allBitsSteps R.bits
  queriesSteps cs high R.qs

def opening (sh : Shape) (root g : Nat) (z : List V) (v : V) (bank : Array Nat)
    (q : TransparentHiding.H) : VM bin320 Unit := do
  let cur := (← get).cur
  let p := places sh root cur.apos cur.sblocks g
  let R := rest320 sh p
  let (xs, η, α) ← laneCoins
  let l ← lanesSteps (z.take 6) xs
  assertEq (l.getD 0 0) v
  let sigma ← startSteps R.colS R.colAt α
  let start ← joinClaim sigma η q.c
  let c ← TransparentOpeningRounds.stagesSteps 6 sh.folds start
  let cs ← recv (2^sh.final)
  let high ← recv1
  let (tail, last) ← verifyQuadRounds c sh.final
  let rs ← (List.range (z.length-6)).mapM fun t => value (.input 1 (17*(cur.sblocks+1+t)))
  let w ← weightSteps R.tc α (z.drop 6) rs
  let bw ← bankStep bank (q.terms.map Prod.fst) (q.terms.map Prod.snd) rs
  let weight ← joinClaim w η bw
  let e ← monoSteps tail cs
  assertEq last (← mul (e.getD 0 0) weight)
  if sh.grind == 0 then absorbConst 0 else
    let _ ← absorbFree 1
  let _ ← drawWords (1+R.queries)
  paths320 sh p cs high

def program (c : Circuit) : VM bin320 (Nat × List (Nat × Nat) × Nat × Bool) := do
  let root := c.header.length-6
  TransparentEmit.headerProg c.header fun i => i ≥ root || c.stated.contains i
  let bits ← TransparentHiding.publicBits c.start c.publicWords c.header
  let (word, qs, base) ← TransparentHiding.wordRun c.prod c.linear c.wiring.bitVars
  let (wires, checks, batchBase, ties) ← TransparentHiding.wireRun c.wiring c.runs bits base c.start
  let nc := 6 + c.sh.folds.sum + c.sh.final
  let (r, v, residual) ← TransparentHiding.batch (word :: wires) batchBase nc c.tiling
  let bank ← TransparentHiding.foldBank (qs ++ checks ++ [residual])
  let lanes := (← get).cur.apos
  opening c.sh root (6*64*c.publicWords) (TransparentHiding.codePoint (c.sh.folds.headD 0) r) v c.bank bank
  let nw := 5*(batchBase+2*nc)
  return (lanes, ties, nw, bank.terms.all fun t => 5*t.1+4 < c.bank.size)

open Dsig.ConcreteSecurity.BinPcsPlan (Row hidingRows hidingRows_opening)
open Dsig.Spine.BinPcsVerify (descriptorWords lbl leNat chunks)

/-- The statement binds the PCS descriptor before the public input.
Match both the verifier schedule and these actual absorbed words
against the same certified hiding row. -/
def rowPrefix (r : Row) : List Nat :=
  let header := fun s =>
    let b := lbl s
    b.length :: (chunks 8 b).map leNat
  [Dsig.Spine.BinPcsVerify.Transcript.formatWord] ++
    header "dsig-slab/slab-circuit/transcript/v1" ++ header "dsig-spine/zk/pcs/uniform/v1" ++
    descriptorWords (.turboShake 48) r

def matchesRow (sh : Shape) (header : List Nat) (r : Row) : Bool :=
  r.target == .qrom128 && r.bitVars == 6+sh.folds.sum+sh.final && r.logInvRate == sh.rate &&
  r.powBits == sh.grind && r.queries == sh.queries && r.finalVars == sh.final && r.folds == sh.folds &&
  header.take (rowPrefix r).length == rowPrefix r

def approved (sh : Shape) (header : List Nat) : Bool :=
  hidingRows.any (matchesRow sh header)

theorem approved_opening {sh : Shape} {header : List Nat} (h : approved sh header = true) :
    ∃ r ∈ hidingRows, matchesRow sh header r = true ∧ r.target = .qrom128 ∧ r.OpeningSound := by
  obtain ⟨r,hr,hm⟩ := List.any_eq_true.mp h
  refine ⟨r,hr,hm,?_,(hidingRows_opening r hr).1⟩
  simp only [matchesRow, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.1.1.1.1.1.1.1

#assert_std_axioms approved_opening

-- Exercise every eligible row. Even changing the query count in both
-- the schedule and the absorbed descriptor must fail registration.
#guard hidingRows.all fun r =>
  if r.target != .qrom128 then true else
  let sh : Shape := ⟨r.folds, r.finalVars, r.logInvRate, r.queries, r.powBits, 0, 2⟩
  let fewer := { sh with queries := r.queries - 1 }
  approved sh (rowPrefix r) && !approved fewer (rowPrefix r) &&
    !approved fewer (rowPrefix { r with queries := fewer.queries })


def circuit (lines : List (List String)) : Option Circuit := do
  let some [rate, grind, queries, final, 6] := TransparentEmit.shapeLine lines ["standard128"] | none
  let folds ← TransparentEmit.shapeLine lines ["folds"]
  let sh : Shape := ⟨folds, final, rate, queries, grind, 0, 2⟩
  guard (!folds.isEmpty && folds.all (· > 0) && queries ≥ 4 && grind < 64 && sh.placeBits < 64)
  let c ← TransparentHiding.parseCircuitFor 5 sh lines
  guard (c.contextBytes == 32 && c.publicWords == 37 && !c.wiring.legacyFlat)
  guard (approved sh c.header && c.header.getD (c.header.length-7) 0 == 1)
  guard (c.bank.toList.eraseDups.length == c.bank.size)
  return c

end PanZk.Zkvm.Transparent320
