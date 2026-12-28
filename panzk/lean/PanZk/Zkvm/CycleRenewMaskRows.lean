-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewLeaf
import PanZk.Zkvm.BankedSpendReceiver
import Dsig.Verifier.FlatCHid

/-! # The seven GF192 queries of the expanded D12 Machine leaf

Read the message and draw ports of the same segment as the Cycle tape.
Keep both the public part and the sparse pad coefficients of each row.
The PCS consumer gets a word value and a weight at its fifteen draws.
A table opening and decoding the deferred row weights are separate
obligations. No private pads are inputs to the reduction.
-/

namespace PanZk.Zkvm.CycleRenewMask

open Dsig.BinField Dsig.Spine Dsig.Category
open Dsig.Sheetpan (Seg)
open Dsig.Verifier.FlatCHid (BH)
open Dsig.Crypto.UniformShippedInstances (machineSpendReserved machineSpend_bank_indices)
open TransparentRun (Streams extAt)
open TransparentVmSumcheck (roundCh quadRounds_snoc rrVal)
open TransparentClosingTiling (prodL twVal)
open TransparentHidingSpec TransparentHidingOpeningSpec
open BankedSpendReceiver (bank publicBits)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

def streams (w : Seg) : Streams := fun t i =>
  if t = 0 then (w (CycleRenewLeaf.message i)).toBitVec
  else (w (CycleRenewLeaf.draw (i / 17) (i % 17))).toBitVec

def run : RunAt bin192 :=
  ⟨⟨102, 0, 20, 16, 20⟩, ⟨425, 48, 49, 12, 1, 107⟩, 602, 71, 149, 21⟩

def wiring : TransparentWiring.Wiring :=
  { bitVars := 20, segs := [(0,20)], slices := [⟨0,1,List.replicate 37 0⟩] }

def tiling : List TransparentClosing.TSeg :=
  let ps := machineSpendReserved.pieces
  [⟨20, 0, List.replicate ps.length [14], ps.zipIdx.map fun (p,i) =>
    ⟨i, 6+p.freeVars, p.comWordOff >>> p.freeVars, [.block p.freeVars p.logWordOff]⟩⟩]

def slots := List.range' 1344 173
def valueSlot : Nat := 1517

def weight (w : Seg) : bin192.E :=
  K192.ofWords (w (8*valueSlot)).toNat (w (8*valueSlot+1)).toNat (w (8*valueSlot+2)).toNat

def konst (w : Seg) : bin192.E :=
  K192.ofWords (w (8*valueSlot+3)).toNat (w (8*1515)).toNat (w (8*1516)).toNat

def statement (w : Seg) := (List.range 37).map fun j => (streams w) 0 (439+j)

structure Q where
  c : bin192.E
  ts : List (Nat × bin192.E)

namespace Q

def plus (q p : Q) : Q := ⟨q.c + p.c, q.ts ++ p.ts⟩
def scale (q : Q) (r : bin192.E) : Q := ⟨q.c * r, q.ts.map fun t => (t.1, t.2 * r)⟩
def fixed (c : bin192.E) : Q := ⟨c, []⟩
def pad (x : bin192.E) (i : Nat) : Q := ⟨x, [(i,1)]⟩

def read (S : Streams) (a i : Nat) := pad (extAt S 0 a) i

def eval (m : Pads bin192) (q : Q) := evalTermsVal m q.c q.ts

/-- A carried query in the flat verifier. The public part is retained
even when all the coefficients happen to vanish at this draw. -/
def handle (q : Q) : BH bin192.E := ⟨true, q.c, fun m => q.eval m⟩

/-- In GF192 the four interpolation denominators coincide. The base
field element 6 is X(X+1), with X the word 2. -/
def inv6 : bin192.E := bin192.base 0x7ffffffffffffffb

def cubic (S : Streams) (a i : Nat) (r : bin192.E) (q : Q) : Q :=
  let t := 1 * r * (r+1) * inv6
  let u := t * (r + bin192.base 2)
  (((q.scale ((1+t)*r)).plus ((read S a i).scale (1+t))).plus
    ((read S (a+3) (i+1)).scale (t+u))).plus ((read S (a+6) (i+2)).scale u)

def outer (S : Streams) (a b : Nat) : Nat → Q
  | 0 => fixed 0
  | n+1 => cubic S (a+9*n) (3*n) (roundCh S b n) (outer S a b n)

def quads (S : Streams) (a b i : Nat) (init : Q) : Nat → Q
  | 0 => init
  | n+1 =>
    let r := roundCh (F := bin192) S b n
    (((quads S a b i init n).scale r).plus (read S (a+6*n) (i+2*n))).plus
      ((read S (a+6*n+3) (i+2*n+1)).scale (r+r*r))

def combine (l : bin192.E) : List Q → Q
  | [] => fixed 0
  | q :: qs => q.plus ((combine l qs).scale l)

end Q

/-! ## Word rows, product seal, one public slice and the claim batch -/

open Q (read fixed)

def wordQs (S : Streams) (k wt : bin192.E) : List Q :=
  let A := run.word
  let a := read S 284 60
  let b := read S 287 61
  let c := read S 290 62
  let v := read S 413 103
  let ab := read S 416 104
  let z := A.z S
  let e := A.e S
  let g := A.gamma S
  let abc := (a.plus (b.scale g)).plus (c.scale (g*g))
  let eq := Sumcheck.eqEval (A.tau S) (A.r S)
  [(Q.outer S 104 4 20).plus ((c.plus ab).scale eq),
   ((Q.quads S 293 27 63 abc 20).plus (fixed (k * prodL (A.rho S)))).plus (v.scale wt),
   (a.scale e).plus (read S 422 105),
   ((b.scale z).plus (ab.scale e)).plus (read S 419 106)]

def wirePoint (S : Streams) : List bin192.E := (List.range 20).map (roundCh S 51)

def wireQs (S : Streams) (bv : List (List bin192.E)) : List Q :=
  let r := run.wire.r S
  let share := read S 476 107
  [(fixed (wireTarget wiring [37] r bv)).plus share,
   (Q.quads S 479 51 108 share 20).plus
     ((read S 599 148).scale (wireWeight wiring r (wirePoint S)))]

def batchQ (S : Streams) : Q :=
  let g := run.gamma S
  let start := Q.combine g [read S 603 103, read S 606 148]
  let tw := fun z => twVal z (run.point S) (some tiling)
  let wt := foldQ g [tw (run.word.rho S), tw (wirePoint S)]
  (Q.quads S 609 72 149 start 21).plus (fixed (wt * extAt S 0 735))

def queries (w : Seg) : List Q :=
  let S := streams w
  wordQs S (konst w) (weight w) ++ wireQs S (publicBits (statement w)) ++ [batchQ S]

def folded (w : Seg) := Q.combine (run.lambda (streams w)) (queries w)

abbrev Terms := List (Nat × bin192.E)

/-- Accumulate every occurrence, with its own power of lambda. -/
def coeff (ts : Terms) (i : Nat) : bin192.E :=
  ts.foldr (fun t a => if t.1 = i then t.2 + a else a) 0

def cells (ts : Terms) (n : Nat) : Terms :=
  (List.range n).map fun i => (i, coeff ts i)

def coalesced (w : Seg) := cells (folded w).ts 191

def rs (w : Seg) : List bin192.E := (List.range 15).map (roundCh (streams w) 95)

def bankValue (w : Seg) := (folded w).c

def bankTerms (w : Seg) := bankTerms192 bank (coalesced w)

def bankWeight (w : Seg) := bankWeightVal bank (coalesced w) (rs w)

end PanZk.Zkvm.CycleRenewMask
