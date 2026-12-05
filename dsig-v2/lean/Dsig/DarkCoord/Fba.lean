import Dsig.DarkCoord.DispatchBalance
import Dsig.DarkCoord.R1csPlace

/-! # `Dsig.DarkCoord.Fba` — the dark batch auction's relation as three templates

The relation of `crates/dsig-dark-coord/src/dark_fba.rs` (single good, `K = 64` ticks, ties-low
maximum volume, surplus and slot ranking of the marginal orders) over `N` sealed orders, as three
Lean templates placed by `R1csPlace`:

* `headCircuit`: the reference tick `d` (six bits) and one output wire holding it;
* `orderCircuit`: one order. Its private opening (16-bit quantity, 6-bit tick, side, 16-bit
  fill, the owner key as two `u32` limbs, four salt words) is sealed to the public order digest
  from the permuted header state of `(ORDER_TAG, epoch[0], epoch[1], slot)`; an empty quantity
  forces the packed word to zero; the fill is at most the quantity; the key is the public note
  XOR `(packed << 16) | fill`; the fill is full when the order is strictly inside `d`, zero when it
  is strictly outside `d` or outside the public tick; and the running sums (filled per side,
  demand and supply at `d`, strict demand and supply, supply below the tick) and the two
  `marginal_closed` flags (a marginal order after a short marginal order on its side is unfilled)
  advance. It reads `d`, the sums and the flags as interface inputs and writes the new sums and
  flags to nine output wires.
* `tailCircuit`: both filled sums equal the public volume, `min(supply, demand)` is the volume,
  the supply at `d` is not below the strict demand, `d` is the lowest tick with that property,
  and a positive volume is above the supply strictly below the public tick.

Template layout: the parameters are the first wires, the interface inputs the next ones, and the
outputs the last base wires. `batchTape` places the head, the `N` orders and the tail
(`R1csPlace.place`): parameters become the statement's constants, the inputs of each order become
the head's output and the previous order's outputs (constants `0` for the first), and the
products of note bits with opening bits become constant multiples, so that the 39 note-bit
products of an order cost no wires.

Order parameters (`orderNumParams = 63`): `0..15` the permuted header state, `16..21` the digest
limbs, `22 + b` bit `b < 39` of the note, `61` the note's bits from 39 up, `62` the public tick.
Tail parameters: `0` the public volume, `1` the indicator `volume > 0`.
-/

namespace Dsig.DarkCoord.Fba

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.DarkCoord.Dispatch (paramWires saltPairs)
open Dsig.Emit

set_option autoImplicit false

def orderTag : Nat := 0x46424101

/-! ## 1. Pieces -/

/-- `x ⊕ n` for bits: `x + n - 2 n x`. When `n` is a parameter the product is inlined at
    placement. -/
def xorBit (x n : R1csLin) (b : TB) : R1csLin × TB :=
  let p := mulW n x b
  (linSub (linAdd x n) (linScale (Fp61.ofNat 2) p.1), p.2)

/-- `acc + Σ 2^s (x ⊕ n)` over `(x, n, s)`. -/
def xorSum : List (R1csLin × R1csLin × Nat) → R1csLin → TB → R1csLin × TB
  | [], acc, b => (acc, b)
  | (x, n, s) :: rest, acc, b =>
    let p := xorBit x n b
    xorSum rest (linAdd acc (linScale (Fp61.ofNat (2 ^ s)) p.1)) p.2

/-- `acc + (bit ? v : 0)`. -/
def addIf (bit v acc : R1csLin) (b : TB) : R1csLin × TB :=
  let s := selectVal bit v R1csLin.zero b
  (linAdd acc s.1, s.2)

/-- Eligibility of an order at reference tick `r` (`n`-bit comparisons): `strict` (strictly
    inside: a buy above `r`, a sell below it) and `at` (`tick = r`). -/
def eligR (tick buy r : R1csLin) (n : Nat) (b : TB) : (R1csLin × R1csLin) × TB :=
  let higher := ltBounded r tick n b
  let lower := ltBounded tick r n higher.2
  let strict := selectVal buy higher.1 lower.1 lower.2
  ((strict.1, linSub (linSub R1csLin.one higher.1) lower.1), strict.2)

/-- One side's marginal ranking: the filled sum advances; a marginal order (at `d`) on a side
    already closed is unfilled; a short marginal order closes the side. -/
def sideR (side at_ fill short filled closed : R1csLin) (b : TB) : (R1csLin × R1csLin) × TB :=
  let f := addIf side fill filled b
  let marginal := andBit side at_ f.2
  let shut := andBit marginal.1 closed marginal.2
  let b1 := eqZero shut.1 fill shut.2
  let stop := andBit marginal.1 short b1
  let c := orBit closed stop.1 stop.2
  ((f.1, c.1), c.2)

/-- Equate output wires `outs` with forms `vals`. -/
def linEqs : List R1csLin → List R1csLin → TB → TB
  | o :: os, v :: vs, b => linEqs os vs (linEq o v b)
  | _, _, b => b

/-! ## 2. The templates -/

def orderNumParams : Nat := 63
/-- `d`, filled (sell, buy), demand, strict demand, supply, strict supply, earlier supply, closed
    (sell, buy). -/
def numInputs : Nat := 10
def numOutputs : Nat := 9

def inW (np k : Nat) : R1csLin := R1csLin.wire (np + k)
def noteW (j : Nat) : R1csLin := R1csLin.wire (22 + j)

def headB : TB :=
  let d := unpackBits 6 TB.empty
  let o := allocBases 1 d.2
  linEqs o.1 [d.1.2] o.2

/-- The order template's rows before its outputs; returns the nine output forms. -/
def orderBody (b : TB) : List R1csLin × TB :=
  let i := inW orderNumParams
  let d := i 0
  let pTick := R1csLin.wire 62
  let qty := unpackBits 16 b
  let tick := unpackBits 6 qty.2
  let buy := unpackBits 1 tick.2
  let buyL := buy.1.2
  let sell := notBit buyL
  let packed := linAdd (linAdd qty.1.2 (linScale (Fp61.ofNat (2 ^ 16)) tick.1.2))
    (linScale (Fp61.ofNat (2 ^ 22)) buyL)
  let empty := isZeroFromBits qty.1.1 buy.2
  let b1 := eqZero empty.1 packed empty.2
  let fill := unpackBits 16 b1
  let fillL := fill.1.2
  let diff := unpackBits 16 fill.2
  let b2 := linEq (linSub qty.1.2 fillL) diff.1.2 diff.2
  let eqQ := isZeroFromBits diff.1.1 b2
  let short := notBit eqQ.1
  let keys := allocBases 2 eqQ.2
  let k0 := keys.1.getD 0 R1csLin.zero
  let k1 := keys.1.getD 1 R1csLin.zero
  let loTerms := (List.range 16).flatMap fun j =>
    [(fill.1.1.getD j R1csLin.zero, noteW j, j), (qty.1.1.getD j R1csLin.zero, noteW (16 + j), 16 + j)]
  let hiTerms := (List.range 6).map (fun j => (tick.1.1.getD j R1csLin.zero, noteW (32 + j), j)) ++
    [(buyL, noteW 38, 6)]
  let lo := xorSum loTerms R1csLin.zero keys.2
  let hi := xorSum hiTerms (linScale (Fp61.ofNat (2 ^ 7)) (R1csLin.wire 61)) lo.2
  let b3 := linEq k0 lo.1 hi.2
  let b4 := linEq k1 hi.1 b3
  let salts := allocBases 8 b4
  let sealed := sealFromR (paramWires 0 16)
    (pairsFlat ([(packed, R1csLin.zero), (k0, k1)] ++ saltPairs salts.1)) (paramWires 16 6) salts.2
  let e := eligR tick.1.2 buyL d 6 sealed
  let strict := e.1.1
  let at_ := e.1.2
  let b5 := eqZero strict (linSub qty.1.2 fillL) e.2
  let b6 := eqZero (linSub (linSub R1csLin.one strict) at_) fillL b5
  let pe := eligR tick.1.2 buyL pTick 7 b6
  let b7 := eqZero (linSub (linSub R1csLin.one pe.1.1) pe.1.2) fillL pe.2
  let eligible := linAdd strict at_
  let bid := andBit buyL eligible b7
  let demand := addIf bid.1 qty.1.2 (i 3) bid.2
  let ask := andBit sell eligible demand.2
  let supply := addIf ask.1 qty.1.2 (i 5) ask.2
  let bidS := andBit buyL strict supply.2
  let strictD := addIf bidS.1 qty.1.2 (i 4) bidS.2
  let askS := andBit sell strict strictD.2
  let strictS := addIf askS.1 qty.1.2 (i 6) askS.2
  let earlier := ltBounded tick.1.2 pTick 7 strictS.2
  let earlierAsk := andBit sell earlier.1 earlier.2
  let earlierS := addIf earlierAsk.1 qty.1.2 (i 7) earlierAsk.2
  let s0 := sideR sell at_ fillL short (i 1) (i 8) earlierS.2
  let s1 := sideR buyL at_ fillL short (i 2) (i 9) s0.2
  ([s0.1.1, s1.1.1, demand.1, strictD.1, supply.1, strictS.1, earlierS.1, s0.1.2, s1.1.2], s1.2)

def orderB : TB :=
  let pub := allocBases (orderNumParams + numInputs) TB.empty
  let body := orderBody pub.2
  let o := allocBases numOutputs body.2
  linEqs o.1 body.1 o.2

def tailNumParams : Nat := 2

def tailB : TB :=
  let pub := allocBases (tailNumParams + numInputs) TB.empty
  let i := inW tailNumParams
  let volume := R1csLin.wire 0
  let vpos := R1csLin.wire 1
  let b1 := linEq (i 1) volume pub.2
  let b2 := linEq (i 2) volume b1
  let sLtD := ltBounded (i 5) (i 3) 34 b2
  let minSD := selectVal sLtD.1 (i 5) (i 3) sLtD.2
  let b3 := linEq minSD.1 volume minSD.2
  let slope := ltBounded (i 5) (i 4) 34 b3
  let b4 := linEq slope.1 R1csLin.zero slope.2
  let prevLt := ltBounded (i 6) (i 3) 34 b4
  let hasPrev := ltBounded R1csLin.zero (i 0) 7 prevLt.2
  let b5 := eqZero (notBit prevLt.1) hasPrev.1 hasPrev.2
  let erOk := ltBounded (i 7) volume 34 b5
  eqZero vpos (linSub erOk.1 R1csLin.one) erOk.2

def name (s : String) : List UInt8 := s.toByteArray.data.toList

def headCircuit : R1csCircuit := { name := name "dark-fba/head/v1", tape := finish headB 0 1, numParams := 0 }
def orderCircuit : R1csCircuit :=
  { name := name "dark-fba/order/v1", tape := finish orderB 0 1, numParams := orderNumParams }
def tailCircuit : R1csCircuit :=
  { name := name "dark-fba/tail/v1", tape := finish tailB 0 1, numParams := tailNumParams }

/-! ## 3. The batch -/

/-- One order's statement: the permuted header state of its seal, its digest limbs, its note. -/
structure OrderStmt where
  state : List Nat
  digest : List Nat
  note : Nat

structure FbaStmt where
  orders : List OrderStmt
  tick : Nat
  volume : Nat

def OrderStmt.params (o : OrderStmt) (tick : Nat) : List Fp61 :=
  (o.state ++ o.digest ++ bitsOf 39 o.note ++ [o.note / 2 ^ 39, tick]).map Fp61.ofNat

def FbaStmt.tailParams (s : FbaStmt) : List Fp61 :=
  [Fp61.ofNat s.volume, Fp61.ofNat (if 0 < s.volume then 1 else 0)]

/-- The target forms of the last `k` base wires of a placed template. -/
def outForms (t : R1csTape) (p : Placed) (k : Nat) : List R1csLin :=
  (t.baseIds.drop (t.baseIds.length - k)).map p.map

/-- The orders, each placed after the previous one, reading `d` and the previous outputs. -/
def placeOrders (tick : Nat) (d : R1csLin) : List OrderStmt → List R1csLin → Nat → List Placed × List R1csLin × Nat
  | [], prev, next => ([], prev, next)
  | o :: os, prev, next =>
    let p := place orderCircuit.tape ⟨o.params tick, d :: prev, next⟩
    let r := placeOrders tick d os (outForms orderCircuit.tape p numOutputs) p.next
    (p :: r.1, r.2)

/-- The head, the orders and the tail, placed. -/
def batchParts (s : FbaStmt) : List Placed × Nat :=
  let h := place headCircuit.tape ⟨[], [], 0⟩
  let d := (outForms headCircuit.tape h 1).getD 0 R1csLin.zero
  let os := placeOrders s.tick d s.orders ((List.range numOutputs).map fun _ => R1csLin.zero) h.next
  let t := place tailCircuit.tape ⟨s.tailParams, d :: os.2.1, os.2.2⟩
  (h :: os.1 ++ [t], t.next)

/-- The tape the verifier proves against for statement `s`. -/
def batchTape (s : FbaStmt) : R1csTape :=
  let p := batchParts s
  assemble p.1 p.2

end Dsig.DarkCoord.Fba
