import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.PinGate`: the child's public words at the pin challenge

The rows `dsig-sheetpan` registers in the `pin` segment of a compact
successor. They compute

    total = static + alpha ^ power * beta * Σ_{i < count} eq(tau, i) * pin i

from the child statement's `count` public words, the challenges `tau`,
`alpha` and `beta` copied from the `main` segment, and a `static` slot the
line fold binds. `power` is the child's prior claims plus its structured
finals: the pins share the link scale of `UnifiedStepCo::linear_query`,
which comes after the prior claims' and the regions' scales. `Dsig.Sheetpan.PinGateSound.total_eq` proves that every
table satisfying these rows has that total.

Segment 0 of the piece is `main` and segment 1 is `pin`.
-/

namespace Dsig.Sheetpan.PinGate

set_option autoImplicit false

/-- Variables of the `pin` segment: `2 ^ 14` single-slot lanes. -/
def vars : Nat := 23
def slots : Nat := 2 ^ (vars - 9)
/-- The last 64 lanes hold up to 32 challenges, the two mixers, the
    independently bound static answer and the result. -/
def tau : Nat := slots - 64
def alpha : Nat := tau + 32
def beta : Nat := alpha + 1
def static : Nat := beta + 1
def total : Nat := static + 1

/-- Word of child pin `j` in `main`: five words to a slot from slot 128. -/
def pinWord (j : Nat) : Nat := 1024 + (j / 5) * 8 + j % 5

/-- Word of child pin `j` in `pin`: eight words to a slot from lane 0. -/
def packWord (j : Nat) : Nat := 64 * (j / 8) + j % 8

structure Params where
  /-- Number of public words of the child statement. -/
  count : Nat
  /-- The power of `alpha` that scales the pins: the child's prior claims plus its
      structured finals. -/
  power : Nat
  /-- Word in `main` that receives the total. -/
  correctionWord : Nat
  /-- Slots of `main` holding `alpha`, `beta` and the coordinates of `tau`. -/
  alphaIn : Nat
  betaF : Nat
  tauR : List Nat
  deriving Repr

def packs (count : Nat) : Nat := (count + 7) / 8

def gfT (w : Nat) : Term := { slot := 0, gf := some w }

/-- Words of the last slot past the child's count are zero. -/
def padRows (count : Nat) : List Row :=
  (List.range (8 * packs count - count)).map fun k =>
    { start := packs count - 1, count := 1, c := { terms := [gfT ((count + k) % 8)] } }

/-- `dst = lo + tau_k * (lo + hi)` in each of the first `n` eight-slot lanes. -/
def leafRow (n k : Nat) (lo hi : Term) (dst : Nat) : Row :=
  { start := 0, count := n, a := Lin.fixed (tau / 8) k, b := { terms := [lo, hi] },
    c := { terms := [lo, { slot := dst }] }, dst := some 1 }

def leafRows (n : Nat) : List Row :=
  (List.range 4).map (fun j => leafRow n 0 (gfT (2 * j)) (gfT (2 * j + 1)) (1 + j)) ++
  (List.range 2).map (fun j => leafRow n 1 { slot := 1 + 2 * j } { slot := 2 + 2 * j } (5 + j)) ++
  [leafRow n 2 { slot := 5 } { slot := 6 } 7]

def leaves (count : Nat) : Region :=
  { seg := 1, laneVars := vars - 12, slotVars := 3, packed := 1, tailEnd := some (packs count),
    rows := padRows count ++ leafRows (packs count) }

def childT (d : Int) : Term := { slot := 0, lane := .child d }

/-- The lane offset that sends lane `first + live + i` to lane `first + 2 i`. -/
def delta (first live : Nat) : Int := (first : Int) - 2 * ((first + live : Nat) : Int)

/-- One binary fold: `live` values from lane `first` become `(live + 1) / 2`
    values from lane `first + live`. An odd last value has a zero partner. -/
def foldLevel (k first live : Nat) : List Row :=
  let a := Lin.fixed (tau + k)
  let d := delta first live
  let c : Lin := { terms := [{ slot := 0 }, childT d] }
  (if 2 ≤ live then
    [{ start := first + live, count := live / 2, a, b := { terms := [childT d, childT (d + 1)] },
       c, dst := some 0 }] else []) ++
  (if live % 2 = 1 then
    [{ start := first + live + live / 2, count := 1, a, b := { terms := [childT d] },
       c, dst := some 0 }] else [])

def foldRows : Nat → Nat → Nat → Nat → List Row
  | 0, _, _, _ => []
  | fuel + 1, k, first, live =>
    foldLevel k first live ++ foldRows fuel (k + 1) (first + live) ((live + 1) / 2)

/-- First lane of the last level. -/
def foldEnd : Nat → Nat → Nat → Nat
  | 0, first, _ => first
  | fuel + 1, first, live => foldEnd fuel (first + live) ((live + 1) / 2)

/-- Multiply the scale by `alpha ^ (2 ^ bit)` for each set bit of `e`. -/
def scaleRows (e : Nat) : Nat → Nat → Nat → Nat → List Row
  | 0, _, _, _ => []
  | fuel + 1, bit, scale, next =>
    if e.testBit bit then
      { start := next, count := 1, a := Lin.fixed scale, b := Lin.fixed alpha 0 bit,
        c := { terms := [{ slot := 0 }] }, dst := some 0 } ::
        scaleRows e fuel (bit + 1) next (next + 1)
    else scaleRows e fuel (bit + 1) scale next

def scaleEnd (e : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, scale, _ => scale
  | fuel + 1, bit, scale, next =>
    if e.testBit bit then scaleEnd e fuel (bit + 1) next (next + 1)
    else scaleEnd e fuel (bit + 1) scale next

def totalRow (first scale : Nat) : Row :=
  { start := total, count := 1, a := Lin.fixed first, b := Lin.fixed scale,
    c := { terms := [{ slot := 0 }, { slot := 0, lane := .fixed static }] }, dst := some 0 }

def upper (p : Params) : Region :=
  let n := packs p.count
  let first := foldEnd (p.tauR.length - 3) (8 * n) n
  { seg := 1, laneVars := vars - 9, slotVars := 0, tailStart := 8 * n,
    rows := foldRows (p.tauR.length - 3) 3 (8 * n) n ++
      scaleRows p.power 8 0 beta (first + 1) ++
      [totalRow first (scaleEnd p.power 8 0 beta (first + 1))] }

/-- Slot 7 of each eight-slot lane becomes one single-slot lane. -/
def liftLink (count : Nat) : Link :=
  { srcSeg := 1, srcBase := 56, srcStride := 6, dstSeg := 1, dstBase := 64 * packs count,
    dstStride := 3, count := packs count, pairs := (List.range 5).map fun i => (i, i) }

/-! ## The template `dsig-sheetpan` loads

Parameter words: `count, power, correctionWord, alphaIn, betaF, bits`,
then the `bits` slots of `tau` in `main`. -/

def Params.words (p : Params) : List Nat :=
  [p.count, p.power, p.correctionWord, p.alphaIn, p.betaF, p.tauR.length] ++ p.tauR

open Gen

section template
open Gen.Ex

def P (i : Nat) : Ex := .param (.lit i)
def v (i : Nat) : Ex := .var i
def cnt : Ex := P 0
def packsT : Ex := (cnt + 7) / 8
def bitsT : Ex := P 5

def fixedT (lane : Ex) (slot : Ex := 0) (frob : Ex := 0) : TLin :=
  { terms := [{ slot, frob, lane := .fixed lane }] }

/-- Pin `e` of the child: from `main` (five to a slot from slot 128) to
    `pin` (eight to a lane). Chunks of 250 pairs. -/
def pinLinksT : Tmpl :=
  let e : Ex := 250 * v 1 + v 0
  .range ((cnt + 249) / 250) (.one (.link {
    srcSeg := 0
    dstSeg := 1
    pairs := .range (.min (250 * v 0 + 250) cnt - 250 * v 0)
      (.one (1024 + (e / 5) * 8 + e % 5, 64 * (e / 8) + e % 8)) }))

/-- The five limbs of `tau`, `alpha` and `beta` from their slots in `main`. -/
def challengeT : Tmpl :=
  let src : Ex := .ite (.lt (v 1) bitsT) (.param (6 + v 1)) (.ite (.lt (v 1) (bitsT + 1)) (P 3) (P 4))
  let dst : Ex := .ite (.lt (v 1) bitsT) (lit tau + v 1) (lit alpha + v 1 - bitsT)
  .one (.link {
    srcSeg := 0
    dstSeg := 1
    pairs := .range (bitsT + 2) (.range 5 (.one (src * 8 + v 0, dst * 8 + v 0))) })

def gfTT (w : Ex) : TTerm := { slot := 0, gf := some w }

def leafRowT (k : Nat) (lo hi : TTerm) (dst : Ex) : TRow := {
  start := 0
  count := packsT
  a := fixedT (lit (tau / 8)) (lit k)
  b := { terms := [lo, hi] }
  c := { terms := [lo, { slot := dst }] }
  dst := some 1 }

def padRowT : TRow := {
  start := packsT - 1
  count := 1
  c := { terms := [gfTT ((cnt + v 0) % 8)] } }

def leavesR : TRegion := {
    seg := 1
    laneVars := lit (vars - 12)
    slotVars := 3
    packed := 1
    tailEnd := some packsT
    rows := .app (.range (8 * packsT - cnt) (.one padRowT))
      (.app (.range 4 (.one (leafRowT 0 (gfTT (2 * v 0)) (gfTT (2 * v 0 + 1)) (1 + v 0))))
      (.app (.range 2 (.one (leafRowT 1 { slot := 1 + 2 * v 0 } { slot := 2 + 2 * v 0 } (5 + v 0))))
        (.one (leafRowT 2 { slot := 5 } { slot := 6 } 7)))) }

def leavesT : Tmpl := .one (.region leavesR)

def liftL : TLink := {
    srcSeg := 1
    srcBase := 56
    srcStride := 6
    dstSeg := 1
    dstBase := 64 * packsT
    dstStride := 3
    count := packsT
    pairs := .range 5 (.one (v 0, v 0)) }

def liftT : Tmpl := .one (.link liftL)

/-- In a fold step `v 0 = j`, `v 1 = first`, `v 2 = live`. -/
def foldLevelT : Many TRow :=
  let a := fixedT (lit tau + v 0 + 3)
  let c0 : TTerm := { slot := 0, lane := .child (v 1) (2 * (v 1 + v 2)) }
  let c1 : TTerm := { slot := 0, lane := .child (v 1 + 1) (2 * (v 1 + v 2)) }
  .app
    (.when (.lt 1 (v 2)) (.one {
      start := v 1 + v 2
      count := v 2 / 2
      a
      b := { terms := [c0, c1] }
      c := { terms := [{ slot := 0 }, c0] }
      dst := some 0 }))
    (.when (v 2 % 2) (.one {
      start := v 1 + v 2 + v 2 / 2
      count := 1
      a
      b := { terms := [c0] }
      c := { terms := [{ slot := 0 }, c0] }
      dst := some 0 }))

/-- In a scale step `v 0 = bit`, `v 1 = scale`, `v 2 = next`; the exponent is `power`. -/
def scaleRowT : Many TRow :=
  .when (.bit (P 1) (v 0)) (.one {
    start := v 2
    count := 1
    a := fixedT (v 1)
    b := fixedT (lit alpha) 0 (v 0)
    c := { terms := [{ slot := 0 }] }
    dst := some 0 })

/-- After the scale steps `v 0 = scale`, and `v 2 = first` from the folds. -/
def totalRowT : Many TRow :=
  .one {
    start := lit total
    count := 1
    a := fixedT (v 2)
    b := fixedT (v 0)
    c := { terms := [{ slot := 0 }, { slot := 0, lane := .fixed (lit static) }] }
    dst := some 0 }

def upperR : TRegion :=
  let set : Ex := .bit (P 1) (v 0)
  {
    seg := 1
    laneVars := lit (vars - 9)
    slotVars := 0
    tailStart := 8 * packsT
    rows := .iter (bitsT - 3) [8 * packsT, packsT] [v 1 + v 2, (v 2 + 1) / 2] foldLevelT
      (.iter 8 [lit beta, v 0 + 1] [.ite set (v 2) (v 1), .ite set (v 2 + 1) (v 2)]
        scaleRowT totalRowT) }

def upperT : Tmpl := .one (.region upperR)

/-- The enclosing verifier writes the total into `main` itself. -/
def totalLinkT : Tmpl :=
  .one (.link {
    srcSeg := 1
    srcBase := lit (8 * total)
    dstSeg := 0
    dstBase := P 2
    pairs := .range 5 (.one (v 0, v 0))
    copy := false })

/-- The rows and links of the pin gate, in registration order. -/
def template : Tmpl :=
  .app pinLinksT (.app challengeT (.app leavesT (.app liftT (.app upperT totalLinkT))))

end template

def piece (p : Params) : Piece := template.piece p.words

end Dsig.Sheetpan.PinGate
