-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingRun

/-!
# A proposer for the S03 hiding certificate

`P3HidingRun.s03_hiding_checked` needs a `P3HidingPlan.Plan` that the checker
accepts at the packet's tape. This module computes one from the tape, by the
procedure of the screen `p3_native_hiding::rank`, keeping the solutions the
screen only counts. Nothing here carries a proof obligation: the checker
verifies whatever it proposes, and the hiding theorem holds for every plan
the checker accepts.

* **High side** (`highSide`, the screen's `high` and `kernel`). The opening's
  rows on the 512 high positions are restricted to the share-pair columns
  `r[i] + r[256 + i]` and the columns `r[g]` of the entirely spare blocks `g`,
  and eliminated over `K` with the rows themselves carried alongside. The
  kernel vector is the screen's: the last non-pivot column of an odd spare
  block, laid out as `x[i]` on both shares of block `i` plus `x[256 + k]` on
  spare block `k`. The high vector of position `p` solves the restricted
  system for the row values at `p`, laid out the same way.
* **Low side** (`lowSide`). Per block, the three `K` coordinates of the low
  equality weights on the block's spare words, eliminated against the unit
  vectors: `low g c` has fold the `c`-th coordinate unit.
* **Lane vectors** (`laneVectors`, the screen's `filtered`). The first fold
  `eq(low[0:4])` on lanes 4 to 15 of a 16-lane group has three pivots; every
  other lane `i` of every group gives `e_i + Σ_k a[k][i] e_(piv k)`, whose
  fold vanishes.
* **Solve bits** (`solveBits`). The packed wiring fields of the generators,
  from `Plan.colOf` as the checker computes them, eliminated over GF(2) with
  the generator combinations carried alongside: row `j` of the result is a
  combination whose fields are wire bit `j`.
-/
namespace Dreggference.Evm.P3HidingPropose
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3HidingOpening Dreggference.Evm.P3HidingCert
open Dreggference.Evm.P3HidingWeights Dreggference.Evm.P3HidingPlan Dreggference.Evm.P3HidingRun
open Dreggference.Evm.P3OrdinaryTape (tab)

/-- A row of elements of `K`. -/
abbrev KRow := Array GF2_64

def kget (r : KRow) (i : Nat) : GF2_64 := r.getD i zero

/-- Gauss–Jordan elimination over `K` with pivots in the columns below
`stop`: a pivot row is scaled to one at its pivot, where every other row is
then zero. The reduced rows and the pivot columns, in row order. -/
def reduceUpto (m0 : Array KRow) (stop : Nat) : Array KRow × Array Nat := Id.run do
  let mut m := m0
  let mut piv : Array Nat := #[]
  for h in [0:stop] do
    let k := piv.size
    let mut sel := m.size
    for i in [k:m.size] do
      if kget (m.getD i #[]) h != zero then
        sel := i
        break
    if sel < m.size then
      m := m.swapIfInBounds k sel
      let pr0 := m.getD k #[]
      let inv := GF2_64.inv (kget pr0 h)
      let pr := pr0.map fun x => mul x inv
      m := m.set! k pr
      for i in [0:m.size] do
        let ri := m.getD i #[]
        let c := kget ri h
        if i != k && c != zero then
          m := m.set! i (Array.zipWith (fun a b => add a (mul c b)) ri pr)
      piv := piv.push h
  return (m, piv)

/-- The blocks of the first share whose 256 words are all spare. -/
def spareBlocks (free : Array Bool) : Array Nat :=
  ((List.range 256).filter fun g => (List.range 256).all fun l => readFree free (256 * g + l)).toArray

/-- What the high side proposes, with the screen's numbers. -/
structure HighSide where
  d : KRow
  high : Array KRow
  rows : Nat
  rank : Nat
  /-- The kernel column, numbered as the screen's report numbers it. -/
  column : Nat

def highSide (free : Array Bool) (v : List F) (ood : List (F × Nat)) (selected : List Nat) :
    HighSide :=
  let rows := ((highRowsK ((v.drop 15) ++ [v.headD zero]) ood selected).map tab512).toArray
  let fb := spareBlocks free
  let n := 256 + fb.size
  let aug := rows.map fun r =>
    (Array.ofFn (n := 256) fun i => add (kget r i.val) (kget r (i.val + 256))) ++ fb.map (kget r) ++ r
  let (m, piv) := reduceUpto aug n
  let c := ((List.range fb.size).reverse.find? fun k =>
    !piv.contains (256 + k) && fb.getD k 0 % 2 == 1).map (256 + ·) |>.getD 0
  let x : KRow := Id.run do
    let mut x := Array.replicate n zero
    x := x.set! c one
    for k in [0:piv.size] do
      x := x.set! (piv.getD k 0) (kget (m.getD k #[]) c)
    return x
  let place (y : KRow) : KRow := Id.run do
    let mut d := Array.ofFn (n := 512) fun p => kget y (p.val % 256)
    for k in [0:fb.size] do
      d := d.modify (fb.getD k 0) fun t => add t (kget y (256 + k))
    return d
  let high := Array.ofFn (n := 512) fun p => Id.run do
    let mut y := Array.replicate n zero
    for k in [0:piv.size] do
      y := y.set! (piv.getD k 0) (kget (m.getD k #[]) (n + p.val))
    return place y
  { d := place x, high, rows := rows.size, rank := piv.size, column := c }

/-- The low vectors of every block, and whether every block had rank 3. -/
def lowSide (free : Array Bool) (low : List F) : Array (Array KRow) × Bool :=
  let eq8 : Array F := Array.ofFn (n := 256) fun l => tab low l.val
  let blocks := Array.ofFn (n := 256) fun g =>
    let L := ((List.range 256).filter fun l => readFree free (256 * g.val + l)).toArray
    let sys : Array KRow := Array.ofFn (n := 3) fun c =>
      L.map (fun l => co (eq8.getD l zero) c.val) ++
        Array.ofFn (n := 3) fun c' => if c'.val == c.val then one else zero
    let (a, pv) := reduceUpto sys L.size
    (Array.ofFn (n := 3) fun c' => Id.run do
      let mut e := Array.replicate 256 zero
      for k in [0:pv.size] do
        e := e.set! (L.getD (pv.getD k 0) 0) (kget (a.getD k #[]) (L.size + c'.val))
      return e, pv.size == 3)
  (blocks.map (·.1), blocks.all (·.2))

/-- The lane vectors of the pairs: every non-pivot lane of every 16-lane
group, corrected on the group's three pivot lanes so that its fold vanishes. -/
def laneVectors (low : List F) : List KRow :=
  let eq4 : Array F := Array.ofFn (n := 16) fun i => tab (low.take 4) i.val
  let first : Array KRow := Array.ofFn (n := 3) fun c =>
    Array.ofFn (n := 12) fun i => co (eq4.getD (4 + i.val) zero) c.val
  let (a, pv) := reduceUpto first 12
  (List.range 16).flatMap fun b => ((List.range 12).filter fun i => !pv.contains i).map fun i =>
    Id.run do
      let mut E := Array.replicate 256 zero
      E := E.set! (16 * b + 4 + i) one
      for k in [0:pv.size] do
        E := E.set! (16 * b + 4 + pv.getD k 0) (kget (a.getD k #[]) i)
      return E

/-- The plan before its solve bits: every lane vector paired with every kernel
vector `ds`. -/
def basePlan (hs : HighSide) (ds : Array KRow) (lows : Array (Array KRow)) (es : List KRow) : Plan where
  ds := ds.map kget
  es := (List.range ds.size).flatMap fun k => es.map fun E => (k, kget E)
  high := fun p p' => kget (hs.high.getD p #[]) p'
  low := fun g c l => kget ((lows.getD g #[]).getD c #[]) l
  solve := fun _ _ => false

/-- The generators' packed wiring fields as numbers, as the checker's wire
check computes them. -/
def columns (pl : Plan) (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F)
    (v : List F) : Array Nat :=
  let W := weightArray basis pub u g e
  let raw := P3HidingWords.rawW pl W v
  Array.ofFn (n := 64 * pl.es.length) fun i => (pl.colOf raw i.val).toNat

/-- Gauss–Jordan elimination over GF(2) of the columns as rows of `width`
bits, each carrying its own index above them. Row `b` of the result is the
combination of columns whose fields are bit `b`, and the rank. -/
def solveBits (cols : Array Nat) (width : Nat) : Array Nat × Nat := Id.run do
  let N := cols.size
  let mut vs : Array Nat := Array.ofFn (n := N) fun i => cols.getD i.val 0 ||| (1 <<< (width + i.val))
  let mut rank := 0
  for b in [0:width] do
    let mut sel := N
    for i in [rank:N] do
      if (vs.getD i 0).testBit b then
        sel := i
        break
    if sel < N then
      vs := vs.swapIfInBounds rank sel
      let p := vs.getD rank 0
      for i in [0:N] do
        let x := vs.getD i 0
        if i != rank && x.testBit b then
          vs := vs.set! i (x ^^^ p)
      rank := rank + 1
  return (Array.ofFn (n := width) fun b => vs.getD b.val 0 >>> width, rank)

/-- The plan with its solve bits. -/
def withSolve (pl : Plan) (s : Array Nat) : Plan :=
  { pl with solve := fun j i => (s.getD j 0).testBit i }

end Dreggference.Evm.P3HidingPropose
