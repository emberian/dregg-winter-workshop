import Dsig.Sheetpan.Chain

/-!
# `Dsig.Sheetpan.HighDeg`: sum-check rounds of degree 8, 9 and 10

`count < 32` chained Lagrange rounds `[p0, p2, …, pD]` of
`dsig_field::sumcheck` (`reduce_round` at degree `D`, nodes
`x_j = domain_node(j)` of `BinExt`: the `GF(2^64)` word `j`), laid out in
blocks of 32 lanes from a lane `base` that is a multiple of 32. Round `k`
lives in lane `base + k` of every block:

* block 0: `0: claim` (lane `base + count` holds the last claim), `1: r`,
  `2..8: p0, p2, …, p6`;
* block 1: `0: p7`, `1: p8` (`2: p9`, `3: p10`);
* blocks 2..: the products, slot `idx % 8` of block `idx / 8` for the
  `idx`-th product from 16 on.

The value at `r` of the polynomial through `(x_j, y_j)`,
`y = [p0, claim + p0, p2, …, pD]`, is computed in barycentric form
`Σ_j y_j w_j Π_{k ≠ j} (r + x_k)` with `w_j = 1 / Π_{k ≠ j} (x_j + x_k)`.
Nodes pair up, `x_{2m+1} = x_{2m} + 1`, so `(r + x_{2m})(r + x_{2m+1})` is
`q_m = r^2 + r + C_m` with `C_m = x_{2m}^2 + x_{2m}`: one product needs no
multiplication by a lane value. Pair `m`'s two terms are
`(a + (a + b)(r + x_{2m})) Q_m` with `a = y_{2m} w_{2m}`,
`b = y_{2m+1} w_{2m+1}` and `Q_m` the product of the other factors.

Each product is a row `a * b + dst = 0` registered on the block holding
`dst`, its other lanes reached by shifts of a multiple of 32; the last row
states that the next claim (slot 0 of lane `base + k + 1`) is the sum of
the terms. These are `gadgets.rs` `SumcheckHighDegLayout::emit_rows`'s rows
term for term (canonical forms).

Parameter words: `0` the region's lane variables, `1` base, `2` count.

`Dsig.Sheetpan.HighDegSound.deg8_chain`, `deg9_chain` and `deg10_chain`
state what a satisfying table holds.
-/

namespace Dsig.Sheetpan.HighDeg

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.BinField

set_option autoImplicit false

/-- Lanes in a block. -/
def stride : Nat := 32

/-- A cell of a round: slot `slot` of block `blk` at lane offset `off`
    (`1` for the next round's claim), `frob` squarings. -/
structure BT where
  blk : Nat
  slot : Nat
  off : Nat := 0
  frob : Nat := 0
  deriving Repr, Inhabited

/-- A form: the sum of the cells and a constant. -/
abbrev BF := List BT × Limbs

def BF.add (a b : BF) : BF := (a.1 ++ b.1, Limbs.xor a.2 b.2)

/-- The cell as a term of a row registered on block `at`. -/
def BT.term (at' : Nat) (t : BT) : TTerm :=
  { slot := .lit t.slot, frob := .lit t.frob,
    lane := if stride * t.blk + t.off = stride * at' then .same
      else .shift (.lit (stride * t.blk + t.off)) (.lit (stride * at')) }

def BF.lin (at' : Nat) (f : BF) : TLin := { terms := f.1.map (BT.term at'), const := f.2, sort := true }

/-- `a * b + dst = 0` registered on block `at`. -/
def mulRow (at' : Nat) (a b c : BF) : TRow :=
  { start := P 1 + .lit (stride * at'), count := P 2, a := a.lin at', b := b.lin at', c := c.lin at' }

/-- `Field::domain_node(j)` of `BinExt`: the `GF(2^64)` word `j`. -/
def node (j : Nat) : GF2_64 := GF2_64.ofNat j

def gadd (a b : GF2_64) : GF2_64 := Dsig.Piop.CommRingOps.add a b
def gmul (a b : GF2_64) : GF2_64 := Dsig.Piop.CommRingOps.mul a b

/-- `w_j = (Π_{k ≠ j, k ≤ deg} (x_j + x_k))⁻¹`. -/
def weight (deg j : Nat) : GF2_64 :=
  GF2_64.inv (((List.range (deg + 1)).filter (· ≠ j)).foldl (fun acc k => gmul acc (gadd (node j) (node k)))
    (GF2_64.ofNat 1))

def cst (x : GF2_64) : BF := ([], gfL x)

def bc (blk slot : Nat) : BF := ([{ blk, slot }], {})

/-- `r + x`. -/
def rPlus (x : GF2_64) : BF := ([{ blk := 0, slot := 1 }], gfL x)

/-- `q_m = r^2 + r + x_{2m}^2 + x_{2m}`. -/
def qPair (m : Nat) : BF :=
  ([{ blk := 0, slot := 1 }, { blk := 0, slot := 1, frob := 1 }],
    gfL (gadd (gmul (node (2 * m)) (node (2 * m))) (node (2 * m))))

/-- `y_j`: `p0`, `claim + p0`, then the message from `p2` on. -/
def y (j : Nat) : BF :=
  if j = 0 then bc 0 2
  else if j = 1 then ([{ blk := 0, slot := 0 }, { blk := 0, slot := 2 }], {})
  else if j - 1 < 6 then bc 0 (2 + (j - 1)) else bc 1 (j - 1 - 6)

/-- The next round's claim. -/
def nextClaim : BF := ([{ blk := 0, slot := 0, off := 1 }], {})

/-- The rows so far and the next product index. -/
structure St where
  rows : Array TRow := #[]
  cur : Nat := 16

/-- A new product `a * b`: its row and its cell. -/
def St.mul (st : St) (a b : BF) : St × BF :=
  let blk := st.cur / 8
  let slot := st.cur % 8
  ({ rows := st.rows.push (mulRow blk a b (bc blk slot)), cur := st.cur + 1 }, bc blk slot)

/-- The closing row: `a * b` is the next claim plus the terms, on block `blk`. -/
def St.close (st : St) (blk : Nat) (a b : BF) (terms : List BF) : List TRow :=
  (st.rows.push (mulRow blk a b (terms.foldl BF.add nextClaim))).toList

/-- Pair `m`'s term `(a + (a + b)(r + x_{2m})) Q` with asymmetric weights (degrees 8 and 10). -/
def St.pairTerm (deg : Nat) (st : St) (m : Nat) (q : BF) : St × BF :=
  let (st, a) := st.mul (y (2 * m)) (cst (weight deg (2 * m)))
  let (st, b) := st.mul (y (2 * m + 1)) (cst (weight deg (2 * m + 1)))
  let (st, u) := st.mul (a.add b) (rPlus (node (2 * m)))
  st.mul (a.add u) q

/-- The rows of one round at degree `deg ∈ {8, 9, 10}`, in the order
    `SumcheckHighDegLayout::emit_rows` pushes them. -/
def rowsOf (deg : Nat) : List TRow := Id.run do
  let st : St := {}
  let (st, p01) := st.mul (qPair 0) (qPair 1)
  let (st, p23) := st.mul (qPair 2) (qPair 3)
  let (st, p0123) := st.mul p01 p23
  if deg = 10 then
    let p4 := qPair 4
    let t10 := rPlus (node 10)
    let (st, p4t) := st.mul p4 t10
    let (st, p23t) := st.mul p23 p4t
    let (st, p01t) := st.mul p01 p4t
    let (st, q0) := st.mul (qPair 1) p23t
    let (st, q1) := st.mul (qPair 0) p23t
    let (st, q2) := st.mul (qPair 3) p01t
    let (st, q3) := st.mul (qPair 2) p01t
    let (st, q4) := st.mul p0123 t10
    let (st, q5) := st.mul p0123 p4
    let qs := [q0, q1, q2, q3, q4]
    let mut s := st
    let mut terms : List BF := []
    for m in [0, 1, 2, 3, 4] do
      let (s', t) := s.pairTerm deg m (qs.getD m ([], {}))
      s := s'
      terms := terms ++ [t]
    let (s1, a10) := s.mul (y 10) (cst (weight deg 10))
    return s1.close ((s1.cur - 1) / 8) a10 q5 terms
  else
    let tail := if deg = 9 then qPair 4 else rPlus (node 8)
    let (st, p23t) := st.mul p23 tail
    let (st, p01t) := st.mul p01 tail
    let (st, q0) := st.mul (qPair 1) p23t
    let (st, q1) := st.mul (qPair 0) p23t
    let (st, q2) := st.mul (qPair 3) p01t
    let (st, q3) := st.mul (qPair 2) p01t
    let qs := [q0, q1, q2, q3, p0123]
    if deg = 9 then
      let mut s := st
      let mut terms : List BF := []
      for m in [0, 1, 2, 3] do
        let (st1, l) := s.mul ((y (2 * m)).add (y (2 * m + 1))) (rPlus (node (2 * m)))
        let (st2, u) := st1.mul ((y (2 * m)).add l) (cst (weight deg (2 * m)))
        let (st3, t) := st2.mul u (qs.getD m ([], {}))
        s := st3
        terms := terms ++ [t]
      let (st1, l) := s.mul ((y 8).add (y 9)) (rPlus (node 8))
      let (st2, u) := st1.mul ((y 8).add l) (cst (weight deg 8))
      return st2.close ((st2.cur - 1) / 8) u p0123 terms
    else
      let mut s := st
      let mut terms : List BF := []
      for m in [0, 1, 2, 3] do
        let (s', t) := s.pairTerm deg m (qs.getD m ([], {}))
        s := s'
        terms := terms ++ [t]
      let (s1, a8) := s.mul (y 8) (cst (weight deg 8))
      return s1.close ((s1.cur - 1) / 8) a8 p0123 terms

/-- The rows, none when `count` is zero. -/
def region (deg : Nat) : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList (rowsOf deg)) }

def deg8 : Tmpl := .one (.region (region 8))
def deg9 : Tmpl := .one (.region (region 9))
def deg10 : Tmpl := .one (.region (region 10))

/-- Blocks a round uses: the product indices stay below `8 * blocks`. -/
def blocks (deg : Nat) : Nat := if deg = 8 then 6 else if deg = 9 then 5 else 7

#guard (rowsOf 8).length = 27 && (rowsOf 9).length = 24 && (rowsOf 10).length = 34
#guard [8, 9, 10].all fun deg =>
  (rowsOf deg).all fun r => match r.start with
    | .add _ (.lit n) => n < stride * blocks deg
    | _ => false

end Dsig.Sheetpan.HighDeg
