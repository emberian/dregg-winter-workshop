import Dsig.Sheetpan.Gates

/-!
# `Dsig.Sheetpan.Chain`: sum-check round chains over the lanes of a region

A chain checks consecutive sum-check rounds, one round per lane of a region
with eight slots to a lane (`slotVars = 3`): lane `start + k` holds round
`k`'s claim in slot 0, and the next round's claim is slot 0 of the next
lane. `dsig-sheetpan` appends a chain's rows to a region it builds
(`lean_piece.rs` `Piece::extend`), so the template's region carries the
caller's lane count only to name the geometry the rows are written for.

`deg4`: the degree-four monomial rounds of the radix-four FFT-GKR layers
(`[c0, c2, c3, c4]`, `deg4_monomial_next_claim`). Lane `start + k` holds
`0: claim, 1: c0, 2: c2, 3: c3, 4: c4, 5: r, 6: t1, 7: t2`, and `t3` lives
in slot 7 of lane `t3 + k`:

    t1 = c4 r + c3
    t2 = t1 r + c2
    t3 = t2 r + claim + c2 + c3 + c4
    next = t3 r + c0

Parameter words: `0` the region's lane variables, `1` start, `2` count,
`3` the first lane of `t3`. A chain of no rounds has no rows.

`deg2`: the degree-two rounds `[c0, c2]` (`structured::quad_next_claim`,
`gadgets::emit_sumcheck_deg2_rows`). Lane `start + k` holds
`0: claim, 1: c0, 2: c2, 3: r, 4: t`:

    t = r c2
    next = r (claim + c2 + t) + c0

Parameter words: `0` lane variables, `1` start, `2` count.

`deg3`: the degree-three rounds `[p0, p2, p3]` of `dsig_field::sumcheck`
(`reduce_round` at degree 3: the values of the round polynomial at the
nodes `0`, `node 2`, `node 3`, with `p(1) = claim + p0`). `BinExt`'s nodes
are `0, 1, x, x + 1` with `x = from_gf64(2)`. Lane `start + k` holds
`0: claim, 1: p0, 2: p2, 3: p3, 4: r, 5: a, 6: b, 7: c`:

    a = claim r
    b = (p2 + p3) (r + x)
    c = (r + r^2) (p2 + p0 + a + b)
    (next + p0 + a) (x^2 + x) = c

Parameter words: `0` lane variables, `1` start, `2` count.

`deg2l`: the degree-two rounds `[p0, p2]` of `dsig_field::sumcheck`
(`reduce_round` at degree 2, nodes `0, 1, x`). Lane `start + k` holds
`0: claim, 1: p0, 2: p2, 3: r, 4: c2, 5: claim x, 6: (r^2 + r) c2`:

    (claim x) = claim x
    c2 (x^2 + x) = p2 + p0 + claim x
    (r + r^2) c2 = slot 6
    claim r = next + p0 + slot 6

`gruen`: the Gruen rounds `[c1, c2]` of the Keccak GKR layers
(`keccak_gkr::packed`). Lane `start + k` holds
`0: claim, 1: c1, 2: c2, 3: tau, 4: r, 5: t0, 6: t1`:

    t0 = tau (c1 + c2)
    t1 = r c2
    r (c1 + t1) = claim + t0 + next

`deg3m`: the degree-three monomial rounds `[c0, c2, c3]` of the Keccak GKR
positions. Lane `start + k` holds
`0: claim, 1: c0, 2: c2, 3: c3, 4: r, 5: t, 6: u`:

    t = r c3
    u = r (c2 + t)
    r (claim + c2 + c3 + u) = c0 + next

Parameter words of all three: `0` lane variables, `1` start, `2` count.

`Dsig.Sheetpan.ChainSound.deg4_chain`, `deg2_chain`, `deg3_chain`,
`deg2l_chain`, `gruen_chain` and `deg3m_chain` state what a satisfying
table holds.
-/

namespace Dsig.Sheetpan.Chain

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates

set_option autoImplicit false

/-- Slot `s` of the row's own lane. -/
def s (slot : Nat) : TTerm := { slot := .lit slot }

/-- A form from terms, in canonical order. -/
def L (ts : List TTerm) : TLin := { terms := ts, sort := true }

/-- `a * b + c = 0` on lanes `start ≤ l < start + count`. -/
def row (a b c : List TTerm) : TRow := { start := P 1, count := P 2, a := L a, b := L b, c := L c }
/-- `t3`: slot 7 of lane `l - start + t3`. -/
def t3 : TTerm := { slot := .lit 7, lane := .shift (P 3) (P 1) }
/-- Slot 0 of the next lane. -/
def next : TTerm := { slot := .lit 0, lane := .shift 1 0 }

/-- The four rows of `count` degree-four monomial rounds from `start`. -/
def deg4Rows : List TRow :=
  [row [s 4] [s 5] [s 3, s 6],
   row [s 6] [s 5] [s 2, s 7],
   row [s 7] [s 5] [s 0, s 2, s 3, s 4, t3],
   row [t3] [s 5] [s 1, next]]

/-- The rows, none when `count` is zero. -/
def deg4Region : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList deg4Rows) }

def deg4 : Tmpl := .one (.region deg4Region)

/-- The claim at lane `start` is zero: how a chain over a sum that must vanish starts. Parameters: lane variables, `start`. -/
def zeroRow : TRow := { start := P 1, count := 1, c := { terms := [s 0] } }

def zero : Tmpl := .one (.region { seg := 0, laneVars := P 0, slotVars := 3, rows := .one zeroRow })

/-- The two rows of `count` degree-two rounds from `start`. -/
def deg2Rows : List TRow :=
  [row [s 3] [s 2] [s 4],
   row [s 3] [s 0, s 2, s 4] [s 1, next]]

/-- The rows, none when `count` is zero. -/
def deg2Region : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList deg2Rows) }

def deg2 : Tmpl := .one (.region deg2Region)

/-- A form from terms and a constant, in canonical order. -/
def Lc (ts : List TTerm) (c : Limbs) : TLin := { terms := ts, const := c, sort := true }

/-- `Field::domain_node(2)` of `BinExt`: `from_gf64(2)`. -/
def nodeX : Limbs := gfL Dsig.BinField.GF2_64.X

/-- `x^2 + x` for `x = domain_node(2)`, computed in `GF(2^64)`. -/
def nodeK : Limbs :=
  gfL (Dsig.Piop.CommRingOps.add (Dsig.Piop.CommRingOps.mul Dsig.BinField.GF2_64.X Dsig.BinField.GF2_64.X)
    Dsig.BinField.GF2_64.X)

#guard nodeX.c0 = 2 && nodeK.c0 = 6

/-- Slot 4 after one squaring: `r^2`. -/
def rSq : TTerm := { slot := .lit 4, frob := .lit 1 }

/-- The four rows of `count` degree-three rounds from `start`. -/
def deg3Rows : List TRow :=
  [row [s 0] [s 4] [s 5],
   { start := P 1, count := P 2, a := L [s 2, s 3], b := Lc [s 4] nodeX, c := L [s 6] },
   row [s 4, rSq] [s 1, s 2, s 5, s 6] [s 7],
   { start := P 1, count := P 2, a := L [s 1, s 5, next], b := Lc [] nodeK, c := L [s 7] }]

/-- The rows, none when `count` is zero. -/
def deg3Region : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList deg3Rows) }

def deg3 : Tmpl := .one (.region deg3Region)

/-- Slot `i` after one squaring. -/
def sq (i : Nat) : TTerm := { slot := .lit i, frob := .lit 1 }

/-- The four rows of `count` degree-two rounds `[p0, p2]` from `start`. -/
def deg2lRows : List TRow :=
  [{ start := P 1, count := P 2, a := L [s 0], b := Lc [] nodeX, c := L [s 5] },
   { start := P 1, count := P 2, a := L [s 4], b := Lc [] nodeK, c := L [s 1, s 2, s 5] },
   row [s 3, sq 3] [s 4] [s 6],
   row [s 0] [s 3] [s 1, s 6, next]]

/-- The rows, none when `count` is zero. -/
def deg2lRegion : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList deg2lRows) }

def deg2l : Tmpl := .one (.region deg2lRegion)

/-- The three rows of `count` Gruen rounds `[c1, c2]` from `start`. -/
def gruenRows : List TRow :=
  [row [s 3] [s 1, s 2] [s 5],
   row [s 4] [s 2] [s 6],
   row [s 4] [s 1, s 6] [s 0, s 5, next]]

/-- The rows, none when `count` is zero. -/
def gruenRegion : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList gruenRows) }

def gruen : Tmpl := .one (.region gruenRegion)

/-- The three rows of `count` degree-three monomial rounds `[c0, c2, c3]` from `start`. -/
def deg3mRows : List TRow :=
  [row [s 4] [s 3] [s 5],
   row [s 4] [s 2, s 5] [s 6],
   row [s 4] [s 0, s 2, s 3, s 6] [s 1, next]]

/-- The rows, none when `count` is zero. -/
def deg3mRegion : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList deg3mRows) }

def deg3m : Tmpl := .one (.region deg3mRegion)

end Dsig.Sheetpan.Chain
