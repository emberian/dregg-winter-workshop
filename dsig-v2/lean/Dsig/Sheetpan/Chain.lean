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

Parameter words: `0` lane variables, `1` start, `2` count. `Dsig.Sheetpan.ChainSound.deg4_chain` states
what a satisfying table holds.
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

/-- The two rows of `count` degree-two rounds from `start`. -/
def deg2Rows : List TRow :=
  [row [s 3] [s 2] [s 4],
   row [s 3] [s 0, s 2, s 4] [s 1, next]]

/-- The rows, none when `count` is zero. -/
def deg2Region : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, rows := .when (P 2) (ofList deg2Rows) }

def deg2 : Tmpl := .one (.region deg2Region)

end Dsig.Sheetpan.Chain
