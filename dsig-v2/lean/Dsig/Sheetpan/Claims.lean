import Dsig.Sheetpan.Forest
import Dsig.Sheetpan.Gates

/-!
# `Dsig.Sheetpan.Claims`: the claims finish of the unified prefix

The rows that finish a cycle child's `UnifiedStepCo` argument in the parent
(`dsig-sheetpan/src/transition/prefix/standard_claims.rs`): the four prior
claims of the child's coprocessors lifted to the child table's point, the
ragged outer terminal check, the inner target and the final equation, in the
terms of `Dsig.Verifier.UnifiedDyn` (`outerExpected`, the prior part of
`hidden`, `priorWeight`, and `dyn`'s final check).

## `lift`

Piece-local segment 0 is `main`; segments `1`, `2`, … are the segments the
prior claims come from. Claim `j < 4` has its point at the `main` slots
`stride * j + i` (`i < dim`) and its value at `stride * j + dim`. Its first
`low` coordinates and its value are copied (links) from the source segment's
slots; each later coordinate is a constant bit (the claim's selector bit and
the segment's position in the child table, `Layout::lift`), which a row of
the region over `main` (`2 ^ lanes` lanes of 128 slots, lane 0) fixes.

Parameter words: `0` the region's lane variables, `1` dim; at `2 + 5 j`:
claim `j`'s source segment (piece-local), `low`, the constant bits (bit `t`
is coordinate `low + t`), the slot of its value, and where its `low` source
slots start among the parameter words.

## `head` and `tail`

Piece-local segment 0 is `main`, segment 1 the claims segment: one region
of `2 ^ lanes` lanes of 1,024 slots; cell `i` is slot `i % 1024` of lane
`i / 1024`, and every row is active on lane 0. Cells 0 and 1 hold the
remaining target and the remaining weight, written by the caller (the
target piece and the cycle fold link them). `head` copies what it reads
from `main` into cells `2, 3, …` (read `r` at cell `2 + r`), and defines:

* `K = 1`;
* for claim `j < 4`, `E_(j,i) = E_(j,i-1) (1 + p_(j,i) + rho_i)`
  (`E_(j,-1) = K`), so `E_(j,dim-1) = eq(p_j, rho)`;
* `Q_i = Q_(i-1) (1 + tau_i + r_i)` (`Q_(-1) = K`), `Q_(mx-1) = eq(tau, r)`;
* `S_u = S_(u-1) (1 + r_(mx-1-u))` (`S_(-1) = K`): `suffix r n` is
  `S_(mx-1-n)` for `n < mx` and `K` otherwise;
* the target `T = alpha_in (alpha_in (alpha_in v_3 + v_2) + v_1) + v_0 + cell 0`
  and the weight `W` the same over `E_(j,dim-1)` and cell 1;
* per outer region `m < k`: `a_m h_m`, then `t_m = (a_m h_m + c_m) suffix(r, n_m)`;
* Horner's rule over the `t_m` in `alpha`, last first, and the check
  `Q_(mx-1) * Σ_m alpha^m t_m + f_outer = 0`.

`head` also links `T` to the inner chain's first claim in `main` (and writes
it there). `tail`, installed after the inner rounds are filled, copies the
chain's last claim from `main` and checks `W * table + final = 0`.

Parameter words of both: `0` lanes, `1` dim, `2` mx (`max_outer_vars`), `3`
k (regions, word regions first), `4` the `main` slot of the inner chain's
first claim, `5` of its last; from `6` the `main` slots read, in order:
`alpha_in`, `table_val`, `alpha`, `f_outer`, `rho` (dim), `tau` (mx), `r`
(mx), then `a, h, c` of each region; after them each region's `outer_vars`.

`Dsig.Sheetpan.ClaimsSound` states what every satisfying table holds.
-/

namespace Dsig.Sheetpan.Claims

open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Forest (P v one lin gate)

set_option autoImplicit false

/-! ## `lift` -/

/-- Slots of `main` between two prior claims. -/
def stride : Nat := 32

namespace Lift

def dim : Ex := P 1
/-- Parameter word `t` of claim `j`. -/
def cw (j : Ex) (t : Nat) : Ex := .param (2 + 5 * j + .lit t)
def srcSeg (j : Ex) : Ex := cw j 0
def low (j : Ex) : Ex := cw j 1
def bits (j : Ex) : Ex := cw j 2
def valSlot (j : Ex) : Ex := cw j 3
def srcSlot (j i : Ex) : Ex := .param (cw j 4 + i)
/-- `main` slot of coordinate `i` of claim `j`. -/
def pt (j i : Ex) : Ex := .lit stride * j + i

/-- Slot `e` of the row's lane. -/
def s (e : Ex) : TTerm := { slot := e }

/-- Claim `j = var 0`: its `low` coordinates (`var 1` each, `var 0` the word)
    and its value. -/
def link : TLink :=
  { srcSeg := srcSeg (v 0), dstSeg := 0,
    pairs := .app
      (.range (low (v 0)) (.range 5 (.one (8 * srcSlot (v 2) (v 1) + v 0, 8 * pt (v 2) (v 1) + v 0))))
      (.range 5 (.one (8 * valSlot (v 1) + v 0, 8 * pt (v 1) dim + v 0))) }

/-- Coordinate `i = var 0 ≥ low` of claim `j = var 1` is the constant `bit`. -/
def fixRow (bit : Bool) : TRow :=
  gate 1 (lin []) (lin []) [] (s (pt (v 1) (v 0))) (if bit then one else {})

def bitE : Ex := .bit (bits (v 1)) (v 0 - low (v 1))
/-- `1` when coordinate `var 0` is past claim `var 1`'s copied ones. -/
def later : Ex := .ite (low (v 1) - v 0) 0 1

def rows : Many TRow :=
  .range 4 (.range dim (.when later
    (.app (.when bitE (.one (fixRow true))) (.when (.ite bitE 0 1) (.one (fixRow false))))))

def region : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 7, tailEnd := some 1, rows }

def template : Tmpl := .app (.range 4 (.one (.link link))) (.one (.region region))

end Lift

/-! ## `head` and `tail` -/

def dim : Ex := P 1
def mx : Ex := P 2
def kk : Ex := P 3
def initSlot : Ex := P 4
def finalSlot : Ex := P 5
/-- The first parameter word of the slot list. -/
def slots : Nat := 6

/-- How many `main` slots the parameter words list. -/
def nSlots : Ex := 4 + dim + 2 * mx + 3 * kk
/-- Region `m`'s `outer_vars`. -/
def outerVars (m : Ex) : Ex := .param (.lit slots + nSlots + m)
/-- Reads of the prior claims. -/
def nPrior : Ex := 4 * (dim + 1)
def nReads : Ex := nPrior + nSlots

/-- The `main` slot of read `r`: the prior claims at `stride * j + i`, then
    the listed slots. -/
def src (r : Ex) : Ex :=
  .ite (nPrior - r) (.lit stride * (r / (dim + 1)) + r % (dim + 1)) (.param (.lit slots + (r - nPrior)))

/-- The cell of read `r`. -/
def rd (r : Ex) : Ex := 2 + r

def priorPt (j i : Ex) : Ex := rd (j * (dim + 1) + i)
def priorVal (j : Ex) : Ex := rd (j * (dim + 1) + dim)
def B : Ex := rd nPrior
def aIn : Ex := B
def table : Ex := B + 1
def alpha : Ex := B + 2
def fOuter : Ex := B + 3
def rho (i : Ex) : Ex := B + 4 + i
def tau (i : Ex) : Ex := B + 4 + dim + i
def rr (i : Ex) : Ex := B + 4 + dim + mx + i
def tri (m : Ex) (t : Nat) : Ex := B + 4 + dim + 2 * mx + 3 * m + .lit t

/-- The cell holding one. -/
def K : Ex := rd nReads
def eqE (j i : Ex) : Ex := K + 1 + j * dim + i
def eqT (i : Ex) : Ex := K + 1 + 4 * dim + i
def suf (u : Ex) : Ex := K + 1 + 4 * dim + mx + u
/-- The cell of `suffix r n`. -/
def sCell (n : Ex) : Ex := .ite (mx - n) (suf (mx - 1 - n)) K
def H0 : Ex := K + 1 + 4 * dim + 2 * mx
def hT (t : Nat) : Ex := H0 + .lit t
def hW (t : Nat) : Ex := H0 + 3 + .lit t
def prodC (m : Ex) : Ex := H0 + 6 + 2 * m
def termC (m : Ex) : Ex := H0 + 7 + 2 * m
def hO (t : Ex) : Ex := H0 + 6 + 2 * kk + t
/-- `Σ_m alpha^m t_m`. -/
def total : Ex := .ite (kk - 1) (hO (kk - 2)) (termC 0)
/-- The first cell after `head`'s: `tail`'s copy of the inner chain's last claim. -/
def tailBase : Ex := H0 + 6 + 3 * kk - 1

/-- Cell `e` of the claims segment. -/
def c (e : Ex) : TTerm := { slot := e % 1024, lane := .fixed (e / 1024) }

/-- `prev` when `i > 0`, else `K`. -/
def after (i prev : Ex) : Ex := .ite i prev K

/-- `dst = (Σ as + ka) (Σ bs + kb) + Σ cs + k`, over claims cells. -/
def crow (as bs cs : List Ex) (dst : Ex) (ka kb k : Limbs := {}) : TRow :=
  gate 1 (lin (as.map c) ka) (lin (bs.map c) kb) (cs.map c) (c dst) k

/-- `Σ as * Σ bs + Σ cs = 0`, over claims cells. -/
def ccheck (as bs cs : List Ex) : TRow :=
  { start := 0, count := 1, a := lin (as.map c), b := lin (bs.map c), c := lin (cs.map c) }

/-- Reads `51 q .. 51 q + 50` for `q = var 0` (at most 255 word pairs a link). -/
def readLink : TLink :=
  { srcSeg := 0, dstSeg := 1,
    pairs := .range (.min 51 (nReads - 51 * v 0)) (.range 5
      (.one (8 * src (51 * v 2 + v 1) + v 0, 8 * rd (51 * v 2 + v 1) + v 0))) }

def oneRow : TRow := crow [] [] [] K one one

/-- `E_(j,i)`, `j = var 1`, `i = var 0`. -/
def eqRow : TRow :=
  crow [after (v 0) (eqE (v 1) (v 0 - 1))] [priorPt (v 1) (v 0), rho (v 0)] [] (eqE (v 1) (v 0)) {} one

/-- `Q_i`, `i = var 0`. -/
def eqTRow : TRow := crow [after (v 0) (eqT (v 0 - 1))] [tau (v 0), rr (v 0)] [] (eqT (v 0)) {} one

/-- `S_u`, `u = var 0`. -/
def sufRow : TRow := crow [after (v 0) (suf (v 0 - 1))] [rr (mx - 1 - v 0)] [] (suf (v 0)) {} one

/-- A Horner step `dst = alpha_in * acc + Σ adds`. -/
def hornerRow (acc : Ex) (adds : List Ex) (dst : Ex) : TRow := crow [aIn] [acc] adds dst

def targetRows : List TRow :=
  [hornerRow (priorVal 3) [priorVal 2] (hT 0), hornerRow (hT 0) [priorVal 1] (hT 1),
   hornerRow (hT 1) [priorVal 0, 0] (hT 2)]

def last (j : Nat) : Ex := eqE (.lit j) (dim - 1)

def weightRows : List TRow :=
  [hornerRow (last 3) [last 2] (hW 0), hornerRow (hW 0) [last 1] (hW 1),
   hornerRow (hW 1) [last 0, 1] (hW 2)]

/-- Region `m = var 0`. -/
def prodRow : TRow := crow [tri (v 0) 0] [tri (v 0) 1] [] (prodC (v 0))
def termRow : TRow := crow [prodC (v 0), tri (v 0) 2] [sCell (outerVars (v 0))] [] (termC (v 0))

/-- Horner step `t = var 0` over the region terms, last first. -/
def outerRow : TRow :=
  crow [alpha] [.ite (v 0) (hO (v 0 - 1)) (termC (kk - 1))] [termC (kk - 2 - v 0)] (hO (v 0))

/-- `Q_(mx-1) * Σ_m alpha^m t_m + f_outer = 0`. -/
def outerCheck : TRow := ccheck [eqT (mx - 1)] [total] [fOuter]

def headRows : Many TRow :=
  .app (.one oneRow) <| .app (.range 4 (.range dim (.one eqRow))) <| .app (.range mx (.one eqTRow)) <|
    .app (.range mx (.one sufRow)) <| .app (Gates.ofList (targetRows ++ weightRows)) <|
    .app (.range kk (.app (.one prodRow) (.one termRow))) <| .app (.range (kk - 1) (.one outerRow)) <|
    .one outerCheck

def headRegion : TRegion := { seg := 1, laneVars := P 0, slotVars := 10, rows := headRows }

/-- The target also is the inner chain's first claim in `main`, which this link writes. -/
def targetLink : TLink :=
  { srcSeg := 1, dstSeg := 0, pairs := .range 5 (.one (8 * hT 2 + v 0, 8 * initSlot + v 0)) }

def head : Tmpl :=
  .app (.range ((nReads + 50) / 51) (.one (.link readLink)))
    (.app (.one (.region headRegion)) (.one (.link targetLink)))

/-- The inner chain's last claim. -/
def tailLink : TLink :=
  { srcSeg := 0, dstSeg := 1, pairs := .range 5 (.one (8 * finalSlot + v 0, 8 * tailBase + v 0)) }

def tailRegion : TRegion :=
  { seg := 1, laneVars := P 0, slotVars := 10, tailEnd := some 0, rows := .one (ccheck [hW 2] [table] [tailBase]) }

def tail : Tmpl := .app (.one (.link tailLink)) (.one (.region tailRegion))

end Dsig.Sheetpan.Claims
