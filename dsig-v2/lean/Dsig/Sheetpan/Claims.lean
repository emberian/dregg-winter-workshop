import Dsig.Sheetpan.Forest
import Dsig.Sheetpan.Gates

/-!
# `Dsig.Sheetpan.Claims`: the claims finish of the unified prefix

The rows that finish a cycle child's `UnifiedStepCo` argument in the parent
(`dsig-sheetpan/src/transition/prefix/standard_claims.rs`): the child's prior
claims of its coprocessors (its Keccak GKR's output and input claims, its
pointer link's target, host and pointer claims), read from the cells that
hold them and lifted to the child table's point, the ragged outer terminal
check, the inner target and the final equation, in the terms of
`Dsig.Verifier.UnifiedDyn` (`outerExpected`, the prior part of `hidden`,
`priorWeight`, and `dyn`'s final check).

## `head` and `tail`

Piece-local segment 0 is `main`, segment 1 the claims segment: one region
of `2 ^ lanes` lanes of 1,024 slots; cell `i` is slot `i % 1024` of lane
`i / 1024`, and every row is active on lane 0. Cells 0 and 1 hold the
remaining target and the remaining weight, written by the caller (the
target piece and the cycle fold link them). The prior claims are read from
piece-local segments of their own (any segment number a parameter word
names; the caller maps them). Prior `j` has `low_j` coordinates in its
segment's cells; its later coordinates (`i` from `low_j` to `dim - 1`) are
the constant bits of its lift to the child table (`Layout::lift`, and the
Keccak claims' input/output bit), bit `i - low_j` of a parameter word.

`head` copies what it reads into cells: the listed `main` slots at cells
`2, 3, …` (read `r` at cell `2 + r`), then, from cell `PB = 2 + nSlots`,
each prior's coordinates and value from its segment (prior `j`'s
coordinate `i < low_j` at `PB + base_j + i`, its value at
`PB + base_j + low_j`). Then it defines:

* `K = 1`;
* for prior `j < np`, `E_(j,i) = E_(j,i-1) (1 + p_(j,i) + rho_i)`
  (`E_(j,-1) = K`), so `E_(j,dim-1) = eq(p_j, rho)`; a constant
  coordinate enters its row as a constant (`rho_i` for a one,
  `1 + rho_i` for a zero);
* `Q_i = Q_(i-1) (1 + tau_i + r_i)` (`Q_(-1) = K`), `Q_(mx-1) = eq(tau, r)`;
* `S_u = S_(u-1) (1 + r_(mx-1-u))` (`S_(-1) = K`): `suffix r n` is
  `S_(mx-1-n)` for `n < mx` and `K` otherwise;
* the target `T`: Horner's rule in `alpha_in` over the values `v_j`,
  last first, plus cell 0, so `T = cell 0 + Σ_j alpha_in^j v_j`; the
  weight `W` the same over the `E_(j,dim-1)` and cell 1;
* per outer region `m < k`: `a_m h_m`, then `t_m = (a_m h_m + c_m) suffix(r, n_m)`;
* Horner's rule over the `t_m` in `alpha`, last first, and the check
  `Q_(mx-1) * Σ_m alpha^m t_m + f_outer = 0`.

`head` also links `T` to the inner chain's first claim in `main` (and writes
it there). `tail`, installed after the inner rounds are filled, copies the
chain's last claim from `main` and checks `W * table + final = 0`.

Parameter words of both: `0` lanes, `1` dim, `2` mx (`max_outer_vars`), `3`
k (regions, word regions first), `4` the `main` slot of the inner chain's
first claim, `5` of its last, `6` np (prior claims), `7` how many cells the
prior reads take (`Σ_j (low_j + 1)`); from `8` the `main` slots read, in
order: `alpha_in`, `table_val`, `alpha`, `f_outer`, `rho` (dim), `tau` (mx),
`r` (mx), then `a, h, c` of each region (`nSlots = 4 + dim + 2 mx + 3 k`
words); after them each region's `outer_vars`; after those six words per
prior `j`: its segment (piece-local), `low_j`, its constant bits (bit `t`
is coordinate `low_j + t`), the slot of its value, where its `low_j`
coordinate slots start among the parameter words, and `base_j`.

`Dsig.Sheetpan.ClaimsSound` states what every satisfying table holds.
-/

namespace Dsig.Sheetpan.Claims

open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Forest (P v one lin gate)

set_option autoImplicit false

def dim : Ex := P 1
def mx : Ex := P 2
def kk : Ex := P 3
def initSlot : Ex := P 4
def finalSlot : Ex := P 5
def np : Ex := P 6
def nPrior : Ex := P 7
/-- The first parameter word of the slot list. -/
def slots : Nat := 8

/-- How many `main` slots the parameter words list. -/
def nSlots : Ex := 4 + dim + 2 * mx + 3 * kk
/-- Region `m`'s `outer_vars`. -/
def outerVars (m : Ex) : Ex := .param (.lit slots + nSlots + m)
/-- Parameter word `t` of prior `j`. -/
def pw (j : Ex) (t : Nat) : Ex := .param (.lit slots + nSlots + kk + 6 * j + .lit t)
def pSeg (j : Ex) : Ex := pw j 0
def low (j : Ex) : Ex := pw j 1
def bits (j : Ex) : Ex := pw j 2
def valSlot (j : Ex) : Ex := pw j 3
/-- The slot of prior `j`'s coordinate `i < low_j` in its segment. -/
def srcSlot (j i : Ex) : Ex := .param (pw j 4 + i)
def cbase (j : Ex) : Ex := pw j 5

/-- The cell of read `r` of `main`. -/
def rd (r : Ex) : Ex := 2 + r
def aIn : Ex := rd 0
def table : Ex := rd 1
def alpha : Ex := rd 2
def fOuter : Ex := rd 3
def rho (i : Ex) : Ex := rd (4 + i)
def tau (i : Ex) : Ex := rd (4 + dim + i)
def rr (i : Ex) : Ex := rd (4 + dim + mx + i)
def tri (m : Ex) (t : Nat) : Ex := rd (4 + dim + 2 * mx + 3 * m + .lit t)

/-- The first cell of the prior reads. -/
def PB : Ex := rd nSlots
def priorPt (j i : Ex) : Ex := PB + cbase j + i
def priorVal (j : Ex) : Ex := PB + cbase j + low j

/-- The cell holding one. -/
def K : Ex := PB + nPrior
def eqE (j i : Ex) : Ex := K + 1 + j * dim + i
def eqT (i : Ex) : Ex := K + 1 + np * dim + i
def suf (u : Ex) : Ex := K + 1 + np * dim + mx + u
/-- The cell of `suffix r n`. -/
def sCell (n : Ex) : Ex := .ite (mx - n) (suf (mx - 1 - n)) K
def H0 : Ex := K + 1 + np * dim + 2 * mx
/-- Horner step `t < np - 1` of the target. -/
def hT (t : Ex) : Ex := H0 + t
/-- The target. -/
def tgt : Ex := H0 + np - 1
def hW (t : Ex) : Ex := H0 + np + t
/-- The weight. -/
def wgt : Ex := H0 + 2 * np - 1
def R0 : Ex := H0 + 2 * np
def prodC (m : Ex) : Ex := R0 + 2 * m
def termC (m : Ex) : Ex := R0 + 1 + 2 * m
def hO (t : Ex) : Ex := R0 + 2 * kk + t
/-- `Σ_m alpha^m t_m`. -/
def total : Ex := .ite (kk - 1) (hO (kk - 2)) (termC 0)
/-- The first cell after `head`'s: `tail`'s copy of the inner chain's last claim. -/
def tailBase : Ex := R0 + 3 * kk - 1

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

/-- Reads `51 q .. 51 q + 50` of `main` for `q = var 0` (at most 255 word pairs a link). -/
def readLink : TLink :=
  { srcSeg := 0, dstSeg := 1,
    pairs := .range (.min 51 (nSlots - 51 * v 0)) (.range 5
      (.one (8 * .param (.lit slots + (51 * v 2 + v 1)) + v 0, 8 * rd (51 * v 2 + v 1) + v 0))) }

/-- Prior `j = var 0`: its `low_j` coordinates (`var 1` each, `var 0` the
    word) and its value, from its own segment. -/
def priorLink : TLink :=
  { srcSeg := pSeg (v 0), dstSeg := 1,
    pairs := .app
      (.range (low (v 0)) (.range 5 (.one (8 * srcSlot (v 2) (v 1) + v 0, 8 * priorPt (v 2) (v 1) + v 0))))
      (.range 5 (.one (8 * valSlot (v 1) + v 0, 8 * priorVal (v 1) + v 0))) }

def oneRow : TRow := crow [] [] [] K one one

/-- `1` when coordinate `i = var 0` of prior `j = var 1` is read. -/
def isLow : Ex := .lt (v 0) (low (v 1))
/-- The constant of a later coordinate. -/
def bitE : Ex := .bit (bits (v 1)) (v 0 - low (v 1))
def prevE : Ex := after (v 0) (eqE (v 1) (v 0 - 1))

/-- `E_(j,i)`, `j = var 1`, `i = var 0`, for a read coordinate. -/
def eqLow : TRow := crow [prevE] [priorPt (v 1) (v 0), rho (v 0)] [] (eqE (v 1) (v 0)) {} one
/-- For a constant coordinate one: `1 + 1 + rho_i = rho_i`. -/
def eqSet : TRow := crow [prevE] [rho (v 0)] [] (eqE (v 1) (v 0))
/-- For a constant coordinate zero. -/
def eqClear : TRow := crow [prevE] [rho (v 0)] [] (eqE (v 1) (v 0)) {} one

def eqRows : Many TRow :=
  .range np (.range dim (.app (.when isLow (.one eqLow))
    (.app (.when (.ite isLow 0 bitE) (.one eqSet)) (.when (.ite isLow 0 (.ite bitE 0 1)) (.one eqClear)))))

/-- `Q_i`, `i = var 0`. -/
def eqTRow : TRow := crow [after (v 0) (eqT (v 0 - 1))] [tau (v 0), rr (v 0)] [] (eqT (v 0)) {} one

/-- `S_u`, `u = var 0`. -/
def sufRow : TRow := crow [after (v 0) (suf (v 0 - 1))] [rr (mx - 1 - v 0)] [] (suf (v 0)) {} one

/-- A Horner step `dst = alpha_in * acc + Σ adds`. -/
def hornerRow (acc : Ex) (adds : List Ex) (dst : Ex) : TRow := crow [aIn] [acc] adds dst

/-- Target step `t = var 0`. -/
def targetStep : TRow :=
  hornerRow (.ite (v 0) (hT (v 0 - 1)) (priorVal (np - 1))) [priorVal (np - 2 - v 0)] (hT (v 0))
/-- `T = acc + cell 0`. -/
def targetLast : TRow := crow [] [.ite (np - 1) (hT (np - 2)) (priorVal 0)] [0] tgt one

def last (j : Ex) : Ex := eqE j (dim - 1)

/-- Weight step `t = var 0`. -/
def weightStep : TRow :=
  hornerRow (.ite (v 0) (hW (v 0 - 1)) (last (np - 1))) [last (np - 2 - v 0)] (hW (v 0))
/-- `W = acc + cell 1`. -/
def weightLast : TRow := crow [] [.ite (np - 1) (hW (np - 2)) (last 0)] [1] wgt one

/-- Region `m = var 0`. -/
def prodRow : TRow := crow [tri (v 0) 0] [tri (v 0) 1] [] (prodC (v 0))
def termRow : TRow := crow [prodC (v 0), tri (v 0) 2] [sCell (outerVars (v 0))] [] (termC (v 0))

/-- Horner step `t = var 0` over the region terms, last first. -/
def outerRow : TRow :=
  crow [alpha] [.ite (v 0) (hO (v 0 - 1)) (termC (kk - 1))] [termC (kk - 2 - v 0)] (hO (v 0))

/-- `Q_(mx-1) * Σ_m alpha^m t_m + f_outer = 0`. -/
def outerCheck : TRow := ccheck [eqT (mx - 1)] [total] [fOuter]

def headRows : Many TRow :=
  .app (.one oneRow) <| .app eqRows <| .app (.range mx (.one eqTRow)) <|
    .app (.range mx (.one sufRow)) <| .app (.range (np - 1) (.one targetStep)) <| .app (.one targetLast) <|
    .app (.range (np - 1) (.one weightStep)) <| .app (.one weightLast) <|
    .app (.range kk (.app (.one prodRow) (.one termRow))) <| .app (.range (kk - 1) (.one outerRow)) <|
    .one outerCheck

def headRegion : TRegion := { seg := 1, laneVars := P 0, slotVars := 10, rows := headRows }

/-- The target also is the inner chain's first claim in `main`, which this link writes. -/
def targetLink : TLink :=
  { srcSeg := 1, dstSeg := 0, pairs := .range 5 (.one (8 * tgt + v 0, 8 * initSlot + v 0)) }

def head : Tmpl :=
  .app (.range np (.one (.link priorLink)))
    (.app (.range ((nSlots + 50) / 51) (.one (.link readLink)))
      (.app (.one (.region headRegion)) (.one (.link targetLink))))

/-- The inner chain's last claim. -/
def tailLink : TLink :=
  { srcSeg := 0, dstSeg := 1, pairs := .range 5 (.one (8 * finalSlot + v 0, 8 * tailBase + v 0)) }

def tailRegion : TRegion :=
  { seg := 1, laneVars := P 0, slotVars := 10, tailEnd := some 0, rows := .one (ccheck [wgt] [table] [tailBase]) }

def tail : Tmpl := .app (.one (.link tailLink)) (.one (.region tailRegion))

/-! ## An instance

At five priors, `dim = 6`, `mx = 3` and two regions: the rows' destinations
are the cells from `K` up to `tail`'s cell, each once, and the reads fill
the cells below `K` from cell 2, each once. -/

/-- The parameter words at those sizes: priors of `low` 3, 2, 6, 0 and 4,
    `main` slots numbered from 100, prior slots from 300. -/
def sample : List Nat :=
  let lows := [3, 2, 6, 0, 4]
  let bases := [0, 4, 7, 14, 15]
  let nS := 4 + 6 + 2 * 3 + 3 * 2
  [0, 6, 3, 2, 900, 901, 5, 20] ++ (List.range nS).map (100 + ·) ++ [1, 3] ++
    ((List.range 5).flatMap fun j =>
      [2 + j % 2, lows.getD j 0, 37 * j + 5, 200 + j, 8 + nS + 2 + 30 + 6 * j, bases.getD j 0]) ++
    (List.range 30).map (300 + ·)

/-- The cell a row defines, if it defines one. -/
def dsts (ps : List Nat) : List (Option Nat) :=
  headRows.eval (fun ps env (r : TRow) => r.dst.map fun i =>
    let t := ((r.c.terms.getD (i.eval ps env) default).inst ps env)
    match t.lane with
    | .fixed l => l * 1024 + t.slot
    | _ => 0) ps []

/-- The claims cells the links write. -/
def reads (ps : List Nat) : List Nat :=
  ((head.piece ps).links.filter (·.dstSeg == 1)).flatMap fun l =>
    (l.pairs.filter (·.2 % 8 == 0)).map (·.2 / 8)

#guard ((dsts sample).filterMap id).mergeSort = List.range' (K.eval sample []) (tailBase.eval sample [] - K.eval sample [])
#guard (reads sample).mergeSort = List.range' 2 (K.eval sample [] - 2)

end Dsig.Sheetpan.Claims
