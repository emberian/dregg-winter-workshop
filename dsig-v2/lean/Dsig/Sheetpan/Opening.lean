import Dsig.Sheetpan.Forest

/-!
# `Dsig.Sheetpan.Opening`: the scalar sum-check rows of an opening a cycle key verifies

`dsig_binfield::pcs::verify_inner` (and `pcs::forest::verify`, table by
table) first checks each claim's 64 lane evaluations `s_u` against the
claimed value at the point `z`: `sum_u s_u * eq(z[..6], u) = value`
(`eq_table(&z[..6])`). After the claim `sigma` is formed, every round of the
sum-check updates the claim: a fold round by `pcs::fold_challenge`,
`claim' = c0 + alpha (c1 + alpha c2) + beta (e0 + alpha e1)` with
`c1 = claim + c2`, and any later round by `pcs::sumcheck_challenge`, the same
without the `beta` term. `rounds` writes both as rows of one region;
`Dsig.Sheetpan.OpeningSound` states what every satisfying table holds, for
all parameter words. `dsig-sheetpan/src/transition/wrap/sumcheck.rs`
(`arena`) installs it for every table of an opening: with the rounds for the
table whose data segment records the stream, with `n = 0` for the others.

## `rounds`

One region in segment 0 with `2 ^ p0` lanes of 512 slots; cell `i` is slot
`i % 512` of lane `i / 512`, and every row is active on lane 0.

Parameter words: `0` the region's lane variables; `1` `n`, the rounds; `2`
`f`, the fold rounds (rounds `i < f` fold); `3` base, the first of the
template's own cells; `4` the cell of `s_0` (`s_u` at `p4 + u`, `u < 64`);
`5` the cell of `x_0` (`x_j` at `p5 + j`, `j < 6`); `6` the cell of the
value; `7` the cell of `claim_0`; for each round `i < n`, at `8 + 3 i`,
`9 + 3 i`, `10 + 3 i`: the cells of `c0_i`, `c2_i`, `r_i`; for each fold
round `i < min f n`, at `8 + 3 n + 3 i`, `9 + 3 n + 3 i`, `10 + 3 n + 3 i`:
the cells of `e0_i`, `e1_i`, `beta_i`.

Own cells, each the destination of exactly one row:

* the lane fold: level `l` (`1 ≤ l ≤ 6`) has `2 ^ (6 - l)` cells, cell `a`
  at `base + 64 - 2 ^ (7 - l) + a`; level 0 is the lanes. Cell `a` of level
  `l + 1` is `v_(2a) + x_l * (v_(2a) + v_(2a+1))`, `v` level `l`. A row
  checks that the one cell of level 6, at `base + 62`, is the value.
* with `R = base + 63`, for round `i < n`: `h_i` at `R + 2 i`,
  `h_i = r_i * c2_i + (claim_i + c2_i)`, and `claim_(i+1)` at `R + 2 i + 1`,
  `claim_(i+1) = r_i * h_i + c0'_i`. So `claim_n` is at
  `claimOut n p7 base = base + 62 + 2 n` when `n ≥ 1`.
* with `FB = R + 2 n`, for fold round `i < min f n`: `E_i` at `FB + 2 i`,
  `E_i = r_i * e1_i + e0_i`, and `c0'_i` at `FB + 2 i + 1`,
  `c0'_i = beta_i * E_i + c0_i`. Any other round has `c0'_i = c0_i`.

`ownCells n f = 63 + 2 n + 2 min f n` cells in all, from `base`.
-/

namespace Dsig.Sheetpan.Opening

open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Forest (P v atT hgate gate lin)

set_option autoImplicit false

/-! ## Own-cell positions -/

/-- The cell of `claim_n`: the start claim's own cell when `n = 0`. -/
def claimOut (n start base : Nat) : Nat := if n = 0 then start else base + 62 + 2 * n
/-- How many cells `rounds` defines, from `base`. -/
def ownCells (n f : Nat) : Nat := 63 + 2 * n + 2 * min f n

/-! ## Parameters -/

def nR : Ex := P 1
def nF : Ex := P 2
def base : Ex := P 3
def lane (u : Ex) : Ex := P 4 + u
def pt (j : Ex) : Ex := P 5 + j
def value : Ex := P 6
def start : Ex := P 7
def c0 (i : Ex) : Ex := .param (8 + 3 * i)
def c2 (i : Ex) : Ex := .param (9 + 3 * i)
def rr (i : Ex) : Ex := .param (10 + 3 * i)
def e0 (i : Ex) : Ex := .param (8 + 3 * nR + 3 * i)
def e1 (i : Ex) : Ex := .param (9 + 3 * nR + 3 * i)
def beta (i : Ex) : Ex := .param (10 + 3 * nR + 3 * i)

/-! ## The lane fold -/

/-- Cell `a` of level `l`; level 0 is the lanes. -/
def vCell (l a : Ex) : Ex := .ite l (base + 64 - .shl 1 (7 - l) + a) (lane a)

/-- Cell `a = v 0` of level `l + 1`, `l = v 1`. -/
def levRow : TRow :=
  gate 1 (lin [atT (pt (v 1))]) (lin [atT (vCell (v 1) (2 * v 0)), atT (vCell (v 1) (2 * v 0 + 1))])
    [atT (vCell (v 1) (2 * v 0))] (atT (vCell (v 1 + 1) (v 0)))

/-- Level 6 is the value. -/
def lanesCheck : TRow :=
  { start := 0, count := 1, a := lin [], b := lin [], c := lin [atT (vCell 6 0), atT value] }

def lanes : Many TRow :=
  .app (.range 6 (.range (.shl 1 (5 - v 0)) (.one levRow))) (.one lanesCheck)

/-! ## The rounds -/

def rBase : Ex := base + 63
def hCell (i : Ex) : Ex := rBase + 2 * i
/-- `claim_j`; `claim_0` is the start claim. -/
def claimCell (j : Ex) : Ex := .ite j (rBase + 2 * j - 1) start
def fBase : Ex := rBase + 2 * nR
def eCell (i : Ex) : Ex := fBase + 2 * i
def foldCell (i : Ex) : Ex := fBase + 2 * i + 1
/-- `c0'_i`. -/
def c0Eff (i : Ex) : Ex := .ite (.lt i nF) (foldCell i) (c0 i)

/-- Round `i = v 0`. -/
def eRow : TRow := hgate (rr (v 0)) (e1 (v 0)) [e0 (v 0)] (eCell (v 0))
def fRow : TRow := hgate (beta (v 0)) (eCell (v 0)) [c0 (v 0)] (foldCell (v 0))
def hRow : TRow := hgate (rr (v 0)) (c2 (v 0)) [claimCell (v 0), c2 (v 0)] (hCell (v 0))
def cRow : TRow := hgate (rr (v 0)) (hCell (v 0)) [c0Eff (v 0)] (claimCell (v 0 + 1))

def roundRows : Many TRow :=
  .range nR (.app (.when (.lt (v 0) nF) (.app (.one eRow) (.one fRow))) (.app (.one hRow) (.one cRow)))

def region : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 9, tailEnd := some 0, rows := .app lanes roundRows }

def rounds : Tmpl := .one (.region region)

/-! ## Instances

The destinations of the rows are exactly the cells `base, …, base +
ownCells n f - 1`, each once, with `claim_n` where `claimOut` puts it; the
first table of a cycle key's opening has 22 rounds, 13 of them fold rounds. -/

/-- The parameter words at `n`, `f`, with own cells from `base` and the
    input cells numbered from 5000. -/
def sample (n f base : Nat) : List Nat :=
  [4, n, f, base, 5000, 5100, 5200, 5300] ++ (List.range (3 * n + 3 * min f n)).map (5400 + ·)

/-- The destination cell of each row of `rounds`, if it has one. -/
def dsts (ps : List Nat) : List (Option Nat) :=
  region.rows.eval (fun ps env (r : TRow) => r.dst.map fun i =>
    let t := ((r.c.terms.getD (i.eval ps env) default).inst ps env)
    match t.lane with
    | .fixed l => l * 512 + t.slot
    | _ => 0) ps []

#guard (dsts (sample 0 0 40)).length = 64
#guard (dsts (sample 22 13 40)).length = 64 + 4 * 13 + 2 * 9
#guard (dsts (sample 3 5 40)).length = 64 + 4 * 3
#guard ((dsts (sample 0 0 40)).filterMap id).mergeSort = List.range' 40 (ownCells 0 0)
#guard ((dsts (sample 22 13 600)).filterMap id).mergeSort = List.range' 600 (ownCells 22 13)
#guard ((dsts (sample 3 5 600)).filterMap id).mergeSort = List.range' 600 (ownCells 3 5)
#guard (dsts (sample 22 13 600)).getLast? = some (some (claimOut 22 5300 600))
#guard (dsts (sample 0 0 600)).getLast? = some none

end Dsig.Sheetpan.Opening
