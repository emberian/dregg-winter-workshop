import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.Forest`: the in-circuit check of one opening shared by several tables

`dsig_binfield::pcs::forest::verify` opens `N = 2 ^ k` committed tables at
once. Its claim is `sum_i gamma ^ i * sigma_i`; `k` index rounds bind the
table index to `r_0, …, r_(k-1)` (`sumcheck_challenge`), the weights are
`e_i = eq(r, i)` with bit `j` of `i` bound by `r_j` (`index_weights`), and
after the later rounds the claim `E` must equal `M * sum_i e_i * gamma ^ i *
W_i` (`claim == final_mle * w_eval`). Stage 0 combines the tables' opened
fibers with the same `e_i` (`mul_gf64_add_slice`).

Two templates write these checks as rows; `Dsig.Sheetpan.ForestSound`
states what every satisfying table holds, for all parameter words.

## `head`

One region in segment 0, 16 lanes of 512 slots; cell `i` is slot `i % 512`
of lane `i / 512`, and every row is active on lane 0.

Parameter words: `0` k (`k ≥ 1`); `1` the cell of gamma; `2` the cell of `M`;
`3` the cell of `E`; `4` base, the first of the template's own cells; for
each index round `j < k`, at `5 + 3 j`, `6 + 3 j`, `7 + 3 j`: the cells of
`c0_j`, `c2_j`, `r_j`; for each table `i < N`, at `5 + 3 k + 2 i` and
`6 + 3 k + 2 i`: the cells of `sigma_i` and `W_i`.

Own cells, each the destination of exactly one row (`N = 2 ^ k`):

* `S_m` (`1 ≤ m ≤ N - 1`) at `base + m - 1`: `S_1 = gamma * sigma_(N-1) +
  sigma_(N-2)`, `S_(m+1) = gamma * S_m + sigma_(N-2-m)`. `claim_0 = S_(N-1)`.
* with `R = base + N - 1`, for round `j < k`: `h_j` at `R + 2 j`,
  `h_j = r_j * c2_j + (claim_j + c2_j)`, and `claim_(j+1)` at `R + 2 j + 1`,
  `claim_(j+1) = r_j * h_j + c0_j`. So `claim_j` is at `base + N + 2 j - 2`
  for every `j ≤ k`, and `claim_k` at `claimOut k base = base + 2 ^ k + 2 k - 2`.
* with `EB = R + 2 k`, level `l` (`1 ≤ l ≤ k`) of the index weights has
  `2 ^ l` cells, cell `a` at `EB + 2 ^ l - 2 + a`. Level `l` binds
  `r_(k-l)`: cell `2 a` is `x + x * r_(k-l)` and cell `2 a + 1` is
  `x * r_(k-l)`, `x` cell `a` of level `l - 1`, level 0 the constant one.
  `e_i` is at `weightOut k base i = base + 2 ^ (k+1) + 2 k - 3 + i`.
* with `GB = EB + 2 N - 2`: `gamma ^ i` (`2 ≤ i ≤ N - 1`) at `GB + i - 2`.
* with `UB = GB + N - 2`: `u_i = e_i * gamma ^ i` (`1 ≤ i ≤ N - 1`) at
  `UB + i - 1`.
* with `AB = UB + N - 1`: `acc_0 = e_0 * W_0` at `AB`, `acc_i = u_i * W_i +
  acc_(i-1)` at `AB + i`.
* the last row checks `acc_(N-1) * M + E = 0` and defines nothing.

`ownCells k = 6 * 2 ^ k + 2 k - 6` cells in all, from `base`.

## `fibers`

One region in segment 0, 128 lanes of 256 slots. Parameter words: `0`
draws (rows act on lanes `0 .. draws - 1`); `1` N; `2` the lane holding the
weights; `3` the slot of `e_0` on it (`e_i` at slot `p3 + i`); `4` the slot
of `F_0`; `5` the slot of `F_1` (`F_i` at `p5 + i - 1` for `i ≥ 1`); `6` the
slot of `acc_0` (`acc_i` at `p6 + i`). On each lane: `acc_0 = e_0 * F_0`,
`acc_i = e_i * F_i + acc_(i-1)`; `acc_(N-1) = sum_i e_i * F_i` is at
`p6 + N - 1`.
-/

namespace Dsig.Sheetpan.Forest

open Dsig.Sheetpan Dsig.Sheetpan.Gen

set_option autoImplicit false

def P (i : Nat) : Ex := .param (.lit i)
def v (i : Nat) : Ex := .var i

/-- `BinExt::ONE`. -/
def one : Limbs := { c0 := 1 }

/-- A form `const + Σ terms`, put in canonical order at registration. -/
def lin (ts : List TTerm) (k : Limbs := {}) : TLin := { terms := ts, const := k, sort := true }

/-- `dst = a * b + Σ c + k` on lanes `0 .. count - 1`; `dst` is the last term
    of `c` as written. -/
def gate (count : Ex) (a b : TLin) (c : List TTerm) (dst : TTerm) (k : Limbs := {}) : TRow :=
  { start := 0, count, a, b, c := lin (c ++ [dst]) k, dst := some (.lit c.length) }

/-! ## Own-cell positions -/

/-- The cell of `claim_k`. -/
def claimOut (k base : Nat) : Nat := base + 2 ^ k + 2 * k - 2
/-- The cell of `e_i`. -/
def weightOut (k base i : Nat) : Nat := base + 2 ^ (k + 1) + 2 * k - 3 + i
/-- How many cells `head` defines, from `base`. -/
def ownCells (k : Nat) : Nat := 6 * 2 ^ k + 2 * k - 6

/-! ## `head` -/

/-- Cell `i`: slot `i % 512` of lane `i / 512`. -/
def atT (i : Ex) : TTerm := { slot := i % 512, lane := .fixed (i / 512) }

/-- `dst = a * b + Σ c` over cells, on lane 0. -/
def hgate (a b : Ex) (c : List Ex) (dst : Ex) : TRow :=
  gate 1 (lin [atT a]) (lin [atT b]) (c.map atT) (atT dst)

def k : Ex := P 0
def nT : Ex := .shl 1 k
def base : Ex := P 4
def c0 (j : Ex) : Ex := .param (5 + 3 * j)
def c2 (j : Ex) : Ex := .param (6 + 3 * j)
def rr (j : Ex) : Ex := .param (7 + 3 * j)
def sigma (i : Ex) : Ex := .param (5 + 3 * k + 2 * i)
def wt (i : Ex) : Ex := .param (6 + 3 * k + 2 * i)

/-- `S_m`, `m ≥ 1`. -/
def sCell (m : Ex) : Ex := base + m - 1
/-- `claim_j`; `claim_0` is `S_(N-1)`. -/
def claimCell (j : Ex) : Ex := base + nT + 2 * j - 2
def hCell (j : Ex) : Ex := base + nT - 1 + 2 * j
def eBase : Ex := base + nT - 1 + 2 * k
/-- Cell `a` of level `l` of the index weights. -/
def eCell (l a : Ex) : Ex := eBase + .shl 1 l - 2 + a
def gBase : Ex := eBase + 2 * nT - 2
/-- The cell of `gamma ^ i`, `i ≥ 1`. -/
def gCell (i : Ex) : Ex := .ite (.lt 1 i) (gBase + i - 2) (P 1)
def uBase : Ex := gBase + nT - 2
/-- `u_i`, `i ≥ 1`; `u_0` is `e_0`. -/
def uCell (i : Ex) : Ex := uBase + i - 1
def accBase : Ex := uBase + nT - 1

def sFirst : TRow := hgate (P 1) (sigma (nT - 1)) [sigma (nT - 2)] (sCell 1)
/-- `S_(m+1)` for `m = v 0 + 1`. -/
def sStep : TRow := hgate (P 1) (sCell (v 0 + 1)) [sigma (nT - 3 - v 0)] (sCell (v 0 + 2))

/-- Round `j = v 0`. -/
def hRow : TRow := hgate (rr (v 0)) (c2 (v 0)) [claimCell (v 0), c2 (v 0)] (hCell (v 0))
def cRow : TRow := hgate (rr (v 0)) (hCell (v 0)) [c0 (v 0)] (claimCell (v 0 + 1))

/-- Level 1: `1 + r_(k-1)` and `r_(k-1)`. -/
def lev1a : TRow := gate 1 (lin [] one) (lin [atT (rr (k - 1))]) [] (atT (eCell 1 0)) one
def lev1b : TRow := gate 1 (lin [] one) (lin [atT (rr (k - 1))]) [] (atT (eCell 1 1))

/-- Level `l = v 1 + 2`, from cell `a = v 0` of level `l - 1`. -/
def levX : Ex := eCell (v 1 + 1) (v 0)
def levR : Ex := rr (k - 2 - v 1)
def levA : TRow := hgate levX levR [levX] (eCell (v 1 + 2) (2 * v 0))
def levB : TRow := hgate levX levR [] (eCell (v 1 + 2) (2 * v 0 + 1))

def levels : Many TRow :=
  .app (.one lev1a) (.app (.one lev1b)
    (.range (k - 1) (.range (.shl 1 (v 0 + 1)) (.app (.one levA) (.one levB)))))

/-- `gamma ^ i` for `i = v 0 + 2`. -/
def gRow : TRow := hgate (P 1) (gCell (v 0 + 1)) [] (gBase + v 0)
/-- `u_i` for `i = v 0 + 1`. -/
def uRow : TRow := hgate (eCell k (v 0 + 1)) (gCell (v 0 + 1)) [] (uCell (v 0 + 1))
def acc0 : TRow := hgate (eCell k 0) (wt 0) [] accBase
/-- `acc_i` for `i = v 0 + 1`. -/
def accRow : TRow := hgate (uCell (v 0 + 1)) (wt (v 0 + 1)) [accBase + v 0] (accBase + v 0 + 1)
/-- `acc_(N-1) * M + E = 0`. -/
def final : TRow :=
  { start := 0, count := 1, a := lin [atT (accBase + nT - 1)], b := lin [atT (P 2)],
    c := lin [atT (P 3)] }

def headRegion : TRegion :=
  { seg := 0, laneVars := 4, slotVars := 9, tailEnd := some 0,
    rows := .app (.one sFirst) (.app (.range (nT - 2) (.one sStep))
      (.app (.range k (.app (.one hRow) (.one cRow))) (.app levels
      (.app (.range (nT - 2) (.one gRow)) (.app (.range (nT - 1) (.one uRow))
      (.app (.one acc0) (.app (.range (nT - 1) (.one accRow)) (.one final)))))))) }

def head : Tmpl := .one (.region headRegion)

/-! ## `fibers` -/

/-- Slot `s` of the row's own lane. -/
def sT (s : Ex) : TTerm := { slot := s }
/-- `e_i`: slot `p3 + i` of lane `p2`. -/
def eT (i : Ex) : TTerm := { slot := P 3 + i, lane := .fixed (P 2) }
def fT (i : Ex) : TTerm := sT (P 5 + i - 1)
def accT (i : Ex) : TTerm := sT (P 6 + i)

def fibFirst : TRow := gate (P 0) (lin [eT 0]) (lin [sT (P 4)]) [] (accT 0)
/-- `acc_i` for `i = v 0 + 1`. -/
def fibStep : TRow := gate (P 0) (lin [eT (v 0 + 1)]) (lin [fT (v 0 + 1)]) [accT (v 0)] (accT (v 0 + 1))

def fibersRegion : TRegion :=
  { seg := 0, laneVars := 7, slotVars := 8, tailEnd := some 0,
    rows := .app (.one fibFirst) (.range (P 1 - 1) (.one fibStep)) }

def fibers : Tmpl := .one (.region fibersRegion)

/-! ## Instances

At `k = 1, 2`: the row count, and the destinations of the rows are exactly
the cells `base, …, base + ownCells k - 1`, each once, with `claim_k` and
the `e_i` where `claimOut` and `weightOut` put them. -/

/-- The parameter words of `head` at `k`, with own cells from `base` and the
    input cells numbered from 1000. -/
def sample (k base : Nat) : List Nat :=
  [k, 1000, 1001, 1002, base] ++ (List.range (3 * k + 2 * 2 ^ k)).map (1003 + ·)

/-- The destination cell of each row of `head`, if it has one. -/
def dsts (ps : List Nat) : List (Option Nat) :=
  headRegion.rows.eval (fun ps env (r : TRow) => r.dst.map fun i =>
    let t := ((r.c.terms.getD (i.eval ps env) default).inst ps env)
    match t.lane with
    | .fixed l => l * 512 + t.slot
    | _ => 0) ps []

#guard (dsts (sample 1 40)).length = 9
#guard (dsts (sample 2 40)).length = 23
#guard ownCells 1 = 8 ∧ ownCells 2 = 22
#guard ((dsts (sample 1 40)).filterMap id).mergeSort = List.range' 40 (ownCells 1)
#guard ((dsts (sample 2 40)).filterMap id).mergeSort = List.range' 40 (ownCells 2)
#guard (dsts (sample 2 40)).getLast? = some none
#guard (dsts (sample 1 600)).getD 2 none = some (claimOut 1 600)
#guard (dsts (sample 2 600)).getD 6 none = some (claimOut 2 600)
#guard (List.range 4).all fun i => (dsts (sample 2 600)).contains (some (weightOut 2 600 i))
#guard ((Forest.fibers.piece [3, 4, 5, 6, 7, 8, 9]).regions.head!.rows.length) = 4

end Dsig.Sheetpan.Forest
