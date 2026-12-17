import Dsig.ConcreteSecurity.BinPcsAffine
import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.Tactics.StdAxioms

/-!
# The Solana pool's opening: its rows under the affine-combiner accounting over `GF(2^192)`

The opening the Solana verifier checks (`dsig-v2/crates/dsig-solana-wire`: `pcs.rs`
`BaseFoldParams`, the prover in `prover.rs`, the crank steps `STEP_BF_SUMCHECK` to
`STEP_FINAL_CHECK` in `slab.rs`) is a BaseFold over the coset domains of `GF(2^64)` with
challenges in `Ext3 = GF(2^192)`. It commits `2^m` words (`m = code_word_vars`) interleaved with a
uniformly random mask `omega` of the same size, and folds with the affine combiner of `[CWYZ26]`
everywhere:

* the mask joins the word as `m + (gamma + delta Y) omega` (`pcs::mask_join`), which is the affine
  fold of the interleaved polynomial of `m + 1` variables from a virtual step below the committed
  domain (its domain exists: an affine subspace of dimension `d + 1` whose normalised subspace
  polynomial maps it two to one onto the step-0 coset);
* every fold round sends `(c0, c2)` and `(e0, e1)` and folds with `(alpha, beta)`
  (`pcs::affine_fold_pair`); the coefficients past the end of every `Y p_o` add up to one high
  coefficient, sent with the final polynomial.

So in the terms of `BinPcsAffine` the opening has `w = m + 1` variables, rate `2^-logInvRate`,
`f = finalVars` final variables and `k = w - f` folds, first stage `2` (the mask join and the first
fold, one stage-0 leaf of two points of both words) and `2` per later tree. Its accounting is
`BinPcsAffine`'s at the challenge field `q = 2^192`:

* the proximity witness `(agreement, mcaM, mcaD)` and the list bound `l` are those of
  `BinPcsAffine.proximity`, whose hypotheses do not involve `q`; Theorem 4.10's numerator at each
  level is `levelBoundAt 192`: `l_B q + D^2 + ...` with `q = 2^192`;
* the round-by-round error `rbr credit = max(63 l / q, 2 l / q, theta^t 2^-credit + mca / q^2)`:
  the ring switch `phi_alpha(x) = sum_(i < 64) alpha^i x^(2^i)` has degree `63` in `alpha`; a fold
  round's claim `q(alpha) + beta (e0 + alpha e1)` has degree `2`; one claim, so no batching term;
* `Everyday80` (ember, 2026-12-17: its own definition): `Dsig.Spine.qromEnvelopeAt 40 k 256` at the
  QROM credit `⌊powBits / 2⌋` at most `2^-80`, and `Dsig.Spine.classicalEnvelopeAt 256` at the full
  credit at most `2^-104` (32-byte digests);
* `Common128`, for comparison only: the error at the full credit at most `2^-128`, no query budget.

`Row.shapeOk` is what the verifier runs today: rate `1/8` or `1/16`, at most `8` final coefficients,
trees of fold `1` then `2` in the committed view, at most `200` queries (`TierLayout::Q_CAP`).
`rows_check`: every row of `rows` meets its target and misses it with one query fewer.
-/

namespace Dsig.ConcreteSecurity.SolanaOpening

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsAffine (level listBound? levelBound levelB johnsonList agreementBits)

set_option exponentiation.threshold 8192

/-- `log2 q`: challenges in `Ext3 = GF(2^192)`. -/
def logQ : Nat := 192

/-- The ring switch's degree in its challenge (`phi_alpha`, 64 terms). -/
def ringSwitchDeg : Nat := 63

/-- Theorem 4.10's numerator `N` (`eps <= N / q^2`) at `q = 2^logF`: `BinPcsAffine.levelBound`'s,
whose `l_B q` term is taken at `2^320`, with that term at `2^logF`. -/
def levelBoundAt (logF n d a m bigD : Nat) : Option Nat := do
  let big ← levelBound n d a m bigD
  let lB ← johnsonList n (levelB n d a) (d + 1)
  return big - lB * 2 ^ BinPcsAffine.logField + lB * 2 ^ logF

/-- `sum_(j = 1)^k N_j` at `q = 2^logF`, when every level's bound exists. -/
def mcaSumAt (logF w r f c m bigD : Nat) : Option Nat :=
  (List.range (w - f)).foldl
    (fun acc i => match acc, level w r f c (i + 1) with
      | some s, some (n, d, a) => (levelBoundAt logF n d a m bigD).map (s + ·)
      | _, _ => none)
    (some 0)

/-- The targets. -/
inductive Target
  | everyday80
  | common128
  deriving DecidableEq, Repr

/-- One row: the committed word's variables (`code_word_vars`), rate, final size, grinding,
target, proximity witness and queries. -/
structure Row where
  codeVars : Nat
  logInvRate : Nat
  finalVars : Nat
  powBits : Nat
  target : Target
  agreement : Nat
  mcaM : Nat
  mcaD : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace Row

/-- The analysis' variables: the committed word's and the mask join's. -/
def w (r : Row) : Nat := r.codeVars + 1

/-- Folds of the committed word (`BaseFoldParams::total_folds`). -/
def folds (r : Row) : Nat := r.codeVars - r.finalVars

/-- Trees: fold `1`, then `2` each (`BaseFoldParams::num_trees`). -/
def trees (r : Row) : Nat := (r.folds + 1) / 2

/-- Challenge rounds the QROM envelope charges: the ring switch, the mask join, a round per fold,
one per tree, the final polynomial, the query challenge and the grinding challenge. -/
def challengeRounds (r : Row) : Nat := 4 + r.w + r.trees + (if 0 < r.powBits then 1 else 0)

/-- `(l, mca)` of the proximity analysis at `q = 2^192`. -/
def proximity (r : Row) : Option (Nat × Nat) := do
  let l ← listBound? r.w r.logInvRate r.finalVars r.agreement
  let mca ← mcaSumAt logQ r.w r.logInvRate r.finalVars r.agreement r.mcaM r.mcaD
  if 2 ^ agreementBits < r.agreement ∨ r.finalVars = 0 ∨ r.w ≤ r.finalVars then none else some (l, mca)

/-- The round-by-round error with `credit` grinding bits credited. -/
def rbr (r : Row) (credit : Nat) : Frac :=
  match r.proximity with
  | none => 1
  | some (l, mca) =>
    let q := 2 ^ logQ
    Frac.max (Frac.max ⟨ringSwitchDeg * l, q, Nat.pow_pos (by decide)⟩ ⟨2 * l, q, Nat.pow_pos (by decide)⟩)
      (⟨r.agreement ^ r.queries, 2 ^ (agreementBits * r.queries + credit), Nat.pow_pos (by decide)⟩ +
        ⟨mca, 2 ^ (2 * logQ), Nat.pow_pos (by decide)⟩)

/-- What the verifier runs today (`slab.rs`, `pcs.rs`). -/
def shapeOk (r : Row) : Bool :=
  decide (r.logInvRate = 3 ∨ r.logInvRate = 4) && decide (1 ≤ r.finalVars) && decide (r.finalVars ≤ 3)
    && decide (r.finalVars + 1 ≤ r.codeVars) && r.folds % 2 == 1
    && decide (r.codeVars + r.logInvRate ≤ 20) && decide (r.powBits ≤ 63)
    && decide (0 < r.queries) && decide (r.queries ≤ 200)

/-- The target's level at the row's query count. -/
def levelOk (r : Row) : Bool :=
  match r.target with
  | .everyday80 =>
    decide (Dsig.Spine.qromEnvelopeAt 40 r.challengeRounds 256 (r.rbr (r.powBits / 2)) ≤ Frac.twoNeg 80) &&
      decide (Dsig.Spine.classicalEnvelopeAt 256 (r.rbr r.powBits) ≤ Frac.twoNeg 104)
  | .common128 => decide (r.rbr r.powBits ≤ Frac.twoNeg 128)

def meets (r : Row) : Bool := r.shapeOk && r.proximity.isSome && r.levelOk

/-- One query fewer misses the target. -/
def tight (r : Row) : Bool := !{ r with queries := r.queries - 1 }.levelOk

/-- The least query count in `1..200` meeting the level, by bisection. -/
def leastQueries (r : Row) : Option Nat := Id.run do
  let ok := fun t => ({ r with queries := t } : Row).levelOk
  if !ok 200 then return none
  let mut x := 1
  let mut y := 200
  for _ in [0:16] do
    if x < y then
      let mid := x + (y - x) / 2
      if ok mid then y := mid else x := mid + 1
  return some x

/-- The descriptor line the Rust gate recomputes. -/
def line (r : Row) : String :=
  s!"solopen m={r.codeVars} target={match r.target with | .everyday80 => "e80" | .common128 => "c128"} rate={r.logInvRate} final={r.finalVars} pow={r.powBits} theta={r.agreement} mcaM={r.mcaM} mcaD={r.mcaD} q={r.queries}"

end Row

/-- The `Everyday80` rows, one per committed size `m = code_word_vars` (`BaseFoldParams::everyday80`; the
d12 JoinSplit key, `word_vars = 14`, is `m = 16`), at rate `1/16`, 16 grinding bits and the verifier's final size (`3` at
even `m`, `2` at odd), sized by `Dsig.Cost.leastProximity (m + 1) 4 f` and the least count. The
same shapes at rate `1/8` need 141 and 161 queries; at `Common128` 69 and 76. -/
def rows : List Row :=
  [ ⟨11, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨12, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩,
    ⟨13, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨14, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩,
    ⟨15, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨16, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩ ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- Every row is a shape the verifier runs, its proximity analysis holds at `q = 2^192`, it meets
`Everyday80`, and one query fewer does not. -/
theorem rows_check : rows.all (fun r => r.meets && r.tight) = true := by
  decide +kernel

#assert_std_axioms rows_check

-- The descriptor lines `crates/dsig-solana-wire/tests/lean_sol_open.rs` requires
-- `BaseFoldParams::everyday80` to have.
/--
info: solopen m=11 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=12 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
solopen m=13 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=14 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
solopen m=15 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=16 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
-/
#guard_msgs in
#eval do for r in rows do IO.println r.line

end Dsig.ConcreteSecurity.SolanaOpening
