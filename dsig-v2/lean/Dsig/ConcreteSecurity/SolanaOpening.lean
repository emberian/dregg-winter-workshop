import Dsig.ConcreteSecurity.BinPcsAffine
import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.Tactics.StdAxioms

/-!
# The on-chain opening: the rows of every tier under the affine-combiner accounting

The opening the Solana verifier and the EVM verifier check (`dsig-v2/crates/dsig-solana-wire`:
`pcs.rs` `BaseFoldParams`, the prover in `prover.rs`, the crank steps `STEP_BF_SUMCHECK` to
`STEP_FINAL_CHECK` in `slab.rs`) is a BaseFold over the coset domains of `GF(2^64)` with challenges
in `Ext3 = GF(2^192)`, or in `Ext5 = GF(2^320)` for `Standard128`. It commits `2^m` words
(`m = code_word_vars`) interleaved with a uniformly random mask `omega` of the same size, and folds
with the affine combiner of `[CWYZ26]` everywhere:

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
`BinPcsAffine`'s at the challenge field `q = 2^logQ` of the row's target:

* the proximity witness `(agreement, mcaM, mcaD)` and the list bound `l` are those of
  `BinPcsAffine.proximity`, whose hypotheses do not involve `q`; Theorem 4.10's numerator at each
  level is `levelBoundAt logQ`: `l_B q + D^2 + ...`;
* the round-by-round error `rbr credit = max(63 l / q, 2 l / q, theta^t 2^-credit + mca / q^2)`:
  the ring switch `phi_alpha(x) = sum_(i < 64) alpha^i x^(2^i)` has degree `63` in `alpha` over
  either field (the words are `GF(2^64)`); a fold round's claim `q(alpha) + beta (e0 + alpha e1)`
  has degree `2`; one claim, so no batching term.

The targets, with `qrom t = Dsig.Spine.qromEnvelopeAt t k digestBits` at the QROM credit
`⌊powBits / 2⌋` and `classical = Dsig.Spine.classicalEnvelopeAt digestBits` (`2^64` queries) at the
full credit:

* `everyday80` (ember, 2026-12-17: its own definition): `qrom 40 ≤ 2^-80` and
  `classical ≤ 2^-104`, over `GF(2^192)` with 32-byte digests. The tier `Everyday80` meets it with
  16 grinding bits, the tier `EvmUnique80` with 20, the tier `SettleEveryday80` with 20 at the
  settlement rates;
* `standard128`: `qrom 64 ≤ 2^-128` and `classical ≤ 2^-210`, over `GF(2^320)` with 48-byte
  digests: the tier `Standard128`;
* `common128`: the round-by-round error at the full credit at most `2^-128`, no query budget, over
  `GF(2^192)`: the tiers `EvmJohnson128` and `SettleCommon128`;
* `common106`: the same at `2^-106`: the tier `EvmJohnson106`.

`Row.shapeOk` is what the verifier runs today: rate `1/8` to `1/64` with the domain within `22`
variables (`MAX_COSET_D`), at most `8` final coefficients, trees of fold `1` then `2` in the
committed view, at most `Target.queryCap` queries (`TierLayout::Q_CAP`).

The settlement rows (`settleCommon128Rows`, `settleEveryday80Rows`) are for a proof checked once per
batch: the `Everyday80` shapes at rate `2^-min(6, 20 - m)`, where each query carries
`log2 (1 / theta) ≈ 2.4` bits (`theta = 196609 / 2^20`) against `1.5` at `1/16`
(`theta = 376833 / 2^20`). `common128` needs `44` and `41` queries
there against `74` and `66` (`22` grinding bits; `20` would add one), `everyday80` `66` and `62`
against `109` and `98`. `rows_check`: every row of `rows` meets its target and misses it with one
query fewer.
-/

namespace Dsig.ConcreteSecurity.SolanaOpening

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsAffine (level listBound? levelBound levelB johnsonList agreementBits
  levelBoundAt mcaSumAt)

set_option exponentiation.threshold 8192

/-- The ring switch's degree in its challenge (`phi_alpha`, 64 terms, over either field). -/
def ringSwitchDeg : Nat := 63

/-- The targets, one per claim a tier makes. -/
inductive Target
  | everyday80
  | standard128
  | common128
  | common106
  deriving DecidableEq, Repr

namespace Target

/-- `log2 q`: challenges in `Ext5 = GF(2^320)` for `standard128`, in `Ext3 = GF(2^192)` otherwise. -/
def logQ : Target → Nat
  | .standard128 => 320
  | _ => 192

/-- Merkle digest bits (`SolanaSecurityTier::digest_bytes`). -/
def digestBits : Target → Nat
  | .standard128 => 384
  | _ => 256

/-- The most queries the verifier's layout holds (`TierLayout::Q_CAP`). -/
def queryCap : Target → Nat
  | .standard128 => 312
  | _ => 200

/-- The name in a descriptor line. -/
def tag : Target → String
  | .everyday80 => "e80"
  | .standard128 => "s128"
  | .common128 => "c128"
  | .common106 => "c106"

end Target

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

/-- `(l, mca)` of the proximity analysis at the target's `q`. -/
def proximity (r : Row) : Option (Nat × Nat) := do
  let l ← listBound? r.w r.logInvRate r.finalVars r.agreement
  let mca ← mcaSumAt r.target.logQ r.w r.logInvRate r.finalVars r.agreement r.mcaM r.mcaD
  if 2 ^ agreementBits < r.agreement ∨ r.finalVars = 0 ∨ r.w ≤ r.finalVars then none else some (l, mca)

/-- The round-by-round error with `credit` grinding bits credited. -/
def rbr (r : Row) (credit : Nat) : Frac :=
  match r.proximity with
  | none => 1
  | some (l, mca) =>
    let q := 2 ^ r.target.logQ
    Frac.max (Frac.max ⟨ringSwitchDeg * l, q, Nat.pow_pos (by decide)⟩ ⟨2 * l, q, Nat.pow_pos (by decide)⟩)
      (⟨r.agreement ^ r.queries, 2 ^ (agreementBits * r.queries + credit), Nat.pow_pos (by decide)⟩ +
        ⟨mca, 2 ^ (2 * r.target.logQ), Nat.pow_pos (by decide)⟩)

/-- What the verifier runs today (`slab.rs`, `pcs.rs`). -/
def shapeOk (r : Row) : Bool :=
  decide (3 ≤ r.logInvRate) && decide (r.logInvRate ≤ 6) && decide (1 ≤ r.finalVars) && decide (r.finalVars ≤ 3)
    && decide (r.finalVars + 1 ≤ r.codeVars) && r.folds % 2 == 1
    && decide (r.codeVars + r.logInvRate ≤ 22) && decide (r.powBits ≤ 63)
    && decide (0 < r.queries) && decide (r.queries ≤ r.target.queryCap)

/-- The target's level at the row's query count. -/
def levelOk (r : Row) : Bool :=
  match r.target with
  | .everyday80 =>
    decide (Dsig.Spine.qromEnvelopeAt 40 r.challengeRounds r.target.digestBits (r.rbr (r.powBits / 2)) ≤ Frac.twoNeg 80) &&
      decide (Dsig.Spine.classicalEnvelopeAt r.target.digestBits (r.rbr r.powBits) ≤ Frac.twoNeg 104)
  | .standard128 =>
    decide (Dsig.Spine.qromEnvelopeAt 64 r.challengeRounds r.target.digestBits (r.rbr (r.powBits / 2)) ≤ Frac.twoNeg 128) &&
      decide (Dsig.Spine.classicalEnvelopeAt r.target.digestBits (r.rbr r.powBits) ≤ Frac.twoNeg 210)
  | .common128 => decide (r.rbr r.powBits ≤ Frac.twoNeg 128)
  | .common106 => decide (r.rbr r.powBits ≤ Frac.twoNeg 106)

def meets (r : Row) : Bool := r.shapeOk && r.proximity.isSome && r.levelOk

/-- One query fewer misses the target. -/
def tight (r : Row) : Bool := !{ r with queries := r.queries - 1 }.levelOk

/-- The least query count in `1..queryCap` meeting the level, by bisection. -/
def leastQueries (r : Row) : Option Nat := Id.run do
  let ok := fun t => ({ r with queries := t } : Row).levelOk
  if !ok r.target.queryCap then return none
  let mut x := 1
  let mut y := r.target.queryCap
  for _ in [0:16] do
    if x < y then
      let mid := x + (y - x) / 2
      if ok mid then y := mid else x := mid + 1
  return some x

/-- The descriptor line the Rust gate recomputes. -/
def line (r : Row) : String :=
  s!"solopen m={r.codeVars} target={r.target.tag} rate={r.logInvRate} final={r.finalVars} pow={r.powBits} theta={r.agreement} mcaM={r.mcaM} mcaD={r.mcaD} q={r.queries}"

end Row

/-- The `Everyday80` rows, one per committed size `m = code_word_vars` (`BaseFoldParams::everyday80`; the
d12 JoinSplit key, `word_vars = 14`, is `m = 16`), at rate `1/16`, 16 grinding bits and the verifier's final size (`3` at
even `m`, `2` at odd), sized by `Dsig.Cost.leastProximity (m + 1) 4 f` and the least count. The
same shapes at rate `1/8` need 141 and 161 queries. -/
def everyday80Rows : List Row :=
  [ ⟨11, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨12, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩,
    ⟨13, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨14, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩,
    ⟨15, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨16, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩,
    ⟨17, 4, 2, 16, .everyday80, 376833, 133, 797, 109⟩,
    ⟨18, 4, 3, 16, .everyday80, 335873, 142, 842, 98⟩ ]

/-- The `Standard128` rows (`BaseFoldParams::standard128`): rate `1/8`, 20 grinding bits. -/
def standard128Rows : List Row :=
  [ ⟨12, 3, 3, 20, .standard128, 475137, 12, 46, 223⟩,
    ⟨13, 3, 2, 20, .standard128, 524289, 16, 67, 255⟩,
    ⟨14, 3, 3, 20, .standard128, 475137, 12, 46, 223⟩,
    ⟨15, 3, 2, 20, .standard128, 524289, 16, 67, 255⟩,
    ⟨16, 3, 3, 20, .standard128, 475137, 12, 46, 223⟩,
    ⟨17, 3, 2, 20, .standard128, 524289, 16, 67, 255⟩,
    ⟨18, 3, 3, 20, .standard128, 475137, 12, 46, 223⟩ ]

/-- `everyday80Rows`' shapes at another grinding and target, `even` queries at even `m` and `odd` at
odd: the shapes of `BaseFoldParams::evm`. -/
def evmRows (powBits : Nat) (target : Target) (even odd : Nat) : List Row :=
  (everyday80Rows.take 6).map fun r => { r with powBits, target, queries := if r.codeVars % 2 = 0 then even else odd }

/-- The `EvmUnique80` rows: `Everyday80`'s target and shapes at 20 grinding bits. -/
def evmUnique80Rows : List Row := evmRows 20 .everyday80 97 108

/-- The `EvmJohnson128` rows. -/
def evmJohnson128Rows : List Row := evmRows 20 .common128 66 74

/-- The `EvmJohnson106` rows. -/
def evmJohnson106Rows : List Row := evmRows 22 .common106 52 57

/-- The `SettleCommon128` rows (`BaseFoldParams::settle`): `everyday80Rows`' shapes at rate
`2^-min(6, 20 - m)` and 22 grinding bits, each witness `Dsig.Cost.leastProximity (m + 1) rate f`. -/
def settleCommon128Rows : List Row :=
  [ ⟨11, 6, 2, 22, .common128, 196609, 51, 624, 44⟩,
    ⟨12, 6, 3, 22, .common128, 174081, 38, 464, 41⟩,
    ⟨13, 6, 2, 22, .common128, 196609, 51, 624, 44⟩,
    ⟨14, 6, 3, 22, .common128, 174081, 38, 464, 41⟩,
    ⟨15, 5, 2, 22, .common128, 278529, 16, 139, 56⟩,
    ⟨16, 4, 3, 22, .common128, 335873, 142, 842, 65⟩ ]

/-- The `SettleEveryday80` rows: the same shapes and rates at 20 grinding bits. -/
def settleEveryday80Rows : List Row :=
  [ ⟨11, 6, 2, 20, .everyday80, 196609, 51, 624, 66⟩,
    ⟨12, 6, 3, 20, .everyday80, 174081, 38, 464, 62⟩,
    ⟨13, 6, 2, 20, .everyday80, 196609, 51, 624, 66⟩,
    ⟨14, 6, 3, 20, .everyday80, 174081, 38, 464, 62⟩,
    ⟨15, 5, 2, 20, .everyday80, 278529, 16, 139, 83⟩,
    ⟨16, 4, 3, 20, .everyday80, 335873, 142, 842, 97⟩ ]

/-- Every tier's rows. -/
def rows : List Row :=
  everyday80Rows ++ standard128Rows ++ evmUnique80Rows ++ evmJohnson128Rows ++ evmJohnson106Rows ++
    settleCommon128Rows ++ settleEveryday80Rows

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- Every row is a shape the verifier runs, its proximity analysis holds, it meets
its target, and one query fewer does not. -/
theorem rows_check : rows.all (fun r => r.meets && r.tight) = true := by
  decide +kernel

#assert_std_axioms rows_check

-- Each count is the one the bisection finds.
#guard rows.all fun r => r.leastQueries == some r.queries

-- The descriptor lines `crates/dsig-solana-wire/tests/lean_sol_open.rs` requires
-- `BaseFoldParams::for_tier` to have, tier by tier.
/--
info: solopen m=11 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=12 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
solopen m=13 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=14 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
solopen m=15 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=16 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
solopen m=17 target=e80 rate=4 final=2 pow=16 theta=376833 mcaM=133 mcaD=797 q=109
solopen m=18 target=e80 rate=4 final=3 pow=16 theta=335873 mcaM=142 mcaD=842 q=98
solopen m=12 target=s128 rate=3 final=3 pow=20 theta=475137 mcaM=12 mcaD=46 q=223
solopen m=13 target=s128 rate=3 final=2 pow=20 theta=524289 mcaM=16 mcaD=67 q=255
solopen m=14 target=s128 rate=3 final=3 pow=20 theta=475137 mcaM=12 mcaD=46 q=223
solopen m=15 target=s128 rate=3 final=2 pow=20 theta=524289 mcaM=16 mcaD=67 q=255
solopen m=16 target=s128 rate=3 final=3 pow=20 theta=475137 mcaM=12 mcaD=46 q=223
solopen m=17 target=s128 rate=3 final=2 pow=20 theta=524289 mcaM=16 mcaD=67 q=255
solopen m=18 target=s128 rate=3 final=3 pow=20 theta=475137 mcaM=12 mcaD=46 q=223
solopen m=11 target=e80 rate=4 final=2 pow=20 theta=376833 mcaM=133 mcaD=797 q=108
solopen m=12 target=e80 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=97
solopen m=13 target=e80 rate=4 final=2 pow=20 theta=376833 mcaM=133 mcaD=797 q=108
solopen m=14 target=e80 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=97
solopen m=15 target=e80 rate=4 final=2 pow=20 theta=376833 mcaM=133 mcaD=797 q=108
solopen m=16 target=e80 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=97
solopen m=11 target=c128 rate=4 final=2 pow=20 theta=376833 mcaM=133 mcaD=797 q=74
solopen m=12 target=c128 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=66
solopen m=13 target=c128 rate=4 final=2 pow=20 theta=376833 mcaM=133 mcaD=797 q=74
solopen m=14 target=c128 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=66
solopen m=15 target=c128 rate=4 final=2 pow=20 theta=376833 mcaM=133 mcaD=797 q=74
solopen m=16 target=c128 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=66
solopen m=11 target=c106 rate=4 final=2 pow=22 theta=376833 mcaM=133 mcaD=797 q=57
solopen m=12 target=c106 rate=4 final=3 pow=22 theta=335873 mcaM=142 mcaD=842 q=52
solopen m=13 target=c106 rate=4 final=2 pow=22 theta=376833 mcaM=133 mcaD=797 q=57
solopen m=14 target=c106 rate=4 final=3 pow=22 theta=335873 mcaM=142 mcaD=842 q=52
solopen m=15 target=c106 rate=4 final=2 pow=22 theta=376833 mcaM=133 mcaD=797 q=57
solopen m=16 target=c106 rate=4 final=3 pow=22 theta=335873 mcaM=142 mcaD=842 q=52
solopen m=11 target=c128 rate=6 final=2 pow=22 theta=196609 mcaM=51 mcaD=624 q=44
solopen m=12 target=c128 rate=6 final=3 pow=22 theta=174081 mcaM=38 mcaD=464 q=41
solopen m=13 target=c128 rate=6 final=2 pow=22 theta=196609 mcaM=51 mcaD=624 q=44
solopen m=14 target=c128 rate=6 final=3 pow=22 theta=174081 mcaM=38 mcaD=464 q=41
solopen m=15 target=c128 rate=5 final=2 pow=22 theta=278529 mcaM=16 mcaD=139 q=56
solopen m=16 target=c128 rate=4 final=3 pow=22 theta=335873 mcaM=142 mcaD=842 q=65
solopen m=11 target=e80 rate=6 final=2 pow=20 theta=196609 mcaM=51 mcaD=624 q=66
solopen m=12 target=e80 rate=6 final=3 pow=20 theta=174081 mcaM=38 mcaD=464 q=62
solopen m=13 target=e80 rate=6 final=2 pow=20 theta=196609 mcaM=51 mcaD=624 q=66
solopen m=14 target=e80 rate=6 final=3 pow=20 theta=174081 mcaM=38 mcaD=464 q=62
solopen m=15 target=e80 rate=5 final=2 pow=20 theta=278529 mcaM=16 mcaD=139 q=83
solopen m=16 target=e80 rate=4 final=3 pow=20 theta=335873 mcaM=142 mcaD=842 q=97
-/
#guard_msgs in
#eval do for r in rows do IO.println r.line

end Dsig.ConcreteSecurity.SolanaOpening
