import Dsig.Spine.BinPcsBridge
import Dsig.Tactics.StdAxioms

/-!
# `BinPcs` plan rows: the accounting, in exact arithmetic, and the opening at each row

A row of the transparent opening's plan table (`crates/dsig-binfield/src/pcs_plan.rs`,
`BinPlan`), the shape `BinPcsParams::for_target` deploys for its size and target, is the size and target with every integer the opening's wire depends on: the rate
`2^-logInvRate`, a fold per stage, `2^finalVars` final coefficients, the grinding bits and the
query count. Its shape `Row.shape` is a `Dsig.Spine.BinPcsShape`, the shape the opening's model
in `Dsig.Spine.Batch` is stated over; the uniform-fold `BinPcsSpec`s of `BinPcsParams::new` (the default before the table) are
the instances `BinPcsSpec.toShape`.

`Row.soundness` is the accounting of `BinPcsParams` (`pcs.rs`, `build_params`) over exact
fractions:

* the round-by-round error `binPcsRbrErrorPow`: the largest of the claim-batching term
  (`1024` claims, the most `bind_pcs_statement` accepts), the ring-switch term, a sum-check
  round, and the query term `((2^r + 1)/2^(r+1))^q 2^-credit` plus `[BCIKS20]`'s
  `2^d0 / 2^320`, with `d0 = bitVars - 6 + logInvRate`;
* the grinding credit: the full `powBits` classically, `⌊powBits / 2⌋` in the QROM;
* `Classical128`: `classicalRomEnvelope` (`t eps + 4 t^2 / 2^400` at `t = 2^64`) at most `2^-128`;
* `Qrom128`: `qromEnvelope k` (`slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^400)`) at most
  `2^-128`, with `k = Row.challengeRounds`, the same function of the shape as
  `BinPcsParams::challenge_rounds_of`.

`Row.meets` decides the shape limits of `BinPcsParams::new_with_schedule`, the round-by-round
level the uniform shapes are held to (`2^-192` classical, `2^-264` QROM, as
`uniform_binPcs_classical128_sound` and `uniform_binPcs_qrom128_sound`), and the target;
`Row.tight` that one query fewer misses the target. The generated module
`Dsig.ConcreteSecurity.BinPcsShipped` holds the rows and proves both for each by kernel
reduction.

`rows_opening_sound` is the verifier statement the uniform shapes have
(`uniform_binPcs_classical128_opening_sound`, `uniform_binPcs_qrom128_opening_sound`), at each
row's shape and with its grinding: under the same `[BCIKS20]` hypothesis
`BCIKS20_UniqueDecodingBaseFoldSound`, now at the row's shape, the verifier accepts a false
claim on at most `2^-184` (classical) or `2^-256` (QROM) of the joint grinding words and coins. -/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

open Dsig.ConcreteSecurity
open Dsig.Spine (BinPcsShape binPcsRbrErrorPow classicalRomEnvelope qromEnvelope)

/-- The two security targets (`BinTarget::Classical128`, `BinTarget::Qrom128`). -/
inductive Target
  | classical128
  | qrom128
  deriving DecidableEq, Repr

/-- One plan row (`BinPlan`). -/
structure Row where
  bitVars : Nat
  target : Target
  logInvRate : Nat
  folds : List Nat
  finalVars : Nat
  powBits : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace Row

/-- The opening's shape. -/
def shape (r : Row) : BinPcsShape := ⟨r.bitVars, r.logInvRate, r.folds, r.finalVars, r.queries⟩

def wordVars (r : Row) : Nat := r.shape.wordVars

/-- The challenge rounds the QROM envelope charges (`BinPcsParams::challenge_rounds_of`): the
shape's (`eta` and `alpha`, a round per variable of the sum-check, one per tree, the query
challenge and one more) and the grinding challenge when there is one. -/
def challengeRounds (r : Row) : Nat :=
  r.shape.challengeRounds + (if 0 < r.powBits then 1 else 0)

/-- Grinding bits credited: all of them classically, `⌊powBits / 2⌋` in the QROM (Grover). -/
def credit (r : Row) : Nat :=
  match r.target with
  | .classical128 => r.powBits
  | .qrom128 => r.powBits / 2

/-- The most claims one opening accepts (`bind_pcs_statement`). -/
def maxClaims : Nat := 1024

/-- The round-by-round error of the row's shape under the accounting. -/
def rbr (r : Row) : Frac := binPcsRbrErrorPow r.shape r.credit maxClaims

/-- The round-by-round level the uniform shapes are held to: `2^-192` classical, `2^-264` QROM. -/
def rbrBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 192
  | .qrom128 => 264

/-- The verifier's accepting fraction on a false claim, `2^-(rbrBits - 8)`: the uniform shapes'
`2^-184` and `2^-256`. -/
def openingBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 184
  | .qrom128 => 256

/-- The soundness error at `2^64` adversary queries for the row's target. -/
def soundness (r : Row) : Frac :=
  match r.target with
  | .classical128 => classicalRomEnvelope r.rbr
  | .qrom128 => qromEnvelope r.challengeRounds r.rbr

/-- The shape limits of `BinPcsParams::new_with_schedule`, and at least one query. -/
def shapeOk (r : Row) : Bool :=
  decide (1 ≤ r.logInvRate) && decide (r.logInvRate ≤ 4)
    && decide (6 ≤ r.finalVars) && decide (r.finalVars ≤ 12)
    && decide (7 + r.finalVars ≤ r.bitVars) && decide (r.bitVars + r.logInvRate ≤ 66)
    && !r.folds.isEmpty && decide (r.folds.length ≤ 64)
    && r.folds.all (fun k => decide (1 ≤ k) && decide (k ≤ 8))
    && decide (r.folds.sum + r.finalVars = r.wordVars)
    && decide (r.powBits ≤ 63) && decide (0 < r.queries)

/-- The row is a valid shape, has round-by-round error at most `2^-rbrBits`, and meets its target. -/
def meets (r : Row) : Bool :=
  r.shapeOk && decide (r.rbr ≤ Frac.twoNeg r.rbrBits) && decide (r.soundness ≤ Frac.twoNeg 128)

/-- One query fewer misses the target: the row's count is the least the accounting admits. -/
def tight (r : Row) : Bool := !decide ({ r with queries := r.queries - 1 }.soundness ≤ Frac.twoNeg 128)

/-- The descriptor line the gate test `crates/dsig-binfield/tests/lean_binpcs_plan.rs` recomputes. -/
def line (r : Row) : String :=
  let t := match r.target with
    | .classical128 => "c"
    | .qrom128 => "q"
  s!"binpcs n={r.bitVars} target={t} rate={r.logInvRate} folds={",".intercalate (r.folds.map toString)} final={r.finalVars} pow={r.powBits} q={r.queries} k={r.challengeRounds}"

theorem soundness_le_of_meets {r : Row} (h : r.meets = true) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold meets at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem rbr_le_of_meets {r : Row} (h : r.meets = true) : r.rbr ≤ Frac.twoNeg r.rbrBits := by
  unfold meets at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- A valid shape has at most `256` rounds (`wordVars ≤ 59`, `totalFolds ≤ wordVars`). -/
theorem rounds_le_256_of_meets {r : Row} (h : r.meets = true) :
    3 + r.shape.wordVars + r.shape.totalFolds ≤ 256 := by
  unfold meets shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  show 3 + (r.bitVars - 6) + (r.bitVars - 6 - r.finalVars) ≤ 256
  omega

theorem rbrBits_eq (r : Row) : r.rbrBits = r.openingBits + 8 := by
  unfold rbrBits openingBits; cases r.target <;> rfl

end Row

/-! ## The opening at a row's shape -/

section Opening

open Dsig.Spine
open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

/-- **The verifier statement at a row.** For every committed word table, every list of at most
`1024` claims on `6 + wordVars` variables of which one is false, every prover strategy, and
every `N > 0` (the `N · 2^powBits` grinding words): if the strategy's BaseFold acceptance
satisfies `BCIKS20_UniqueDecodingBaseFoldSound` at the row's shape and no Merkle collision
occurs, the grinding check and `binPcsVerifyAt` together accept on at most a `2^-openingBits`
fraction of the joint words and verifier coins. The hypotheses are those of
`uniform_binPcs_classical128_opening_sound`, with the shape the row's. -/
def Row.OpeningSound (r : Row) : Prop :=
  ∀ (N : Nat) (_ : 0 < N) (wTable : Nat → GF2_64) (claims : List (Claim BinExt320))
    (_ : claims.length ≤ Row.maxClaims)
    (_ : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (trueFinal : List BinExt320 → List BinExt320)
    (_ : ∀ η α, Tsum η α [] =
      query 320 (2 ^ r.shape.wordVars)
        (fun k y => extBit (combinedHiWeight r.shape.wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (_ : ∀ η α rPrime, rPrime.length = r.shape.wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (_ : ∀ η α pref x, pref.length < r.shape.wordVars →
      (Gring η α pref).eval x = Tsum η α (pref ++ [x]))
    (_ : ∀ η α pref, pref.length < r.shape.wordVars → (Gring η α pref).coeffs.length ≤ 3)
    (_ : ∀ η α pref, pref.length < r.shape.wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (_ : ∀ rPrime, rPrime.length = r.shape.wordVars →
      finalEval (trueFinal (rPrime.take r.shape.totalFolds)) (rPrime.drop r.shape.totalFolds) = trueP rPrime)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (merkleCollision : Prop)
    (_ : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound r.shape (baseFoldAccepts η α) trueFinal
      merkleCollision)
    (_ : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable))
    (_ : ¬ merkleCollision),
    let p := r.shape
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits

theorem Row.credit_le (r : Row) : r.credit ≤ r.powBits := by
  unfold Row.credit; cases r.target
  · exact Nat.le_refl _
  · exact Nat.div_le_self _ _

/-- **`Row.openingSound_of_meets`.** A row that meets its target has the verifier statement:
`binPcs_pow_opening_sound` at the row's shape, then the round count
(`binPcsSoundnessErrorPow_le_rounds_mul_rbr`), the claim count, and the row's
round-by-round level. -/
theorem Row.openingSound_of_meets {r : Row} (h : r.meets = true) : r.OpeningSound := by
  intro N hN wTable claims hK hclLen laneEvals ringP finalOf finalEval Tsum Gring wEval trueP trueFinal
    hT0 hTfin hGring hGdeg hGsum hfinal baseFoldAccepts merkleCollision hbf hfalse hnocoll
  intro p S AllCoins AllCoinsPow accPow
  have hpow := binPcs_pow_opening_sound r.shape r.powBits r.credit r.credit_le N hN wTable claims
    hclLen laneEvals ringP finalOf finalEval Tsum Gring wEval trueP trueFinal hT0 hTfin hGring hGdeg
    hGsum hfinal baseFoldAccepts merkleCollision hbf hfalse hnocoll
  have hbridge := binPcsSoundnessErrorPow_le_rounds_mul_rbr r.shape r.credit claims.length
  have hrbr : binPcsRbrErrorPow r.shape r.credit claims.length ≤ Frac.twoNeg (r.openingBits + 8) := by
    rw [← Row.rbrBits_eq]
    exact Frac.le_trans (binPcsRbrErrorPow_mono_claims r.shape r.credit hK) (Row.rbr_le_of_meets h)
  exact Frac.le_trans hpow (Frac.le_trans hbridge
    (rounds_mul_twoNeg _ r.openingBits (Row.rounds_le_256_of_meets h) _ hrbr))

/-- **`rows_opening_sound`.** Every row of a list whose rows all `meet` has the verifier
statement `Row.OpeningSound`. -/
theorem rows_opening_sound (rows : List Row) (h : rows.all Row.meets = true) :
    ∀ r ∈ rows, r.OpeningSound :=
  fun r hr => Row.openingSound_of_meets (List.all_eq_true.mp h r hr)

end Opening

#assert_std_axioms Row.openingSound_of_meets rows_opening_sound

end Dsig.ConcreteSecurity.BinPcsPlan
