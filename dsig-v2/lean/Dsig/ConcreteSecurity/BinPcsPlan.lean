import Dsig.Spine.BinPcsBridge
import Dsig.Tactics.StdAxioms

/-!
# `BinPcs` plan rows: the accounting, in exact arithmetic, and the opening at each row

A row of the transparent opening's plan table (`crates/dsig-binfield/src/pcs_plan.rs`,
`BinPlan`), the shape `BinPcsParams::for_target` deploys for its size and target, is the size and
target with every integer the opening's wire and its proximity analysis depend on: the rate
`2^-logInvRate`, a fold per stage, `2^finalVars` final coefficients, the grinding bits, the
proximity witness (query agreement `agreement / 2^20` and the interpolation pair `(mcaM, mcaD)`)
and the query count. Its shape `Row.shape` is a `Dsig.Spine.BinPcsShape`, the shape the opening's
model in `Dsig.Spine.Batch` is stated over.

`Row.soundness` is the accounting of `BinPcsParams` (`pcs.rs`, `build_params`;
`crates/dsig-binfield/src/accounting.rs`) over exact fractions:

* the proximity analysis `Row.shape.proximity` (`Dsig.ConcreteSecurity.BinPcsAffine.proximity`):
  `[CWYZ26]` Theorem 4.10's hypotheses at every fold with the row's `(m, D)`, the folds' MCA error
  `mca / q^2`, and the list bound `l` (Lemma 3.2) at level `0`;
* the round-by-round error `binPcsRbrErrorPow` at `l` list members and `1024` claims (the most
  `bind_pcs_statement` accepts): `max(l (K - 1)/q, 319 l/q, 2 l/q, theta^t 2^-credit + mca/q^2)`;
* the grinding credit: the full `powBits` classically, `⌊powBits / 2⌋` in the QROM;
* `Classical128`: `classicalRomEnvelope` (`t eps + 4 t^2 / 2^384` at `t = 2^64`) at most `2^-128`;
* `Qrom128`: `qromEnvelope k` (`slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^384)`) at most
  `2^-128`, with `k = Row.challengeRounds`, the same function of the shape as
  `BinPcsParams::challenge_rounds_of`;
* `Qrom148`: the same envelope at most `2^-148` (`accounting::meets_qrom_bits` at `148`).

`Row.meets` decides the shape limits of `BinPcsParams::new_with_schedule`, that the proximity
analysis holds at the row's witness, the round-by-round level (`2^-192` classical, `2^-264` QROM,
`2^-284` QROM-148; `accounting::meets`, `meets_qrom_bits`) and the target (`2^-soundnessBits`); `Row.tight` that one query fewer misses that level or the
target (the row's count is the least `least_affine_queries` admits). The generated module
`Dsig.ConcreteSecurity.BinPcsShipped` holds the rows and proves both for each by kernel reduction;
`Dsig.ConcreteSecurity.BinPcsShippedTeeth` checks that every row's agreement is inside the Johnson
radius and outside unique decoding.

`rows_opening_sound` is the verifier statement at each row's shape and grinding: under
`CWYZ26_AffineBaseFoldSound` at the row's shape, for any committed word whose list members all
fail some claim, the verifier accepts on at most `2^-184` (classical), `2^-256` (QROM) or `2^-276`
(QROM-148) of the joint grinding words and coins. -/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity
open Dsig.Spine (BinPcsShape binPcsRbrErrorPow classicalRomEnvelope qromEnvelope)

/-- The security targets (`BinTarget::Classical128`, `BinTarget::Qrom128`, `BinTarget::Qrom148`).
`qrom148` is the QROM target with `20` bits of headroom for a recursive `DagPcd` causal cone of at
most `2^20` nodes; `BinPcsParams::for_target` gives it the `qrom128` row's shape and witness with
the query count sized here.

`common128` is the level other deployed hash-based proof systems report and the Ethereum
Foundation's zkEVM requirement asks (128-bit provable security as `soundcalc` estimates it, by the
end of 2026): every round's round-by-round error at most `2^-128` in a proven decoding regime (here
the Johnson radius with the `[CWYZ26]` affine fold), grinding credited in full on the query round,
256-bit digests, and no adversary query budget charged against the level. It asks less than
`classical128`, which holds the same error to `2^-192` so that `2^64` hash queries leave `2^-128`. -/
inductive Target
  | classical128
  | qrom128
  | qrom148
  | common128
  deriving DecidableEq, Repr

/-- The target's code in descriptor lines and the measurement table: `c`, `q`, `q148`. -/
def Target.code : Target → String
  | .classical128 => "c"
  | .qrom128 => "q"
  | .qrom148 => "q148"
  | .common128 => "common128"

/-- The Merkle digest width of the target's openings, in bytes: 48, and 32 at `common128`. -/
def Target.digestBytes : Target → Nat
  | .common128 => 32
  | _ => 48

/-- One plan row (`BinPlan`). -/
structure Row where
  bitVars : Nat
  target : Target
  logInvRate : Nat
  folds : List Nat
  finalVars : Nat
  powBits : Nat
  agreement : Nat
  mcaM : Nat
  mcaD : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace Row

/-- The opening's shape. -/
def shape (r : Row) : BinPcsShape :=
  ⟨r.bitVars, r.logInvRate, r.folds, r.finalVars, r.agreement, r.mcaM, r.mcaD, r.queries⟩

def wordVars (r : Row) : Nat := r.shape.wordVars

/-- The challenge rounds the QROM envelope charges (`BinPcsParams::challenge_rounds_of`): the
shape's (`eta` and `alpha`, a round per variable of the sum-check, one per tree, the query
challenge and one more) and the grinding challenge when there is one. -/
def challengeRounds (r : Row) : Nat :=
  r.shape.challengeRounds + (if 0 < r.powBits then 1 else 0)

/-- Grinding bits credited: all of them classically, `⌊powBits / 2⌋` in the QROM (Grover). -/
def credit (r : Row) : Nat :=
  match r.target with
  | .classical128 | .common128 => r.powBits
  | .qrom128 | .qrom148 => r.powBits / 2

/-- The most claims one opening accepts (`bind_pcs_statement`, `MAX_CLAIMS`). -/
def maxClaims : Nat := 1024

/-- The round-by-round error of the row under the accounting, at the row's list bound. -/
def rbr (r : Row) : Frac := binPcsRbrErrorPow r.shape r.credit r.shape.listBound maxClaims

/-- The round-by-round level the targets are held to: `2^-192` classical, `2^-264` QROM, `2^-284`
QROM-148 (`2^-(148 + 136)`), `2^-128` common. -/
def rbrBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 192
  | .qrom128 => 264
  | .qrom148 => 284
  | .common128 => 128

/-- The verifier's accepting fraction on a false claim, `2^-(rbrBits - 8)`: `2^-184`, `2^-256`,
`2^-276` and `2^-120`. -/
def openingBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 184
  | .qrom128 => 256
  | .qrom148 => 276
  | .common128 => 120

/-- The soundness the target asks at `2^64` adversary queries: `2^-128`, or `2^-148` for QROM-148.
At `common128` it is the round-by-round level itself: the common convention charges no queries. -/
def soundnessBits (r : Row) : Nat :=
  match r.target with
  | .classical128 | .qrom128 | .common128 => 128
  | .qrom148 => 148

/-- The soundness error at `2^64` adversary queries for the row's target; at `common128`, the
round-by-round error, with no envelope. -/
def soundness (r : Row) : Frac :=
  match r.target with
  | .classical128 => classicalRomEnvelope r.rbr
  | .qrom128 | .qrom148 => qromEnvelope r.challengeRounds r.rbr
  | .common128 => r.rbr

/-- The shape limits of `BinPcsParams::new_with_schedule`, and at least one query. -/
def shapeOk (r : Row) : Bool :=
  decide (1 ≤ r.logInvRate) && decide (r.logInvRate ≤ 9)
    && decide (6 ≤ r.finalVars) && decide (r.finalVars ≤ 12)
    && decide (7 + r.finalVars ≤ r.bitVars) && decide (r.bitVars + r.logInvRate ≤ 66)
    && !r.folds.isEmpty && decide (r.folds.length ≤ 64)
    && r.folds.all (fun k => decide (1 ≤ k) && decide (k ≤ 8))
    && decide (r.folds.sum + r.finalVars = r.wordVars)
    && decide (r.powBits ≤ 63) && decide (0 < r.queries)

/-- The accounting's level and target at the row's query count (`accounting::meets`). -/
def levelOk (r : Row) : Bool :=
  decide (r.rbr ≤ Frac.twoNeg r.rbrBits) && decide (r.soundness ≤ Frac.twoNeg r.soundnessBits)

/-- The row is a valid shape, every fold's `[CWYZ26]` Theorem 4.10 hypotheses hold at its witness
and the list is bounded (`proximity`), its round-by-round error is at most `2^-rbrBits`, and it
meets its target. -/
def meets (r : Row) : Bool :=
  r.shapeOk && r.shape.proximity.isSome && r.levelOk

/-- One query fewer misses the level or the target: the row's count is the least the accounting
admits. -/
def tight (r : Row) : Bool := !{ r with queries := r.queries - 1 }.levelOk

/-- The descriptor line the gate test `crates/dsig-binfield/tests/lean_binpcs_plan.rs` recomputes. -/
def line (r : Row) : String :=
  s!"binpcs n={r.bitVars} target={r.target.code} rate={r.logInvRate} folds={",".intercalate (r.folds.map toString)} final={r.finalVars} pow={r.powBits} theta={r.agreement} m={r.mcaM} D={r.mcaD} q={r.queries} k={r.challengeRounds}"

theorem rbr_le_of_meets {r : Row} (h : r.meets = true) : r.rbr ≤ Frac.twoNeg r.rbrBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

theorem rbr_le_of_levelOk {r : Row} (h : r.levelOk = true) : r.rbr ≤ Frac.twoNeg r.rbrBits := by
  unfold levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- At its level a row's soundness error is at most `2^-128`, whatever its target
(`soundnessBits ≥ 128`). -/
theorem soundness_le_of_levelOk {r : Row} (h : r.levelOk = true) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Frac.le_trans h.2 ?_
  have h128 : 128 ≤ r.soundnessBits := by unfold soundnessBits; cases r.target <;> decide
  rw [Frac.le_def]
  simp only [Frac.twoNeg, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h128

theorem soundness_le_soundnessBits_of_meets {r : Row} (h : r.meets = true) :
    r.soundness ≤ Frac.twoNeg r.soundnessBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2

theorem soundness_le_of_meets {r : Row} (h : r.meets = true) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold meets at h
  simp only [Bool.and_eq_true] at h
  exact soundness_le_of_levelOk h.2

/-- A valid shape has at most `256` rounds (`wordVars ≤ 59`). -/
theorem rounds_le_256_of_meets {r : Row} (h : r.meets = true) : 3 + r.shape.wordVars ≤ 256 := by
  unfold meets shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  show 3 + (r.bitVars - 6) ≤ 256
  omega

theorem soundness_of_classical {r : Row} (h : r.target = .classical128) :
    r.soundness = classicalRomEnvelope r.rbr := by
  unfold soundness; rw [h]

theorem rbrBits_eq (r : Row) : r.rbrBits = r.openingBits + 8 := by
  unfold rbrBits openingBits; cases r.target <;> rfl

end Row

/-! ## The opening at a row's shape -/

section Opening

open Dsig.Spine
open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

/-- **The verifier statement at a row.** For every list of at most `1024` claims on
`6 + wordVars` variables, every prover strategy, every `N > 0` (the `N · 2^powBits` grinding
words), and every committed word with list `members` (each with its honest sum-check data): if the
strategy's BaseFold acceptance satisfies `CWYZ26_AffineBaseFoldSound` at the row's shape (which
also bounds `members.length` by the row's list bound), every member fails some claim, and no Merkle
collision occurs, the grinding check and `binPcsVerifyAt` together accept on at most a
`2^-openingBits` fraction of the joint words and verifier coins. -/
def Row.OpeningSound (r : Row) : Prop :=
  ∀ (N : Nat) (_ : 0 < N) (claims : List (Claim BinExt320))
    (_ : claims.length ≤ Row.maxClaims)
    (_ : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List (BinExt320 × BinExt320) →
      UniPoly BinExt320 × UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List (BinExt320 × BinExt320) → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (baseFoldAccepts : BinExt320 → BinExt320 → List (BinExt320 × BinExt320) → List BinExt320 →
      List Nat → Bool)
    (merkleCollision : Prop) (members : List BinPcsMember)
    (_ : ∀ m ∈ members, m.Honest r.shape claims finalEval wEval)
    (_ : ∀ η α, CWYZ26_AffineBaseFoldSound r.shape (baseFoldAccepts η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (_ : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable))
    (_ : ¬ merkleCollision),
    let p := r.shape
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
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
  · exact Nat.div_le_self _ _
  · exact Nat.le_refl _

/-- The conditional verifier argument uses the error and round bounds.
Keeping those premises explicit allows a research schedule to be checked
without expanding the production constructor's accepted shapes. -/
theorem Row.openingSound_of_bounds {r : Row} (herr : r.rbr ≤ Frac.twoNeg r.rbrBits)
    (hrounds : 3 + r.shape.wordVars ≤ 256) : r.OpeningSound := by
  intro N hN claims hK hclLen laneEvals ringP finalOf finalEval wEval baseFoldAccepts
    merkleCollision members hhonest hbf hfalse hnocoll
  intro p S AllCoins AllCoinsPow accPow
  have hpow := binPcs_pow_opening_sound r.shape r.powBits r.credit r.credit_le N hN claims hclLen
    laneEvals ringP finalOf finalEval wEval baseFoldAccepts merkleCollision members hhonest hbf
    hfalse hnocoll
  have hl : members.length ≤ r.shape.listBound := by
    have h := (hbf zero zero).1
    rwa [List.length_map] at h
  have hbridge := binPcsSoundnessErrorPow_le_rounds_mul_rbr r.shape r.credit members.length
    claims.length
  have hrbr : binPcsRbrErrorPow r.shape r.credit members.length claims.length ≤
      Frac.twoNeg (r.openingBits + 8) := by
    rw [← Row.rbrBits_eq]
    exact Frac.le_trans (binPcsRbrErrorPow_mono r.shape r.credit hl hK) herr
  exact Frac.le_trans hpow (Frac.le_trans hbridge
    (rounds_mul_twoNeg _ r.openingBits hrounds _ hrbr))

/-- **`Row.openingSound_of_meets`.** A row that meets its target has the verifier statement:
`binPcs_pow_opening_sound` at the row's shape, the list size (at most the row's list bound, by
the `CWYZ26` hypothesis) and the claim count, the bridge to the round-by-round error
(`binPcsSoundnessErrorPow_le_rounds_mul_rbr`, `3 + wordVars` rounds), and the row's level. -/
theorem Row.openingSound_of_meets {r : Row} (h : r.meets = true) : r.OpeningSound :=
  Row.openingSound_of_bounds (Row.rbr_le_of_meets h) (Row.rounds_le_256_of_meets h)

/-- **`rows_opening_sound`.** Every row of a list whose rows all `meet` has the verifier
statement `Row.OpeningSound`. -/
theorem rows_opening_sound (rows : List Row) (h : rows.all Row.meets = true) :
    ∀ r ∈ rows, r.OpeningSound :=
  fun r hr => Row.openingSound_of_meets (List.all_eq_true.mp h r hr)

end Opening

#assert_std_axioms Row.openingSound_of_meets rows_opening_sound

end Dsig.ConcreteSecurity.BinPcsPlan
