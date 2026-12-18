import Dsig.Spine.BinPcsBridge
import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.ConcreteSecurity.SolanaOpening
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
* `Classical128`: `classicalEnvelopeAt 384` (`t eps + 4 t^2 / 2^384` at `t = 2^64`) at most `2^-128`;
* `Qrom128`: `qromEnvelopeAt 64 k 384` (`slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^384)`) at most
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
open Dsig.Spine (BinPcsShape binPcsRbrErrorPow classicalEnvelopeAt qromEnvelopeAt)

/-- The security targets (`BinTarget::Classical128`, `BinTarget::Qrom128`, `BinTarget::Qrom148`).
`qrom148` is the QROM target with `20` bits of headroom for a recursive `DagPcd` causal cone of at
most `2^20` nodes; `BinPcsParams::for_target` gives it the `qrom128` row's shape and witness with
the query count sized here.

`common128` is the level other deployed hash-based proof systems report and the Ethereum
Foundation's zkEVM requirement asks (128-bit provable security as `soundcalc` estimates it, by the
end of 2026): every round's round-by-round error at most `2^-128` in a proven decoding regime (here
the Johnson radius with the `[CWYZ26]` affine fold), grinding credited in full on the query round,
256-bit digests, and no adversary query budget charged against the level. It asks less than
`classical128`, which holds the same error to `2^-192` so that `2^64` hash queries leave `2^-128`.
It is a comparison profile; no deployment defaults to it.

`everyday80` is the `Everyday80` tier by its definition (`accounting::EVERYDAY80`,
`Dsig.ConcreteSecurity.SecurityTier`): soundness at most `2^-80` against `2^40` quantum queries
(`[CDHZ25]`) and at most `2^-104` against `2^64` classical queries, with 256-bit (32-byte) Merkle
digests; both query budgets are charged. Its rows' round-by-round error is about `2^-168`, against
the `2^-192` of the `classical128` rows the tier ran on before. It is the default hiding tier. -/
inductive Target
  | classical128
  | qrom128
  | qrom148
  | common128
  | everyday80
  deriving DecidableEq, Repr

/-- The target's code in descriptor lines and the measurement table: `c`, `q`, `q148`. -/
def Target.code : Target → String
  | .classical128 => "c"
  | .qrom128 => "q"
  | .qrom148 => "q148"
  | .common128 => "common128"
  | .everyday80 => "e80"

/-- The Merkle digest width of the target's openings, in bytes: 48, and 32 at `common128` and
`everyday80`. -/
def Target.digestBytes : Target → Nat
  | .common128 | .everyday80 => 32
  | _ => 48

/-- The width in bits of the target's challenge field (`BinTarget::field_bits`,
`Dsig.BinField.ChallengeField`): `320`, `GF(2^320)` (`Dsig.BinField.bin320`), for every target.
`everyday80` moves to `192` (`Dsig.BinField.bin192`) in the switch commit; its rows meet their
level there at their own query counts (`Dsig.Cost.FieldWidth.everyday80_chain_192`,
`everyday80_offchain_192`). -/
def Target.fieldBits : Target → Nat
  | .classical128 | .qrom128 | .qrom148 | .common128 | .everyday80 => 320

/-- Every target's field is `GF(2^320)` until the switch commit; `Row.OpeningSound` is the
opening's model over `GF(2^320)`, and `Row.openingSound_of_meets` uses this. When `everyday80`
moves to `192` this is false for it, and the opening's model is stated over the challenge field
(`Dsig.BinField.ChallengeField`) instead. -/
theorem Target.fieldBits_eq_320 (t : Target) : t.fieldBits = 320 := by cases t <;> rfl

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

/-- Grinding bits credited: all of them classically, `⌊powBits / 2⌋` in the QROM (Grover).
`everyday80` charges both of its envelopes at the QROM credit, which only strengthens the classical
one. -/
def credit (r : Row) : Nat :=
  match r.target with
  | .classical128 | .common128 => r.powBits
  | .qrom128 | .qrom148 | .everyday80 => r.powBits / 2

/-- The most claims one opening accepts (`bind_pcs_statement`, `MAX_CLAIMS`). -/
def maxClaims : Nat := 1024

end Row

/-! ## The round-by-round error at a width `b`

The opening's accounting with the challenge field's size `q = 2^b`:
`max(l (K - 1)/q, (b - 1) l/q, 2 l/q, theta^t 2^-credit + mca_b/q^2)`, where `l (K - 1)` is the
claim batch, `(b - 1) l` the ring switch (the combined lanes' `b` bits as a polynomial of degree
below `b` in `alpha`), `2 l` the fold rounds' sum-check, and `mca_b = SolanaOpening.mcaSumAt b`
`[CWYZ26]` Theorem 4.10's numerator at every level with `q = 2^b` (its hypotheses do not involve
`q`; `max(q, C(n, 2)) = q` needs `q ≥ 2^128`, true for every width here). `Row.rbr` is `rbrAt` at
the target's width `Target.fieldBits`; at `320` it is `binPcsRbrErrorPow` (`rbrAt_320`), the
accounting the opening's model over `GF(2^320)` (`Dsig.Spine.Batch`) is proved against. -/

section Width

open Dsig.Spine (binPcsQueryTerm binPcsRbrErrorPow)


theorem levelBoundAt_320 (n d a m bigD : Nat) :
    SolanaOpening.levelBoundAt 320 n d a m bigD = BinPcsAffine.levelBound n d a m bigD := by
  unfold SolanaOpening.levelBoundAt
  cases h : BinPcsAffine.levelBound n d a m bigD with
  | none => rfl
  | some big =>
    have hlB : ∃ lB, BinPcsAffine.johnsonList n (BinPcsAffine.levelB n d a) (d + 1) = some lB ∧
        lB * 2 ^ 320 ≤ big := by
      unfold BinPcsAffine.levelBound at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · rename_i hb
        cases hj : BinPcsAffine.johnsonList n (BinPcsAffine.levelB n d a) (d + 1) with
        | none => rw [hj] at h; cases h
        | some lB =>
          rw [hj] at h
          cases hi : BinPcsAffine.interpolationHolds n d a m bigD with
          | none => rw [hi] at h; cases h
          | some bigM =>
            rw [hi] at h
            simp only [Option.some.injEq] at h
            refine ⟨lB, rfl, ?_⟩
            rw [← h]
            exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
      · cases h
    obtain ⟨lB, hj, hle⟩ := hlB
    simp only [Option.bind_eq_bind, Option.bind_some, hj, Option.pure_def, Option.some.injEq]
    show big - lB * 2 ^ 320 + lB * 2 ^ 320 = big
    exact Nat.sub_add_cancel hle

theorem mcaSumAt_320 (w r f c m bigD : Nat) :
    SolanaOpening.mcaSumAt 320 w r f c m bigD = BinPcsAffine.mcaSum w r f c m bigD := by
  unfold SolanaOpening.mcaSumAt BinPcsAffine.mcaSum
  congr 1
  funext acc i
  cases acc <;> cases BinPcsAffine.level w r f c (i + 1) <;> simp [levelBoundAt_320]

/-! ## The opening's round-by-round error at width `b` -/

/-- `BinPcsAffine.proximity` at `q = 2^b`: the list bound `l` (its hypotheses do not involve `q`)
and `mca_b`. -/
def proximityAt (b : Nat) (r : Row) : Option (Nat × Nat) :=
  match r.shape.proximity with
  | none => none
  | some (l, _) => (SolanaOpening.mcaSumAt b r.shape.wordVars r.logInvRate r.finalVars r.agreement
      r.mcaM r.mcaD).map fun mca => (l, mca)

theorem proximityAt_320 (r : Row) : proximityAt 320 r = r.shape.proximity := by
  unfold proximityAt
  cases hp : r.shape.proximity with
  | none => rfl
  | some lm =>
    obtain ⟨l, mca⟩ := lm
    simp only
    rw [mcaSumAt_320]
    unfold Dsig.Spine.BinPcsShape.proximity BinPcsAffine.proximity at hp
    split at hp
    · cases hp
    · split at hp
      · rename_i l' mca' _ hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp only [Dsig.Spine.BinPcsShape.wordVars, Row.shape] at hm ⊢
        rw [hm]; rfl
      · cases hp

/-- `binPcsRbrErrorPow` at `q = 2^b` (at the list bound and `mca` the analysis gives; `0` and `0`
when it fails, as `listBound` and `mcaNum` are). -/
def rbrAt (b : Nat) (r : Row) : Frac :=
  let lm := (proximityAt b r).getD (0, 0)
  Frac.max (Frac.max ⟨lm.1 * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩
      ⟨(b - 1) * lm.1, 2 ^ b, Nat.two_pow_pos b⟩)
    (Frac.max ⟨2 * lm.1, 2 ^ b, Nat.two_pow_pos b⟩
      (binPcsQueryTerm r.shape * Frac.twoNeg r.credit + ⟨lm.2, 2 ^ (2 * b), Nat.two_pow_pos _⟩))

/-- At `b = 320`, `rbrAt` is the opening's accounting `binPcsRbrErrorPow` over `GF(2^320)`. -/
theorem rbrAt_320 (r : Row) :
    rbrAt 320 r = binPcsRbrErrorPow r.shape r.credit r.shape.listBound Row.maxClaims := by
  unfold rbrAt binPcsRbrErrorPow Dsig.Spine.BinPcsShape.listBound
    Dsig.Spine.BinPcsShape.mcaNum
  rw [proximityAt_320]
  cases r.shape.proximity with
  | none => simp only [Option.getD_none]; rfl
  | some lm => simp only [Option.getD_some]; rfl

end Width

namespace Row

/-- The round-by-round error of the row under the accounting, at the row's list bound and its
target's field width. -/
def rbr (r : Row) : Frac := rbrAt r.target.fieldBits r

/-- In a field of `320` bits the row's error is the opening's accounting over `GF(2^320)`. -/
theorem rbr_of_320 {r : Row} (h : r.target.fieldBits = 320) :
    r.rbr = binPcsRbrErrorPow r.shape r.credit r.shape.listBound maxClaims := by
  rw [rbr, h, rbrAt_320]

/-- The round-by-round level the targets are held to: `2^-192` classical, `2^-264` QROM, `2^-284`
QROM-148 (`2^-(148 + 136)`), `2^-128` common, `2^-168` Everyday80 (`104 + 64`; its envelopes,
checked by `soundness`, ask slightly more). -/
def rbrBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 192
  | .qrom128 => 264
  | .qrom148 => 284
  | .common128 => 128
  | .everyday80 => 168

/-- The verifier's accepting fraction on a false claim, `2^-(rbrBits - 8)`: `2^-184`, `2^-256`,
`2^-276`, `2^-120` and `2^-160`. -/
def openingBits (r : Row) : Nat :=
  match r.target with
  | .classical128 => 184
  | .qrom128 => 256
  | .qrom148 => 276
  | .common128 => 120
  | .everyday80 => 160

/-- The soundness the target asks at `2^64` adversary queries: `2^-128`, or `2^-148` for QROM-148.
At `common128` it is the round-by-round level itself: the common convention charges no queries.
At `everyday80`, `2^-80` (see `soundness`). -/
def soundnessBits (r : Row) : Nat :=
  match r.target with
  | .classical128 | .qrom128 | .common128 => 128
  | .qrom148 => 148
  | .everyday80 => 80

/-- `Everyday80`'s two envelopes at `digestBits`-bit digests (`256`: 32 bytes), as one number
against `2^-80`: the larger of the `[CDHZ25]` QROM envelope at `2^40` queries and the classical ROM
envelope at `2^64` queries times `2^24` (so that it is at most `2^-80` exactly when the classical
envelope is at most `2^-104`). -/
def everyday80Envelope (digestBits k : Nat) (eps : Frac) : Frac :=
  Frac.max (Dsig.Spine.qromEnvelopeAt 40 k digestBits eps)
    (⟨2 ^ 24, 1, Nat.one_pos⟩ * Dsig.Spine.classicalEnvelopeAt digestBits eps)

theorem everyday80Envelope_mono {digestBits k : Nat} {e₁ e₂ : Frac} (he : e₁ ≤ e₂) :
    everyday80Envelope digestBits k e₁ ≤ everyday80Envelope digestBits k e₂ := by
  unfold everyday80Envelope
  rw [Dsig.Tactics.SoundnessBound.Frac.max_le_iff]
  constructor
  · refine Frac.le_trans ?_ (Dsig.ConcreteSecurity.Whir.Frac.le_max_left _ _)
    unfold Dsig.Spine.qromEnvelopeAt
    apply Dsig.Spine.frac_mul_le_mul (Frac.le_refl _)
    exact Frac.add_le_add (Dsig.Spine.frac_mul_le_mul (Frac.le_refl _) he) (Frac.le_refl _)
  · refine Frac.le_trans ?_ (Dsig.ConcreteSecurity.Whir.Frac.le_max_right _ _)
    apply Dsig.Spine.frac_mul_le_mul (Frac.le_refl _)
    unfold Dsig.Spine.classicalEnvelopeAt
    exact Frac.add_le_add (Dsig.Spine.frac_mul_le_mul (Frac.le_refl _) he) (Frac.le_refl _)

/-- The soundness error at `2^64` adversary queries for the row's target, its digests the target's
width (`8 * Target.digestBytes` bits); at `common128`, the round-by-round error, with no envelope;
at `everyday80`, `everyday80Envelope`. -/
def soundness (r : Row) : Frac :=
  match r.target with
  | .classical128 => classicalEnvelopeAt (8 * r.target.digestBytes) r.rbr
  | .qrom128 | .qrom148 => qromEnvelopeAt 64 r.challengeRounds (8 * r.target.digestBytes) r.rbr
  | .common128 => r.rbr
  | .everyday80 => everyday80Envelope (8 * r.target.digestBytes) r.challengeRounds r.rbr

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

/-- At its level a row's soundness error is at most `2^-128` when its target asks at least that
(`soundnessBits ≥ 128`: every target but `everyday80`; for a concrete row `decide` shows it). -/
theorem soundness_le_of_levelOk {r : Row} (h : r.levelOk = true)
    (h128 : 128 ≤ r.soundnessBits := by decide) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Frac.le_trans h.2 ?_
  rw [Frac.le_def]
  simp only [Frac.twoNeg, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h128

theorem soundness_le_soundnessBits_of_meets {r : Row} (h : r.meets = true) :
    r.soundness ≤ Frac.twoNeg r.soundnessBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2

theorem soundness_le_of_meets {r : Row} (h : r.meets = true)
    (h128 : 128 ≤ r.soundnessBits := by decide) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold meets at h
  simp only [Bool.and_eq_true] at h
  exact soundness_le_of_levelOk h.2 h128

/-- A valid shape has at most `256` rounds (`wordVars ≤ 59`). -/
theorem rounds_le_256_of_meets {r : Row} (h : r.meets = true) : 3 + r.shape.wordVars ≤ 256 := by
  unfold meets shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  show 3 + (r.bitVars - 6) ≤ 256
  omega

theorem soundness_of_classical {r : Row} (h : r.target = .classical128) :
    r.soundness = classicalEnvelopeAt 384 r.rbr := by
  unfold soundness; rw [h]; rfl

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
  · exact Nat.div_le_self _ _

/-- The conditional verifier argument uses the error and round bounds.
Keeping those premises explicit allows a research schedule to be checked
without expanding the production constructor's accepted shapes. `h320`: the statement is the
opening's model over `GF(2^320)`, so the row's error is taken at `320` bits. -/
theorem Row.openingSound_of_bounds {r : Row} (h320 : r.target.fieldBits = 320)
    (herr : r.rbr ≤ Frac.twoNeg r.rbrBits)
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
    exact Frac.le_trans (binPcsRbrErrorPow_mono r.shape r.credit hl hK) (Row.rbr_of_320 h320 ▸ herr)
  exact Frac.le_trans hpow (Frac.le_trans hbridge
    (rounds_mul_twoNeg _ r.openingBits hrounds _ hrbr))

/-- **`Row.openingSound_of_meets`.** A row that meets its target has the verifier statement:
`binPcs_pow_opening_sound` at the row's shape, the list size (at most the row's list bound, by
the `CWYZ26` hypothesis) and the claim count, the bridge to the round-by-round error
(`binPcsSoundnessErrorPow_le_rounds_mul_rbr`, `3 + wordVars` rounds), and the row's level. -/
theorem Row.openingSound_of_meets {r : Row} (h : r.meets = true) : r.OpeningSound :=
  Row.openingSound_of_bounds r.target.fieldBits_eq_320 (Row.rbr_le_of_meets h)
    (Row.rounds_le_256_of_meets h)

/-- **`rows_opening_sound`.** Every row of a list whose rows all `meet` has the verifier
statement `Row.OpeningSound`. -/
theorem rows_opening_sound (rows : List Row) (h : rows.all Row.meets = true) :
    ∀ r ∈ rows, r.OpeningSound :=
  fun r hr => Row.openingSound_of_meets (List.all_eq_true.mp h r hr)

end Opening

#assert_std_axioms Row.openingSound_of_meets rows_opening_sound

end Dsig.ConcreteSecurity.BinPcsPlan
