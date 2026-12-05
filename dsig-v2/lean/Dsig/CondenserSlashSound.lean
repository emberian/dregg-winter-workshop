import Dsig.Tactics.AxiomAudit
import Dsig.ConcreteSecurity.SecurityTier
import Dsig.CondenserCircuit

/-!
# Optimistic condenser slashing and deterministic seeded one-hot garbling

This file mechanizes the protocol-level statements of
`crates/dsig-hypergraph/src/condenser_slash.rs` and `seeded_garble_lut.rs`:

* total decoding has a constant-false evaluator abort predicate, independently of the secret
  six-bit address;
* an opened canary seed deterministically binds the complete published table under the digest's
  binding model, so changing even one row is detected and an honest deterministic garble is never
  convicted;
* if each of `k ≥ 1` falsified batches is independently audited with rate `r`, detection
  probability `1 - (1-r)^k` is at least `r` (including the deployed one-percent rate);
* a receipt-checked condenser challenge names its extracted witness and proves its exact SiLU or
  RMSNorm output specification. A single wrong output entry therefore cannot verify.

Digest functions are parameterized by explicit injectivity/binding fields. This is the standard
idealized collision-resistance interface; no unproved finite 256-bit hash injectivity claim is
smuggled into the development.
-/

namespace Dsig.CondenserSlashSound

open Dsig.Piop

set_option autoImplicit false

/-! ## 1. Total one-hot decoding and selective-failure immunity -/

abbrev SecretIndex := Fin 64

/-- Total decoding runs `decode` at every public row. The secret index is not an argument. -/
def totalDecode {Label : Type} (decode : Fin 64 → List Label → Label) (labels : List Label) :
    Fin 64 → Label :=
  fun row => decode row labels

/-- There is no invalid-label branch: the evaluator abort predicate is constant `false`. -/
def evaluatorAborts {Label : Type} (_decode : Fin 64 → List Label → Label)
    (_labels : List Label) (_secret : SecretIndex) : Bool := false

theorem evaluator_abort_constant_false {Label : Type}
    (decode : Fin 64 → List Label → Label) (labels : List Label) (secret : SecretIndex) :
    evaluatorAborts decode labels secret = false := by
  rfl

/-- Any two secret addresses produce exactly the same abort predicate. -/
theorem total_decoding_selective_failure_immunity {Label : Type}
    (decode : Fin 64 → List Label → Label) (labels : List Label) (u v : SecretIndex) :
    evaluatorAborts decode labels u = evaluatorAborts decode labels v := by
  rfl

theorem total_decode_has_every_row {Label : Type}
    (decode : Fin 64 → List Label → Label) (labels : List Label) (row : Fin 64) :
    totalDecode decode labels row = decode row labels := by
  rfl

/-! ## 2. Deterministic seeded garbling and canary binding -/

/-- A seeded-garble model with an explicitly binding digest. `garble` returns all 64 rows. -/
structure SeededGarbleModel where
  Label : Type
  Digest : Type
  garble : Nat → (Fin 64 → Int) → Fin 64 → Label
  digest : (Fin 64 → Label) → Digest
  digest_injective : Function.Injective digest

/-- A canary contains no user secret: it names a committed seed, function and complete table. -/
structure CanaryBatch (M : SeededGarbleModel) where
  committedSeed : Nat
  committedDigest : M.Digest
  expectedFunction : Fin 64 → Int
  published : Fin 64 → M.Label

/-- The complete canary check: the opened seed is the committed seed, the published table has the
committed digest, and deterministic regeneration from the opened seed has that same digest. -/
def canaryAccept (M : SeededGarbleModel) (batch : CanaryBatch M) (openedSeed : Nat) : Prop :=
  openedSeed = batch.committedSeed ∧
  M.digest batch.published = batch.committedDigest ∧
  M.digest (M.garble openedSeed batch.expectedFunction) = batch.committedDigest

def canaryConvicted (M : SeededGarbleModel) (batch : CanaryBatch M) (openedSeed : Nat) : Prop :=
  ¬ canaryAccept M batch openedSeed

/-- Digest binding gives deterministic seeded-garble binding of the actual published rows. -/
theorem seeded_garble_canary_binding (M : SeededGarbleModel)
    (batch : CanaryBatch M) (openedSeed : Nat)
    (hAccept : canaryAccept M batch openedSeed) :
    batch.published = M.garble batch.committedSeed batch.expectedFunction := by
  have hRows : batch.published = M.garble openedSeed batch.expectedFunction :=
    M.digest_injective (hAccept.2.1.trans hAccept.2.2.symm)
  rw [← hAccept.1]
  exact hRows

/-- An honest deterministic garble always passes: false conviction probability is exactly zero. -/
theorem honest_canary_zero_false_conviction (M : SeededGarbleModel)
    (seed : Nat) (f : Fin 64 → Int) :
    let batch : CanaryBatch M :=
      { committedSeed := seed
        committedDigest := M.digest (M.garble seed f)
        expectedFunction := f
        published := M.garble seed f }
    canaryAccept M batch seed ∧ ¬ canaryConvicted M batch seed := by
  dsimp only
  have hAccept : canaryAccept M
      { committedSeed := seed
        committedDigest := M.digest (M.garble seed f)
        expectedFunction := f
        published := M.garble seed f } seed := ⟨rfl, rfl, rfl⟩
  exact ⟨hAccept, fun hConvicted => hConvicted hAccept⟩

/-- Corrupting one row of an opened canary is sufficient for deterministic rejection. -/
theorem falsified_single_canary_row_rejected (M : SeededGarbleModel)
    (batch : CanaryBatch M) (openedSeed : Nat) (row : Fin 64)
    (hSeed : openedSeed = batch.committedSeed)
    (hRow : batch.published row ≠ M.garble openedSeed batch.expectedFunction row) :
    canaryConvicted M batch openedSeed := by
  intro hAccept
  have hRows := seeded_garble_canary_binding M batch openedSeed hAccept
  have hAtRow : batch.published row = M.garble openedSeed batch.expectedFunction row := by
    rw [hSeed]
    exact congrFun hRows row
  exact hRow hAtRow

/-! ## 3. Independent one-percent canary audits -/

/-- Exact detection probability when each of `k` falsified batches is independently selected.
There are `den^k` equally likely audit outcomes and `(den-num)^k` all-miss outcomes. -/
def detectionProbability (auditRate : RatProb) (falsifiedBatches : Nat) : RatProb :=
  { num := auditRate.den ^ falsifiedBatches - (auditRate.den - auditRate.num) ^ falsifiedBatches
    den := auditRate.den ^ falsifiedBatches
    den_pos := Nat.pow_pos auditRate.den_pos }

/-- At least one falsified canary batch gives detection probability no smaller than one audit. -/
theorem canary_detection_probability_ge_audit_rate (auditRate : RatProb) (k : Nat)
    (hRate : auditRate.num ≤ auditRate.den) (hk : 1 ≤ k) :
    RatProb.le auditRate (detectionProbability auditRate k) := by
  cases k with
  | zero => omega
  | succ n =>
      let d := auditRate.den
      let a := auditRate.num
      let m := d - a
      have hmd : m ≤ d := Nat.sub_le _ _
      have hPow : m ^ (n + 1) ≤ m * d ^ n := by
        rw [Nat.pow_succ]
        calc
          m ^ n * m ≤ d ^ n * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hmd n)
          _ = m * d ^ n := Nat.mul_comm _ _
      have hSum : a * d ^ n + m ^ (n + 1) ≤ d ^ (n + 1) := by
        calc
          a * d ^ n + m ^ (n + 1) ≤ a * d ^ n + m * d ^ n := Nat.add_le_add_left hPow _
          _ = (a + m) * d ^ n := by rw [Nat.add_mul]
          _ = d * d ^ n := by dsimp only [a, m, d]; rw [show auditRate.num + (auditRate.den - auditRate.num) = auditRate.den by omega]
          _ = d ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl
      have hMiss : m ^ (n + 1) ≤ d ^ (n + 1) := by omega
      have hBase : a * d ^ n ≤ d ^ (n + 1) - m ^ (n + 1) := by omega
      unfold RatProb.le detectionProbability
      dsimp only
      change a * d ^ (n + 1) ≤ (d ^ (n + 1) - m ^ (n + 1)) * d
      calc
        a * d ^ (n + 1) = (a * d ^ n) * d := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (d ^ (n + 1) - m ^ (n + 1)) * d := Nat.mul_le_mul_right d hBase

/-- The deployed one-percent VRF audit rate is covered directly. -/
def onePercentAuditRate : RatProb := ⟨1, 100, by decide⟩

theorem one_percent_canary_detection (k : Nat) (hk : 1 ≤ k) :
    RatProb.le onePercentAuditRate (detectionProbability onePercentAuditRate k) := by
  exact canary_detection_probability_ge_audit_rate onePercentAuditRate k (by decide) hk

/-! ## 4. Receipt-bound SiLU and RMSNorm fraud challenges -/

inductive CondenserTier where
  | everyday80
  | standard128
  deriving DecidableEq, Repr

/-- The Rust tier selector names the existing concrete-security parameter structures. -/
def CondenserTier.config : CondenserTier → Dsig.ConcreteSecurity.SecurityTier.TierConfig
  | .everyday80 => Dsig.ConcreteSecurity.SecurityTier.everyday80
  | .standard128 => Dsig.ConcreteSecurity.SecurityTier.standard128

inductive ActivationKind where
  | siLU
  | rmsNorm
  deriving DecidableEq, Repr

structure CondenserStatement where
  tier : CondenserTier
  width : Nat
  kind : ActivationKind
  table : Fin 64 → Fp61
  rescale : Fp61
  bias : Fp61
  outputScale : Fp61
  inputCommitment : Nat
  outputCommitment : Nat
  stepSeq : Nat

structure CondenserWitness where
  inputShare : List Fp61
  outputShare : List Fp61
  droplets : List Fp61
  selectors : List (Fin 64)

def peeled (w : CondenserWitness) : List Fp61 :=
  (w.inputShare.zip w.droplets).map fun (x, d) => Fp61.sub x d

def sumFp : List Fp61 → Fp61
  | [] => Fp61.zero
  | x :: xs => Fp61.add x (sumFp xs)

def meanSquare (xs : List Fp61) : Fp61 :=
  Fp61.mul (sumFp (xs.map fun x => Fp61.mul x x)) (Fp61.inv (Fp61.ofNat xs.length))

/-- The deterministic output specification, using the concrete selectors named by the witness. -/
def transitionSpec (statement : CondenserStatement) (w : CondenserWitness) : List Fp61 :=
  match statement.kind with
  | .siLU => w.selectors.map statement.table
  | .rmsNorm =>
      let q := w.selectors.head?.getD 0
      (peeled w).map fun x => Fp61.mul (Fp61.mul statement.outputScale x) (statement.table q)

/-- A minimal core-only relation on corresponding list entries. -/
inductive ZipRel {A B : Type} (r : A → B → Prop) : List A → List B → Prop where
  | nil : ZipRel r [] []
  | cons {x y xs ys} : r x y → ZipRel r xs ys → ZipRel r (x :: xs) (y :: ys)

/-- Exact arithmetic relation enforced by the quadratic one-hot circuit. -/
def TransitionRelation (statement : CondenserStatement) (w : CondenserWitness) : Prop :=
  w.inputShare.length = statement.width ∧
  w.droplets.length = statement.width ∧
  (peeled w).length = statement.width ∧
  match statement.kind with
  | .siLU =>
      w.selectors.length = statement.width ∧
      ZipRel (fun x q => Fp61.ofNat q.val = Fp61.add (Fp61.mul statement.rescale x) statement.bias)
        (peeled w) w.selectors ∧
      ZipRel (fun q y => y = statement.table q) w.selectors w.outputShare
  | .rmsNorm =>
      0 < statement.width ∧
      ∃ q : Fin 64,
        w.selectors = [q] ∧
        Fp61.ofNat q.val = Fp61.add (Fp61.mul statement.rescale (meanSquare (peeled w))) statement.bias ∧
        w.outputShare = (peeled w).map fun x => Fp61.mul (Fp61.mul statement.outputScale x) (statement.table q)

/-- A receipt digest with an explicit binding interface. -/
structure ReceiptModel where
  Receipt : Type
  digest : CondenserStatement → Receipt
  digest_injective : Function.Injective digest

/-- Everything checked by the optimistic receipt and its fraud challenge. -/
def ValidChallenge (M : ReceiptModel) (commit : List Fp61 → Nat)
    (statement : CondenserStatement) (w : CondenserWitness) (receipt : M.Receipt) : Prop :=
  receipt = M.digest statement ∧
  commit w.inputShare = statement.inputCommitment ∧
  commit w.outputShare = statement.outputCommitment ∧
  TransitionRelation statement w

def CondenserConvicted (M : ReceiptModel) (commit : List Fp61 → Nat)
    (statement : CondenserStatement) (w : CondenserWitness) (receipt : M.Receipt) : Prop :=
  ¬ ValidChallenge M commit statement w receipt

/-- The extractor returns the committed arithmetic witness, not an opaque existential token. -/
def extractCondenserWitness (_statement : CondenserStatement) (w : CondenserWitness) :
    CondenserWitness := w

private theorem output_eq_map_of_forall₂ {Q : Type} {table : Q → Fp61}
    {selectors : List Q} {outputs : List Fp61}
    (h : ZipRel (fun q y => y = table q) selectors outputs) :
    selectors.map table = outputs := by
  induction h with
  | nil => rfl
  | cons hHead _hTail ih => simp only [List.map_cons, hHead, ih]

/-- Main binding-soundness theorem: verification determines the exact output of the explicitly
extracted committed witness, for either deployed tier and either activation relation. -/
theorem condenser_receipt_sound_with_extractor (M : ReceiptModel) (commit : List Fp61 → Nat)
    (statement : CondenserStatement) (w : CondenserWitness) (receipt : M.Receipt)
    (hValid : ValidChallenge M commit statement w receipt) :
    transitionSpec statement (extractCondenserWitness statement w) =
      (extractCondenserWitness statement w).outputShare := by
  rcases hValid with ⟨_hReceipt, _hInput, _hOutput, hRelation⟩
  rcases hRelation with ⟨_hInputLen, _hDropLen, _hPeeledLen, hKind⟩
  cases hKindTag : statement.kind with
  | siLU =>
      rw [hKindTag] at hKind
      rcases hKind with ⟨_hSelectorLen, _hAddresses, hOutputs⟩
      simp only [transitionSpec, extractCondenserWitness, hKindTag]
      exact output_eq_map_of_forall₂ hOutputs
  | rmsNorm =>
      rw [hKindTag] at hKind
      rcases hKind with ⟨_hPositive, q, hSelectors, _hAddress, hOutput⟩
      simp only [transitionSpec, extractCondenserWitness, hKindTag, hSelectors,
        List.head?_cons, Option.getD_some]
      exact hOutput.symm

/-- Two accepted challenges carrying the same receipt bind the same complete public statement. -/
theorem condenser_receipt_binding (M : ReceiptModel) (commit : List Fp61 → Nat)
    (s₁ s₂ : CondenserStatement) (w₁ w₂ : CondenserWitness) (receipt : M.Receipt)
    (h₁ : ValidChallenge M commit s₁ w₁ receipt)
    (h₂ : ValidChallenge M commit s₂ w₂ receipt) :
    s₁ = s₂ := by
  apply M.digest_injective
  rw [← h₁.1, ← h₂.1]

/-- A one-entry output lie is an explicit negative instance: no valid fraud challenge can contain
it, regardless of how every other entry or witness value is chosen. -/
theorem falsifier_single_output_entry (M : ReceiptModel) (commit : List Fp61 → Nat)
    (statement : CondenserStatement) (w : CondenserWitness) (receipt : M.Receipt)
    (entry : Nat) (expected actual : Fp61)
    (hExpected : (transitionSpec statement w)[entry]? = some expected)
    (hActual : w.outputShare[entry]? = some actual)
    (hLie : expected ≠ actual) :
    ¬ ValidChallenge M commit statement w receipt := by
  intro hValid
  have hSound := condenser_receipt_sound_with_extractor M commit statement w receipt hValid
  have hAtEntry := congrArg (fun xs => xs[entry]?) hSound
  simp only [extractCondenserWitness, hExpected, hActual] at hAtEntry
  exact hLie (Option.some.inj hAtEntry)

/-- Honest SiLU witnesses inhabit the relation whenever their addresses are exact and outputs are
computed by the public table. -/
theorem honest_silu_witness_inhabited (statement : CondenserStatement) (w : CondenserWitness)
    (hKind : statement.kind = .siLU)
    (hInput : w.inputShare.length = statement.width)
    (hDroplets : w.droplets.length = statement.width)
    (hPeeled : (peeled w).length = statement.width)
    (hSelectors : w.selectors.length = statement.width)
    (hAddresses : ZipRel
      (fun x q => Fp61.ofNat q.val = Fp61.add (Fp61.mul statement.rescale x) statement.bias)
      (peeled w) w.selectors)
    (hOutput : w.outputShare = w.selectors.map statement.table) :
    TransitionRelation statement w := by
  refine ⟨hInput, hDroplets, hPeeled, ?_⟩
  rw [hKind]
  refine ⟨hSelectors, hAddresses, ?_⟩
  rw [hOutput]
  induction w.selectors with
  | nil => exact ZipRel.nil
  | cons q qs ih => exact ZipRel.cons rfl ih

/-- An honest condenser with a valid committed transition is accepted and never convicted. -/
theorem honest_condenser_zero_false_conviction (M : ReceiptModel) (commit : List Fp61 → Nat)
    (statement : CondenserStatement) (w : CondenserWitness) (receipt : M.Receipt)
    (hValid : ValidChallenge M commit statement w receipt) :
    ValidChallenge M commit statement w receipt ∧
      ¬ CondenserConvicted M commit statement w receipt := by
  exact ⟨hValid, fun hConvicted => hConvicted hValid⟩

/-! ## 5. Kernel audits -/

#audit_iacr_theorem total_decoding_selective_failure_immunity
#audit_iacr_theorem seeded_garble_canary_binding
#audit_iacr_theorem honest_canary_zero_false_conviction
#audit_iacr_theorem falsified_single_canary_row_rejected
#audit_iacr_theorem canary_detection_probability_ge_audit_rate
#audit_iacr_theorem one_percent_canary_detection
#audit_iacr_theorem condenser_receipt_sound_with_extractor
#audit_iacr_theorem condenser_receipt_binding
#audit_iacr_theorem falsifier_single_output_entry
#audit_iacr_theorem honest_silu_witness_inhabited
#audit_iacr_theorem honest_condenser_zero_false_conviction

end Dsig.CondenserSlashSound
