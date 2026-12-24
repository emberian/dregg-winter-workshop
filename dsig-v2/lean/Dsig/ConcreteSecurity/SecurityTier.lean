import Dsig.ConcreteSecurity.Whir
import Dsig.ConcreteSecurity.WhirShipped

/-! # `Dsig.ConcreteSecurity.SecurityTier`: the WHIR calculator's terms at `Everyday80` and `Standard128`

The two levels a WHIR schedule is sized for, and the sums that a schedule's terms come to at each:

* **`Everyday80`:** `2^-80` against `2^40` quantum queries (`rbr ≤ 2^-168`) and `2^-104` against
  `2^64` classical ones.
* **`Standard128`:** `2^-128` against `2^64` quantum queries (`rbr ≤ 2^-264`) and `2^-200` against
  `2^64` classical ones, the level of the `WhirShipped` plans.

What is proved here is about the calculator and no protocol. `U.rbr`, `U.qrom` and `U.rom` are fields
of an uninterpreted `Whir.Unmodelled`, and the hypotheses say of them what the cited papers say of
WHIR; then a schedule that `checkForTier` takes has `U`'s errors below its level
(`tier_rbr_le`, `tier_qrom_and_rom_le`, `everyday80ZkRows_terms_le`, `standard128ZkRows_terms_le`).
So they hold of any schedule the calculator accepts, whatever a verifier does with it. The statement
about the verifier's checks is `Dsig.Crypto.Whir.protocol_rbr_of_ok`
(`Dsig.Crypto.WhirShippedSound`), which asks in addition that the schedule's dimensions are those the
verifier holds a proof to.
-/

namespace Dsig.ConcreteSecurity.SecurityTier

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.Whir

set_option autoImplicit false

/-- A level: its targets, the queries it grants and the grinding. -/
structure TierConfig where
  name : String
  /-- Target QROM security bits (`eps_QROM <= 2^-targetQromBits`). -/
  targetQromBits : Nat
  /-- Adversary quantum random-oracle query budget (`t = 2^logQuantumQueries`). -/
  logQuantumQueries : Nat
  /-- Required round-by-round soundness floor (`eps_RBR <= 2^-minRbrBits`). -/
  minRbrBits : Nat
  /-- Guaranteed classical ROM security bits at `2^64` classical queries. -/
  targetRomBits : Nat
  /-- Proof-of-work grinding bits on query challenges. -/
  grindBits : Nat
  deriving DecidableEq, Repr

/-- First-class default shipping profile: `Everyday80` (`>= 80`-bit QROM at `2^40` quantum queries,
`>= 104`-bit classical ROM at `2^64` queries, 16-bit PoW grinding). -/
def everyday80 : TierConfig where
  name := "Everyday80"
  targetQromBits := 80
  logQuantumQueries := 40
  minRbrBits := 168
  targetRomBits := 104
  grindBits := 16

/-- High-assurance reference profile: `Standard128` (`>= 128`-bit QROM at `2^64` quantum queries,
`>= 200`-bit classical ROM at `2^64` queries, 16-bit PoW grinding). -/
def standard128 : TierConfig where
  name := "Standard128"
  targetQromBits := 128
  logQuantumQueries := 64
  minRbrBits := 264
  targetRomBits := 200
  grindBits := 16

/-- Exact RBR error budget for any `TierConfig` and challenge-round bound `k`, derived directly from
the `[CDHZ25]` 400-bit Merkle QROM envelope. -/
def tierBudget (tier : TierConfig) (k : Nat) : Frac :=
  ⟨10 ^ 6 * 2 ^ (400 - tier.targetQromBits) - 6380 * (2 ^ tier.logQuantumQueries) ^ 3 * slackNum,
    slackNum * 2 ^ 400 * 320 * ((2 ^ tier.logQuantumQueries + k + 1) * (2 ^ tier.logQuantumQueries + k)),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)))⟩

/-- Every WHIR round-by-round error term of `s` is at most `tierBudget tier (kBound s)`. -/
def tierTermsOk (tier : TierConfig) (s : Schedule) : Bool :=
  (terms s).all fun t => decide (t ≤ tierBudget tier (kBound s))

/-- Complete decidable schedule verifier parameterized directly by `tier : TierConfig`. -/
def checkForTier (tier : TierConfig) (s : Schedule) : Bool :=
  !s.rounds.isEmpty &&
  s.rounds.all (roundCert s.regime) &&
  tierTermsOk tier s &&
  sideOk s &&
  decide (24 ≤ tier.logQuantumQueries) &&
  decide (tierBudget tier (kBound s) ≤ Frac.twoNeg tier.minRbrBits) &&
  decide (qromEnvelope tier.logQuantumQueries (challengeRounds s) (tierBudget tier (kBound s)) ≤
    Frac.twoNeg tier.targetQromBits) &&
  decide (romEnvelope logQueryBudget (tierBudget tier (kBound s)) ≤ Frac.twoNeg tier.targetRomBits)

/-- Tiered RBR soundness reduction:
Any schedule `s` accepted by `checkForTier tier s` has round-by-round soundness error at most
`tierBudget tier (kBound s) ≤ 2^-tier.minRbrBits`. -/
theorem tier_rbr_le (U : Unmodelled) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U) (tier : TierConfig) (s : Schedule)
    (hP : ProximityFor U s.regime) (h : checkForTier tier s = true) :
    U.rbr s ≤ tierBudget tier (kBound s) ∧
    U.rbr s ≤ Frac.twoNeg tier.minRbrBits := by
  simp only [checkForTier, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hne, hcert⟩, hterms⟩, _⟩, _⟩, hmin⟩, _⟩, _⟩ := h
  have hrads : ∀ p ∈ s.rounds.zip (rads s), RadOk U p.1 p.2 := by
    intro p hp
    obtain ⟨hmem, heq⟩ := mem_zip_map (radOf s.regime) s.rounds p hp
    rw [heq]
    exact hP p.1 (List.all_eq_true.mp hcert p.1 hmem)
  have hterms' : ∀ t ∈ terms s, t ≤ tierBudget tier (kBound s) := by
    intro t ht
    unfold tierTermsOk at hterms
    rw [List.all_eq_true] at hterms
    exact of_decide_eq_true (hterms t ht)
  have hrbr : U.rbr s ≤ tierBudget tier (kBound s) := by
    rcases Nat.eq_zero_or_pos s.grind with hz | hz
    · exact hW s (rads s) _ hz hne (by simp [rads]) hrads hterms'
    · exact hG s (rads s) _ hz hne (by simp [rads]) hrads hterms'
  exact ⟨hrbr, Frac.le_trans hrbr hmin⟩

/-- A schedule that `checkForTier tier` takes has `U.qrom` at the tier's quantum queries at most
`2^-tier.targetQromBits`, and `U.rom` at `2^64` classical ones at most `2^-tier.targetRomBits`. -/
theorem tier_qrom_and_rom_le (U : Unmodelled)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U)
    (hR : RomEnvelope_AsStated U)
    (tier : TierConfig) (s : Schedule)
    (hP : ProximityFor U s.regime) (h : checkForTier tier s = true) :
    U.qrom s tier.logQuantumQueries ≤ Frac.twoNeg tier.targetQromBits ∧
    U.rom s logQueryBudget ≤ Frac.twoNeg tier.targetRomBits := by
  have ⟨hrbr, _⟩ := tier_rbr_le U hW hG tier s hP h
  simp only [checkForTier, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hside⟩, hlogT⟩, _⟩, hqEnv⟩, hrEnv⟩ := h
  have hq : U.qrom s tier.logQuantumQueries ≤ Frac.twoNeg tier.targetQromBits :=
    Frac.le_trans (hQ s (tierBudget tier (kBound s)) tier.logQuantumQueries hlogT hrbr hside) hqEnv
  have hr : U.rom s logQueryBudget ≤ Frac.twoNeg tier.targetRomBits :=
    Frac.le_trans (hR s (tierBudget tier (kBound s)) logQueryBudget hrbr) hrEnv
  exact ⟨hq, hr⟩

/-! ## The zero-knowledge schedules of both levels, `n = 8..20`

Each is checked by kernel reduction against `checkForTier`. -/

/-- Shipped `Everyday80` (default) ZK schedules for `n = 8..20` (`JohnsonLinear`, `grind = 16`,
`>= 80`-bit QROM at `2^40` quantum queries, `>= 104`-bit classical ROM at `2^64` queries),
matching `dsig_whir::Schedule::for_tier(n, true, SecurityTier::Everyday80)` round-for-round. -/
def everyday80ZkRows : List Schedule :=
  [ buildWithDomains .johnsonLinear 8 true 2 [(3,15,57,1,1),(2,12,57,0,1)] 16,
    buildWithDomains .johnsonLinear 9 true 2 [(3,15,63,1,1),(2,12,63,0,1)] 16,
    buildWithDomains .johnsonLinear 10 true 2 [(5,16,74,0,1)] 16,
    buildWithDomains .johnsonLinear 11 true 2 [(3,15,87,1,1),(3,14,56,0,1)] 16,
    buildWithDomains .johnsonLinear 12 true 2 [(4,16,87,1,1),(2,15,47,0,1)] 16,
    buildWithDomains .johnsonLinear 13 true 2 [(4,17,82,1,1),(2,16,46,0,1)] 16,
    buildWithDomains .johnsonLinear 14 true 2 [(4,18,79,1,1),(3,17,45,0,1)] 16,
    buildWithDomains .johnsonLinear 15 true 2 [(5,19,79,1,1),(3,18,39,0,1)] 16,
    buildWithDomains .johnsonLinear 16 true 2 [(5,20,78,1,1),(4,19,39,0,1)] 16,
    buildWithDomains .johnsonLinear 17 true 2 [(5,21,77,1,1),(3,20,39,1,1),(2,19,31,0,1)] 16,
    buildWithDomains .johnsonLinear 18 true 2 [(5,22,77,1,1),(3,21,39,1,1),(3,20,31,0,1)] 16,
    buildWithDomains .johnsonLinear 19 true 2 [(5,23,77,1,1),(3,22,39,1,1),(4,21,31,0,1)] 16,
    buildWithDomains .johnsonLinear 20 true 2 [(5,24,77,1,1),(4,23,39,1,1),(4,22,28,0,1)] 16 ]

/-- Shipped `Standard128` (reference) ZK schedules for `n = 8..20` from `WhirShipped.shippedRows`. -/
def standard128ZkRows : List Schedule :=
  (shippedRows.filter fun p => p.2.zk && p.2.numVars ≥ 8 && p.2.numVars ≤ 20).map (·.2)

set_option exponentiation.threshold 512 in
theorem everyday80ZkRows_checked :
    everyday80ZkRows.all (checkForTier everyday80) = true := by
  decide +kernel

/-- The `Everyday80` rows are analysed at the dimensions their verifier enforces: every round's
dimension is `2^fold` times the next one's (`roundsExact`, from `dim0Of`). -/
theorem everyday80ZkRows_dims_exact : everyday80ZkRows.all (fun s => roundsExact s.rounds) = true := by
  decide +kernel

set_option exponentiation.threshold 512 in
theorem standard128ZkRows_checked :
    standard128ZkRows.all (checkForTier standard128) = true := by
  decide +kernel

/-- The calculator's terms of the `Everyday80` rows (`n = 8..20`) come to at most `2^-80` in the
`[CDHZ25]` envelope at `2^40` quantum queries and `2^-104` in the classical one at `2^64`. -/
theorem everyday80ZkRows_terms_le (U : Unmodelled)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U)
    (hR : RomEnvelope_AsStated U)
    (hJL : DKT26_Thm5_12_JohnsonLinear_Preprint U) :
    ∀ s ∈ everyday80ZkRows,
      U.qrom s everyday80.logQuantumQueries ≤ Frac.twoNeg everyday80.targetQromBits ∧
      U.rom s logQueryBudget ≤ Frac.twoNeg everyday80.targetRomBits := by
  intro s hs
  have hchk : checkForTier everyday80 s = true := List.all_eq_true.mp everyday80ZkRows_checked s hs
  have hreg : s.regime = .johnsonLinear := by
    have : everyday80ZkRows.all (fun x => x.regime == .johnsonLinear) = true := by decide
    exact eq_of_beq (List.all_eq_true.mp this s hs)
  exact tier_qrom_and_rom_le U hW hG hQ hR everyday80 s (by rw [hreg]; exact radOk_johnsonLinear hJL) hchk

/-- The calculator's terms of the `Standard128` rows (`n = 8..20`) come to at most `2^-128` in the
`[CDHZ25]` envelope at `2^64` quantum queries and `2^-200` in the classical one at `2^64`. -/
theorem standard128ZkRows_terms_le (U : Unmodelled)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U)
    (hR : RomEnvelope_AsStated U)
    (hJL : DKT26_Thm5_12_JohnsonLinear_Preprint U) :
    ∀ s ∈ standard128ZkRows,
      U.qrom s standard128.logQuantumQueries ≤ Frac.twoNeg standard128.targetQromBits ∧
      U.rom s logQueryBudget ≤ Frac.twoNeg standard128.targetRomBits := by
  intro s hs
  have hchk : checkForTier standard128 s = true := List.all_eq_true.mp standard128ZkRows_checked s hs
  have hreg : s.regime = .johnsonLinear := by
    have : standard128ZkRows.all (fun x => x.regime == .johnsonLinear) = true := by decide
    exact eq_of_beq (List.all_eq_true.mp this s hs)
  exact tier_qrom_and_rom_le U hW hG hQ hR standard128 s (by rw [hreg]; exact radOk_johnsonLinear hJL) hchk

/-- Falsifier: an `Everyday80` schedule does NOT satisfy `Standard128` (distinguishes the two
deployed tiers strictly by kernel evaluation). -/
theorem everyday80_is_distinct_from_standard128 :
    everyday80ZkRows.all (fun s => !checkForTier standard128 s) = true := by
  decide +kernel

end Dsig.ConcreteSecurity.SecurityTier
