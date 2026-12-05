import Dsig.Emit.GuardrailDescriptor

/-! # `Aikwua.AntiKleptoPq`: Anti-Kleptographic Post-Quantum Meter Attestation

Formalizes two core mechanisms for treaty telemetry verification:

1. **Pre-enrolled static-`pk` ML-DSA-65 registry leaf `(tr, Com(A), t_1)`:**
   FIPS 204 ML-DSA-65 (`K = 6, L = 5`, `pk = 1952 B`) spends 150 SHAKE128 Keccak-f permutations
   expanding the `6 × 5` matrix `A` (`ExpandA`) and 15 SHAKE256 permutations hashing `pk` into `tr`
   (`ceil(1952 / 136) = 15`), totaling 165 static key-only permutations out of 175 total. Enrolling
   the static leaf `(tr, Com(A), t_1)` once per meter cuts dynamic per-epoch Keccak work from 175
   to 10 permutations (`17.5×` reduction).
2. **2-of-2 host-diode + meter co-committed deterministic attestation:**
   Unilateral randomized ECDSA (`ES256`) lets a compromised meter embed arbitrary kleptographic
   subliminal payloads in the per-signature nonce `k` (Young–Yung channel). Replacing randomized
   signing with a deterministic function of `(sk, hostNonceCommit, batchCommit, epoch, meterId)`
   uniquely determines the attestation tag, giving zero subliminal channel capacity
   (`subliminal_channel_capacity_zero`), contrasted with a falsifier for randomized signing
   (`randomized_signing_admits_subliminal_choice`).

Deployed WHIR security tiers (`Everyday80` default + `Standard128` reference) are formalized in
`Aikwua.SecurityTiers`.
-/

namespace Aikwua.AntiKleptoPq

open Dsig.Emit.Guardrail (permuteNat)
open Dsig.Piop (p61)

set_option autoImplicit false

/-! ## 1. Static-`pk` ML-DSA-65 Enrollment Accounting (`175 → 10` Keccak-f perms = `17.5×`) -/

/-- FIPS 204 ML-DSA-65 matrix rows `K = 6` and columns `L = 5`. -/
def mldsa65K : Nat := 6
def mldsa65L : Nat := 5
def mldsa65PkBytes : Nat := 32 + mldsa65K * 320
def shake256RateBytes : Nat := 136

/-- Keccak-f permutations per matrix entry in `ExpandA` (5 SHAKE128 blocks cover rejection sampling
for a degree-256 polynomial over `q = 8380417`). -/
def expandAPermsPerPoly : Nat := 5

/-- Static public-key Keccak-f permutations: `ExpandA` (150) + `tr = SHAKE256(pk)` (15) = 165. -/
def mldsa65ExpandAPerms : Nat := mldsa65K * mldsa65L * expandAPermsPerPoly
def mldsa65TrPerms : Nat := (mldsa65PkBytes + shake256RateBytes - 1) / shake256RateBytes
def mldsa65StaticPerms : Nat := mldsa65ExpandAPerms + mldsa65TrPerms

/-- Dynamic per-signature Keccak-f permutations (`mu` + `SampleInBall` + `c_tilde` commitment). -/
def mldsa65DynamicPerms : Nat := 10
def mldsa65TotalPerms : Nat := mldsa65StaticPerms + mldsa65DynamicPerms

/-- Exact ML-DSA-65 static-`pk` amortization identity: pre-enrolling `(tr, Com(A), t_1)` eliminates
`165` of `175` Keccak-f permutations (`17.5×` dynamic reduction: `10 * 175 = 175 * 10`). -/
theorem staticPk_keccak_reduction :
    mldsa65PkBytes = 1952 ∧
    mldsa65ExpandAPerms = 150 ∧
    mldsa65TrPerms = 15 ∧
    mldsa65StaticPerms = 165 ∧
    mldsa65TotalPerms = 175 ∧
    mldsa65TotalPerms * 2 = 35 * mldsa65DynamicPerms := by
  decide

/-! ## 2. Pre-Enrolled Static-`pk` Leaf & Co-Committed Deterministic Attestation -/

/-- Domain separation constants (`< 2^56 < p61`). -/
def domState : Nat := 0x01414b575f5354
def domNullifier : Nat := 0x02414b575f4e4c
def domEnrolledPk : Nat := 0x03414b575f504b
def domBatch : Nat := 0x04414b575f4243
def domAttest : Nat := 0x05414b575f4154

/-- Canonical 4-limb Poseidon2 hash over 12 rate limbs (matching `Dsig.Emit.Guardrail.permuteNat`). -/
def poseidonHashNat (rate12 : List Nat) : List Nat :=
  let padded := (List.range 12).map (fun i => rate12.getD i 0 % p61) ++ [0, 0, 0, 0]
  (permuteNat padded).take 4

/-- Pre-enrolled static-`pk` ML-DSA-65 registry record `(tr, Com(A), t_1)` paired with the meter's
enrolled identity secret `sk` (`2` field limbs). -/
structure EnrolledMeterKey where
  meterId : Nat
  /-- First two field limbs of `tr = SHAKE256(pk, 64)`. -/
  tr0 : Nat
  tr1 : Nat
  /-- First two field limbs of `Com(A) = Poseidon2(ExpandA(rho))`. -/
  comA0 : Nat
  comA1 : Nat
  /-- First two field limbs of `Poseidon2(t_1)`. -/
  t1_0 : Nat
  t1_1 : Nat
  /-- Meter hardware-enclave secret key limbs. -/
  sk0 : Nat
  sk1 : Nat
  deriving DecidableEq, Repr

/-- Public registry leaf committed once at meter enrollment. -/
def enrolledPkLeaf (k : EnrolledMeterKey) : List Nat :=
  poseidonHashNat
    [domEnrolledPk, k.meterId, k.tr0, k.tr1, k.comA0, k.comA1, k.t1_0, k.t1_1, k.sk0, k.sk1, 0, 0]

/-- Deterministic 2-of-2 co-committed PQ attestation digest: binds the meter's enrolled key `sk`,
the host boundary diode's fresh commitment `hostNonceCommit`, the private batch commitment
`batchCommit`, `epoch`, and `meterId` with zero meter-chosen per-signature randomness. -/
def coCommittedAttest (sk0 sk1 : Nat) (hostNonceCommit batchCommit : List Nat)
    (epoch meterId : Nat) : List Nat :=
  poseidonHashNat
    [domAttest, sk0, sk1,
     hostNonceCommit.getD 0 0, hostNonceCommit.getD 1 0,
     hostNonceCommit.getD 2 0, hostNonceCommit.getD 3 0,
     batchCommit.getD 0 0, batchCommit.getD 1 0,
     batchCommit.getD 2 0, batchCommit.getD 3 0,
     (epoch + meterId * 16777216) % p61]

/-- Validity predicate for a co-committed deterministic attestation. -/
def ValidCoCommittedAttest (sk0 sk1 : Nat) (hostNonceCommit batchCommit : List Nat)
    (epoch meterId : Nat) (tag : List Nat) : Prop :=
  tag = coCommittedAttest sk0 sk1 hostNonceCommit batchCommit epoch meterId

/-- **Zero Subliminal Channel Capacity Theorem:**
For fixed `(sk, hostNonceCommit, batchCommit, epoch, meterId)`, any two valid co-committed
attestations are identical (`tag₁ = tag₂`), leaving zero bits of unilateral subliminal bandwidth
for Young–Yung kleptographic exfiltration. -/
theorem subliminal_channel_capacity_zero (sk0 sk1 : Nat)
    (hostNonceCommit batchCommit : List Nat) (epoch meterId : Nat)
    (tag1 tag2 : List Nat)
    (h1 : ValidCoCommittedAttest sk0 sk1 hostNonceCommit batchCommit epoch meterId tag1)
    (h2 : ValidCoCommittedAttest sk0 sk1 hostNonceCommit batchCommit epoch meterId tag2) :
    tag1 = tag2 := by
  rw [h1, h2]

/-- Contrast falsifier: a unilateral randomized signing relation `ValidRand msg nonce sig` that
accepts distinct valid signatures for distinct nonces admits at least 1 bit of subliminal choice on
the same message (modeling the Young–Yung nonce channel eliminated above). -/
theorem randomized_signing_admits_subliminal_choice :
    ∃ (ValidRand : Nat → Nat → Nat → Prop) (msg sig1 sig2 : Nat),
      (∃ k1, ValidRand msg k1 sig1) ∧
      (∃ k2, ValidRand msg k2 sig2) ∧
      sig1 ≠ sig2 := by
  exact ⟨fun msg k sig => sig = msg + k, 42, 42, 43, ⟨0, rfl⟩, ⟨1, rfl⟩, by decide⟩

end Aikwua.AntiKleptoPq
