import Dsig.Compiler.SlabDsl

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

Every hash is one block of `TurboSHAKE256` over a seven-byte tag and 64-bit words, 32 bytes out.
-/

namespace Aikwua.AntiKleptoPq

open Dsig.Compiler.SlabDsl (turboShake1Block32)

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

/-- 32 bytes as four little-endian words. -/
abbrev Digest := List (BitVec 64)

/-- What one hash reads: its tag and its words. -/
abbrev Query := List UInt8 × List (BitVec 64)

/-- One-block `TurboSHAKE256(tag ‖ words)`, 32 bytes. -/
def tsHash (q : Query) : Digest := turboShake1Block32 q.1 q.2

/-- `"AKW3STA"`, `"AKW3NUL"`, `"AKW3KEY"`, `"AKW3BAT"`, `"AKW3ATT"`: a state's commitment, an epoch's
nullifier, an enrolled key's leaf, a batch's chain and an attestation. -/
def stateTag : List UInt8 := [0x41, 0x4B, 0x57, 0x33, 0x53, 0x54, 0x41]
def nullifierTag : List UInt8 := [0x41, 0x4B, 0x57, 0x33, 0x4E, 0x55, 0x4C]
def enrolledPkTag : List UInt8 := [0x41, 0x4B, 0x57, 0x33, 0x4B, 0x45, 0x59]
def batchTag : List UInt8 := [0x41, 0x4B, 0x57, 0x33, 0x42, 0x41, 0x54]
def attestTag : List UInt8 := [0x41, 0x4B, 0x57, 0x33, 0x41, 0x54, 0x54]

/-- Pre-enrolled static-`pk` ML-DSA-65 registry record `(tr, Com(A), t_1)` paired with the meter's
enrolled identity secret `sk`. -/
structure EnrolledMeterKey where
  meterId : Nat
  /-- Digest of `tr = SHAKE256(pk, 64)`. -/
  tr : Digest
  /-- Digest of `ExpandA(rho)`. -/
  comA : Digest
  /-- Digest of the encoded `t_1`. -/
  t1 : Digest
  /-- The meter's enclave secret: 192 bits. -/
  sk : List (BitVec 64)
  deriving DecidableEq, Repr

/-- Public registry leaf committed once at meter enrollment. -/
def enrolledPkLeaf (k : EnrolledMeterKey) : Digest :=
  tsHash (enrolledPkTag, BitVec.ofNat 64 k.meterId :: (k.tr ++ k.comA ++ k.t1 ++ k.sk))

/-- Deterministic 2-of-2 co-committed PQ attestation digest: binds the meter's enrolled key `sk`,
the host boundary diode's fresh commitment `hostNonceCommit`, the private batch commitment
`batchCommit`, `epoch`, and `meterId` with zero meter-chosen per-signature randomness. -/
def coCommittedAttest (sk : List (BitVec 64)) (hostNonceCommit batchCommit : Digest) (epoch meterId : Nat) : Digest :=
  tsHash (attestTag, sk ++ hostNonceCommit ++ batchCommit ++ [BitVec.ofNat 64 epoch, BitVec.ofNat 64 meterId])

/-- Validity predicate for a co-committed deterministic attestation. -/
def ValidCoCommittedAttest (sk : List (BitVec 64)) (hostNonceCommit batchCommit : Digest)
    (epoch meterId : Nat) (tag : Digest) : Prop :=
  tag = coCommittedAttest sk hostNonceCommit batchCommit epoch meterId

/-- **Zero Subliminal Channel Capacity Theorem:**
For fixed `(sk, hostNonceCommit, batchCommit, epoch, meterId)`, any two valid co-committed
attestations are identical (`tag₁ = tag₂`), leaving zero bits of unilateral subliminal bandwidth
for Young–Yung kleptographic exfiltration. -/
theorem subliminal_channel_capacity_zero (sk : List (BitVec 64))
    (hostNonceCommit batchCommit : Digest) (epoch meterId : Nat) (tag1 tag2 : Digest)
    (h1 : ValidCoCommittedAttest sk hostNonceCommit batchCommit epoch meterId tag1)
    (h2 : ValidCoCommittedAttest sk hostNonceCommit batchCommit epoch meterId tag2) :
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
