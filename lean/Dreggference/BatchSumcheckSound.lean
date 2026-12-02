-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# Batched Multi-Projection `PTQ1_0` Sumcheck: Exact Mod-`Q5` Lift Soundness & Account Security

Mechanizes the exact mathematical soundness boundary and on-chain account security of
`crates/dreggference-batch-sumcheck/src/{sumcheck,processor}.rs` and `dreggference-wire/src/fp.rs`
using pure Lean 4 (`v4.36.0`) kernel proofs (zero `sorry`, zero `admit`, zero `native_decide`,
zero `bv_decide`):

1. **Exact Constants, `BatchSumcheckStatement` (`144 B`) & `BPS2` Layout (`3,064 B`)
   (`batch_sumcheck_constants_exact`, `batchSumcheckStatement_encoded_length`,
   `batchSumcheckStatement_injective`)**:
   Verifies `p61 = 2^61 - 2^54 + 1`, `Q5 = 251 * 241 * 239 * 233 * 229`,
   `Z_MAX = (HALF_P - 1) / Q5 - 1 = 1,482,904`, `Q5 * Z_MAX + Q5 < HALF_P`,
   exact tightness of `v_k ≤ 14` (`2^14 * 128 * H5 < HALF_P < 2^15 * 128 * H5`),
   and exact injectivity of the 144-byte `BatchSumcheckStatement` wire prefix.
2. **Exact Centered/Unsigned `Fp61` Wire Range Predicates (`centeredFp61_range_exact`)**:
   Matches `verify_staged_io_matrices`'s per-word bounds (`|B_c| ≤ H5`, `Y_c ∈ [0, Q5)`,
   `|Z_wrap| ≤ Z_MAX`) on canonical `u64` `Fp61` words and proves bijective round-tripping
   between bounded signed integers and wire words.
3. **Why Omitting Range Bounds or `Q5` Pinning Collapses Soundness to Probability 1
   (`unbounded_zwrap_admits_prob1_forgery`, `unpinned_qmod_allows_trivial_forgery`)**:
   Exhibits the exact inverse `Q5⁻¹ mod p61 = 873,031,392,836,913,235` and proves that WITHOUT
   a range bound on `Z_wrap`, ANY arbitrary forged output `Y_c*` satisfies
   `Y_c* + Q5 * Z_wrap* ≡ B_c · W (mod p61)` via `Z_wrap* = (B_c · W - Y_c*) * Q5⁻¹ mod p61`
   with probability `1`.
4. **Exact Mod-`Q5` Lift Soundness, Wire-Level Matrix Soundness & Honest Completeness
   (`bounded_zwrap_uniquely_pins_mod_q5`, `wire_words_lift_to_exact_dot_mod_q5`,
   `honest_dot_admits_valid_wire_lift`, `batch_matrix_lift_sound`)**:
   Proves that enforcing `q_mod = Q5`, `v_k ≤ 14`, `|B_c| ≤ H5`, `|W| ≤ 128`, `Y_c ∈ [0, Q5)`,
   and `|Z_wrap| ≤ Z_MAX` eliminates modular wraparound modulo `p61` (`|(Y_c + Q5 * Z_wrap) - S| < p61`),
   forcing the exact integer identity `Y_c + Q5 * Z_wrap = B_c · W` and uniquely pinning
   `Y_c = (B_c · W) mod Q5` and `Z_wrap = (B_c · W) / Q5` for every cell of the batched matmul.
5. **Write-Once Signer Initialization & Chained `IO_VERIFIED` Gate
   (`write_once_init_prevents_account_hijack`, `chain_requires_verified_sumcheck_and_range_checked_io`,
   `unprotected_verify_sumcheck_hijacks_victim_rent`)**:
   Proves that requiring zero magic `[0; 4]` and account signer on initialization prevents hijacking
   any existing `PBUF`/`ZCLB`/`BPS2` rent account, and requiring `SC_OFF_VERIFIED = 1`,
   `SC_OFF_IO_VERIFIED = 1`, and `SC_OFF_RANGE_VERSION = 1` prevents unverified-IO chaining.
-/

namespace Dreggference.BatchSumcheckSound

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Exact Field/Modulus Constants & `BatchSumcheckStatement` / `BPS2` Layouts -/

/-- The 61-bit Riesel prime `p61 = 2^61 - 2^54 + 1` (`dreggference-wire/src/fp.rs:12`). -/
def p61 : Nat := 2287828610704211969

/-- `HALF_P = (p61 - 1) / 2`. -/
def halfP61 : Nat := (p61 - 1) / 2

/-- Exact 5-plane RNS ciphertext modulus `Q5 = 251 * 241 * 239 * 233 * 229`. -/
def Q5 : Nat := 251 * 241 * 239 * 233 * 229

/-- Centered ciphertext half-modulus `H5 = Q5 / 2 = (Q5 - 1) / 2`. -/
def H5 : Nat := Q5 / 2

/-- Shipped wrap-quotient ceiling `Z_MAX = (HALF_P - 1) / Q5 - 1` (`sumcheck.rs:143`). -/
def zMax : Nat := (halfP61 - 1) / Q5 - 1

/-- Exact multiplicative inverse of `Q5` modulo `p61`. -/
def q5InvModP61 : Nat := 873031392836913235

/-- Maximum allowed `v_k` (`K = 2^v_k ≤ 16,384`) so `K * 128 * H5 < HALF_P` (`sumcheck.rs:209`). -/
def maxVk : Nat := 14

/-- Exact `BPS2` account layout sizes & offsets (`sumcheck.rs:119-144`). -/
def bpscStateLen      : Nat := 3064
def scOffMagic        : Nat := 0
def scOffVerified     : Nat := 4
def scOffIoVerified   : Nat := 5
def scOffRangeVersion : Nat := 10
def scOffQMod         : Nat := 16
def scOffAuthority    : Nat := 24
def stmtWireLen       : Nat := 144

def maxTauP        : Nat := 8
def maxTauM        : Nat := 16
def maxTauN        : Nat := 16
def maxSumcheckVars : Nat := 28

/-- **Apex Theorem 5A-1 — Exact `Fp61` / `Q5` / `Z_MAX` / `v_k` Soundness Arithmetic
    (`batch_sumcheck_constants_exact`)**:
    Certifies every deployed constant and verifies:
    1. `Q5 * q5InvModP61 ≡ 1 (mod p61)` (so `Q5` is invertible in `F_p61`);
    2. `Q5 * zMax + Q5 < halfP61` (strict no-wrap margin on `Y_c + Q5 * Z_wrap`);
    3. `2^14 * 128 * H5 < halfP61 < 2^15 * 128 * H5` (`v_k = 14` is the exact tight power-of-2
       inner-dimension ceiling for `|B_c| ≤ H5` and `|W| ≤ 128`);
    4. `2^14 * 128 * H5 ≤ Q5 * zMax` (honest Euclidean quotient `⌊S / Q5⌋` always fits in `[-zMax, zMax]`). -/
theorem batch_sumcheck_constants_exact :
    p61 = 2 ^ 61 - 2 ^ 54 + 1 ∧
    halfP61 = 1143914305352105984 ∧
    Q5 = 771400770593 ∧
    H5 = 385700385296 ∧
    zMax = 1482904 ∧
    q5InvModP61 < p61 ∧
    (Q5 * q5InvModP61) % p61 = 1 ∧
    Q5 * zMax + Q5 < halfP61 ∧
    2 ^ maxVk * (128 * H5) < halfP61 ∧
    halfP61 < 2 ^ (maxVk + 1) * (128 * H5) ∧
    2 ^ maxVk * (128 * H5) ≤ Q5 * zMax ∧
    scOffMagic + 4 = scOffVerified ∧
    scOffVerified + 1 = scOffIoVerified ∧
    scOffIoVerified < scOffRangeVersion ∧
    scOffRangeVersion < scOffQMod ∧
    scOffQMod + 8 = scOffAuthority ∧
    scOffAuthority + 32 < bpscStateLen := by
  decide

/-- Exact `BatchSumcheckStatement` (`sumcheck.rs:156-167`, `WIRE_LEN = 144`). -/
structure BatchSumcheckStatement where
  weightCommitRoot : Digest32
  batchBRoot : Digest32
  batchYRoot : Digest32
  batchZRoot : Digest32
  qMod : UInt64
  numUsers : UInt32
  vP : UInt8
  vM : UInt8
  vK : UInt8
  vN : UInt8
  deriving DecidableEq

def encodeBatchSumcheckStatement (s : BatchSumcheckStatement) : List UInt8 :=
  s.weightCommitRoot.toList ++ s.batchBRoot.toList ++ s.batchYRoot.toList ++
  s.batchZRoot.toList ++ leBytes s.qMod.toNat 8 ++ leBytes s.numUsers.toNat 4 ++
  [s.vP, s.vM, s.vK, s.vN]

theorem batchSumcheckStatement_encoded_length (s : BatchSumcheckStatement) :
    (encodeBatchSumcheckStatement s).length = stmtWireLen := by
  simp [encodeBatchSumcheckStatement, leBytes_length, stmtWireLen]

/-- Exact byte-level injectivity of `BatchSumcheckStatement` (`144 B`) absorbed by the
    Fiat-Shamir transcript (`sumcheck.rs:354`). -/
theorem batchSumcheckStatement_injective {a b : BatchSumcheckStatement}
    (hEq : encodeBatchSumcheckStatement a = encodeBatchSumcheckStatement b) : a = b := by
  unfold encodeBatchSumcheckStatement at hEq
  simp only [List.append_assoc] at hEq
  have h1 := append_eq_of_len_eq (by simp) hEq
  have hW := vector_eq_of_toList_eq h1.1
  have h2 := append_eq_of_len_eq (by simp) h1.2
  have hB := vector_eq_of_toList_eq h2.1
  have h3 := append_eq_of_len_eq (by simp) h2.2
  have hY := vector_eq_of_toList_eq h3.1
  have h4 := append_eq_of_len_eq (by simp) h3.2
  have hZ := vector_eq_of_toList_eq h4.1
  have h5 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h4.2
  have hQ : a.qMod = b.qMod := leBytes_u64_injective h5.1
  have h6 := append_eq_of_len_eq (by rw [leBytes_length, leBytes_length]) h5.2
  have hU : a.numUsers = b.numUsers := leBytes_u32_injective h6.1
  injection h6.2 with hP hT1
  injection hT1 with hM hT2
  injection hT2 with hK hT3
  injection hT3 with hN _
  cases a; cases b
  simp only at hW hB hY hZ hQ hU hP hM hK hN
  subst hW; subst hB; subst hY; subst hZ; subst hQ; subst hU
  subst hP; subst hM; subst hK; subst hN
  rfl

/-- Exact statement validator matching `BatchSumcheckStatement::from_bytes` (`sumcheck.rs:208-221`). -/
def validStatement (s : BatchSumcheckStatement) : Bool :=
  s.qMod.toNat == Q5 &&
  0 < s.numUsers.toNat &&
  s.numUsers.toNat ≤ 2 ^ s.vM.toNat &&
  s.vP.toNat ≤ maxTauP &&
  s.vM.toNat ≤ maxTauM &&
  0 < s.vK.toNat &&
  s.vK.toNat ≤ maxVk &&
  0 < s.vN.toNat &&
  s.vN.toNat ≤ maxTauN &&
  (s.vP.toNat + s.vK.toNat + s.vN.toNat ≤ maxSumcheckVars &&
   s.vP.toNat + s.vM.toNat + s.vK.toNat ≤ maxSumcheckVars &&
   s.vP.toNat + s.vM.toNat + s.vN.toNat ≤ maxSumcheckVars)

/-! ## 2. Canonical `Fp61` Wire Word Range Checks (`verify_staged_io_matrices`) -/

/-- Exact unsigned `Fp61` range check (`x ≤ bound`, used for `Y_c` with `bound = Q5 - 1`). -/
def inUnsignedBound (bound : Nat) (x : UInt64) : Bool :=
  decide (x.toNat ≤ bound)

/-- Exact signed centered `Fp61` range check (`sumcheck.rs:587`):
    `x ≤ bound ∨ (x < p61 ∧ p61 - bound ≤ x)`, used for `B_c` (`bound = H5`) and `Z_wrap` (`bound = zMax`). -/
def inSignedBound (bound : Nat) (x : UInt64) : Bool :=
  decide (x.toNat ≤ bound) || decide (x.toNat < p61 ∧ p61 - bound ≤ x.toNat)

/-- Centered signed representative of a canonical `Fp61` word `x < p61` in `[-halfP61, halfP61]`. -/
def decodeCenteredFp61 (x : UInt64) : Int :=
  if x.toNat ≤ halfP61 then (x.toNat : Int) else (x.toNat : Int) - (p61 : Int)

/-- Canonical `Fp61` wire word encoding of a signed integer `z`. -/
def encodeCenteredFp61 (z : Int) : UInt64 :=
  UInt64.ofNat ((z % (p61 : Int)).toNat)

/-- **Apex Theorem 5B — Bijective Centered `Fp61` Wire Range Correspondence (`centeredFp61_range_exact`)**:
    For ANY symmetric bound `bound ≤ halfP61` (in particular `H5` and `zMax`):
    1. Every `x : UInt64` accepted by `inSignedBound bound` is canonical (`x < p61`), decodes to
       a signed integer with `|decodeCenteredFp61 x| ≤ bound`, and satisfies
       `decodeCenteredFp61 x % p61 = x`;
    2. Conversely, every signed integer `z` with `|z| ≤ bound` encodes via `encodeCenteredFp61 z`
       to a canonical word passing `inSignedBound bound` and decoding back to `z` identically. -/
theorem centeredFp61_range_exact {bound : Nat} (hBnd : bound ≤ halfP61) :
    (∀ x : UInt64, inSignedBound bound x = true →
      x.toNat < p61 ∧
      (decodeCenteredFp61 x).natAbs ≤ bound ∧
      (decodeCenteredFp61 x) % (p61 : Int) = (x.toNat : Int)) ∧
    (∀ z : Int, z.natAbs ≤ bound →
      inSignedBound bound (encodeCenteredFp61 z) = true ∧
      (encodeCenteredFp61 z).toNat < p61 ∧
      decodeCenteredFp61 (encodeCenteredFp61 z) = z) := by
  have hpDef : p61 = 2 * halfP61 + 1 := by decide
  have hpU64 : p61 < 2 ^ 64 := by decide
  constructor
  · intro x hIn
    unfold inSignedBound at hIn
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hIn
    unfold decodeCenteredFp61
    rcases hIn with hLo | ⟨hLtP, hHi⟩
    · have hLtHalf : x.toNat ≤ halfP61 := by omega
      rw [ite_eq_left hLtHalf]
      refine ⟨by omega, by omega, ?_⟩
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have hNotHalf : ¬ (x.toNat ≤ halfP61) := by omega
      rw [ite_eq_right hNotHalf]
      refine ⟨hLtP, by omega, ?_⟩
      have hAdd : ((x.toNat : Int) - (p61 : Int) + (p61 : Int)) = (x.toNat : Int) := by omega
      rw [← Int.add_emod_right ((x.toNat : Int) - (p61 : Int)) (p61 : Int), hAdd]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  · intro z hz
    have hModNonneg : 0 ≤ z % (p61 : Int) := Int.emod_nonneg z (by decide)
    have hModLt : z % (p61 : Int) < (p61 : Int) := Int.emod_lt_of_pos z (by decide)
    have hWordNat : (encodeCenteredFp61 z).toNat = (z % (p61 : Int)).toNat := by
      unfold encodeCenteredFp61
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hNonneg : 0 ≤ z
    · have hEqMod : z % (p61 : Int) = z := Int.emod_eq_of_lt hNonneg (by omega)
      have hWN : (encodeCenteredFp61 z).toNat = z.toNat := by rw [hWordNat, hEqMod]
      refine ⟨?_, by omega, ?_⟩
      · unfold inSignedBound
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; omega
      · unfold decodeCenteredFp61
        rw [ite_eq_left (by omega : (encodeCenteredFp61 z).toNat ≤ halfP61)]
        omega
    · have hNeg : z < 0 := by omega
      have hEqMod : z % (p61 : Int) = z + (p61 : Int) := by
        rw [← Int.add_emod_right z (p61 : Int)]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hWN : ((encodeCenteredFp61 z).toNat : Int) = z + (p61 : Int) := by
        rw [hWordNat, hEqMod]; omega
      refine ⟨?_, by omega, ?_⟩
      · unfold inSignedBound
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      · unfold decodeCenteredFp61
        rw [ite_eq_right (by omega : ¬ (encodeCenteredFp61 z).toNat ≤ halfP61)]
        omega

/-! ## 3. Adversarial Falsifiers: Why Unbounded `Z_wrap` or Unpinned `q_mod` Gives Prob-1 Forgery -/

/-- Exact attacker forgery formula when `Z_wrap` is left range-unbounded:
    `Z_wrap* = (S - Y_c*) * Q5⁻¹ mod p61`. -/
def forgedZWrap (S : Int) (yStar : Nat) : Nat :=
  (((S % (p61 : Int) - (yStar : Int)) % (p61 : Int)).toNat * q5InvModP61) % p61

/-- **Apex Falsifier 5C-1 — Omitting `Z_wrap` Range Bounds Admits Probability-1 Forgery
    (`unbounded_zwrap_admits_prob1_forgery`)**:
    Because `Q5` is invertible modulo prime `p61` (`Q5 * 873031392836913235 ≡ 1 mod p61`),
    for EVERY inner product `S : Int` and EVERY arbitrary forged output `yStar < p61` (even
    when `yStar < Q5` and `yStar ≠ S mod Q5`!), setting `zStar = forgedZWrap S yStar`:
    1. Produces a canonical field element `zStar < p61`;
    2. Satisfies `yStar + Q5 * zStar ≡ S (mod p61)` **identically** (probability `1` forgery of
       unbounded Sumcheck + IO opening!);
    3. Concrete witness: for `S = 1000`, `yStar = 999` (`yStar < Q5`, `yStar ≠ 1000`), `zStar`
       passes mod `p61` while violating `inSignedBound zMax`, proving the range bound is
       strictly necessary to block the attack. -/
theorem unbounded_zwrap_admits_prob1_forgery :
    (∀ (S : Int) (yStar : Nat), yStar < p61 →
      let zStar := forgedZWrap S yStar
      zStar < p61 ∧
      ((yStar : Int) + (Q5 : Int) * (zStar : Int)) % (p61 : Int) = S % (p61 : Int)) ∧
    (let S : Int := 1000
     let yStar : Nat := 999
     let zStar := forgedZWrap S yStar
     yStar < Q5 ∧
     (yStar : Int) ≠ S % (Q5 : Int) ∧
     ((yStar : Int) + (Q5 : Int) * (zStar : Int)) % (p61 : Int) = S % (p61 : Int) ∧
     inSignedBound zMax (UInt64.ofNat zStar) = false) := by
  have hpPos : 0 < p61 := by decide
  have hInv : (Q5 * q5InvModP61) % p61 = 1 := by decide
  constructor
  · intro S yStar hyLt
    intro zStar
    have hzLt : zStar < p61 := Nat.mod_lt _ hpPos
    refine ⟨hzLt, ?_⟩
    let dInt : Int := (S % (p61 : Int) - (yStar : Int)) % (p61 : Int)
    have hdNonneg : 0 ≤ dInt := Int.emod_nonneg _ (by decide)
    have hdLt : dInt < (p61 : Int) := Int.emod_lt_of_pos _ (by decide)
    have hdNatCast : (dInt.toNat : Int) = dInt := Int.toNat_of_nonneg hdNonneg
    have hQzNat : (Q5 * zStar) % p61 = dInt.toNat % p61 := by
      change (Q5 * ((dInt.toNat * q5InvModP61) % p61)) % p61 = dInt.toNat % p61
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.mul_mod]
      have hAssoc : Q5 * (dInt.toNat * q5InvModP61) = dInt.toNat * (Q5 * q5InvModP61) := by
        rw [Nat.mul_left_comm]
      rw [hAssoc, Nat.mul_mod, hInv, Nat.mul_one, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61)]
    have hQzInt : ((Q5 : Int) * (zStar : Int)) % (p61 : Int) = dInt := by
      have hCast : ((Q5 : Int) * (zStar : Int)) % (p61 : Int) = (((Q5 * zStar) % p61 : Nat) : Int) := by
        rfl
      rw [hCast, hQzNat, Nat.mod_eq_of_lt (by omega : dInt.toNat < p61), hdNatCast]
    have hSum : ((yStar : Int) + (Q5 : Int) * (zStar : Int)) % (p61 : Int) =
        ((yStar : Int) + dInt) % (p61 : Int) := by
      rw [Int.add_emod, hQzInt, Int.add_emod (yStar : Int) dInt, Int.emod_emod]
    rw [hSum]
    dsimp only [dInt]
    rw [Int.add_emod (yStar : Int) ((S % (p61 : Int) - (yStar : Int)) % (p61 : Int)),
        Int.emod_emod, ← Int.add_emod]
    have hCancel : (yStar : Int) + (S % (p61 : Int) - (yStar : Int)) = S % (p61 : Int) := by omega
    rw [hCancel, Int.emod_emod]
  · decide

/-- **Apex Falsifier 5C-2 — Unpinned `q_mod` Decouples Mod-`Q5` Reduction (`unpinned_qmod_allows_trivial_forgery`)**:
    If `stmt.q_mod` is not pinned to `Q5` (accepting `q_mod = 0` or `q_mod = p61`), setting
    `Y_c = Q5` (`Y_c ∉ [0, Q5)`) and ANY `Z_wrap` satisfies `Y_c + q_mod * Z_wrap ≡ Q5 (mod p61)`
    with `Y_c ≠ Q5 mod Q5 = 0`. -/
theorem unpinned_qmod_allows_trivial_forgery (zAny : Int) :
    ((Q5 : Int) + (0 : Int) * zAny) % (p61 : Int) = (Q5 : Int) % (p61 : Int) ∧
    ((Q5 : Int) + (p61 : Int) * zAny) % (p61 : Int) = (Q5 : Int) % (p61 : Int) ∧
    (Q5 : Int) ≠ (Q5 : Int) % (Q5 : Int) := by
  refine ⟨by simp, ?_, by decide⟩
  rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

/-! ## 4. Exact Mod-`Q5` Lift Soundness, Wire-Level Matrix Soundness & Honest Completeness -/

/-- Fundamental no-wrap uniqueness lemma in `ℤ`: two integers congruent mod `p61` whose
    difference has absolute value `< p61` MUST be equal in `ℤ`. -/
theorem int_eq_of_emod_eq_of_abs_sub_lt {a b : Int}
    (hMod : a % (p61 : Int) = b % (p61 : Int))
    (hDiff : (a - b).natAbs < p61) : a = b := by
  have hDivA : (p61 : Int) * (a / (p61 : Int)) + a % (p61 : Int) = a := Int.mul_ediv_add_emod a (p61 : Int)
  have hDivB : (p61 : Int) * (b / (p61 : Int)) + b % (p61 : Int) = b := Int.mul_ediv_add_emod b (p61 : Int)
  let qa : Int := a / (p61 : Int)
  let qb : Int := b / (p61 : Int)
  have hSub : a - b = (p61 : Int) * (qa - qb) := by
    have h1 : (p61 : Int) * qa + a % (p61 : Int) - ((p61 : Int) * qb + b % (p61 : Int)) =
        (p61 : Int) * (qa - qb) := by
      rw [hMod, Int.mul_sub]; omega
    change (p61 : Int) * qa + a % (p61 : Int) = a at hDivA
    change (p61 : Int) * qb + b % (p61 : Int) = b at hDivB
    omega
  have hAbsEq : (a - b).natAbs = p61 * (qa - qb).natAbs := by
    rw [hSub, Int.natAbs_mul]; rfl
  have hQZero : (qa - qb).natAbs = 0 := by
    by_cases hNz : (qa - qb).natAbs = 0
    · exact hNz
    · have hGe1 : 1 ≤ (qa - qb).natAbs := by omega
      have hMulGe : p61 * 1 ≤ p61 * (qa - qb).natAbs := Nat.mul_le_mul_left p61 hGe1
      omega
  have hQEq : qa = qb := by omega
  change (p61 : Int) * qa + a % (p61 : Int) = a at hDivA
  change (p61 : Int) * qb + b % (p61 : Int) = b at hDivB
  rw [hQEq] at hDivA
  omega

/-- **Apex Theorem 5D-1 — Exact Mod-`Q5` Lift Soundness (`bounded_zwrap_uniquely_pins_mod_q5`)**:
    For ANY wrap bound `zBound` satisfying `Q5 * zBound + Q5 ≤ halfP61` (in particular
    `zMax = (halfP61 - 1) / Q5 - 1`), ANY true integer inner product `S : Int` with
    `|S| ≤ halfP61`, ANY `y < Q5`, and ANY signed `z : Int` with `|z| ≤ zBound`:
    If `y + Q5 * z ≡ S (mod p61)`, then:
    1. `y + Q5 * z = S` **exactly in `ℤ`** (zero wraparound modulo `p61`!);
    2. `y = S % Q5` (uniquely pins the mod-`Q5` output!);
    3. `z = S / Q5` (uniquely pins the Euclidean wrap quotient!). -/
theorem bounded_zwrap_uniquely_pins_mod_q5
    (zBound : Nat) (hSafe : Q5 * zBound + Q5 ≤ halfP61)
    (S : Int) (hSBound : S.natAbs ≤ halfP61)
    (y : Nat) (hyRange : y < Q5)
    (z : Int) (hzRange : z.natAbs ≤ zBound)
    (hCong : ((y : Int) + (Q5 : Int) * z) % (p61 : Int) = S % (p61 : Int)) :
    (y : Int) + (Q5 : Int) * z = S ∧
    (y : Int) = S % (Q5 : Int) ∧
    z = S / (Q5 : Int) := by
  have hpDef : p61 = 2 * halfP61 + 1 := by decide
  have hQzAbs : ((Q5 : Int) * z).natAbs ≤ Q5 * zBound := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left Q5 hzRange
  have hLhsAbs : ((y : Int) + (Q5 : Int) * z).natAbs < halfP61 := by
    have hTri := Int.natAbs_add_le (y : Int) ((Q5 : Int) * z)
    have hyAbs : (y : Int).natAbs = y := Int.natAbs_natCast y
    omega
  have hDiffLt : (((y : Int) + (Q5 : Int) * z) - S).natAbs < p61 := by
    have hTri := Int.natAbs_sub_le ((y : Int) + (Q5 : Int) * z) S
    omega
  have hExact : (y : Int) + (Q5 : Int) * z = S :=
    int_eq_of_emod_eq_of_abs_sub_lt hCong hDiffLt
  have hModY : S % (Q5 : Int) = (y : Int) := by
    rw [← hExact, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hDivZ : S / (Q5 : Int) = z := by
    have hEucl := Int.mul_ediv_add_emod S (Q5 : Int)
    rw [hModY] at hEucl
    have hMulEq : (Q5 : Int) * (S / (Q5 : Int)) = (Q5 : Int) * z := by omega
    exact Int.eq_of_mul_eq_mul_left (by decide : (Q5 : Int) ≠ 0) hMulEq
  exact ⟨hExact, hModY.symm, hDivZ.symm⟩

/-- Exact integer inner product over decoded signed `B_c` and `PTQ1_0` weights `W`. -/
def intDot : List Int → List Int → Int
  | b :: bs, w :: ws => b * w + intDot bs ws
  | _, _ => 0

theorem intDot_natAbs_le (bCap wCap : Nat) :
    ∀ (bs ws : List Int),
      (∀ b ∈ bs, b.natAbs ≤ bCap) →
      (∀ w ∈ ws, w.natAbs ≤ wCap) →
      (intDot bs ws).natAbs ≤ bs.length * (bCap * wCap)
  | [], _, _, _ => by simp [intDot]
  | _ :: _, [], _, _ => by simp [intDot]
  | b :: bs, w :: ws, hB, hW => by
    simp only [intDot, List.length_cons]
    have hTri := Int.natAbs_add_le (b * w) (intDot bs ws)
    have hMul : (b * w).natAbs ≤ bCap * wCap := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hB b (List.mem_cons_self ..)) (hW w (List.mem_cons_self ..))
    have ih := intDot_natAbs_le bCap wCap bs ws
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      (fun y hy => hW y (List.mem_cons_of_mem _ hy))
    have hStep : (bs.length + 1) * (bCap * wCap) = bCap * wCap + bs.length * (bCap * wCap) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- **Apex Theorem 5D-2 — End-to-End On-Chain Wire-Word Lift Soundness
    (`wire_words_lift_to_exact_dot_mod_q5`)**:
    Connects the EXACT `u64` wire-word range checks executed in `verify_staged_io_matrices`
    (`sumcheck.rs:583-591`) to exact mod-`Q5` inner-product soundness:
    For ANY `K ≤ 2^14 = 16,384`, any `bWords` passing `inSignedBound H5`, any `PTQ1_0` weight
    column `wVals` (`|w| ≤ 128`), any `yWord` passing `inUnsignedBound (Q5 - 1)`, and any
    `zWord` passing `inSignedBound zMax`:
    If `yWord + Q5 * zWord ≡ intDot (bWords.map decodeCenteredFp61) wVals (mod p61)`, then
    `yWord` equals the EXACT `mod Q5` inner product and `decodeCenteredFp61 zWord` equals its
    exact Euclidean wrap quotient! -/
theorem wire_words_lift_to_exact_dot_mod_q5
    (bWords : List UInt64) (wVals : List Int)
    (yWord zWord : UInt64)
    (hKLe : bWords.length ≤ 2 ^ maxVk)
    (hBIn : ∀ b ∈ bWords, inSignedBound H5 b = true)
    (hWIn : ∀ w ∈ wVals, w.natAbs ≤ 128)
    (hYIn : inUnsignedBound (Q5 - 1) yWord = true)
    (hZIn : inSignedBound zMax zWord = true)
    (hCong : ((yWord.toNat : Int) + (Q5 : Int) * (zWord.toNat : Int)) % (p61 : Int) =
      (intDot (bWords.map decodeCenteredFp61) wVals) % (p61 : Int)) :
    let S := intDot (bWords.map decodeCenteredFp61) wVals
    S.natAbs < halfP61 ∧
    (yWord.toNat : Int) + (Q5 : Int) * decodeCenteredFp61 zWord = S ∧
    (yWord.toNat : Int) = S % (Q5 : Int) ∧
    decodeCenteredFp61 zWord = S / (Q5 : Int) := by
  intro S
  have hH5Le : H5 ≤ halfP61 := by decide
  have hZMaxLe : zMax ≤ halfP61 := by decide
  have hSafe : Q5 * zMax + Q5 ≤ halfP61 := by decide
  have hBBnd : ∀ b ∈ bWords.map decodeCenteredFp61, b.natAbs ≤ H5 := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨bw, hMem, rfl⟩
    exact ((centeredFp61_range_exact hH5Le).1 bw (hBIn bw hMem)).2.1
  have hSDot : S.natAbs ≤ bWords.length * (H5 * 128) := by
    have h1 := intDot_natAbs_le H5 128 (bWords.map decodeCenteredFp61) wVals hBBnd hWIn
    simpa [List.length_map] using h1
  have hSBoundLt : S.natAbs < halfP61 := by
    have hMulLe : bWords.length * (H5 * 128) ≤ 2 ^ maxVk * (H5 * 128) :=
      Nat.mul_le_mul_right _ hKLe
    have hConst : 2 ^ maxVk * (H5 * 128) < halfP61 := by decide
    omega
  have hYLt : yWord.toNat < Q5 := by
    unfold inUnsignedBound at hYIn
    simp only [decide_eq_true_eq] at hYIn
    have hQ5Pos : 0 < Q5 := by decide
    omega
  have hZProps := (centeredFp61_range_exact hZMaxLe).1 zWord hZIn
  have hCongCentered :
      ((yWord.toNat : Int) + (Q5 : Int) * decodeCenteredFp61 zWord) % (p61 : Int) =
      S % (p61 : Int) := by
    have hZWordMod : (zWord.toNat : Int) % (p61 : Int) = (zWord.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by have := hZProps.1; omega)
    have hModZ : ((Q5 : Int) * decodeCenteredFp61 zWord) % (p61 : Int) =
        ((Q5 : Int) * (zWord.toNat : Int)) % (p61 : Int) := by
      rw [Int.mul_emod, hZProps.2.2, ← hZWordMod, ← Int.mul_emod, hZWordMod]
    rw [Int.add_emod, hModZ, ← Int.add_emod]
    exact hCong
  have hLift := bounded_zwrap_uniquely_pins_mod_q5 zMax hSafe S (by omega)
    yWord.toNat hYLt (decodeCenteredFp61 zWord) hZProps.2.1 hCongCentered
  exact ⟨hSBoundLt, hLift.1, hLift.2.1, hLift.2.2⟩

/-- **Apex Theorem 5D-3 — Honest Completeness Within Deployed Bounds (`honest_dot_admits_valid_wire_lift`)**:
    For EVERY valid `B_c` row (`K ≤ 2^14`, centered `|B_k| ≤ H5`) and `PTQ1_0` weight column
    (`|W_k| ≤ 128`), the honest Euclidean residue `Y_hon = S % Q5` and quotient `Z_hon = S / Q5`
    ALWAYS pass ALL on-chain range bounds (`inUnsignedBound (Q5 - 1)` and `inSignedBound zMax`)
    and satisfy the exact `Fp61` wire-word congruence! -/
theorem honest_dot_admits_valid_wire_lift
    (bWords : List UInt64) (wVals : List Int)
    (hKLe : bWords.length ≤ 2 ^ maxVk)
    (hBIn : ∀ b ∈ bWords, inSignedBound H5 b = true)
    (hWIn : ∀ w ∈ wVals, w.natAbs ≤ 128) :
    let S := intDot (bWords.map decodeCenteredFp61) wVals
    let yWord := UInt64.ofNat ((S % (Q5 : Int)).toNat)
    let zWord := encodeCenteredFp61 (S / (Q5 : Int))
    inUnsignedBound (Q5 - 1) yWord = true ∧
    inSignedBound zMax zWord = true ∧
    ((yWord.toNat : Int) + (Q5 : Int) * (zWord.toNat : Int)) % (p61 : Int) =
      S % (p61 : Int) := by
  intro S yWord zWord
  have hH5Le : H5 ≤ halfP61 := by decide
  have hZMaxLe : zMax ≤ halfP61 := by decide
  have hBBnd : ∀ b ∈ bWords.map decodeCenteredFp61, b.natAbs ≤ H5 := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨bw, hMem, rfl⟩
    exact ((centeredFp61_range_exact hH5Le).1 bw (hBIn bw hMem)).2.1
  have hSDot : S.natAbs ≤ bWords.length * (H5 * 128) := by
    have h1 := intDot_natAbs_le H5 128 (bWords.map decodeCenteredFp61) wVals hBBnd hWIn
    simpa [List.length_map] using h1
  have hSLeQ5Z : S.natAbs ≤ Q5 * zMax := by
    have hMulLe : bWords.length * (H5 * 128) ≤ 2 ^ maxVk * (H5 * 128) :=
      Nat.mul_le_mul_right _ hKLe
    have hConst : 2 ^ maxVk * (H5 * 128) ≤ Q5 * zMax := by decide
    omega
  have hModNonneg : 0 ≤ S % (Q5 : Int) := Int.emod_nonneg S (by decide)
  have hModLt : S % (Q5 : Int) < (Q5 : Int) := Int.emod_lt_of_pos S (by decide)
  have hQ5U64 : Q5 < 2 ^ 64 := by decide
  have hYNat : yWord.toNat = (S % (Q5 : Int)).toNat := by
    dsimp only [yWord]
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hYOk : inUnsignedBound (Q5 - 1) yWord = true := by
    unfold inUnsignedBound
    simp only [decide_eq_true_eq]
    omega
  have hEucl : (Q5 : Int) * (S / (Q5 : Int)) + S % (Q5 : Int) = S := Int.mul_ediv_add_emod S (Q5 : Int)
  have hDivAbs : (S / (Q5 : Int)).natAbs ≤ zMax := by
    have hQ5Pos : (0 : Int) < (Q5 : Int) := by decide
    by_cases hNonneg : 0 ≤ S / (Q5 : Int)
    · have hLeZ : S / (Q5 : Int) ≤ (zMax : Int) := by
        by_cases hGt : (zMax : Int) < S / (Q5 : Int)
        · have hGe : (zMax : Int) + 1 ≤ S / (Q5 : Int) := by omega
          have hM : (Q5 : Int) * ((zMax : Int) + 1) ≤ (Q5 : Int) * (S / (Q5 : Int)) :=
            Int.mul_le_mul_of_nonneg_left hGe (by omega)
          have hExp : (Q5 : Int) * ((zMax : Int) + 1) = (Q5 : Int) * (zMax : Int) + (Q5 : Int) := by
            rw [Int.mul_add, Int.mul_one]
          omega
        · omega
      omega
    · have hGeNegZ : -(zMax : Int) ≤ S / (Q5 : Int) := by
        by_cases hLt : S / (Q5 : Int) < -(zMax : Int)
        · have hLe : S / (Q5 : Int) ≤ -((zMax : Int) + 1) := by omega
          have hM : (Q5 : Int) * (S / (Q5 : Int)) ≤ (Q5 : Int) * (-((zMax : Int) + 1)) :=
            Int.mul_le_mul_of_nonneg_left hLe (by omega)
          have hExp : (Q5 : Int) * (-((zMax : Int) + 1)) = -((Q5 : Int) * (zMax : Int) + (Q5 : Int)) := by
            rw [Int.mul_neg, Int.mul_add, Int.mul_one]
          omega
        · omega
      omega
  have hZEnc := (centeredFp61_range_exact hZMaxLe).2 (S / (Q5 : Int)) hDivAbs
  have hZProps := (centeredFp61_range_exact hZMaxLe).1 zWord hZEnc.1
  have hZWordMod : (zWord.toNat : Int) % (p61 : Int) = (zWord.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by have := hZProps.1; omega)
  have hZMod : ((Q5 : Int) * (zWord.toNat : Int)) % (p61 : Int) =
      ((Q5 : Int) * (S / (Q5 : Int))) % (p61 : Int) := by
    rw [Int.mul_emod, hZWordMod, ← hZProps.2.2, hZEnc.2.2, ← Int.mul_emod]
  refine ⟨hYOk, hZEnc.1, ?_⟩
  rw [Int.add_emod, hZMod, ← Int.add_emod]
  have hYCast : (yWord.toNat : Int) = S % (Q5 : Int) := by rw [hYNat]; omega
  have hSumEq : (yWord.toNat : Int) + (Q5 : Int) * (S / (Q5 : Int)) = S := by omega
  rw [hSumEq]

/-- **Apex Theorem 5D-4 — Full Batched Multi-Projection Matrix Soundness (`batch_matrix_lift_sound`)**:
    Lifts cell-wise wire soundness to an entire batch of `P` projections of `M × K` by `K × N`
    (`K ≤ 2^14`): if every `B_c`, `Y_c`, `Z_wrap` wire entry satisfies `verify_staged_io_matrices`'s
    range checks, every `PTQ1_0` weight satisfies `|W| ≤ 128`, and the mod-`p61` identity
    `Y_c + Q5 * Z_wrap ≡ B_c · W (mod p61)` holds entrywise, then EVERY output entry
    `Y_c[p, m, n]` equals the exact `mod Q5` matrix product! -/
theorem batch_matrix_lift_sound
    {P M K N : Nat} (hKLe : K ≤ 2 ^ maxVk)
    (Bc : Fin P → Fin M → Vector UInt64 K)
    (W : Fin P → Fin N → Vector Int K)
    (Yc Zwrap : Fin P → Fin M → Fin N → UInt64)
    (hBIn : ∀ p m (k : Fin K), inSignedBound H5 (Bc p m)[k] = true)
    (hWIn : ∀ p n (k : Fin K), ((W p n)[k]).natAbs ≤ 128)
    (hYIn : ∀ p m n, inUnsignedBound (Q5 - 1) (Yc p m n) = true)
    (hZIn : ∀ p m n, inSignedBound zMax (Zwrap p m n) = true)
    (hCong : ∀ p m n,
      (((Yc p m n).toNat : Int) + (Q5 : Int) * ((Zwrap p m n).toNat : Int)) % (p61 : Int) =
      (intDot ((Bc p m).toList.map decodeCenteredFp61) (W p n).toList) % (p61 : Int)) :
    ∀ p m n,
      ((Yc p m n).toNat : Int) =
        (intDot ((Bc p m).toList.map decodeCenteredFp61) (W p n).toList) % (Q5 : Int) ∧
      decodeCenteredFp61 (Zwrap p m n) =
        (intDot ((Bc p m).toList.map decodeCenteredFp61) (W p n).toList) / (Q5 : Int) := by
  intro p m n
  have hBLen : (Bc p m).toList.length ≤ 2 ^ maxVk := by simp [hKLe]
  have hBList : ∀ b ∈ (Bc p m).toList, inSignedBound H5 b = true := by
    intro b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    simp only [Vector.length_toList] at hi
    simpa using hBIn p m ⟨i, hi⟩
  have hWList : ∀ w ∈ (W p n).toList, w.natAbs ≤ 128 := by
    intro w hw
    rcases List.getElem_of_mem hw with ⟨i, hi, rfl⟩
    simp only [Vector.length_toList] at hi
    simpa using hWIn p n ⟨i, hi⟩
  have hCell := wire_words_lift_to_exact_dot_mod_q5
    (Bc p m).toList (W p n).toList (Yc p m n) (Zwrap p m n)
    hBLen hBList hWList (hYIn p m n) (hZIn p m n) (hCong p m n)
  exact ⟨hCell.2.2.1, hCell.2.2.2⟩

/-! ## 5. Write-Once Signer Init Security & Chained `IO_VERIFIED` Gate (`processor.rs`) -/

/-- Four-byte account magic discriminator inside `dreggference-batch-sumcheck`. -/
inductive AccountMagic where
  | uninit  -- `[0, 0, 0, 0]`
  | pbuf    -- `b"PBUF"`
  | zclb    -- `b"ZCLB"`
  | bpsc    -- `b"BPS2"`
  deriving DecidableEq, Repr

/-- The four bytes checked by the standalone session discriminator. -/
def AccountMagic.bytes : AccountMagic → List UInt8
  | .uninit => [0, 0, 0, 0]
  | .pbuf => "PBUF".toUTF8.toList
  | .zclb => "ZCLB".toUTF8.toList
  | .bpsc => [66, 80, 83, 50]

example : AccountMagic.bpsc.bytes = [66, 80, 83, 50] := by decide

/-- Exact security-relevant state of a `dreggference-batch-sumcheck` program-owned account. -/
structure BatchProgAccount where
  magic : AccountMagic
  authority : Digest32
  verified : UInt8
  ioVerified : UInt8
  rangeVersion : UInt8
  qMod : UInt64
  vK : UInt8
  totalLen : Nat
  lamports : Nat
  deriving DecidableEq

/-- Hardened instructions modeled directly from `dreggference-batch-sumcheck/src/processor.rs`. -/
inductive BatchIx where
  | initBuffer (accIsSigner : Bool) (auth : Digest32) (totalLen : Nat)
  | initOlabStandalone (accIsSigner : Bool) (auth : Digest32)
  | verifySumcheck (accIsSigner : Bool) (auth : Digest32) (stmt : BatchSumcheckStatement) (proofOk : Bool)
  | verifyIoMatrices (rangesAndRootsOk : Bool)
  | closeAccount (auth : Digest32) (targetSigner : Bool := false)
  deriving DecidableEq

/-- Exact hardened single-account transition matching Round-3 `processor.rs` + `sumcheck.rs`:
    - Every initializer (`initBuffer`, `initOlabStandalone`, `verifySumcheck`) requires
      `accIsSigner = true` AND `acc.magic = .uninit` (`state[0..4] == [0; 4]`)!
    - `initBuffer` rejects `totalLen = 0`;
    - `verifySumcheck` validates `validStatement stmt` (enforcing `q_mod = Q5` and `v_k ≤ 14`);
    - `verifyIoMatrices` sets `ioVerified = 1` AND `rangeVersion = 1` ONLY when `magic = .bpsc`,
      `verified = 1`, `qMod = Q5`, `vK ≤ 14`, and range+root+MLE checks pass;
    - `closeAccount` requires `magic ≠ .uninit` and `auth = acc.authority`. -/
def stepBatchAccount (acc : BatchProgAccount) (ix : BatchIx) : Option BatchProgAccount :=
  match ix with
  | .initBuffer accIsSigner auth totalLen =>
    if accIsSigner = true ∧ acc.magic = .uninit ∧ 0 < totalLen then
      some { acc with magic := .pbuf, authority := auth, totalLen := totalLen }
    else none
  | .initOlabStandalone accIsSigner auth =>
    if accIsSigner = true ∧ acc.magic = .uninit then
      some { acc with magic := .zclb, authority := auth }
    else none
  | .verifySumcheck accIsSigner auth stmt proofOk =>
    if accIsSigner = true ∧ acc.magic = .uninit ∧ validStatement stmt = true ∧ proofOk = true then
      some { acc with
        magic := .bpsc
        authority := auth
        verified := 1
        ioVerified := 0
        rangeVersion := 0
        qMod := stmt.qMod
        vK := stmt.vK }
    else none
  | .verifyIoMatrices rangesAndRootsOk =>
    if acc.magic = .bpsc ∧ acc.verified = 1 ∧ acc.qMod.toNat = Q5 ∧
       acc.vK.toNat ≤ maxVk ∧ rangesAndRootsOk = true then
      some { acc with ioVerified := 1, rangeVersion := 1 }
    else none
  | .closeAccount auth targetSigner =>
    if (acc.magic = .uninit ∧ targetSigner = true) ∨ (acc.magic ≠ .uninit ∧ auth = acc.authority) then
      some { acc with magic := .uninit, verified := 0, ioVerified := 0, rangeVersion := 0, lamports := 0 }
    else none

/-- Exact `IX_CHAIN_SUMCHECK_TO_OLAB` gate (`processor.rs:271-305`):
    requires `olabAcc` is signer + uninit AND `scAcc` has `magic = .bpsc`, `verified = 1`,
    `ioVerified = 1`, AND `rangeVersion = 1`! -/
def chainSumcheckToOlab (olabAcc scAcc : BatchProgAccount)
    (olabIsSigner : Bool) (auth : Digest32) : Option BatchProgAccount :=
  if olabIsSigner = true ∧ olabAcc.magic = .uninit ∧
     scAcc.magic = .bpsc ∧ scAcc.verified = 1 ∧
     scAcc.ioVerified = 1 ∧ scAcc.rangeVersion = 1 then
    some { olabAcc with magic := .zclb, authority := auth }
  else none

def runBatchAccountSeq : BatchProgAccount → List BatchIx → BatchProgAccount
  | acc, [] => acc
  | acc, ix :: rest =>
    match stepBatchAccount acc ix with
    | none => runBatchAccountSeq acc rest
    | some acc' => runBatchAccountSeq acc' rest

/-- Predicate that a trace contains NO action signed by `victim` (adversarial attacker trace). -/
def AttackerOnlyTrace (victim : Digest32) (ixs : List BatchIx) : Prop :=
  ∀ ix ∈ ixs, match ix with
    | .initBuffer _ auth _ => auth ≠ victim
    | .initOlabStandalone _ auth => auth ≠ victim
    | .verifySumcheck _ auth _ _ => auth ≠ victim
    | .verifyIoMatrices _ => True
    | .closeAccount auth _ => auth ≠ victim

theorem unsigned_buffer_initialization_fails (acc : BatchProgAccount) (authority : Digest32) (len : Nat) :
    stepBatchAccount acc (.initBuffer false authority len) = none := by
  simp [stepBatchAccount]

/-- **Apex Theorem 5E-1 — Write-Once Init Prevents Account Hijack & Rent Theft
    (`write_once_init_prevents_account_hijack`)**:
    Once ANY program-owned account is initialized (`magic ≠ .uninit` — whether `PBUF`, `ZCLB`, or
    `BPS2`) with `authority = victim`, NO attacker-only sequence of instructions (even with
    `accIsSigner = true`!) can ever overwrite its `magic`, change its `authority`, or drain a
    single lamport of its rent! -/
theorem write_once_init_prevents_account_hijack
    (victim : Digest32) (acc0 : BatchProgAccount) (ixs : List BatchIx)
    (hInit : acc0.magic ≠ .uninit)
    (hAuth : acc0.authority = victim)
    (hAtt : AttackerOnlyTrace victim ixs) :
    let acc1 := runBatchAccountSeq acc0 ixs
    acc1.magic = acc0.magic ∧ acc1.authority = victim ∧ acc1.lamports = acc0.lamports := by
  induction ixs generalizing acc0 with
  | nil => exact ⟨rfl, hAuth, rfl⟩
  | cons ix rest ih =>
    have hIxAtt := hAtt ix (List.mem_cons_self ..)
    have hRestAtt : AttackerOnlyTrace victim rest := fun x hx => hAtt x (List.mem_cons_of_mem _ hx)
    dsimp only [runBatchAccountSeq]
    cases hSt : stepBatchAccount acc0 ix with
    | none => exact ih acc0 hInit hAuth hRestAtt
    | some nxt =>
      have hPres : nxt.magic = acc0.magic ∧ nxt.authority = victim ∧ nxt.lamports = acc0.lamports := by
        cases ix with
        | initBuffer s a len =>
          dsimp only [stepBatchAccount] at hSt
          split at hSt
          · rename_i hG; exact False.elim (hInit hG.2.1)
          · cases hSt
        | initOlabStandalone s a =>
          dsimp only [stepBatchAccount] at hSt
          split at hSt
          · rename_i hG; exact False.elim (hInit hG.2)
          · cases hSt
        | verifySumcheck s a st ok =>
          dsimp only [stepBatchAccount] at hSt
          split at hSt
          · rename_i hG; exact False.elim (hInit hG.2.1)
          · cases hSt
        | verifyIoMatrices ok =>
          dsimp only [stepBatchAccount] at hSt
          split at hSt
          · cases hSt; exact ⟨rfl, hAuth, rfl⟩
          · cases hSt
        | closeAccount a signed =>
          dsimp only [stepBatchAccount] at hSt
          split at hSt
          · rename_i hG
            exact False.elim (hG.elim (fun h => hInit h.1) (fun h => hIxAtt (h.2.trans hAuth)))
          · cases hSt
      have hNxtInit : nxt.magic ≠ .uninit := by rw [hPres.1]; exact hInit
      have hRes := ih nxt hNxtInit hPres.2.1 hRestAtt
      exact ⟨hRes.1.trans hPres.1, hRes.2.1, hRes.2.2.trans hPres.2.2⟩

/-- Reachable invariant on `BPS2` accounts created from zero-initialized Solana accounts:
    `ioVerified = 1` AND `rangeVersion = 1` hold ONLY when `qMod = Q5` and `vK ≤ 14` (`K ≤ 16384`),
    and a fresh `verifySumcheck` alone ALWAYS leaves `ioVerified = 0` and `rangeVersion = 0`. -/
def SafeBpscInvariant (acc : BatchProgAccount) : Prop :=
  (acc.magic = .bpsc → acc.qMod.toNat = Q5 ∧ 0 < acc.vK.toNat ∧ acc.vK.toNat ≤ maxVk) ∧
  (acc.ioVerified = 1 → acc.magic = .bpsc ∧ acc.verified = 1 ∧ acc.rangeVersion = 1)

theorem stepBatchAccount_preserves_safeBpsc (acc acc' : BatchProgAccount) (ix : BatchIx)
    (hInv : SafeBpscInvariant acc)
    (hStep : stepBatchAccount acc ix = some acc') :
    SafeBpscInvariant acc' := by
  cases ix with
  | initBuffer s a len =>
    dsimp only [stepBatchAccount] at hStep
    split at hStep
    · rename_i hG; cases hStep
      refine ⟨fun h => (by cases h), fun hIo => ?_⟩
      have hOld := hInv.2 hIo
      rw [hG.2.1] at hOld; cases hOld.1
    · cases hStep
  | initOlabStandalone s a =>
    dsimp only [stepBatchAccount] at hStep
    split at hStep
    · rename_i hG; cases hStep
      refine ⟨fun h => (by cases h), fun hIo => ?_⟩
      have hOld := hInv.2 hIo
      rw [hG.2] at hOld; cases hOld.1
    · cases hStep
  | verifySumcheck s a st ok =>
    dsimp only [stepBatchAccount] at hStep
    split at hStep
    · rename_i hG; cases hStep
      have hVal := hG.2.2.1
      unfold validStatement at hVal
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hVal
      refine ⟨fun _ => ⟨hVal.1.1.1.1.1.1.1.1.1, hVal.1.1.1.1.2, hVal.1.1.1.2⟩, fun h => (by cases h)⟩
    · cases hStep
  | verifyIoMatrices ok =>
    dsimp only [stepBatchAccount] at hStep
    split at hStep
    · rename_i hG; cases hStep
      exact ⟨fun _ => hInv.1 hG.1, fun _ => ⟨hG.1, hG.2.1, rfl⟩⟩
    · cases hStep
  | closeAccount a signed =>
    dsimp only [stepBatchAccount] at hStep
    split at hStep
    · cases hStep
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · cases hStep

/-- **Apex Theorem 5E-2 — Chaining Requires BOTH Sumcheck AND Range-Checked IO Verification
    (`chain_requires_verified_sumcheck_and_range_checked_io`)**:
    1. Immediately after `verifySumcheck` (without `verifyIoMatrices`), `chainSumcheckToOlab`
       ALWAYS returns `none` (`ioVerified = 0`, `rangeVersion = 0`);
    2. For ANY reachable `scAcc` starting from a fresh uninit account, if `chainSumcheckToOlab`
       succeeds, then `scAcc` has `verified = 1`, `ioVerified = 1`, `rangeVersion = 1`,
       `qMod = Q5`, and `1 ≤ vK ≤ 14` (`K ≤ 16,384`), discharging all preconditions of
       `batch_matrix_lift_sound`! -/
theorem chain_requires_verified_sumcheck_and_range_checked_io :
    (∀ (sc0 sc1 olab0 : BatchProgAccount) (s1 s2 : Bool) (a1 a2 : Digest32)
       (stmt : BatchSumcheckStatement) (ok : Bool),
      stepBatchAccount sc0 (.verifySumcheck s1 a1 stmt ok) = some sc1 →
      chainSumcheckToOlab olab0 sc1 s2 a2 = none) ∧
    (∀ (sc0 olab0 olab1 : BatchProgAccount) (ixs : List BatchIx) (s : Bool) (auth : Digest32),
      sc0.magic = .uninit → sc0.ioVerified = 0 →
      let sc1 := runBatchAccountSeq sc0 ixs
      chainSumcheckToOlab olab0 sc1 s auth = some olab1 →
      sc1.magic = .bpsc ∧ sc1.verified = 1 ∧ sc1.ioVerified = 1 ∧
      sc1.rangeVersion = 1 ∧ sc1.qMod.toNat = Q5 ∧ 0 < sc1.vK.toNat ∧ sc1.vK.toNat ≤ maxVk) := by
  constructor
  · intro sc0 sc1 olab0 s1 s2 a1 a2 stmt ok hVer
    dsimp only [stepBatchAccount] at hVer
    split at hVer
    · cases hVer; unfold chainSumcheckToOlab; simp
    · cases hVer
  · intro sc0 olab0 olab1 ixs s auth hUninit hIo0
    intro sc1 hChain
    have hInv0 : SafeBpscInvariant sc0 :=
      ⟨fun h => (by rw [hUninit] at h; cases h), fun h => (by rw [hIo0] at h; cases h)⟩
    have hRunInv : ∀ (xs : List BatchIx) (cur : BatchProgAccount),
        SafeBpscInvariant cur → SafeBpscInvariant (runBatchAccountSeq cur xs) := by
      intro xs
      induction xs with
      | nil => intro cur hI; exact hI
      | cons x rest ih =>
        intro cur hI
        dsimp only [runBatchAccountSeq]
        cases hSt : stepBatchAccount cur x with
        | none => exact ih cur hI
        | some nxt => exact ih nxt (stepBatchAccount_preserves_safeBpsc cur nxt x hI hSt)
    have hInv1 := hRunInv ixs sc0 hInv0
    unfold chainSumcheckToOlab at hChain
    split at hChain
    · rename_i hG
      rcases hG with ⟨_, _, hMag, hVer, hIo, hRv⟩
      have hBpscProps := hInv1.1 hMag
      exact ⟨hMag, hVer, hIo, hRv, hBpscProps.1, hBpscProps.2.1, hBpscProps.2.2⟩
    · cases hChain

/-- Unhardened `handle_verify_sumcheck` (pre-fix bug: omits `state[..4] == [0; 4]` and `sc_acc.is_signer()`). -/
def buggyVerifySumcheckOverwrite (acc : BatchProgAccount) (attacker : Digest32) : BatchProgAccount :=
  { acc with magic := .bpsc, authority := attacker, verified := 1, ioVerified := 0 }

/-- **Apex Falsifier 5E-3 — Pre-Fix `verify_sumcheck` Hijacks Victim's `4.216 SOL` `ZCLB` Account
    (`unprotected_verify_sumcheck_hijacks_victim_rent`)**:
    Omitting the write-once `state[..4] == [0; 4]` check lets an attacker overwrite a victim's
    `ZCLB` account (`authority = victim`, `4,216,000,000` lamports) to `BPS2` (`authority = attacker`)
    and drain 100% of its rent via `closeAccount` in 2 steps, whereas `stepBatchAccount` rejects it! -/
theorem unprotected_verify_sumcheck_hijacks_victim_rent :
    let victim   : Digest32 := Vector.replicate 32 1
    let attacker : Digest32 := Vector.replicate 32 2
    let zclbAcc  : BatchProgAccount := ⟨.zclb, victim, 0, 0, 0, 0, 0, 0, 4216000000⟩
    let hijacked := buggyVerifySumcheckOverwrite zclbAcc attacker
    ∃ drained : BatchProgAccount,
      stepBatchAccount hijacked (.closeAccount attacker) = some drained ∧
      drained.lamports = 0 ∧
      (∀ stmt ok s, stepBatchAccount zclbAcc (.verifySumcheck s attacker stmt ok) = none) ∧
      stepBatchAccount zclbAcc (.closeAccount attacker) = none := by
  let victim   : Digest32 := Vector.replicate 32 1
  let attacker : Digest32 := Vector.replicate 32 2
  let zclbAcc  : BatchProgAccount := ⟨.zclb, victim, 0, 0, 0, 0, 0, 0, 4216000000⟩
  refine ⟨⟨.uninit, attacker, 0, 0, 0, 0, 0, 0, 0⟩, by decide, rfl, ?_, by decide⟩
  intro stmt ok s
  unfold stepBatchAccount
  simp

/-! ## 5F. Unified `SETTLE_FROM_BATCH_SUMCHECK` Cross-Program Binding (`dreggference-program`) -/

/-- Minimal on-chain view of a `ZCLB` static-weight opening account (`zero_copy_olab.rs`). -/
structure ZclbOpeningView where
  owner : Digest32
  magicIsZclb : Bool
  mode : UInt8
  phase : UInt8
  verified : UInt8
  transcriptVersion : UInt8
  vW : UInt8
  stmtDigest : Digest32
  wEval : List UInt8
  rPt : List UInt8
  deriving DecidableEq

/-- Minimal on-chain view of a `BPS2` session account consumed by `dreggference-program`. -/
structure Bps2SessionView where
  owner : Digest32
  magicIsBps2 : Bool
  verified : UInt8
  ioVerified : UInt8
  rangeVersion : UInt8
  qMod : UInt64
  vP : UInt8
  vM : UInt8
  vK : UInt8
  vN : UInt8
  weightRoot : Digest32
  batchBRoot : Digest32
  batchYRoot : Digest32
  wEval : List UInt8
  rPt : List UInt8
  deriving DecidableEq

/-- Exact cross-program guard in `dreggference-program::handle_settle_from_batch_sumcheck`. -/
def settleFromBatchSumcheckGuard
    (pinnedVerifier : Digest32)
    (modelRoot promptRoot responseRoot : Digest32)
    (dimM dimK dimN : Nat)
    (bpsc : Bps2SessionView)
    (zclb : ZclbOpeningView) : Bool :=
  let vW := bpsc.vP.toNat + bpsc.vK.toNat + bpsc.vN.toNat
  bpsc.owner == pinnedVerifier &&
  zclb.owner == pinnedVerifier &&
  bpsc.magicIsBps2 &&
  bpsc.verified == 1 &&
  bpsc.ioVerified == 1 &&
  bpsc.rangeVersion == 1 &&
  bpsc.qMod.toNat == Q5 &&
  0 < vW && vW ≤ maxSumcheckVars &&
  2 ^ bpsc.vM.toNat == dimM &&
  2 ^ bpsc.vK.toNat == dimK &&
  2 ^ bpsc.vN.toNat == dimN &&
  bpsc.weightRoot == modelRoot &&
  bpsc.batchBRoot == promptRoot &&
  bpsc.batchYRoot == responseRoot &&
  zclb.magicIsZclb &&
  zclb.mode == 1 &&
  zclb.phase == 10 &&
  zclb.verified == 1 &&
  zclb.transcriptVersion == 2 &&
  zclb.vW.toNat == vW &&
  zclb.stmtDigest == bpsc.weightRoot &&
  zclb.wEval == bpsc.wEval &&
  zclb.rPt == bpsc.rPt

/-- **Apex Theorem 5F-1 — Cross-Program `SETTLE_FROM_BATCH_SUMCHECK` Binding Soundness
    (`settleFromBatchSumcheck_binds_model_prompt_response`)**:
    Whenever `settleFromBatchSumcheckGuard` accepts:
    1. Both `BPS2` and `ZCLB` are owned by `pinnedVerifier` (`cfg.batch_sumcheck_program_id`);
    2. `BPS2` has range-checked `Q5` IO verification (`verified = 1`, `ioVerified = 1`, `rangeVersion = 1`);
    3. `ZCLB` has completed static-weight opening verification (`mode = 1`, `phase = 10`, `verified = 1`,
       `transcriptVersion = 2`);
    4. `(modelRoot, promptRoot, responseRoot)` and `(wEval, rPt)` are pinned identically across
       `ModelRecord`, `PromptJob`, `BPS2`, and `ZCLB`! -/
theorem settleFromBatchSumcheck_binds_model_prompt_response
    (pinnedVerifier modelRoot promptRoot responseRoot : Digest32)
    (dimM dimK dimN : Nat)
    (bpsc : Bps2SessionView)
    (zclb : ZclbOpeningView)
    (hOk : settleFromBatchSumcheckGuard pinnedVerifier modelRoot promptRoot responseRoot
             dimM dimK dimN bpsc zclb = true) :
    bpsc.owner = pinnedVerifier ∧
    zclb.owner = pinnedVerifier ∧
    bpsc.verified = 1 ∧
    bpsc.ioVerified = 1 ∧
    bpsc.rangeVersion = 1 ∧
    bpsc.qMod.toNat = Q5 ∧
    2 ^ bpsc.vM.toNat = dimM ∧
    2 ^ bpsc.vK.toNat = dimK ∧
    2 ^ bpsc.vN.toNat = dimN ∧
    bpsc.weightRoot = modelRoot ∧
    zclb.stmtDigest = modelRoot ∧
    bpsc.batchBRoot = promptRoot ∧
    bpsc.batchYRoot = responseRoot ∧
    zclb.mode = 1 ∧
    zclb.phase = 10 ∧
    zclb.verified = 1 ∧
    zclb.transcriptVersion = 2 ∧
    zclb.wEval = bpsc.wEval ∧
    zclb.rPt = bpsc.rPt := by
  unfold settleFromBatchSumcheckGuard at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBo, hZo⟩, _⟩, hBv⟩, hBio⟩, hBrv⟩, hQ⟩, _⟩, _⟩, hDm⟩, hDk⟩, hDn⟩, hWr⟩, hBr⟩, hYr⟩, _⟩, hZm⟩, hZp⟩, hZv⟩, hZtv⟩, _⟩, hZs⟩, hWe⟩, hRp⟩
  exact ⟨hBo, hZo, hBv, hBio, hBrv, hQ, hDm, hDk, hDn, hWr, hZs.trans hWr, hBr, hYr,
         hZm, hZp, hZv, hZtv, hWe, hRp⟩

/-- **Apex Theorem 5F-2 — Spoofed Verifier or Mismatched Root Rejected
    (`settleFromBatchSumcheck_rejects_mismatch`)**. -/
theorem settleFromBatchSumcheck_rejects_mismatch
    (pinnedVerifier modelRoot promptRoot responseRoot : Digest32)
    (dimM dimK dimN : Nat)
    (bpsc : Bps2SessionView)
    (zclb : ZclbOpeningView)
    (hBad : bpsc.owner ≠ pinnedVerifier ∨ zclb.owner ≠ pinnedVerifier ∨
            bpsc.weightRoot ≠ modelRoot ∨ bpsc.batchBRoot ≠ promptRoot ∨
            bpsc.batchYRoot ≠ responseRoot ∨ zclb.stmtDigest ≠ bpsc.weightRoot ∨
            zclb.verified ≠ 1 ∨ bpsc.ioVerified ≠ 1 ∨ bpsc.rangeVersion ≠ 1) :
    settleFromBatchSumcheckGuard pinnedVerifier modelRoot promptRoot responseRoot
      dimM dimK dimN bpsc zclb = false := by
  cases h : settleFromBatchSumcheckGuard pinnedVerifier modelRoot promptRoot responseRoot
      dimM dimK dimN bpsc zclb with
  | false => rfl
  | true =>
    have hProps := settleFromBatchSumcheck_binds_model_prompt_response
      pinnedVerifier modelRoot promptRoot responseRoot dimM dimK dimN bpsc zclb h
    rcases hProps with ⟨hBo, hZo, _, hBio, hBrv, _, _, _, _, hWr, hZs, hBr, hYr, _, _, hZv, _, _, _⟩
    rcases hBad with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact absurd hBo h1
    · exact absurd hZo h2
    · exact absurd hWr h3
    · exact absurd hBr h4
    · exact absurd hYr h5
    · exact absurd (hZs.trans hWr.symm) h6
    · exact absurd hZv h7
    · exact absurd hBio h8
    · exact absurd hBrv h9

/-! ## 6. Compile-Time Pinned Axiom Audit (`#guard_msgs`, Zero `Lean.ofReduceBool`!) -/

/-- info: 'Dreggference.BatchSumcheckSound.settleFromBatchSumcheck_binds_model_prompt_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms settleFromBatchSumcheck_binds_model_prompt_response

/-- info: 'Dreggference.BatchSumcheckSound.settleFromBatchSumcheck_rejects_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms settleFromBatchSumcheck_rejects_mismatch

/-- info: 'Dreggference.BatchSumcheckSound.batch_sumcheck_constants_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms batch_sumcheck_constants_exact

/-- info: 'Dreggference.BatchSumcheckSound.batchSumcheckStatement_encoded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms batchSumcheckStatement_encoded_length

/-- info: 'Dreggference.BatchSumcheckSound.batchSumcheckStatement_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms batchSumcheckStatement_injective

/-- info: 'Dreggference.BatchSumcheckSound.centeredFp61_range_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms centeredFp61_range_exact

/-- info: 'Dreggference.BatchSumcheckSound.unbounded_zwrap_admits_prob1_forgery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unbounded_zwrap_admits_prob1_forgery

/-- info: 'Dreggference.BatchSumcheckSound.unpinned_qmod_allows_trivial_forgery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unpinned_qmod_allows_trivial_forgery

/-- info: 'Dreggference.BatchSumcheckSound.bounded_zwrap_uniquely_pins_mod_q5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bounded_zwrap_uniquely_pins_mod_q5

/-- info: 'Dreggference.BatchSumcheckSound.wire_words_lift_to_exact_dot_mod_q5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms wire_words_lift_to_exact_dot_mod_q5

/-- info: 'Dreggference.BatchSumcheckSound.honest_dot_admits_valid_wire_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms honest_dot_admits_valid_wire_lift

/-- info: 'Dreggference.BatchSumcheckSound.batch_matrix_lift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms batch_matrix_lift_sound

/-- info: 'Dreggference.BatchSumcheckSound.write_once_init_prevents_account_hijack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms write_once_init_prevents_account_hijack

/-- info: 'Dreggference.BatchSumcheckSound.chain_requires_verified_sumcheck_and_range_checked_io' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms chain_requires_verified_sumcheck_and_range_checked_io

/-- info: 'Dreggference.BatchSumcheckSound.unprotected_verify_sumcheck_hijacks_victim_rent' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms unprotected_verify_sumcheck_hijacks_victim_rent

end Dreggference.BatchSumcheckSound
