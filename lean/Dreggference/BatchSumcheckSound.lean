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

/-- Exact cross-program guard in `dreggference-program::handle_settle_from_batch_sumcheck`
    (succinct `WOPN` v3 with `transcriptVersion = 3`, separate `batch_sumcheck_weight_root`,
    and zero-padded power-of-2 dimensions e.g. real Bonsai `K = 5120 -> 8192 = 2^13`). -/
def isPaddedPow2 (dim pow2 : Nat) : Bool :=
  0 < dim && dim ≤ pow2 && pow2 < 2 * dim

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
  isPaddedPow2 dimM (2 ^ bpsc.vM.toNat) &&
  isPaddedPow2 dimK (2 ^ bpsc.vK.toNat) &&
  isPaddedPow2 dimN (2 ^ bpsc.vN.toNat) &&
  bpsc.weightRoot == modelRoot &&
  bpsc.batchBRoot == promptRoot &&
  bpsc.batchYRoot == responseRoot &&
  zclb.magicIsZclb &&
  zclb.mode == 1 &&
  zclb.phase == 10 &&
  zclb.verified == 1 &&
  zclb.transcriptVersion == 3 &&
  zclb.vW.toNat == vW &&
  zclb.stmtDigest == bpsc.weightRoot &&
  zclb.wEval == bpsc.wEval &&
  zclb.rPt == bpsc.rPt

/-- Real Bonsai `K = 5120` pads cleanly to `2 ^ 13 = 8192` in `isPaddedPow2`. -/
theorem bonsai_k5120_padded_to_8192 : isPaddedPow2 5120 (2 ^ 13) = true := by decide

/-- **Apex Theorem 5F-1 — Cross-Program `SETTLE_FROM_BATCH_SUMCHECK` Binding Soundness
    (`settleFromBatchSumcheck_binds_model_prompt_response`)**:
    Whenever `settleFromBatchSumcheckGuard` accepts:
    1. Both `BPS2` and `ZCLB` are owned by `pinnedVerifier` (`cfg.batch_sumcheck_program_id`);
    2. `BPS2` has range-checked `Q5` IO verification (`verified = 1`, `ioVerified = 1`, `rangeVersion = 1`)
       over zero-padded power-of-2 dimensions (`dimM ≤ 2^vM`, `dimK ≤ 2^vK`, `dimN ≤ 2^vN`);
    3. `ZCLB` has completed succinct static-weight opening verification (`mode = 1`, `phase = 10`,
       `verified = 1`, `transcriptVersion = 3`, zero plaintext weights on-chain);
    4. `(modelRoot, promptRoot, responseRoot)` and `(wEval, rPt)` are pinned identically across
       `ModelRecord.batch_sumcheck_weight_root`, `PromptJob`, `BPS2`, and `ZCLB`! -/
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
    dimM ≤ 2 ^ bpsc.vM.toNat ∧
    dimK ≤ 2 ^ bpsc.vK.toNat ∧
    dimN ≤ 2 ^ bpsc.vN.toNat ∧
    bpsc.weightRoot = modelRoot ∧
    zclb.stmtDigest = modelRoot ∧
    bpsc.batchBRoot = promptRoot ∧
    bpsc.batchYRoot = responseRoot ∧
    zclb.mode = 1 ∧
    zclb.phase = 10 ∧
    zclb.verified = 1 ∧
    zclb.transcriptVersion = 3 ∧
    zclb.wEval = bpsc.wEval ∧
    zclb.rPt = bpsc.rPt := by
  unfold settleFromBatchSumcheckGuard isPaddedPow2 at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBo, hZo⟩, _⟩, hBv⟩, hBio⟩, hBrv⟩, hQ⟩, _⟩, _⟩, ⟨⟨_, hDm⟩, _⟩⟩, ⟨⟨_, hDk⟩, _⟩⟩, ⟨⟨_, hDn⟩, _⟩⟩, hWr⟩, hBr⟩, hYr⟩, _⟩, hZm⟩, hZp⟩, hZv⟩, hZtv⟩, _⟩, hZs⟩, hWe⟩, hRp⟩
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

/-! ## 6. Kernel-Proved `p61` Primality, `Fp61` Field, Polynomial Root Bound & Sumcheck Soundness -/

/-- Extended Euclidean algorithm on `Nat`: returns `(u, v) : Int × Int` with `a * u + b * v = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := extGcd (b % (a + 1)) (a + 1)
    (r.2 - (b / (a + 1) : Nat) * r.1, r.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

theorem extGcd_bezout :
    ∀ (a b : Nat),
      (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int)
  | 0, b => by simp [extGcd, Nat.gcd_zero_left]
  | a + 1, b => by
    have ih := extGcd_bezout (b % (a + 1)) (a + 1)
    rw [← Nat.gcd_succ] at ih
    unfold extGcd
    dsimp only []
    let x := (extGcd (b % (a + 1)) (a + 1)).1
    let y := (extGcd (b % (a + 1)) (a + 1)).2
    have hDivMod : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
    have hRem : ((b % (a + 1) : Nat) : Int) =
        (b : Int) - ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) := by
      have hCast := congrArg (fun n : Nat => (n : Int)) hDivMod
      simp only [Int.natCast_add, Int.natCast_mul] at hCast
      omega
    have hAlg : ∀ (A B Q X Y : Int), A * (Y - Q * X) + B * X = (B - A * Q) * X + A * Y := by
      intro A B Q X Y
      rw [Int.mul_sub, ← Int.mul_assoc, Int.sub_mul]
      omega
    have hStep := hAlg ((a + 1 : Nat) : Int) (b : Int) ((b / (a + 1) : Nat) : Int) x y
    rw [← hRem] at hStep
    exact hStep.trans ih
termination_by a _ => a
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- Euclid / Gauss coprime cancellation in `Nat` directly from `extGcd_bezout`. -/
theorem dvd_of_dvd_mul_left_of_gcd_one {m a b : Nat}
    (hGcd : Nat.gcd m a = 1) (hDvd : m ∣ a * b) : m ∣ b := by
  rcases hDvd with ⟨k, hk⟩
  have hBez := extGcd_bezout m a
  rw [hGcd] at hBez
  let u := (extGcd m a).1
  let v := (extGcd m a).2
  have hMulB : ((m : Int) * u + (a : Int) * v) * (b : Int) = (1 : Int) * (b : Int) :=
    congrArg (· * (b : Int)) hBez
  have hRhs : ((m : Int) * u + (a : Int) * v) * (b : Int) =
      (m : Int) * (u * (b : Int) + (k : Int) * v) := by
    have hab : (a : Int) * (b : Int) = (m : Int) * (k : Int) := by
      have hc := congrArg (fun n : Nat => (n : Int)) hk
      simpa [Int.natCast_mul] using hc
    rw [Int.add_mul, Int.mul_assoc, Int.mul_right_comm (a : Int) v (b : Int), hab,
      Int.mul_assoc, ← Int.mul_add]
  rw [hRhs, Int.one_mul] at hMulB
  have hAbs := congrArg Int.natAbs hMulB
  rw [Int.natAbs_mul] at hAbs
  have hmAbs : ((m : Int)).natAbs = m := Int.natAbs_natCast m
  have hbAbs : ((b : Int)).natAbs = b := Int.natAbs_natCast b
  rw [hmAbs, hbAbs] at hAbs
  exact ⟨(u * (b : Int) + (k : Int) * v).natAbs, hAbs.symm⟩

/-- Canonical modular inverse via `extGcd`. -/
def modInv (a m : Nat) : Nat :=
  ((extGcd a m).1 % (m : Int)).toNat

theorem modInv_cancel {a m : Nat} (hm : 1 < m) (hGcd : Nat.gcd a m = 1) :
    (a * modInv a m) % m = 1 := by
  have hBez := extGcd_bezout a m
  rw [hGcd] at hBez
  let u := (extGcd a m).1
  have hmPos : (0 : Int) < (m : Int) := by omega
  have hNonneg : 0 ≤ u % (m : Int) := Int.emod_nonneg u (by omega)
  have hCast : ((modInv a m : Nat) : Int) = u % (m : Int) := Int.toNat_of_nonneg hNonneg
  have hCong : ((a : Int) * (u % (m : Int))) % (m : Int) = (1 : Int) % (m : Int) := by
    have h1 := congrArg (· % (m : Int)) hBez
    rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod,
      Int.mul_emod (a : Int) u] at h1
    rw [Int.mul_emod, Int.emod_emod]
    exact h1
  have hOneMod : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hOneMod, ← hCast, ← Int.natCast_mul, ← Int.natCast_emod] at hCong
  exact Int.ofNat.inj hCong

/-- Pure-Lean primality predicate (`1 < p` and only trivial divisors). -/
def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_gcd_one_of_not_dvd {p a : Nat} (hp : IsPrimeNat p) (hNot : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hDvdP : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  have hDvdA : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
  rcases hp.2 _ hDvdP with h1 | hEqP
  · exact h1
  · rw [hEqP] at hDvdA; exact absurd hDvdA hNot

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_dvd_mul_left_of_gcd_one (prime_gcd_one_of_not_dvd hp ha) h)

/-- Every `n > 1` has a prime divisor (`exists_prime_factor`). -/
theorem exists_prime_factor : ∀ n : Nat, 1 < n → ∃ q : Nat, IsPrimeNat q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hProper : ∃ d : Nat, 1 < d ∧ d < n ∧ d ∣ n
    · rcases hProper with ⟨d, hd1, hdn, hdd⟩
      rcases ih d hdn hd1 with ⟨q, hqP, hqd⟩
      exact ⟨q, hqP, Nat.dvd_trans hqd hdd⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
      intro d hd
      have hdPos : 0 < d := by
        rcases hd with ⟨k, hk⟩
        by_cases h0 : d = 0
        · subst h0; simp at hk; omega
        · omega
      have hdLe : d ≤ n := Nat.le_of_dvd (by omega) hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hEq : d = n
        · exact Or.inr hEq
        · exact False.elim (hProper ⟨d, by omega, by omega, hd⟩)

/-! ### Self-Contained Fermat's Little Theorem & Pocklington Certificate for `p61` -/

inductive Distinct {α : Type} : List α → Prop where
  | nil : Distinct []
  | cons {x : α} {xs : List α} : x ∉ xs → Distinct xs → Distinct (x :: xs)

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem mem_split {α : Type} {a : α} :
    ∀ {ys : List α}, a ∈ ys → ∃ l₁ l₂ : List α, ys = l₁ ++ a :: l₂
  | [], h => by cases h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hTail
    · exact ⟨[], ys, rfl⟩
    · rcases mem_split hTail with ⟨l₁, l₂, rfl⟩
      exact ⟨y :: l₁, l₂, rfl⟩

private theorem listProd_append :
    ∀ (xs ys : List Nat), listProd (xs ++ ys) = listProd xs * listProd ys
  | [], ys => by simp [listProd]
  | x :: xs, ys => by
    simp only [List.cons_append, listProd, listProd_append xs ys, Nat.mul_assoc]

private theorem distinct_erase_mid {α : Type} :
    ∀ {l₁ : List α} {a : α} {l₂ : List α},
      Distinct (l₁ ++ a :: l₂) → a ∉ l₁ ++ l₂ ∧ Distinct (l₁ ++ l₂)
  | [], _, _, .cons hNot hD => ⟨hNot, hD⟩
  | _ :: l₁, _, _, .cons hNot hD => by
    have ih := distinct_erase_mid (l₁ := l₁) hD
    refine ⟨?_, .cons ?_ ih.2⟩
    · intro hMem
      rcases List.mem_cons.mp hMem with rfl | hRest
      · exact hNot (by simp)
      · exact ih.1 hRest
    · intro hMem
      apply hNot
      change _ ∈ l₁ ++ (_ :: _)
      change _ ∈ l₁ ++ _ at hMem
      rw [List.mem_append] at hMem ⊢
      rcases hMem with hL | hR
      · exact Or.inl hL
      · exact Or.inr (List.mem_cons_of_mem _ hR)

private theorem prod_eq_of_distinct_subset_len :
    ∀ (xs ys : List Nat),
      Distinct xs → Distinct ys →
      (∀ x ∈ xs, x ∈ ys) →
      xs.length = ys.length →
      listProd xs = listProd ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hL => absurd hL (by simp)
  | x :: xs, ys, .cons hxNot hDx, hDy, hSub, hLen => by
    rcases mem_split (hSub x (List.mem_cons_self ..)) with ⟨l₁, l₂, rfl⟩
    have hEr := distinct_erase_mid hDy
    have hSubRest : ∀ z ∈ xs, z ∈ l₁ ++ l₂ := by
      intro z hz
      have hIn := hSub z (List.mem_cons_of_mem _ hz)
      have hzNe : z ≠ x := fun hEq => hxNot (hEq ▸ hz)
      simp only [List.mem_append, List.mem_cons] at hIn ⊢
      rcases hIn with hL | rfl | hR
      · exact Or.inl hL
      · exact absurd rfl hzNe
      · exact Or.inr hR
    have hLenRest : xs.length = (l₁ ++ l₂).length := by
      simp [List.length_append] at hLen ⊢
      omega
    have ih := prod_eq_of_distinct_subset_len xs (l₁ ++ l₂) hDx hEr.2 hSubRest hLenRest
    dsimp only [listProd]
    rw [ih, listProd_append, listProd_append]
    dsimp only [listProd]
    ac_rfl

def posRange : Nat → List Nat
  | 0 => []
  | k + 1 => (k + 1) :: posRange k

private theorem posRange_length (k : Nat) : (posRange k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [posRange, ih]

private theorem mem_posRange {k x : Nat} : x ∈ posRange k ↔ 1 ≤ x ∧ x ≤ k := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · intro _; omega
  | succ k ih =>
    simp only [posRange, List.mem_cons, ih]
    omega

private theorem distinct_posRange : ∀ k : Nat, Distinct (posRange k)
  | 0 => .nil
  | k + 1 => .cons (by rw [mem_posRange]; omega) (distinct_posRange k)

private theorem listProd_map_mul_mod (q x : Nat) :
    ∀ xs : List Nat,
      (listProd (xs.map (fun a => (a * x) % q))) % q =
      ((x ^ xs.length) * listProd xs) % q
  | [] => by simp [listProd]
  | a :: xs => by
    simp only [List.map_cons, listProd, List.length_cons, Nat.pow_succ']
    have ih := listProd_map_mul_mod q x xs
    rw [Nat.mul_mod, ih, ← Nat.mul_mod,
        Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
    have hRearr : a * x * (x ^ xs.length * listProd xs) =
        x * x ^ xs.length * (a * listProd xs) := by
      ac_rfl
    rw [hRearr]

/-- Fermat's Little Theorem for any prime `q`: if `¬ (q ∣ x)`, then `x ^ (q - 1) % q = 1`. -/
theorem fermat_little {q x : Nat} (hq : IsPrimeNat q) (hNotDvd : ¬ (q ∣ x)) :
    (x ^ (q - 1)) % q = 1 := by
  have hqGt1 := hq.1
  let base := posRange (q - 1)
  let mapped := base.map (fun a => (a * x) % q)
  have hGcdXQ : Nat.gcd x q = 1 := by
    rw [Nat.gcd_comm]; exact prime_gcd_one_of_not_dvd hq hNotDvd
  have hSub : ∀ y ∈ mapped, y ∈ base := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, haMem, rfl⟩
    rw [mem_posRange] at haMem ⊢
    have hLt : (a * x) % q < q := Nat.mod_lt _ (by omega)
    have hNeZero : (a * x) % q ≠ 0 := by
      intro hZ
      have hDvd := Nat.dvd_of_mod_eq_zero hZ
      rcases prime_dvd_mul hq hDvd with hDa | hDx
      · have := Nat.le_of_dvd (by omega) hDa; omega
      · exact hNotDvd hDx
    omega
  have hDistMapped : Distinct mapped := by
    have hAux : ∀ xs : List Nat, Distinct xs → (∀ a ∈ xs, 1 ≤ a ∧ a ≤ q - 1) →
        Distinct (xs.map (fun a => (a * x) % q)) := by
      intro xs hD hBnd
      induction hD with
      | nil => exact .nil
      | @cons a rest haNot hDRest ih =>
        refine .cons ?_ (ih (fun z hz => hBnd z (List.mem_cons_of_mem _ hz)))
        intro hIn
        rcases List.mem_map.mp hIn with ⟨b, hbMem, hModEq⟩
        have haB := hBnd a (List.mem_cons_self ..)
        have hbB := hBnd b (List.mem_cons_of_mem _ hbMem)
        let inv := modInv x q
        have hInv : (x * inv) % q = 1 := modInv_cancel hqGt1 hGcdXQ
        have hCancelA : ((a * x) % q * inv) % q = a := by
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
            Nat.mul_assoc, Nat.mul_mod, hInv, Nat.mul_one, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
          exact Nat.mod_eq_of_lt (by omega)
        have hCancelB : ((b * x) % q * inv) % q = b := by
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
            Nat.mul_assoc, Nat.mul_mod, hInv, Nat.mul_one, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
          exact Nat.mod_eq_of_lt (by omega)
        have hAB : a = b := by
          rw [← hCancelA, ← hCancelB, hModEq]
        exact haNot (hAB ▸ hbMem)
    exact hAux base (distinct_posRange (q - 1)) (fun a ha => (mem_posRange.mp ha))
  have hProdEq : listProd mapped = listProd base :=
    prod_eq_of_distinct_subset_len mapped base hDistMapped (distinct_posRange (q - 1))
      hSub (by simp [mapped])
  have hModEq : ((x ^ (q - 1)) * listProd base) % q = (listProd base) % q := by
    have h1 := listProd_map_mul_mod q x base
    rw [posRange_length] at h1
    rw [← h1, hProdEq]
  have hFactNotDvd : ¬ (q ∣ listProd base) := by
    have hAux : ∀ k : Nat, k < q → ¬ (q ∣ listProd (posRange k)) := by
      intro k hk
      induction k with
      | zero => simp [posRange, listProd]; omega
      | succ k ih =>
        dsimp only [posRange, listProd]
        intro hDvd
        rcases prime_dvd_mul hq hDvd with hHead | hTail
        · have := Nat.le_of_dvd (by omega) hHead; omega
        · exact ih (by omega) hTail
    exact hAux (q - 1) (by omega)
  have hFactGcd : Nat.gcd (listProd base) q = 1 := by
    rw [Nat.gcd_comm]; exact prime_gcd_one_of_not_dvd hq hFactNotDvd
  let fInv := modInv (listProd base) q
  have hfInv : (listProd base * fInv) % q = 1 := modInv_cancel hqGt1 hFactGcd
  have hMulR : ((x ^ (q - 1) * listProd base) % q * fInv) % q =
      ((listProd base) % q * fInv) % q :=
    congrArg (fun v => (v * fInv) % q) hModEq
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
      Nat.mul_assoc (x ^ (q - 1)), Nat.mul_mod (x ^ (q - 1)), hfInv, Nat.mul_one,
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hMulR
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod, hfInv] at hMulR
  exact hMulR

private theorem pow_mod_one {q x : Nat} (hq : 1 < q) (hx : x % q = 1) :
    ∀ k : Nat, (x ^ k) % q = 1
  | 0 => Nat.mod_eq_of_lt hq
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_one hq hx k, hx, Nat.one_mul, Nat.mod_eq_of_lt hq]

/-- Bézout order lemma in pure `Nat` (`(x ^ a) % q = 1 ∧ (x ^ b) % q = 1 → (x ^ gcd a b) % q = 1`). -/
private theorem pow_gcd_mod_eq_one {q x a b : Nat} (hq : 1 < q)
    (ha : (x ^ a) % q = 1) (hb : (x ^ b) % q = 1) :
    (x ^ Nat.gcd a b) % q = 1 := by
  have hBez := extGcd_bezout a b
  let g := Nat.gcd a b
  let u := (extGcd a b).1
  let v := (extGcd a b).2
  let uP := u.toNat
  let uM := (-u).toNat
  let vP := v.toNat
  let vM := (-v).toNat
  have huSplit : u = (uP : Int) - (uM : Int) := by omega
  have hvSplit : v = (vP : Int) - (vM : Int) := by omega
  have hNatEq : a * uP + b * vP = a * uM + b * vM + g := by
    have hInt : (a : Int) * ((uP : Int) - (uM : Int)) + (b : Int) * ((vP : Int) - (vM : Int)) = (g : Int) := by
      change (a : Int) * u + (b : Int) * v = (g : Int) at hBez
      rwa [← huSplit, ← hvSplit]
    rw [Int.mul_sub, Int.mul_sub] at hInt
    have hCast : (((a * uP + b * vP : Nat) : Int)) = (((a * uM + b * vM + g : Nat) : Int)) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    exact Int.ofNat.inj hCast
  have hLhs : (x ^ (a * uP + b * vP)) % q = 1 := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul, Nat.mul_mod,
      pow_mod_one hq ha uP, pow_mod_one hq hb vP]
    simp [Nat.mod_eq_of_lt hq]
  rw [hNatEq, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul,
    Nat.mul_mod, Nat.mul_mod ((x ^ a) ^ uM),
    pow_mod_one hq ha uM, pow_mod_one hq hb vM, Nat.one_mul,
    Nat.mod_eq_of_lt hq, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hLhs
  exact hLhs

private theorem dvd_pow2_dichotomy :
    ∀ (k d : Nat), d ∣ 2 ^ (k + 1) → d = 2 ^ (k + 1) ∨ d ∣ 2 ^ k
  | 0, d, h => by
    have hLe : d ≤ 2 := Nat.le_of_dvd (by decide) h
    have hdPos : 0 < d := by
      rcases h with ⟨c, hc⟩
      by_cases h0 : d = 0
      · subst h0; simp at hc
      · omega
    by_cases hd2 : d = 2
    · exact Or.inl hd2
    · have hd1 : d = 1 := by omega
      exact Or.inr (hd1 ▸ Nat.one_dvd _)
  | k + 1, d, h => by
    by_cases hEven : 2 ∣ d
    · rcases hEven with ⟨d', rfl⟩
      rcases h with ⟨c, hc⟩
      have hPow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ']
      rw [hPow, Nat.mul_assoc] at hc
      have hTwoPos : (0 : Nat) < 2 := by decide
      have hSub : d' ∣ 2 ^ (k + 1) := ⟨c, Nat.eq_of_mul_eq_mul_left hTwoPos hc⟩
      rcases dvd_pow2_dichotomy k d' hSub with hEq | hDvd
      · left; rw [hEq, hPow]
      · right
        rcases hDvd with ⟨t, ht⟩
        exact ⟨t, by rw [Nat.pow_succ', ht, Nat.mul_assoc]⟩
    · have hPrime2 : IsPrimeNat 2 := ⟨by decide, fun u hu => by
        have hLe := Nat.le_of_dvd (by decide) hu
        have huPos : 0 < u := by
          rcases hu with ⟨c, hc⟩
          by_cases h0 : u = 0
          · subst h0; simp at hc
          · omega
        omega⟩
      have hGcd : Nat.gcd d 2 = 1 := by
        rw [Nat.gcd_comm]
        exact prime_gcd_one_of_not_dvd hPrime2 hEven
      have hPow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ']
      rw [hPow] at h
      exact Or.inr (dvd_of_dvd_mul_left_of_gcd_one hGcd h)

/-- Repeated modular squaring (`sqIter x m k = x ^ (2 ^ k) % m`), avoiding huge literal exponents! -/
def sqIter (x m : Nat) : Nat → Nat
  | 0 => x % m
  | k + 1 => (sqIter x m k * sqIter x m k) % m

theorem sqIter_mod_eq (x m : Nat) : ∀ k : Nat, sqIter (x % m) m k = sqIter x m k
  | 0 => Nat.mod_mod_of_dvd x (Nat.dvd_refl m)
  | k + 1 => by simp only [sqIter, sqIter_mod_eq x m k]

theorem sqIter_eq_pow_two_pow (x m : Nat) :
    ∀ k : Nat, sqIter x m k = (x ^ (2 ^ k)) % m
  | 0 => by simp [sqIter]
  | k + 1 => by
    dsimp only [sqIter]
    rw [sqIter_eq_pow_two_pow x m k]
    have hPow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ']; omega
    rw [hPow2, Nat.pow_add, ← Nat.mul_mod]

theorem sqIter_dvd_factor {x p q : Nat} (hqDvd : q ∣ p) :
    ∀ k : Nat, (sqIter x p k) % q = sqIter x q k
  | 0 => Nat.mod_mod_of_dvd x hqDvd
  | k + 1 => by
    simp only [sqIter]
    rw [Nat.mod_mod_of_dvd _ hqDvd, Nat.mul_mod, sqIter_dvd_factor hqDvd k]

/-- Symbolic Pocklington factor bound parameterized over `K : Nat` (so `2^K` is never unfolded!). -/
private theorem pocklington_factor_ge {K p x : Nat}
    (hpGt1 : 1 < p) (hpOdd : ¬ (2 ∣ p))
    (hSqP : sqIter x p K = p - 1) :
    ∀ m : Nat, 1 < m → m ∣ p → 2 ^ (K + 1) + 1 ≤ m := by
  intro m hm1 hmDvd
  rcases exists_prime_factor m hm1 with ⟨q, hqPrime, hqm⟩
  have hqP : q ∣ p := Nat.dvd_trans hqm hmDvd
  have hqGt1 := hqPrime.1
  have hqNe2 : q ≠ 2 := fun h2 => hpOdd (h2 ▸ hqP)
  have hSqModQ : sqIter x q K = q - 1 := by
    have hFromP : (sqIter x p K + 1) % q = 0 := by
      rw [hSqP]
      have hSubAdd : p - 1 + 1 = p := by omega
      rw [hSubAdd]
      rcases hqP with ⟨u, hu⟩
      rw [hu, Nat.mul_mod_right]
    rw [Nat.add_mod, sqIter_dvd_factor hqP K, Nat.mod_eq_of_lt hqGt1] at hFromP
    have hLtQ : sqIter x q K < q := by
      cases K <;> simp [sqIter, Nat.mod_lt _ (by omega : 0 < q)]
    by_cases hEq : sqIter x q K = q - 1
    · exact hEq
    · rw [Nat.mod_eq_of_lt (by omega : sqIter x q K + 1 < q)] at hFromP
      omega
  have hxHalfModQ : (x ^ (2 ^ K)) % q = q - 1 := by
    rw [← sqIter_eq_pow_two_pow, hSqModQ]
  have hxHalfNe1 : (x ^ (2 ^ K)) % q ≠ 1 := by
    rw [hxHalfModQ]; omega
  have hxFullQ : (x ^ (2 ^ (K + 1))) % q = 1 := by
    rw [← sqIter_eq_pow_two_pow]
    change (sqIter x q K * sqIter x q K) % q = 1
    rw [hSqModQ]
    have hqGe3 : 3 ≤ q := by omega
    have hQm1Sq : (q - 1) * (q - 1) = q * (q - 2) + 1 := by
      have h1 : (q - 1) * (q - 1) + (q - 1) = (q - 1) * q := by
        have := Nat.mul_add (q - 1) (q - 1) 1
        have hSub : q - 1 + 1 = q := by omega
        rw [hSub, Nat.mul_one] at this; exact this.symm
      have h2 : q * (q - 2) + q = q * (q - 1) := by
        have := Nat.mul_add q (q - 2) 1
        have hSub : q - 2 + 1 = q - 1 := by omega
        rw [hSub, Nat.mul_one] at this; exact this.symm
      rw [Nat.mul_comm (q - 1) q] at h1
      omega
    rw [hQm1Sq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), Nat.mod_eq_of_lt hqGt1]
  have hPosPow : 0 < 2 ^ (K + 1) := Nat.one_le_two_pow
  have hNotDvdX : ¬ (q ∣ x) := by
    intro hDx
    rcases hDx with ⟨c, hc⟩
    have hSplit : 2 ^ (K + 1) = 1 + (2 ^ (K + 1) - 1) := by omega
    rw [hSplit, Nat.pow_add, Nat.pow_one, hc, Nat.mul_assoc, Nat.mul_mod_right] at hxFullQ
    omega
  have hFermat : (x ^ (q - 1)) % q = 1 := fermat_little hqPrime hNotDvdX
  have hGcdPow : (x ^ Nat.gcd (q - 1) (2 ^ (K + 1))) % q = 1 :=
    pow_gcd_mod_eq_one hqGt1 hFermat hxFullQ
  have hGcdDvd : Nat.gcd (q - 1) (2 ^ (K + 1)) ∣ 2 ^ (K + 1) := Nat.gcd_dvd_right _ _
  have hGcdEq : Nat.gcd (q - 1) (2 ^ (K + 1)) = 2 ^ (K + 1) := by
    rcases dvd_pow2_dichotomy K _ hGcdDvd with hEq | hSubK
    · exact hEq
    · rcases hSubK with ⟨t, ht⟩
      have hOne : (x ^ (2 ^ K)) % q = 1 := by
        rw [ht, Nat.pow_mul]
        exact pow_mod_one hqGt1 hGcdPow t
      exact False.elim (hxHalfNe1 hOne)
  have hPowDvd : 2 ^ (K + 1) ∣ (q - 1) := by
    rw [← hGcdEq]; exact Nat.gcd_dvd_left _ _
  have hqGe : 2 ^ (K + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hPowDvd
  have hqmLe : q ≤ m := Nat.le_of_dvd (by omega) hqm
  omega

/-- **Apex Theorem 6A-1 — Kernel-Proved Pocklington Primality of `p61 = 2^61 - 2^54 + 1`
    (`p61_is_prime`)**:
    Proves `p61` is strictly prime in the pure Lean 4 kernel (zero `sorry`, zero `native_decide`):
    `sqIter (3^127 % p61) p61 53 = p61 - 1` (`53` squarings!) forces every prime factor `q ∣ p61`
    to have `3^127` of multiplicative order `2^54`, whence `2^54 ∣ (q - 1)` by Fermat's Little
    Theorem and `q^2 > 2^108 > p61`! -/
theorem p61_is_prime : IsPrimeNat p61 := by
  let x := 3 ^ 127
  have hSqWitness : sqIter (x % p61) p61 53 = p61 - 1 := by decide
  have hSqP61 : sqIter x p61 53 = p61 - 1 := by rwa [sqIter_mod_eq] at hSqWitness
  have hpOdd : ¬ (2 ∣ p61) := by decide
  have hTwo54 : 2 ^ (53 + 1) = (2 ^ 27) * (2 ^ 27) := by
    have hAdd : 53 + 1 = 27 + 27 := rfl
    rw [hAdd, Nat.pow_add]
  refine ⟨by decide, ?_⟩
  intro d hd
  have hdPos : 0 < d := by
    rcases hd with ⟨k, hk⟩
    by_cases h0 : d = 0
    · subst h0; simp at hk; exact absurd hk (by decide)
    · omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    rcases hd with ⟨k, hk⟩
    by_cases hk1 : k = 1
    · subst hk1; omega
    · have hkGt1 : 1 < k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hk; exact absurd hk (by decide)
        · omega
      have hdBig := pocklington_factor_ge (by decide) hpOdd hSqP61 d (by omega) ⟨k, hk⟩
      have hkBig := pocklington_factor_ge (by decide) hpOdd hSqP61 k hkGt1
        ⟨d, by rw [Nat.mul_comm]; exact hk⟩
      rw [hTwo54] at hdBig hkBig
      have hProdBig : ((2 ^ 27) * (2 ^ 27) + 1) * ((2 ^ 27) * (2 ^ 27) + 1) ≤ d * k :=
        Nat.mul_le_mul hdBig hkBig
      rw [← hk] at hProdBig
      have hImp : ¬ (((2 ^ 27) * (2 ^ 27) + 1) * ((2 ^ 27) * (2 ^ 27) + 1) ≤ p61) := by decide
      exact False.elim (hImp hProdBig)

/-! ### Prime Field `Fp` (`ZMod p61`) & Univariate Polynomial Root Bound -/

/-- Canonical prime-field element `x ∈ F_p61` (`val < p61`). -/
structure Fp where
  val : Nat
  isLt : val < p61
  deriving DecidableEq, Repr

namespace Fp

def ofNat (n : Nat) : Fp := ⟨n % p61, Nat.mod_lt n (by decide)⟩

def ofInt (z : Int) : Fp :=
  have hpPos : (0 : Int) < (p61 : Int) := by decide
  have hNonneg : 0 ≤ z % (p61 : Int) := Int.emod_nonneg z (by decide)
  have hLt : z % (p61 : Int) < (p61 : Int) := Int.emod_lt_of_pos z hpPos
  ⟨(z % (p61 : Int)).toNat, by omega⟩

def zero  : Fp := ⟨0, by decide⟩
def one   : Fp := ⟨1, by decide⟩
def two   : Fp := ⟨2, by decide⟩
def three : Fp := ⟨3, by decide⟩
def inv2  : Fp := ⟨(p61 + 1) / 2, by decide⟩
def inv6  : Fp := ofNat (modInv 6 p61)

def add (a b : Fp) : Fp := ⟨(a.val + b.val) % p61, Nat.mod_lt _ (by decide)⟩
def neg (a : Fp) : Fp := ⟨(p61 - a.val) % p61, Nat.mod_lt _ (by decide)⟩
def sub (a b : Fp) : Fp := add a (neg b)
def mul (a b : Fp) : Fp := ⟨(a.val * b.val) % p61, Nat.mod_lt _ (by decide)⟩

instance : Zero Fp := ⟨zero⟩
instance : One Fp := ⟨one⟩
instance : Add Fp := ⟨add⟩
instance : Neg Fp := ⟨neg⟩
instance : Sub Fp := ⟨sub⟩
instance : Mul Fp := ⟨mul⟩

theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

@[simp] theorem val_zero : (0 : Fp).val = 0 := rfl
@[simp] theorem val_one : (1 : Fp).val = 1 := rfl
@[simp] theorem val_add (a b : Fp) : (a + b).val = (a.val + b.val) % p61 := rfl
@[simp] theorem val_mul (a b : Fp) : (a * b).val = (a.val * b.val) % p61 := rfl
@[simp] theorem val_neg (a : Fp) : (-a).val = (p61 - a.val) % p61 := rfl

theorem val_ofInt_emod (z : Int) : ((ofInt z).val : Int) = z % (p61 : Int) := by
  unfold ofInt
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))

theorem ofInt_eq_iff {x y : Int} : ofInt x = ofInt y ↔ x % (p61 : Int) = y % (p61 : Int) := by
  constructor
  · intro h
    have hVal := congrArg (fun v : Fp => (v.val : Int)) h
    rwa [val_ofInt_emod, val_ofInt_emod] at hVal
  · intro hMod
    apply ext
    unfold ofInt
    simp [hMod]

theorem ofInt_val (a : Fp) : ofInt (a.val : Int) = a := by
  apply ext
  have hMod : (a.val : Int) % (p61 : Int) = (a.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega)
  have hCast := val_ofInt_emod (a.val : Int)
  rw [hMod] at hCast
  exact Int.ofNat.inj hCast

theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  apply ext
  have h1 := val_ofInt_emod (x + y)
  have h2 := val_ofInt_emod x
  have h3 := val_ofInt_emod y
  have hRhs : (((ofInt x + ofInt y).val : Nat) : Int) =
      ((ofInt x).val + (ofInt y).val) % (p61 : Int) := by
    simp [val_add]
  have hEq : (((ofInt (x + y)).val : Nat) : Int) = (((ofInt x + ofInt y).val : Nat) : Int) := by
    rw [h1, hRhs, h2, h3, ← Int.add_emod]
  exact Int.ofNat.inj hEq

theorem ofInt_neg (x : Int) : ofInt (-x) = -(ofInt x) := by
  apply ext
  have h1 := val_ofInt_emod (-x)
  have h2 := val_ofInt_emod x
  have hRhs : (((-(ofInt x)).val : Nat) : Int) =
      ((p61 - (ofInt x).val : Nat) : Int) % (p61 : Int) := by
    simp [val_neg]
  have hSubCast : ((p61 - (ofInt x).val : Nat) : Int) = (p61 : Int) - ((ofInt x).val : Int) := by
    have := (ofInt x).isLt; omega
  have hEq : (((ofInt (-x)).val : Nat) : Int) = (((-(ofInt x)).val : Nat) : Int) := by
    rw [h1, hRhs, hSubCast, h2]
    -- `(-x) % p61 = (p61 - x % p61) % p61`
    have hSum : ((p61 : Int) - x % (p61 : Int) - (-x)) % (p61 : Int) = 0 := by
      have hDiv := Int.mul_ediv_add_emod x (p61 : Int)
      have hR : (p61 : Int) - x % (p61 : Int) - (-x) = (p61 : Int) * (x / (p61 : Int) + 1) := by
        rw [Int.mul_add, Int.mul_one]; omega
      rw [hR, Int.mul_emod_right]
    have hLtA := Int.emod_lt_of_pos (-x) (by decide : (0 : Int) < (p61 : Int))
    have hGeA := Int.emod_nonneg (-x) (by decide : (p61 : Int) ≠ 0)
    have hLtB := Int.emod_lt_of_pos ((p61 : Int) - x % (p61 : Int)) (by decide : (0 : Int) < (p61 : Int))
    have hGeB := Int.emod_nonneg ((p61 : Int) - x % (p61 : Int)) (by decide : (p61 : Int) ≠ 0)
    have hModEq : ((p61 : Int) - x % (p61 : Int)) % (p61 : Int) = (-x) % (p61 : Int) := by
      -- `A - (-x)` is a multiple of `p61`, so `A % p61 = (-x) % p61`!
      have hId : (p61 : Int) - x % (p61 : Int) =
          ((p61 : Int) - x % (p61 : Int) - (-x)) + (-x) := by omega
      rw [hId, Int.add_emod, hSum, Int.zero_add, Int.emod_emod]
    exact hModEq.symm
  exact Int.ofNat.inj hEq

theorem ofInt_sub (x y : Int) : ofInt (x - y) = ofInt x - ofInt y := by
  have hSub : x - y = x + (-y) := by omega
  rw [hSub, ofInt_add, ofInt_neg]; rfl

theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by
  apply ext
  have h1 := val_ofInt_emod (x * y)
  have h2 := val_ofInt_emod x
  have h3 := val_ofInt_emod y
  have hRhs : (((ofInt x * ofInt y).val : Nat) : Int) =
      (((ofInt x).val : Int) * ((ofInt y).val : Int)) % (p61 : Int) := by
    simp [val_mul]
  have hEq : (((ofInt (x * y)).val : Nat) : Int) = (((ofInt x * ofInt y).val : Nat) : Int) := by
    rw [h1, hRhs, h2, h3, ← Int.mul_emod]
  exact Int.ofNat.inj hEq

theorem zero_ne_one : (0 : Fp) ≠ (1 : Fp) := by decide

theorem add_comm (a b : Fp) : a + b = b + a := by
  rw [← ofInt_val a, ← ofInt_val b, ← ofInt_add, ← ofInt_add]
  exact congrArg ofInt (by omega)

theorem add_assoc (a b c : Fp) : a + b + c = a + (b + c) := by
  rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c]
  simp only [← ofInt_add]
  exact congrArg ofInt (by omega)

theorem add_zero (a : Fp) : a + 0 = a :=
  ext (by simp [Nat.mod_eq_of_lt a.isLt])

theorem zero_add (a : Fp) : 0 + a = a :=
  ext (by simp [Nat.mod_eq_of_lt a.isLt])

theorem add_neg_cancel (a : Fp) : a + (-a) = 0 := by
  have hz : (0 : Fp) = ofInt 0 := rfl
  rw [← ofInt_val a, ← ofInt_neg, ← ofInt_add, hz]
  exact congrArg ofInt (by omega)

theorem sub_self (a : Fp) : a - a = 0 := add_neg_cancel a

theorem sub_eq_zero {a b : Fp} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have hz : (0 : Fp) = ofInt 0 := rfl
    rw [← ofInt_val a, ← ofInt_val b, ← ofInt_sub, hz, ofInt_eq_iff] at h
    have ha := a.isLt; have hb := b.isLt
    have hEqInt : (a.val : Int) = (b.val : Int) :=
      int_eq_of_emod_eq_of_abs_sub_lt (by simpa [Int.sub_emod] using
        (show ((a.val : Int) - (b.val : Int) + (b.val : Int)) % (p61 : Int) =
              (0 + (b.val : Int)) % (p61 : Int) by
          rw [Int.add_emod ((a.val : Int) - (b.val : Int)), h, ← Int.add_emod]))
        (by omega)
    exact ext (Int.ofNat.inj hEqInt)
  · rintro rfl; exact sub_self a

theorem mul_comm (a b : Fp) : a * b = b * a :=
  ext (by simp [Nat.mul_comm])

theorem mul_assoc (a b c : Fp) : a * b * c = a * (b * c) := by
  rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c]
  simp only [← ofInt_mul]
  exact congrArg ofInt (Int.mul_assoc ..)

theorem mul_one (a : Fp) : a * 1 = a :=
  ext (by simp [Nat.mod_eq_of_lt a.isLt])

theorem one_mul (a : Fp) : 1 * a = a :=
  ext (by simp [Nat.mod_eq_of_lt a.isLt])

theorem mul_zero (a : Fp) : a * 0 = 0 := ext (by simp)
theorem zero_mul (a : Fp) : 0 * a = 0 := ext (by simp)

theorem left_distrib (a b c : Fp) : a * (b + c) = a * b + a * c := by
  rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c]
  simp only [← ofInt_add, ← ofInt_mul]
  exact congrArg ofInt (Int.mul_add ..)

theorem right_distrib (a b c : Fp) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm a c, mul_comm b c]

theorem mul_neg (a b : Fp) : a * (-b) = -(a * b) := by
  rw [← ofInt_val a, ← ofInt_val b, ← ofInt_neg, ← ofInt_mul, ← ofInt_mul, ← ofInt_neg]
  exact congrArg ofInt (Int.mul_neg ..)

theorem mul_sub (a b c : Fp) : a * (b - c) = a * b - a * c := by
  rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c]
  simp only [← ofInt_sub, ← ofInt_mul]
  exact congrArg ofInt (Int.mul_sub ..)

theorem sub_mul (a b c : Fp) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

/-- **Integral-Domain Theorem for `Fp` (`mul_eq_zero`)**, derived directly from `p61_is_prime`! -/
theorem mul_eq_zero {a b : Fp} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hDvd : p61 ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (congrArg Fp.val h)
    rcases prime_dvd_mul p61_is_prime hDvd with ha | hb
    · left
      apply ext
      by_cases ha0 : a.val = 0
      · exact ha0
      · have := Nat.le_of_dvd (by omega) ha; have := a.isLt; omega
    · right
      apply ext
      by_cases hb0 : b.val = 0
      · exact hb0
      · have := Nat.le_of_dvd (by omega) hb; have := b.isLt; omega
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem inv2_spec : two * inv2 = 1 ∧ inv2 * two = 1 := by decide

theorem inv6_spec : (ofNat 6) * inv6 = 1 ∧ inv6 * (ofNat 6) = 1 := by
  have h1 : (6 * modInv 6 p61) % p61 = 1 :=
    modInv_cancel (by decide) (by decide)
  have hEq : (ofNat 6) * inv6 = 1 := by
    apply ext
    simp only [val_mul, ofNat, inv6, val_one]
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61),
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl p61), ← Nat.mul_mod]
    exact h1
  exact ⟨hEq, by rw [mul_comm]; exact hEq⟩

end Fp

/-! ### Univariate Polynomials over `Fp`, Synthetic Division & Root Bound `≤ d` -/

abbrev Poly := List Fp

namespace Poly

def eval : Poly → Fp → Fp
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def add : Poly → Poly → Poly
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: add ps qs

def neg (ps : Poly) : Poly := ps.map (fun c => -c)
def sub (ps qs : Poly) : Poly := add ps (neg qs)

theorem add_length (ps qs : Poly) : (add ps qs).length = max ps.length qs.length := by
  induction ps generalizing qs with
  | nil => simp [add]
  | cons p ps ih =>
    cases qs with
    | nil => simp [add]
    | cons q qs => simp [add, ih qs, Nat.succ_max_succ]

theorem sub_length (ps qs : Poly) : (sub ps qs).length = max ps.length qs.length := by
  simp [sub, neg, add_length]

theorem eval_add : ∀ (ps qs : Poly) (x : Fp), eval (add ps qs) x = eval ps x + eval qs x
  | [], qs, x => by simp [add, eval, Fp.zero_add]
  | p :: ps, [], x => by simp [add, eval, Fp.add_zero]
  | p :: ps, q :: qs, x => by
    simp only [add, eval, eval_add ps qs x, Fp.left_distrib]
    rw [← Fp.ofInt_val p, ← Fp.ofInt_val q,
        ← Fp.ofInt_val (x * eval ps x), ← Fp.ofInt_val (x * eval qs x)]
    simp only [← Fp.ofInt_add]
    exact congrArg Fp.ofInt (by omega)

theorem eval_neg : ∀ (ps : Poly) (x : Fp), eval (neg ps) x = -(eval ps x)
  | [], _ => by simp [neg, eval]; rfl
  | p :: ps, x => by
    dsimp only [neg, List.map_cons, eval]
    have ih : eval (neg ps) x = -(eval ps x) := eval_neg ps x
    change (-p) + x * eval (neg ps) x = -(p + x * eval ps x)
    rw [ih, Fp.mul_neg]
    rw [← Fp.ofInt_val p, ← Fp.ofInt_val (x * eval ps x)]
    simp only [← Fp.ofInt_neg, ← Fp.ofInt_add]
    exact congrArg Fp.ofInt (by omega)

theorem eval_sub (ps qs : Poly) (x : Fp) : eval (sub ps qs) x = eval ps x - eval qs x := by
  unfold sub; rw [eval_add, eval_neg]; rfl

def NonzeroCoeffs (ps : Poly) : Prop := ∃ c ∈ ps, c ≠ 0

theorem eval_eq_zero_of_not_nonzero {ps : Poly} (hZero : ¬ NonzeroCoeffs ps) (x : Fp) :
    eval ps x = 0 := by
  induction ps with
  | nil => rfl
  | cons c cs ih =>
    have hc0 : c = 0 := by
      by_cases h : c = 0
      · exact h
      · exact False.elim (hZero ⟨c, List.mem_cons_self .., h⟩)
    have hRest : ¬ NonzeroCoeffs cs := fun ⟨z, hz, hNe⟩ =>
      hZero ⟨z, List.mem_cons_of_mem _ hz, hNe⟩
    simp [eval, hc0, ih hRest, Fp.mul_zero, Fp.add_zero]

/-- Exact synthetic difference quotient `(P(X) - P(r)) / (X - r)` in 3 lines! -/
def diffQuot (r : Fp) : Poly → Poly
  | [] => []
  | [_] => []
  | _ :: c1 :: rest => eval (c1 :: rest) r :: diffQuot r (c1 :: rest)

theorem diffQuot_length (r : Fp) : ∀ ps : Poly, (diffQuot r ps).length = ps.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c1 :: rest => by
    simp only [diffQuot, List.length_cons, diffQuot_length r (c1 :: rest)]
    simp

theorem eval_sub_eval_eq_mul_diffQuot (r : Fp) :
    ∀ (ps : Poly) (x : Fp), eval ps x - eval ps r = (x - r) * eval (diffQuot r ps) x
  | [], x => by simp [eval, diffQuot, Fp.sub_self, Fp.mul_zero]
  | [c0], x => by simp [eval, diffQuot, Fp.mul_zero, Fp.sub_self]
  | c0 :: c1 :: rest, x => by
    let tail := c1 :: rest
    have ih := eval_sub_eval_eq_mul_diffQuot r tail x
    change (c0 + x * eval tail x) - (c0 + r * eval tail r) =
      (x - r) * (eval tail r + x * eval (diffQuot r tail) x)
    have hCancelC0 : (c0 + x * eval tail x) - (c0 + r * eval tail r) =
        x * eval tail x - r * eval tail r := by
      rw [← Fp.ofInt_val c0, ← Fp.ofInt_val (x * eval tail x), ← Fp.ofInt_val (r * eval tail r)]
      simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
      exact congrArg Fp.ofInt (by omega)
    have hMulSwap : (x - r) * (x * eval (diffQuot r tail) x) =
        x * ((x - r) * eval (diffQuot r tail) x) := by
      rw [← Fp.mul_assoc (x - r) x _, Fp.mul_comm (x - r) x, Fp.mul_assoc]
    rw [hCancelC0, Fp.left_distrib, hMulSwap, ← ih, Fp.mul_sub, Fp.sub_mul]
    rw [← Fp.ofInt_val (x * eval tail x), ← Fp.ofInt_val (r * eval tail r),
        ← Fp.ofInt_val (x * eval tail r)]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
    exact congrArg Fp.ofInt (by omega)

theorem diffQuot_nonzero_of_tail_nonzero (r : Fp) :
    ∀ (tail : Poly), NonzeroCoeffs tail → ∀ c0 : Fp, NonzeroCoeffs (diffQuot r (c0 :: tail))
  | [], ⟨_, hMem, _⟩, _ => by cases hMem
  | c1 :: rest, hTailNz, c0 => by
    dsimp only [diffQuot]
    by_cases hRestNz : NonzeroCoeffs rest
    · rcases diffQuot_nonzero_of_tail_nonzero r rest hRestNz c1 with ⟨z, hzMem, hzNe⟩
      exact ⟨z, List.mem_cons_of_mem _ hzMem, hzNe⟩
    · have hRestZero := eval_eq_zero_of_not_nonzero hRestNz r
      have hc1Ne : c1 ≠ 0 := by
        rcases hTailNz with ⟨z, hzMem, hzNe⟩
        rcases List.mem_cons.mp hzMem with rfl | hInRest
        · exact hzNe
        · exact False.elim (hRestNz ⟨z, hInRest, hzNe⟩)
      refine ⟨eval (c1 :: rest) r, List.mem_cons_self .., ?_⟩
      simp [eval, hRestZero, Fp.mul_zero, Fp.add_zero]
      exact hc1Ne

end Poly

def countTrue {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x = true then 1 else 0) + countTrue p xs

theorem countTrue_le_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, countTrue p xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    dsimp only [countTrue, List.length_cons]
    have ih := countTrue_le_length p xs
    cases p x <;> simp <;> omega

theorem countTrue_eq_zero_of_forall_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false) → countTrue p xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [countTrue]
    rw [h x (List.mem_cons_self ..),
        countTrue_eq_zero_of_forall_false p xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- **Apex Theorem 6A-2 — Degree-`d` Polynomial Root Bound Over `Fp61` (`fp_poly_roots_le_deg`)**:
    Every nonzero polynomial `ps : Poly` of degree `≤ d` (`ps.length ≤ d + 1`) has AT MOST `d`
    roots in ANY duplicate-free pool `pool : List Fp`! -/
theorem fp_poly_roots_le_deg :
    ∀ (d : Nat) (ps : Poly) (pool : List Fp),
      Distinct pool →
      ps.length ≤ d + 1 →
      Poly.NonzeroCoeffs ps →
      countTrue (fun r => Poly.eval ps r == 0) pool ≤ d
  | 0, ps, pool, _, hLen, ⟨c, hcMem, hcNe⟩ => by
    cases ps with
    | nil => cases hcMem
    | cons c0 rest =>
      have hRestNil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hLen
      subst hRestNil
      have hc0Eq : c = c0 := by simpa using hcMem
      subst hc0Eq
      have hZero : countTrue (fun r => Poly.eval [c] r == 0) pool = 0 := by
        apply countTrue_eq_zero_of_forall_false
        intro r _
        simp [Poly.eval, Fp.mul_zero, Fp.add_zero, hcNe]
      omega
  | d + 1, ps, pool, hDist, hLen, hNz => by
    induction hDist with
    | nil => simp [countTrue]
    | @cons r rest hrNot hDRest ih =>
      dsimp only [countTrue]
      by_cases hRoot : Poly.eval ps r = 0
      · have hIte : (if (Poly.eval ps r == 0) = true then 1 else 0) = 1 := by simp [hRoot]
        rw [hIte]
        cases ps with
        | nil => rcases hNz with ⟨_, hM, _⟩; cases hM
        | cons c0 tail =>
          have hTailNz : Poly.NonzeroCoeffs tail := by
            by_cases hTNz : Poly.NonzeroCoeffs tail
            · exact hTNz
            · have hT0 := Poly.eval_eq_zero_of_not_nonzero hTNz r
              simp [Poly.eval, hT0, Fp.mul_zero, Fp.add_zero] at hRoot
              subst hRoot
              rcases hNz with ⟨z, hzMem, hzNe⟩
              rcases List.mem_cons.mp hzMem with rfl | hInT
              · exact absurd rfl hzNe
              · exact False.elim (hTNz ⟨z, hInT, hzNe⟩)
          have hqLen : (Poly.diffQuot r (c0 :: tail)).length ≤ d + 1 := by
            have := Poly.diffQuot_length r (c0 :: tail); simp at hLen this; omega
          have hqNz : Poly.NonzeroCoeffs (Poly.diffQuot r (c0 :: tail)) :=
            Poly.diffQuot_nonzero_of_tail_nonzero r tail hTailNz c0
          have hSubImp : countTrue (fun x => Poly.eval (c0 :: tail) x == 0) rest ≤
              countTrue (fun x => Poly.eval (Poly.diffQuot r (c0 :: tail)) x == 0) rest := by
            clear ih hDRest
            induction rest with
            | nil => exact Nat.le_refl 0
            | cons x xs ihXs =>
              have hxNeR : x ≠ r := fun hEq => hrNot (hEq ▸ List.mem_cons_self ..)
              have hRestNot : r ∉ xs := fun hIn => hrNot (List.mem_cons_of_mem _ hIn)
              have ihSub := ihXs hRestNot
              dsimp only [countTrue]
              by_cases hxRoot : Poly.eval (c0 :: tail) x = 0
              · have hFac := Poly.eval_sub_eval_eq_mul_diffQuot r (c0 :: tail) x
                rw [hxRoot, hRoot, Fp.sub_self] at hFac
                rcases Fp.mul_eq_zero.mp hFac.symm with hSub0 | hQ0
                · exact False.elim (hxNeR (Fp.sub_eq_zero.mp hSub0))
                · have i1 : (if (Poly.eval (c0 :: tail) x == 0) = true then 1 else 0) = 1 := by simp [hxRoot]
                  have i2 : (if (Poly.eval (Poly.diffQuot r (c0 :: tail)) x == 0) = true then 1 else 0) = 1 := by
                    simp [hQ0]
                  rw [i1, i2]; omega
              · have i1 : (if (Poly.eval (c0 :: tail) x == 0) = true then 1 else 0) = 0 := by simp [hxRoot]
                rw [i1]; omega
          have hQBound := fp_poly_roots_le_deg d (Poly.diffQuot r (c0 :: tail)) rest hDRest hqLen hqNz
          omega
      · have hIte : (if (Poly.eval ps r == 0) = true then 1 else 0) = 0 := by simp [hRoot]
        rw [hIte, Nat.zero_add]
        exact ih

/-! ### Exact `reduce_deg2` & `reduce_deg3` Interpolation (`sumcheck.rs:253-277`) -/

def reduceDeg2Poly (claim y0 y2 : Fp) : Poly :=
  let y1 := claim - y0
  let d1 := y1 - y0
  let d2 := (y2 - y1) - d1
  let c2 := d2 * Fp.inv2
  [y0, d1 - c2, c2]

def reduceDeg2 (claim y0 y2 r : Fp) : Fp :=
  let y1 := claim - y0
  let d1 := y1 - y0
  let d2 := (y2 - y1) - d1
  let halfD2 := d2 * Fp.inv2
  y0 + r * (d1 + (r - 1) * halfD2)

def reduceDeg3Poly (claim y0 y2 y3 : Fp) : Poly :=
  let y1 := claim - y0
  let d1 := y1 - y0
  let d2 := (y2 - y1) - d1
  let d2Hi := (y3 - y2) - (y2 - y1)
  let d3 := d2Hi - d2
  let c2 := d2 * Fp.inv2
  let c3 := d3 * Fp.inv6
  [y0, d1 - c2 + Fp.two * c3, c2 - Fp.three * c3, c3]

def reduceDeg3 (claim y0 y2 y3 r : Fp) : Fp :=
  let y1 := claim - y0
  let d1 := y1 - y0
  let d2 := (y2 - y1) - d1
  let d2Hi := (y3 - y2) - (y2 - y1)
  let d3 := d2Hi - d2
  let c2 := d2 * Fp.inv2
  let c3 := d3 * Fp.inv6
  y0 + r * (d1 + (r - 1) * (c2 + (r - Fp.two) * c3))

/-- **Apex Theorem 6B-1 — Exact `reduce_deg2` & `reduce_deg3` Uniqueness (`reduceDeg2_exact`, `reduceDeg3_exact`)**. -/
theorem reduceDeg2_exact (claim y0 y2 : Fp) :
    let g := reduceDeg2Poly claim y0 y2
    g.length ≤ 3 ∧
    (∀ r : Fp, reduceDeg2 claim y0 y2 r = Poly.eval g r) ∧
    Poly.eval g 0 = y0 ∧
    Poly.eval g 0 + Poly.eval g 1 = claim ∧
    Poly.eval g Fp.two = y2 ∧
    (∀ h : Poly, h.length ≤ 3 →
      Poly.eval h 0 = y0 → Poly.eval h 1 = claim - y0 → Poly.eval h Fp.two = y2 →
      ∀ r : Fp, Poly.eval h r = reduceDeg2 claim y0 y2 r) := by
  intro g
  have hEvalEq : ∀ r : Fp, reduceDeg2 claim y0 y2 r = Poly.eval g r := by
    intro r
    dsimp only [reduceDeg2, g, reduceDeg2Poly, Poly.eval]
    rw [Fp.mul_zero, Fp.add_zero]
    let c2 := ((y2 - (claim - y0)) - ((claim - y0) - y0)) * Fp.inv2
    let d1 := (claim - y0) - y0
    have hInner : d1 + (r - 1) * c2 = (d1 - c2) + r * c2 := by
      rw [Fp.sub_mul, Fp.one_mul, ← Fp.ofInt_val d1, ← Fp.ofInt_val (r * c2), ← Fp.ofInt_val c2]
      simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
      exact congrArg Fp.ofInt (by omega)
    exact congrArg (fun t => y0 + r * t) hInner
  have hAt0 : Poly.eval g 0 = y0 := by
    dsimp only [g, reduceDeg2Poly, Poly.eval]; rw [Fp.zero_mul, Fp.add_zero]
  have hSum01 : Poly.eval g 0 + Poly.eval g 1 = claim := by
    rw [hAt0, ← hEvalEq 1]
    dsimp only [reduceDeg2]
    rw [Fp.sub_self, Fp.zero_mul, Fp.add_zero, Fp.one_mul,
        ← Fp.ofInt_val y0, ← Fp.ofInt_val claim]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
    exact congrArg Fp.ofInt (by omega)
  have hAt2 : Poly.eval g Fp.two = y2 := by
    rw [← hEvalEq Fp.two]
    dsimp only [reduceDeg2]
    have h2m1 : Fp.two - 1 = 1 := by decide
    rw [h2m1, Fp.one_mul]
    let y1 := claim - y0
    let d1 := y1 - y0
    let d2 := (y2 - y1) - d1
    change y0 + Fp.two * (d1 + d2 * Fp.inv2) = y2
    rw [Fp.left_distrib, ← Fp.mul_assoc Fp.two d2 Fp.inv2,
        Fp.mul_comm Fp.two d2, Fp.mul_assoc d2 Fp.two Fp.inv2,
        Fp.inv2_spec.1, Fp.mul_one]
    have hTwoD1 : Fp.two * d1 = d1 + d1 := by
      have h11 : Fp.two = 1 + 1 := by decide
      rw [h11, Fp.right_distrib, Fp.one_mul]
    rw [hTwoD1]
    dsimp only [d1, d2, y1]
    rw [← Fp.ofInt_val y0, ← Fp.ofInt_val claim, ← Fp.ofInt_val y2]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
    exact congrArg Fp.ofInt (by omega)
  refine ⟨by simp [g, reduceDeg2Poly], hEvalEq, hAt0, hSum01, hAt2, ?_⟩
  intro h hhLen hh0 hh1 hh2 r
  rw [hEvalEq r]
  let diff := Poly.sub h g
  have hDiffLen : diff.length ≤ 3 := by
    dsimp only [diff]
    rw [Poly.sub_length]; exact Nat.max_le.mpr ⟨hhLen, by simp [g, reduceDeg2Poly]⟩
  by_cases hNz : Poly.NonzeroCoeffs diff
  · have hAt1G : Poly.eval g 1 = claim - y0 := by
      rw [← hSum01, hAt0, ← Fp.ofInt_val y0, ← Fp.ofInt_val (Poly.eval g 1)]
      simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
      exact congrArg Fp.ofInt (by omega)
    have hr0 : Poly.eval diff 0 = 0 := by rw [Poly.eval_sub, hh0, hAt0, Fp.sub_self]
    have hr1 : Poly.eval diff 1 = 0 := by rw [Poly.eval_sub, hh1, hAt1G, Fp.sub_self]
    have hr2 : Poly.eval diff Fp.two = 0 := by rw [Poly.eval_sub, hh2, hAt2, Fp.sub_self]
    have hDist3 : Distinct ([0, 1, Fp.two] : List Fp) :=
      .cons (by decide) (.cons (by decide) (.cons (by decide) .nil))
    have hCountLe := fp_poly_roots_le_deg 2 diff [0, 1, Fp.two] hDist3 hDiffLen hNz
    have hCountEq3 : countTrue (fun x => Poly.eval diff x == 0) [0, 1, Fp.two] = 3 := by
      simp [countTrue, hr0, hr1, hr2]
    omega
  · have hZeroR := Poly.eval_eq_zero_of_not_nonzero hNz r
    rw [Poly.eval_sub] at hZeroR
    exact Fp.sub_eq_zero.mp hZeroR

theorem reduceDeg3_exact (claim y0 y2 y3 : Fp) :
    let g := reduceDeg3Poly claim y0 y2 y3
    g.length ≤ 4 ∧
    (∀ r : Fp, reduceDeg3 claim y0 y2 y3 r = Poly.eval g r) ∧
    Poly.eval g 0 = y0 ∧
    Poly.eval g 0 + Poly.eval g 1 = claim ∧
    Poly.eval g Fp.two = y2 ∧
    Poly.eval g Fp.three = y3 ∧
    (∀ h : Poly, h.length ≤ 4 →
      Poly.eval h 0 = y0 → Poly.eval h 1 = claim - y0 →
      Poly.eval h Fp.two = y2 → Poly.eval h Fp.three = y3 →
      ∀ r : Fp, Poly.eval h r = reduceDeg3 claim y0 y2 y3 r) := by
  intro g
  have hEvalEq : ∀ r : Fp, reduceDeg3 claim y0 y2 y3 r = Poly.eval g r := by
    intro r
    dsimp only [reduceDeg3, g, reduceDeg3Poly, Poly.eval]
    rw [Fp.mul_zero, Fp.add_zero]
    let y1 := claim - y0
    let d1 := y1 - y0
    let d2 := (y2 - y1) - d1
    let d3 := ((y3 - y2) - (y2 - y1)) - d2
    let c2 := d2 * Fp.inv2
    let c3 := d3 * Fp.inv6
    have hStep1 : d1 + (r - 1) * (c2 + (r - Fp.two) * c3) =
        (d1 - c2 + Fp.two * c3) + r * ((c2 - Fp.three * c3) + r * c3) := by
      rw [← Fp.ofInt_val r, ← Fp.ofInt_val d1, ← Fp.ofInt_val c2, ← Fp.ofInt_val c3]
      have h1 : (1 : Fp) = Fp.ofInt 1 := rfl
      have h2 : Fp.two = Fp.ofInt 2 := rfl
      have h3 : Fp.three = Fp.ofInt 3 := rfl
      rw [h1, h2, h3]
      simp only [← Fp.ofInt_sub, ← Fp.ofInt_add, ← Fp.ofInt_mul]
      apply congrArg Fp.ofInt
      -- Pure integer polynomial identity:
      -- `D + (R - 1) * (C2 + (R - 2) * C3) = (D - C2 + 2 * C3) + R * ((C2 - 3 * C3) + R * C3)`
      generalize (r.val : Int) = R, (d1.val : Int) = D, (c2.val : Int) = C2, (c3.val : Int) = C3
      rw [Int.mul_add (R - 1), Int.sub_mul R 1 C2, Int.one_mul,
          ← Int.mul_assoc (R - 1) (R - 2) C3,
          Int.sub_mul R 1 (R - 2), Int.one_mul, Int.mul_sub R R 2,
          Int.sub_mul (R * R - R * 2) (R - 2) C3,
          Int.sub_mul (R * R) (R * 2) C3,
          Int.sub_mul R 2 C3,
          Int.mul_add R (C2 - 3 * C3) (R * C3),
          Int.mul_sub R C2 (3 * C3),
          ← Int.mul_assoc R 3 C3, Int.mul_comm R 3, Int.mul_assoc 3 R C3,
          Int.mul_assoc R 2 C3, Int.mul_comm R (2 * C3),
          Int.mul_assoc 2 C3 R, Int.mul_comm C3 R, ← Int.mul_assoc R R C3]
      have h3R : (3 : Int) * (R * C3) = (2 : Int) * (R * C3) + R * C3 := by
        have : (3 : Int) = 2 + 1 := rfl
        rw [this, Int.add_mul, Int.one_mul]
      rw [h3R]
      omega
    exact congrArg (fun t => y0 + r * t) hStep1
  have hAt0 : Poly.eval g 0 = y0 := by
    dsimp only [g, reduceDeg3Poly, Poly.eval]; rw [Fp.zero_mul, Fp.add_zero]
  have hSum01 : Poly.eval g 0 + Poly.eval g 1 = claim := by
    rw [hAt0, ← hEvalEq 1]
    dsimp only [reduceDeg3]
    rw [Fp.sub_self, Fp.zero_mul, Fp.add_zero, Fp.one_mul,
        ← Fp.ofInt_val y0, ← Fp.ofInt_val claim]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
    exact congrArg Fp.ofInt (by omega)
  have hAt2 : Poly.eval g Fp.two = y2 := by
    rw [← hEvalEq Fp.two]
    dsimp only [reduceDeg3]
    rw [Fp.sub_self Fp.two, Fp.zero_mul, Fp.add_zero]
    change reduceDeg2 claim y0 y2 Fp.two = y2
    rw [(reduceDeg2_exact claim y0 y2).2.1 Fp.two]
    exact (reduceDeg2_exact claim y0 y2).2.2.2.2.1
  have hAt3 : Poly.eval g Fp.three = y3 := by
    rw [← hEvalEq Fp.three]
    dsimp only [reduceDeg3]
    have h3m1 : Fp.three - 1 = Fp.two := by decide
    have h3m2 : Fp.three - Fp.two = 1 := by decide
    rw [h3m1, h3m2, Fp.one_mul]
    let y1 := claim - y0
    let d1 := y1 - y0
    let d2 := (y2 - y1) - d1
    let d3 := ((y3 - y2) - (y2 - y1)) - d2
    change y0 + Fp.three * (d1 + Fp.two * (d2 * Fp.inv2 + d3 * Fp.inv6)) = y3
    rw [Fp.left_distrib Fp.two, Fp.left_distrib Fp.three, Fp.left_distrib Fp.three,
        ← Fp.mul_assoc Fp.two d2 Fp.inv2, Fp.mul_comm Fp.two d2,
        Fp.mul_assoc d2 Fp.two Fp.inv2, Fp.inv2_spec.1, Fp.mul_one,
        ← Fp.mul_assoc Fp.three Fp.two (d3 * Fp.inv6)]
    have h32 : Fp.three * Fp.two = Fp.ofNat 6 := by decide
    rw [h32, ← Fp.mul_assoc (Fp.ofNat 6) d3 Fp.inv6, Fp.mul_comm (Fp.ofNat 6) d3,
        Fp.mul_assoc d3 (Fp.ofNat 6) Fp.inv6, Fp.inv6_spec.1, Fp.mul_one]
    have h3x : ∀ x : Fp, Fp.three * x = x + x + x := by
      intro x
      have h3Def : Fp.three = 1 + 1 + 1 := by decide
      rw [h3Def, Fp.right_distrib, Fp.right_distrib, Fp.one_mul]
    rw [h3x d1, h3x d2]
    dsimp only [d1, d2, d3, y1]
    rw [← Fp.ofInt_val y0, ← Fp.ofInt_val claim, ← Fp.ofInt_val y2, ← Fp.ofInt_val y3]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
    exact congrArg Fp.ofInt (by omega)
  refine ⟨by simp [g, reduceDeg3Poly], hEvalEq, hAt0, hSum01, hAt2, hAt3, ?_⟩
  intro h hhLen hh0 hh1 hh2 hh3 r
  rw [hEvalEq r]
  let diff := Poly.sub h g
  have hDiffLen : diff.length ≤ 4 := by
    dsimp only [diff]
    rw [Poly.sub_length]; exact Nat.max_le.mpr ⟨hhLen, by simp [g, reduceDeg3Poly]⟩
  by_cases hNz : Poly.NonzeroCoeffs diff
  · have hAt1G : Poly.eval g 1 = claim - y0 := by
      rw [← hSum01, hAt0, ← Fp.ofInt_val y0, ← Fp.ofInt_val (Poly.eval g 1)]
      simp only [← Fp.ofInt_add, ← Fp.ofInt_sub]
      exact congrArg Fp.ofInt (by omega)
    have hr0 : Poly.eval diff 0 = 0 := by rw [Poly.eval_sub, hh0, hAt0, Fp.sub_self]
    have hr1 : Poly.eval diff 1 = 0 := by rw [Poly.eval_sub, hh1, hAt1G, Fp.sub_self]
    have hr2 : Poly.eval diff Fp.two = 0 := by rw [Poly.eval_sub, hh2, hAt2, Fp.sub_self]
    have hr3 : Poly.eval diff Fp.three = 0 := by rw [Poly.eval_sub, hh3, hAt3, Fp.sub_self]
    have hDist4 : Distinct ([0, 1, Fp.two, Fp.three] : List Fp) :=
      .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)))
    have hCountLe := fp_poly_roots_le_deg 3 diff [0, 1, Fp.two, Fp.three] hDist4 hDiffLen hNz
    have hCountEq4 : countTrue (fun x => Poly.eval diff x == 0) [0, 1, Fp.two, Fp.three] = 4 := by
      simp [countTrue, hr0, hr1, hr2, hr3]
    omega
  · have hZeroR := Poly.eval_eq_zero_of_not_nonzero hNz r
    rw [Poly.eval_sub] at hZeroR
    exact Fp.sub_eq_zero.mp hZeroR

/-! ### Cartesian Challenge Tapes, Multilinear Schwartz-Zippel & Multi-Round Sumcheck Soundness -/

def consAll (pool : List Fp) (tails : List (List Fp)) : List (List Fp) :=
  match pool with
  | [] => []
  | r :: rs => tails.map (r :: ·) ++ consAll rs tails

def tuples (pool : List Fp) : Nat → List (List Fp)
  | 0 => [[]]
  | k + 1 => consAll pool (tuples pool k)

theorem consAll_length (pool : List Fp) (tails : List (List Fp)) :
    (consAll pool tails).length = pool.length * tails.length := by
  induction pool with
  | nil => simp [consAll]
  | cons r rs ih =>
    simp only [consAll, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem tuples_length (pool : List Fp) :
    ∀ k : Nat, (tuples pool k).length = pool.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [tuples, consAll_length, tuples_length pool k, Nat.pow_succ']

theorem mem_tuples_length (pool : List Fp) :
    ∀ (k : Nat) (xs : List Fp), xs ∈ tuples pool k → xs.length = k
  | 0, xs, h => by
    simp [tuples] at h; subst h; rfl
  | k + 1, xs, h => by
    unfold tuples at h
    have hAux : ∀ ps : List Fp, xs ∈ consAll ps (tuples pool k) → xs.length = k + 1 := by
      intro ps hIn
      induction ps with
      | nil => cases hIn
      | cons r rs ih =>
        dsimp only [consAll] at hIn
        rcases List.mem_append.mp hIn with hL | hR
        · rcases List.mem_map.mp hL with ⟨tl, hTl, rfl⟩
          simp [mem_tuples_length pool k tl hTl]
        · exact ih hR
    exact hAux pool h

theorem countTrue_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), countTrue p (xs ++ ys) = countTrue p xs + countTrue p ys
  | [], ys => by simp [countTrue]
  | x :: xs, ys => by
    simp only [List.cons_append, countTrue, countTrue_append p xs ys, Nat.add_assoc]

theorem countTrue_map {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ xs : List α, countTrue p (xs.map f) = countTrue (fun x => p (f x)) xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, countTrue, countTrue_map p f xs]

/-- Weighted Cartesian product union bound (`countTrue_consAll_le`):
    if at most `dHead` elements of `pool` satisfy `badHead`, and every `r ∈ pool` with
    `badHead r = false` accepts on at most `bTail` tails, then `consAll pool tails` has at most
    `dHead * tails.length + pool.length * bTail` accepting pairs! -/
theorem countTrue_consAll_le
    (pool : List Fp) (tails : List (List Fp))
    (badHead : Fp → Bool) (ok : List Fp → Bool) (dHead bTail : Nat)
    (hHead : countTrue badHead pool ≤ dHead)
    (hTail : ∀ r ∈ pool, badHead r = false → countTrue (fun rs => ok (r :: rs)) tails ≤ bTail) :
    countTrue ok (consAll pool tails) ≤ dHead * tails.length + pool.length * bTail := by
  have hExact : ∀ ps : List Fp,
      (∀ r ∈ ps, badHead r = false → countTrue (fun rs => ok (r :: rs)) tails ≤ bTail) →
      countTrue ok (consAll ps tails) ≤ (countTrue badHead ps) * tails.length + ps.length * bTail := by
    intro ps
    induction ps with
    | nil => intro _; simp [consAll, countTrue]
    | cons r rs ih =>
      intro hT
      have ihRs := ih (fun x hx => hT x (List.mem_cons_of_mem _ hx))
      dsimp only [consAll, countTrue, List.length_cons]
      rw [countTrue_append, countTrue_map]
      cases hb : badHead r with
      | true =>
        simp only [↓reduceIte]
        have hAll : countTrue (fun x => ok (r :: x)) tails ≤ tails.length :=
          countTrue_le_length _ tails
        have h1 : (1 + countTrue badHead rs) * tails.length =
            tails.length + countTrue badHead rs * tails.length := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : (rs.length + 1) * bTail = rs.length * bTail + bTail := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hGood := hT r (List.mem_cons_self ..) hb
        have h2 : (rs.length + 1) * bTail = rs.length * bTail + bTail := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  have h1 := hExact pool hTail
  have hMulLe : countTrue badHead pool * tails.length ≤ dHead * tails.length :=
    Nat.mul_le_mul_right _ hHead
  omega

/-- Symbolic enumeration of all `p61` canonical `Fp` elements (never unfolded at runtime!). -/
def fpBelow : (n : Nat) → n ≤ p61 → List Fp
  | 0, _ => []
  | k + 1, hk => ⟨k, by omega⟩ :: fpBelow k (by omega)

def fpAll : List Fp := fpBelow p61 (Nat.le_refl p61)

theorem fpBelow_length : ∀ (n : Nat) (hn : n ≤ p61), (fpBelow n hn).length = n
  | 0, _ => rfl
  | k + 1, hk => by simp [fpBelow, fpBelow_length k]

theorem mem_fpBelow_lt :
    ∀ (n : Nat) (hn : n ≤ p61) (x : Fp), x ∈ fpBelow n hn → x.val < n
  | 0, _, _, h => by cases h
  | k + 1, hk, x, h => by
    dsimp only [fpBelow] at h
    rcases List.mem_cons.mp h with rfl | hRest
    · exact Nat.lt_succ_self k
    · have := mem_fpBelow_lt k (by omega) x hRest; omega

theorem distinct_fpBelow : ∀ (n : Nat) (hn : n ≤ p61), Distinct (fpBelow n hn)
  | 0, _ => .nil
  | k + 1, hk =>
    .cons
      (fun hIn => Nat.lt_irrefl k (mem_fpBelow_lt k (by omega) ⟨k, by omega⟩ hIn))
      (distinct_fpBelow k (by omega))

theorem fpAll_spec : fpAll.length = p61 ∧ Distinct fpAll :=
  ⟨fpBelow_length p61 (Nat.le_refl p61), distinct_fpBelow p61 (Nat.le_refl p61)⟩

/-! ### Multilinear Extension Binary Trees (`eval_mle_fp_bytes`) & Schwartz-Zippel -/

/-- Exact binary carry-tree representation of a `2^k`-entry multilinear extension table
    matching `sumcheck.rs::eval_mle_fp_bytes` and `zero_copy_olab.rs::step_init_lane_from_eq`. -/
inductive MleTable : Nat → Type where
  | leaf (val : Fp) : MleTable 0
  | branch {k : Nat} (lo hi : MleTable k) : MleTable (k + 1)
  deriving DecidableEq

namespace MleTable

def zero : (k : Nat) → MleTable k
  | 0 => .leaf 0
  | k + 1 => .branch (zero k) (zero k)

def eval : {k : Nat} → MleTable k → List Fp → Fp
  | 0, .leaf v, _ => v
  | _ + 1, .branch lo hi, r :: rs =>
    let v0 := lo.eval rs
    let v1 := hi.eval rs
    v0 + r * (v1 - v0)
  | _ + 1, .branch lo _, [] => lo.eval []

def atBool : {k : Nat} → MleTable k → List Bool → Fp
  | 0, .leaf v, _ => v
  | _ + 1, .branch lo hi, b :: bs => if b then hi.atBool bs else lo.atBool bs
  | _ + 1, .branch lo _, [] => lo.atBool []

def add : {k : Nat} → MleTable k → MleTable k → MleTable k
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .branch l1 h1, .branch l2 h2 => .branch (add l1 l2) (add h1 h2)

def sub : {k : Nat} → MleTable k → MleTable k → MleTable k
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .branch l1 h1, .branch l2 h2 => .branch (sub l1 l2) (sub h1 h2)

def scale (s : Fp) : {k : Nat} → MleTable k → MleTable k
  | 0, .leaf a => .leaf (s * a)
  | _ + 1, .branch l h => .branch (scale s l) (scale s h)

/-- Fold the head variable at `r : Fp`, producing an `(k)`-variable `MleTable`. -/
def fixHead {k : Nat} (lo hi : MleTable k) (r : Fp) : MleTable k :=
  add lo (scale r (sub hi lo))

theorem eval_add {k : Nat} :
    ∀ (a b : MleTable k) (rs : List Fp), (add a b).eval rs = a.eval rs + b.eval rs
  | .leaf x, .leaf y, _ => rfl
  | .branch l1 h1, .branch l2 h2, [] => eval_add l1 l2 []
  | .branch l1 h1, .branch l2 h2, r :: rs => by
    simp only [add, eval, eval_add l1 l2 rs, eval_add h1 h2 rs]
    rw [← Fp.ofInt_val (l1.eval rs), ← Fp.ofInt_val (l2.eval rs),
        ← Fp.ofInt_val (h1.eval rs), ← Fp.ofInt_val (h2.eval rs), ← Fp.ofInt_val r]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub, ← Fp.ofInt_mul]
    apply congrArg Fp.ofInt
    simp only [Int.mul_add, Int.mul_sub]
    omega

theorem eval_sub {k : Nat} :
    ∀ (a b : MleTable k) (rs : List Fp), (sub a b).eval rs = a.eval rs - b.eval rs
  | .leaf x, .leaf y, _ => rfl
  | .branch l1 h1, .branch l2 h2, [] => eval_sub l1 l2 []
  | .branch l1 h1, .branch l2 h2, r :: rs => by
    simp only [sub, eval, eval_sub l1 l2 rs, eval_sub h1 h2 rs]
    rw [← Fp.ofInt_val (l1.eval rs), ← Fp.ofInt_val (l2.eval rs),
        ← Fp.ofInt_val (h1.eval rs), ← Fp.ofInt_val (h2.eval rs), ← Fp.ofInt_val r]
    simp only [← Fp.ofInt_add, ← Fp.ofInt_sub, ← Fp.ofInt_mul]
    apply congrArg Fp.ofInt
    simp only [Int.mul_sub]
    omega

theorem eval_scale (s : Fp) {k : Nat} :
    ∀ (a : MleTable k) (rs : List Fp), (scale s a).eval rs = s * a.eval rs
  | .leaf x, _ => rfl
  | .branch l h, [] => eval_scale s l []
  | .branch l h, r :: rs => by
    simp only [scale, eval, eval_scale s l rs, eval_scale s h rs]
    rw [← Fp.mul_sub s, ← Fp.mul_assoc r s _, Fp.mul_comm r s, Fp.mul_assoc s r _, ← Fp.left_distrib]

theorem eval_fixHead {k : Nat} (lo hi : MleTable k) (r : Fp) (rs : List Fp) :
    (fixHead lo hi r).eval rs = (MleTable.branch lo hi).eval (r :: rs) := by
  unfold fixHead
  rw [eval_add, eval_scale, eval_sub]
  rfl

theorem atBool_fixHead {k : Nat} :
    ∀ (lo hi : MleTable k) (r : Fp) (bs : List Bool),
      (fixHead lo hi r).atBool bs = lo.atBool bs + r * (hi.atBool bs - lo.atBool bs)
  | .leaf a, .leaf b, r, _ => rfl
  | .branch l1 h1, .branch l2 h2, r, [] => atBool_fixHead l1 l2 r []
  | .branch l1 h1, .branch l2 h2, r, b :: bs => by
    unfold fixHead add scale sub atBool
    cases b with
    | false => exact atBool_fixHead l1 l2 r bs
    | true => exact atBool_fixHead h1 h2 r bs

theorem exists_nonzero_vertex :
    ∀ {k : Nat} (t : MleTable k), t ≠ zero k → ∃ bs : List Bool, t.atBool bs ≠ 0
  | 0, .leaf v, hNe => ⟨[], fun hv => hNe (by subst hv; rfl)⟩
  | k + 1, .branch lo hi, hNe => by
    by_cases hLo : lo = zero k
    · have hHi : hi ≠ zero k := fun hh => hNe (by rw [hLo, hh]; rfl)
      rcases exists_nonzero_vertex hi hHi with ⟨bs, hbs⟩
      exact ⟨true :: bs, hbs⟩
    · rcases exists_nonzero_vertex lo hLo with ⟨bs, hbs⟩
      exact ⟨false :: bs, hbs⟩

theorem sub_ne_zero_of_ne :
    ∀ {k : Nat} {a b : MleTable k}, a ≠ b → sub a b ≠ zero k
  | 0, .leaf x, .leaf y, hNe => fun hZ => by
    injection hZ with hSub0
    exact hNe (congrArg MleTable.leaf (Fp.sub_eq_zero.mp hSub0))
  | k + 1, .branch l1 h1, .branch l2 h2, hNe => fun hZ => by
    dsimp only [sub, zero] at hZ
    injection hZ with _ hL hH
    by_cases hEqL : l1 = l2
    · have hNeH : h1 ≠ h2 := fun hEqH => hNe (by rw [hEqL, hEqH])
      exact sub_ne_zero_of_ne hNeH hH
    · exact sub_ne_zero_of_ne hEqL hL

end MleTable

theorem countTrue_consAll_singleton (p : List Fp → Bool) :
    ∀ pool : List Fp, countTrue p (consAll pool [[]]) = countTrue (fun r => p [r]) pool
  | [] => rfl
  | r :: rs => by
    simp only [consAll, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      countTrue, countTrue_consAll_singleton p rs]

/-- **Apex Theorem 6B-2 — Multilinear Schwartz-Zippel Over `Fp61` (`mle_nonzero_roots_le`,
    `mle_false_matrix_caught`)**:
    1. Any nonzero `k`-variable `MleTable` (`k ≥ 1`) vanishes on AT MOST `k * |pool|^(k - 1)`
       points of `tuples pool k` for any duplicate-free `pool`;
    2. For ANY two distinct tables `T₁ ≠ T₂ : MleTable v` (`v ≥ 1`, e.g., `Y_c + Q5 * Z_wrap`
       vs `B_c · W` over `v = v_p + v_m + v_n` variables), out of all `p61 ^ v` points in
       `tuples fpAll v`, `T₁.eval τ = T₂.eval τ` holds on AT MOST `v * p61 ^ (v - 1)` points! -/
theorem mle_nonzero_roots_le (pool : List Fp) (hDist : Distinct pool) :
    ∀ (k : Nat) (t : MleTable (k + 1)),
      t ≠ MleTable.zero (k + 1) →
      countTrue (fun rs => t.eval rs == 0) (tuples pool (k + 1)) ≤ (k + 1) * pool.length ^ k
  | 0, .branch (.leaf v0) (.leaf v1), hNe => by
    have hLinNz : Poly.NonzeroCoeffs [v0, v1 - v0] := by
      by_cases hv0 : v0 = 0
      · subst hv0
        have hv1 : v1 ≠ 0 := fun h => hNe (by subst h; rfl)
        refine ⟨v1 - 0, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        intro h0; exact hv1 (Fp.sub_eq_zero.mp h0)
      · exact ⟨v0, List.mem_cons_self .., hv0⟩
    have hRoot1 := fp_poly_roots_le_deg 1 [v0, v1 - v0] pool hDist (by simp) hLinNz
    have hFn : (fun r => (MleTable.branch (.leaf v0) (.leaf v1)).eval [r] == 0) =
        (fun r => Poly.eval [v0, v1 - v0] r == 0) := by
      funext r
      simp only [MleTable.eval, Poly.eval, Fp.mul_zero, Fp.add_zero]
    show countTrue _ (consAll pool [[]]) ≤ (0 + 1) * pool.length ^ 0
    rw [countTrue_consAll_singleton, hFn, Nat.pow_zero, Nat.mul_one]
    exact hRoot1
  | k + 1, .branch lo hi, hNe => by
    rcases MleTable.exists_nonzero_vertex (.branch lo hi) hNe with ⟨bs, hbs⟩
    -- Extract the single boolean vertex `bTail` where `lo` or `hi` is nonzero!
    have hSubV : ∃ bTail : List Bool, lo.atBool bTail ≠ 0 ∨ hi.atBool bTail ≠ 0 := by
      cases bs with
      | nil => exact ⟨[], Or.inl hbs⟩
      | cons b rest =>
        cases b with
        | false => exact ⟨rest, Or.inl hbs⟩
        | true => exact ⟨rest, Or.inr hbs⟩
    rcases hSubV with ⟨bTail, hLoOrHi⟩
    let pHead : Poly := [lo.atBool bTail, hi.atBool bTail - lo.atBool bTail]
    have hpHeadNz : Poly.NonzeroCoeffs pHead := by
      by_cases h0 : lo.atBool bTail = 0
      · rcases hLoOrHi with hL | hH
        · exact absurd h0 hL
        · refine ⟨hi.atBool bTail - lo.atBool bTail, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
          intro hSub0
          exact hH ((Fp.sub_eq_zero.mp hSub0).trans h0)
      · exact ⟨lo.atBool bTail, List.mem_cons_self .., h0⟩
    have hBadHeadLe : countTrue (fun r => Poly.eval pHead r == 0) pool ≤ 1 :=
      fp_poly_roots_le_deg 1 pHead pool hDist (by simp [pHead]) hpHeadNz
    have hGoodTail : ∀ r ∈ pool, (Poly.eval pHead r == 0) = false →
        countTrue (fun rs => (MleTable.branch lo hi).eval (r :: rs) == 0) (tuples pool (k + 1)) ≤
          (k + 1) * pool.length ^ k := by
      intro r _ hNotRoot
      have hEvalNe : Poly.eval pHead r ≠ 0 := beq_eq_false_iff_ne.mp hNotRoot
      have hPolyId : Poly.eval pHead r = (MleTable.fixHead lo hi r).atBool bTail := by
        dsimp only [pHead, Poly.eval]
        rw [Fp.mul_zero, Fp.add_zero, MleTable.atBool_fixHead]
      have hFixNeZero : MleTable.fixHead lo hi r ≠ MleTable.zero (k + 1) := by
        intro hEqZ
        rw [hPolyId, hEqZ] at hEvalNe
        have hZeroAt : ∀ m (bs' : List Bool), (MleTable.zero m).atBool bs' = 0 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihM =>
            intro bs'
            cases bs' with
            | nil => exact ihM []
            | cons b bs'' => cases b <;> exact ihM bs''
        exact hEvalNe (hZeroAt (k + 1) bTail)
      have ihTail := mle_nonzero_roots_le pool hDist k (MleTable.fixHead lo hi r) hFixNeZero
      have hSameFn : (fun rs => (MleTable.branch lo hi).eval (r :: rs) == 0) =
          (fun rs => (MleTable.fixHead lo hi r).eval rs == 0) := by
        funext rs; rw [MleTable.eval_fixHead]
      rwa [hSameFn]
    have hStep := countTrue_consAll_le pool (tuples pool (k + 1))
      (fun r => Poly.eval pHead r == 0)
      (fun xs => (MleTable.branch lo hi).eval xs == 0)
      1 ((k + 1) * pool.length ^ k) hBadHeadLe hGoodTail
    rw [tuples_length] at hStep
    -- `1 * L^(k+1) + L * ((k+1) * L^k) = (k + 2) * L^(k+1)`
    have hAlg : 1 * pool.length ^ (k + 1) + pool.length * ((k + 1) * pool.length ^ k) =
        (k + 1 + 1) * pool.length ^ (k + 1) := by
      rw [Nat.one_mul, Nat.mul_left_comm pool.length (k + 1), ← Nat.pow_succ',
          Nat.succ_mul (k + 1), Nat.add_comm]
    unfold tuples
    omega

theorem mle_false_matrix_caught {v : Nat} (t₁ t₂ : MleTable v) (hNe : t₁ ≠ t₂) :
    (tuples fpAll v).length = p61 ^ v ∧
    countTrue (fun τ => t₁.eval τ == t₂.eval τ) (tuples fpAll v) ≤ v * p61 ^ (v - 1) := by
  refine ⟨by rw [tuples_length, fpAll_spec.1], ?_⟩
  have hEqPred : (fun τ => t₁.eval τ == t₂.eval τ) =
      (fun τ => (MleTable.sub t₁ t₂).eval τ == 0) := by
    funext τ
    rw [MleTable.eval_sub]
    by_cases hEq : t₁.eval τ = t₂.eval τ
    · rw [hEq, Fp.sub_self]; simp
    · have hSubNe : t₁.eval τ - t₂.eval τ ≠ 0 := fun h0 => hEq (Fp.sub_eq_zero.mp h0)
      rw [beq_eq_false_iff_ne.mpr hEq, beq_eq_false_iff_ne.mpr hSubNe]
  rw [hEqPred]
  have hDiffNe := MleTable.sub_ne_zero_of_ne hNe
  cases v with
  | zero =>
    generalize MleTable.sub t₁ t₂ = D at hDiffNe ⊢
    cases D with
    | leaf x =>
      have hx : x ≠ 0 := fun h => hDiffNe (by subst h; rfl)
      simp [tuples, countTrue, MleTable.eval, hx]
  | succ v =>
    have hBnd := mle_nonzero_roots_le fpAll fpAll_spec.2 v (MleTable.sub t₁ t₂) hDiffNe
    rw [fpAll_spec.1] at hBnd
    simpa using hBnd

/-! ### Multi-round sumcheck protocol and soundness (`sumcheck.rs`) -/

def sumDegrees : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumDegrees ds

/-- A sumcheck target over the round-degree schedule `ds`. Each round carries a univariate
    round polynomial of degree `≤ d` (the true partial sum of the summand with the remaining
    variables summed over the Boolean cube) and, for every challenge `r`, the residual target
    for the remaining rounds. The final leaf is the oracle evaluation of the summand at the
    challenge point. Round-to-round consistency is the separate predicate
    `SumcheckTarget.WellFormed`. -/
inductive SumcheckTarget : List Nat → Type where
  | leaf (val : Fp) : SumcheckTarget []
  | round {d : Nat} {ds : List Nat}
      (roundPoly : Poly)
      (hDeg : roundPoly.length ≤ d + 1)
      (next : Fp → SumcheckTarget ds) :
      SumcheckTarget (d :: ds)

/-- The value a target sums to: the leaf value, or `g(0) + g(1)` for its first round polynomial. -/
def SumcheckTarget.claimSum : {ds : List Nat} → SumcheckTarget ds → Fp
  | [], .leaf v => v
  | _ :: _, .round gp _ _ => Poly.eval gp 0 + Poly.eval gp 1

/-- Round consistency of a target: for every challenge `r`, the residual target sums to the
    current round polynomial evaluated at `r`, recursively in every round. -/
inductive SumcheckTarget.WellFormed : {ds : List Nat} → SumcheckTarget ds → Prop where
  | leaf (val : Fp) : SumcheckTarget.WellFormed (.leaf val)
  | round {d : Nat} {ds : List Nat}
      (gp : Poly) (hDeg : gp.length ≤ d + 1) (next : Fp → SumcheckTarget ds)
      (hCons : ∀ r : Fp, (next r).claimSum = Poly.eval gp r)
      (hNext : ∀ r : Fp, SumcheckTarget.WellFormed (next r)) :
      SumcheckTarget.WellFormed (.round gp hDeg next)

theorem SumcheckTarget.WellFormed.inv_round {d : Nat} {ds : List Nat}
    {gp : Poly} {hDeg : gp.length ≤ d + 1} {next : Fp → SumcheckTarget ds}
    (h : SumcheckTarget.WellFormed (.round gp hDeg next)) :
    (∀ r : Fp, (next r).claimSum = Poly.eval gp r) ∧
    (∀ r : Fp, SumcheckTarget.WellFormed (next r)) := by
  cases h with
  | round _ _ _ hCons hNext => exact ⟨hCons, hNext⟩

/-- An arbitrary prover strategy: in each round it sends a polynomial of degree `≤ d`, and its
    continuation may depend on the verifier's challenge (adaptive cheating is allowed). -/
inductive SumcheckProver : List Nat → Type where
  | done : SumcheckProver []
  | step {d : Nat} {ds : List Nat}
      (sentPoly : Poly)
      (hDeg : sentPoly.length ≤ d + 1)
      (next : Fp → SumcheckProver ds) :
      SumcheckProver (d :: ds)

/-- The honest prover sends the target's true round polynomial in every round. -/
def honestSumcheckProver : {ds : List Nat} → SumcheckTarget ds → SumcheckProver ds
  | [], .leaf _ => .done
  | _ :: _, .round gp hDeg next => .step gp hDeg (fun r => honestSumcheckProver (next r))

/-- Multi-round sumcheck verifier (`sumcheck.rs:374-447`): in every round it checks
    `g_i(0) + g_i(1) = claim_{i-1}` for the prover's polynomial `g_i` and sets
    `claim_i := g_i(r_i)`; at the end it compares the final claim against the oracle
    evaluation at `(r_1, ..., r_v)` (the target leaf). The verifier only consults the target to
    follow the challenge path to the oracle leaf; it never reads the target's round polynomials. -/
def verifySumcheckRounds :
    {ds : List Nat} → SumcheckTarget ds → SumcheckProver ds → Fp → List Fp → Bool
  | [], .leaf val, .done, claim, _ => claim == val
  | _ :: _, .round _ _ tgtNext, .step gp _ prvNext, claim, r :: rs =>
    (Poly.eval gp 0 + Poly.eval gp 1 == claim) &&
    verifySumcheckRounds (tgtNext r) (prvNext r) (Poly.eval gp r) rs
  | _ :: _, .round _ _ _, .step _ _ _, _, [] => false

theorem verifySumcheckRounds_step {d : Nat} {ds : List Nat}
    (gp : Poly) (hDeg : gp.length ≤ d + 1) (tgtNext : Fp → SumcheckTarget ds)
    (sentGp : Poly) (hSentDeg : sentGp.length ≤ d + 1) (prvNext : Fp → SumcheckProver ds)
    (claim r : Fp) (rs : List Fp) :
    verifySumcheckRounds (.round gp hDeg tgtNext) (.step sentGp hSentDeg prvNext) claim (r :: rs) =
      ((Poly.eval sentGp 0 + Poly.eval sentGp 1 == claim) &&
        verifySumcheckRounds (tgtNext r) (prvNext r) (Poly.eval sentGp r) rs) := rfl

/-- Completeness: on a well-formed target, the honest prover with the true claim is accepted on
    every challenge vector of the right length. -/
theorem honest_sumcheck_complete :
    ∀ {ds : List Nat} (tgt : SumcheckTarget ds), tgt.WellFormed → ∀ (rs : List Fp),
      rs.length = ds.length →
      verifySumcheckRounds tgt (honestSumcheckProver tgt) tgt.claimSum rs = true
  | [], .leaf _, _, _, _ => by
    simp [honestSumcheckProver, SumcheckTarget.claimSum, verifySumcheckRounds]
  | _ :: _, .round _ _ _, _, [], hLen => by simp at hLen
  | _ :: _, .round gp hDeg next, hWF, r :: rs, hLen => by
    obtain ⟨hCons, hNext⟩ := hWF.inv_round
    have ih := honest_sumcheck_complete (next r) (hNext r) rs (Nat.succ.inj hLen)
    rw [hCons r] at ih
    show verifySumcheckRounds (.round gp hDeg next) (.step gp hDeg (fun r => honestSumcheckProver (next r)))
      (Poly.eval gp 0 + Poly.eval gp 1) (r :: rs) = true
    rw [verifySumcheckRounds_step, ih]
    simp

private theorem pow_mul_sumDegrees_le (L a : Nat) :
    ∀ ds : List Nat,
      L ^ a * (sumDegrees ds * L ^ (ds.length - 1)) ≤ sumDegrees ds * L ^ (a + ds.length - 1)
  | [] => by simp [sumDegrees]
  | d :: ds => by
    have hE : a + (d :: ds).length - 1 = a + ((d :: ds).length - 1) := by
      simp only [List.length_cons]; omega
    rw [hE, Nat.pow_add, Nat.mul_left_comm]
    exact Nat.le_refl _

/-- Soundness of the multi-round sumcheck over `Fp61` against an adaptive prover.
    For every round-degree schedule `ds`, every well-formed target `tgt`, every prover strategy
    `prv`, every duplicate-free challenge pool `pool` and every false claim
    `claim ≠ tgt.claimSum`, the number of challenge vectors in `tuples pool |ds|` that the
    verifier accepts is at most `sumDegrees ds * |pool| ^ (|ds| - 1)`, i.e. the acceptance
    probability under uniform challenges is at most `sumDegrees ds / |pool|`.
    The proof is the standard round-by-round argument: if the prover's round polynomial differs
    from the true one, they agree on at most `d` challenges (`fp_poly_roots_le_deg`); otherwise
    the next claim is again false and the induction hypothesis applies. -/
theorem sumcheck_false_claim_accept_le (pool : List Fp) (hDist : Distinct pool) :
    ∀ {ds : List Nat} (tgt : SumcheckTarget ds), tgt.WellFormed →
      ∀ (prv : SumcheckProver ds) (claim : Fp), claim ≠ tgt.claimSum →
      countTrue (verifySumcheckRounds tgt prv claim) (tuples pool ds.length) ≤
        sumDegrees ds * pool.length ^ (ds.length - 1)
  | [], .leaf v, _, .done, claim, hFalse => by
    have hB : (claim == v) = false := beq_eq_false_iff_ne.mpr hFalse
    simp [tuples, countTrue, verifySumcheckRounds, hB]
  | d :: ds, .round trueGp hTrueDeg tgtNext, hWF, .step sentGp hSentDeg prvNext, claim, hFalse => by
    obtain ⟨hCons, hNext⟩ := hWF.inv_round
    have hFalse' : claim ≠ Poly.eval trueGp 0 + Poly.eval trueGp 1 := hFalse
    show countTrue _ (consAll pool (tuples pool ds.length)) ≤
      (d + sumDegrees ds) * pool.length ^ (ds.length + 1 - 1)
    rw [Nat.add_sub_cancel]
    by_cases hSumOk : Poly.eval sentGp 0 + Poly.eval sentGp 1 = claim
    · have hDiffLen : (Poly.sub sentGp trueGp).length ≤ d + 1 := by
        rw [Poly.sub_length]; exact Nat.max_le.mpr ⟨hSentDeg, hTrueDeg⟩
      have hDiffNz : Poly.NonzeroCoeffs (Poly.sub sentGp trueGp) := by
        by_cases hNz : Poly.NonzeroCoeffs (Poly.sub sentGp trueGp)
        · exact hNz
        · have h0 := Poly.eval_eq_zero_of_not_nonzero hNz 0
          have h1 := Poly.eval_eq_zero_of_not_nonzero hNz 1
          rw [Poly.eval_sub] at h0 h1
          rw [Fp.sub_eq_zero.mp h0, Fp.sub_eq_zero.mp h1] at hSumOk
          exact absurd hSumOk.symm hFalse'
      have hRootsLe := fp_poly_roots_le_deg d (Poly.sub sentGp trueGp) pool hDist hDiffLen hDiffNz
      have hTail : ∀ r ∈ pool, (Poly.eval (Poly.sub sentGp trueGp) r == 0) = false →
          countTrue (fun rs => verifySumcheckRounds (.round trueGp hTrueDeg tgtNext)
            (.step sentGp hSentDeg prvNext) claim (r :: rs)) (tuples pool ds.length) ≤
            sumDegrees ds * pool.length ^ (ds.length - 1) := by
        intro r _ hNotR
        have hNe0 : Poly.eval (Poly.sub sentGp trueGp) r ≠ 0 := beq_eq_false_iff_ne.mp hNotR
        have hValNe : Poly.eval sentGp r ≠ Poly.eval trueGp r := fun hEq =>
          hNe0 (by rw [Poly.eval_sub, hEq, Fp.sub_self])
        have hClaimNe : Poly.eval sentGp r ≠ (tgtNext r).claimSum := by
          rw [hCons r]; exact hValNe
        have ih := sumcheck_false_claim_accept_le pool hDist (tgtNext r) (hNext r) (prvNext r)
          (Poly.eval sentGp r) hClaimNe
        have hEqFn : (fun rs => verifySumcheckRounds (.round trueGp hTrueDeg tgtNext)
            (.step sentGp hSentDeg prvNext) claim (r :: rs)) =
            verifySumcheckRounds (tgtNext r) (prvNext r) (Poly.eval sentGp r) := by
          funext rs
          rw [verifySumcheckRounds_step, beq_iff_eq.mpr hSumOk, Bool.true_and]
        rw [hEqFn]; exact ih
      have hStep := countTrue_consAll_le pool (tuples pool ds.length)
        (fun r => Poly.eval (Poly.sub sentGp trueGp) r == 0)
        (verifySumcheckRounds (.round trueGp hTrueDeg tgtNext) (.step sentGp hSentDeg prvNext) claim)
        d (sumDegrees ds * pool.length ^ (ds.length - 1)) hRootsLe hTail
      have hTailAlg := pow_mul_sumDegrees_le pool.length 1 ds
      rw [Nat.pow_one, Nat.add_comm 1 ds.length, Nat.add_sub_cancel] at hTailAlg
      rw [tuples_length] at hStep
      rw [Nat.add_mul]
      omega
    · have hZero : countTrue (verifySumcheckRounds (.round trueGp hTrueDeg tgtNext)
          (.step sentGp hSentDeg prvNext) claim) (consAll pool (tuples pool ds.length)) = 0 := by
        apply countTrue_eq_zero_of_forall_false
        intro xs _
        cases xs with
        | nil => rfl
        | cons r rs =>
          rw [verifySumcheckRounds_step, beq_eq_false_iff_ne.mpr hSumOk, Bool.false_and]
      rw [hZero]; exact Nat.zero_le _

/-! ### Exact `ZCLB` `step_init_lane_from_eq` `|W| ≤ 128` & MLE Verification (`zero_copy_olab.rs:1064-1138`) -/

/-- Exact two's-complement signed `i16` little-endian decoder matching
    `i16::from_le_bytes([weights[2*idx], weights[2*idx+1]])` (`zero_copy_olab.rs:1119`). -/
def decodeSignedI16 (lo hi : UInt8) : Int :=
  let u := lo.toNat + 256 * hi.toNat
  if u < 32768 then (u : Int) else (u : Int) - 65536

/-- Stream and bound-check every signed `i16` weight in `[-128, 128]` (`zero_copy_olab.rs:1119-1122`). -/
def decodeBoundedWeights : List UInt8 → Option (List Int)
  | [] => some []
  | [_] => none
  | lo :: hi :: rest =>
    let w := decodeSignedI16 lo hi
    if -128 ≤ w ∧ w ≤ 128 then
      match decodeBoundedWeights rest with
      | none => none
      | some ws => some (w :: ws)
    else none

theorem decodeBoundedWeights_props :
    ∀ (bytes : List UInt8) (ws : List Int),
      decodeBoundedWeights bytes = some ws →
      bytes.length = 2 * ws.length ∧ ∀ w ∈ ws, w.natAbs ≤ 128
  | [], ws, h => by
    simp [decodeBoundedWeights] at h; subst h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | [_], _, h => by cases h
  | lo :: hi :: rest, ws, h => by
    dsimp only [decodeBoundedWeights] at h
    split at h
    · rename_i hRange
      cases hRec : decodeBoundedWeights rest with
      | none => rw [hRec] at h; cases h
      | some tail =>
        rw [hRec] at h
        injection h with hEqWs
        subst hEqWs
        have ih := decodeBoundedWeights_props rest tail hRec
        refine ⟨by simp [ih.1]; omega, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hInTail
        · omega
        · exact ih.2 w hInTail
    · cases h

/-- Construct a `k`-variable `MleTable` from a flat `2^k`-element list (matching `eval_mle_fp_bytes`). -/
def mleTableOfList : (k : Nat) → List Fp → Option (MleTable k)
  | 0, [v] => some (.leaf v)
  | 0, _ => none
  | k + 1, xs =>
    let half := 2 ^ k
    if xs.length == 2 * half then
      match mleTableOfList k (xs.take half), mleTableOfList k (xs.drop half) with
      | some lo, some hi => some (.branch lo hi)
      | _, _ => none
    else none

/-- Exact `ZCLB` `step_init_lane_from_eq` static-weight verifier (`zero_copy_olab.rs:1064-1138`):
    1. Verifies `weightsBytes.length = 2 * 2^vW` and decodes all `2^vW` signed `i16` weights;
    2. Rejects unless EVERY weight satisfies `-128 ≤ w ≤ 128` (`|w| ≤ 128`);
    3. Evaluates the multilinear extension `\tilde{W}(r_pt)` and checks `== expectedWEval`! -/
def verifyZclbStaticWeights
    (vW : Nat) (weightsBytes : List UInt8) (rPt : List Fp) (expectedWEval : Fp) :
    Option (List Int × MleTable vW) :=
  if weightsBytes.length == 2 * 2 ^ vW && rPt.length == vW then
    match decodeBoundedWeights weightsBytes with
    | none => none
    | some wInts =>
      match mleTableOfList vW (wInts.map Fp.ofInt) with
      | none => none
      | some wTbl =>
        if wTbl.eval rPt == expectedWEval then some (wInts, wTbl) else none
  else none

/-- **Apex Theorem 6D-1 — `ZCLB` `step_init_lane_from_eq` Proves `|W| ≤ 128` & Binds `w_eval`
    (`verifyZclbStaticWeights_enforces_w_bound_and_mle`)**:
    Closes the `|W| ≤ 128` boundary with ZERO external assumptions: any `weightsBytes` accepted by
    `ZCLB`'s `PHASE_INIT_LANE_FROM_EQ` step decodes to `2^vW` integers EVERY ONE OF WHICH satisfies
    `w.natAbs ≤ 128` AND evaluates at `rPt` to `expectedWEval`! -/
theorem verifyZclbStaticWeights_enforces_w_bound_and_mle
    {vW : Nat} {weightsBytes : List UInt8} {rPt : List Fp} {expectedWEval : Fp}
    {wInts : List Int} {wTbl : MleTable vW}
    (hOk : verifyZclbStaticWeights vW weightsBytes rPt expectedWEval = some (wInts, wTbl)) :
    wInts.length = 2 ^ vW ∧
    rPt.length = vW ∧
    (∀ w ∈ wInts, w.natAbs ≤ 128) ∧
    wTbl.eval rPt = expectedWEval := by
  unfold verifyZclbStaticWeights at hOk
  split at hOk
  · rename_i hHdr
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
    cases hDec : decodeBoundedWeights weightsBytes with
    | none => rw [hDec] at hOk; cases hOk
    | some ws =>
      rw [hDec] at hOk
      dsimp only at hOk
      have hProps := decodeBoundedWeights_props weightsBytes ws hDec
      cases hTbl : mleTableOfList vW (ws.map Fp.ofInt) with
      | none => rw [hTbl] at hOk; cases hOk
      | some tbl =>
        rw [hTbl] at hOk
        dsimp only at hOk
        split at hOk
        · rename_i hEv
          simp only [beq_iff_eq] at hEv
          injection hOk with hPair
          injection hPair with hWs hT
          subst hWs; subst hT
          exact ⟨by omega, hHdr.2, hProps.2, hEv⟩
        · cases hOk
  · cases hOk

/-! ### End-to-end: two-stage Schwartz-Zippel + sumcheck, `ZCLB` `|W| ≤ 128`, mod-`Q5` lift -/

/-- Round-degree schedule of `sumcheck.rs::verify_batch_sumcheck` (`v_p` degree-3 rounds,
    `v_k` degree-2 rounds, and `v_n` degree-2 rounds). -/
def shippedSumcheckDegrees (vP vK vN : Nat) : List Nat :=
  List.replicate vP 3 ++ List.replicate vK 2 ++ List.replicate vN 2

theorem sumDegrees_replicate : ∀ (n d : Nat), sumDegrees (List.replicate n d) = d * n
  | 0, d => by simp [sumDegrees]
  | n + 1, d => by
    simp only [List.replicate_succ, sumDegrees, sumDegrees_replicate n d]
    rw [Nat.mul_succ, Nat.add_comm]

theorem sumDegrees_append : ∀ (xs ys : List Nat), sumDegrees (xs ++ ys) = sumDegrees xs + sumDegrees ys
  | [], ys => by simp [sumDegrees]
  | x :: xs, ys => by simp only [List.cons_append, sumDegrees, sumDegrees_append xs ys, Nat.add_assoc]

theorem shippedSumcheckDegrees_sum (vP vK vN : Nat) :
    (shippedSumcheckDegrees vP vK vN).length = vP + vK + vN ∧
    sumDegrees (shippedSumcheckDegrees vP vK vN) = 3 * vP + 2 * vK + 2 * vN := by
  unfold shippedSumcheckDegrees
  refine ⟨by simp [Nat.add_assoc], ?_⟩
  simp only [sumDegrees_append, sumDegrees_replicate]

/-- Two-stage verifier over a challenge tape: the first `vOut` challenges are the
    Schwartz-Zippel point `τ` at which the claimed output table `lhsMle` is evaluated to form the
    sumcheck claim; the remaining challenges drive the multi-round sumcheck against the target
    `tgtForTau τ`. -/
def verifyTwoStageMatrixSumcheck
    {vOut : Nat} {ds : List Nat}
    (lhsMle : MleTable vOut)
    (tgtForTau : List Fp → SumcheckTarget ds)
    (prvForTau : List Fp → SumcheckProver ds)
    (tape : List Fp) : Bool :=
  let tau := tape.take vOut
  let rSc := tape.drop vOut
  verifySumcheckRounds (tgtForTau tau) (prvForTau tau) (lhsMle.eval tau) rSc

private def appendAll (xs ys : List (List Fp)) : List (List Fp) :=
  match xs with
  | [] => []
  | x :: rest => ys.map (x ++ ·) ++ appendAll rest ys

private theorem appendAll_append (xs ys zs : List (List Fp)) :
    appendAll (xs ++ ys) zs = appendAll xs zs ++ appendAll ys zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, appendAll, ih, List.append_assoc]

private theorem appendAll_map_cons (r : Fp) (ts us : List (List Fp)) :
    appendAll (ts.map (r :: ·)) us = (appendAll ts us).map (r :: ·) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, appendAll, ih, List.map_append, List.map_map]
    rfl

private theorem appendAll_consAll (pool : List Fp) (ts us : List (List Fp)) :
    appendAll (consAll pool ts) us = consAll pool (appendAll ts us) := by
  induction pool with
  | nil => rfl
  | cons r rs ih => simp only [consAll, appendAll_append, appendAll_map_cons, ih]

private theorem tuples_add (pool : List Fp) :
    ∀ (a b : Nat), tuples pool (a + b) = appendAll (tuples pool a) (tuples pool b)
  | 0, b => by simp [tuples, appendAll]
  | a + 1, b => by
    rw [Nat.add_right_comm]
    show consAll pool (tuples pool (a + b)) = appendAll (consAll pool (tuples pool a)) (tuples pool b)
    rw [tuples_add pool a b, appendAll_consAll]

private theorem countTrue_appendAll_le
    (taus rScs : List (List Fp))
    (badTau : List Fp → Bool) (ok : List Fp → Bool) (dTau bSc : Nat)
    (hTau : countTrue badTau taus ≤ dTau)
    (hSc : ∀ tau ∈ taus, badTau tau = false → countTrue (fun r => ok (tau ++ r)) rScs ≤ bSc) :
    countTrue ok (appendAll taus rScs) ≤ dTau * rScs.length + taus.length * bSc := by
  have hAux : ∀ ts : List (List Fp),
      (∀ tau ∈ ts, badTau tau = false → countTrue (fun r => ok (tau ++ r)) rScs ≤ bSc) →
      countTrue ok (appendAll ts rScs) ≤ countTrue badTau ts * rScs.length + ts.length * bSc := by
    intro ts
    induction ts with
    | nil => intro _; simp [appendAll, countTrue]
    | cons tau rest ih =>
      intro hS
      have ihR := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      dsimp only [appendAll, countTrue, List.length_cons]
      rw [countTrue_append, countTrue_map]
      cases hb : badTau tau with
      | true =>
        simp only [↓reduceIte]
        have hAll := countTrue_le_length (fun r => ok (tau ++ r)) rScs
        have h1 : (1 + countTrue badTau rest) * rScs.length =
            rScs.length + countTrue badTau rest * rScs.length := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : (rest.length + 1) * bSc = rest.length * bSc + bSc := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hGood := hS tau (List.mem_cons_self ..) hb
        have h2 : (rest.length + 1) * bSc = rest.length * bSc + bSc := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  have h1 := hAux taus hSc
  have hMulLe : countTrue badTau taus * rScs.length ≤ dTau * rScs.length :=
    Nat.mul_le_mul_right _ hTau
  omega

private theorem mul_pow_pred_mul_pow_le (L v n : Nat) :
    v * L ^ (v - 1) * L ^ n ≤ v * L ^ (v + n - 1) := by
  cases v with
  | zero => simp
  | succ v =>
    have hE : v + 1 + n - 1 = v + 1 - 1 + n := by omega
    rw [Nat.mul_assoc, ← Nat.pow_add, hE]
    exact Nat.le_refl _

/-- Two-stage soundness bound over all challenge tapes in `tuples fpAll (vOut + |ds|)`.
    Hypotheses: the claimed output table `lhsMle` differs from the true output table `rhsMle`;
    for every `τ` the sumcheck target is well-formed and sums to `rhsMle.eval τ`. The prover
    strategy `prvForTau` is arbitrary and may depend on `τ`. Conclusion: out of
    `p61 ^ (vOut + |ds|)` tapes, at most `(vOut + sumDegrees ds) * p61 ^ (vOut + |ds| - 1)` are
    accepted, i.e. the soundness error is at most `(vOut + sumDegrees ds) / p61`. The first term
    is multilinear Schwartz-Zippel for `τ` (`mle_false_matrix_caught`); the second is the
    sumcheck bound (`sumcheck_false_claim_accept_le`) for every `τ` at which the tables differ. -/
theorem two_stage_matrix_sumcheck_soundness
    {vOut : Nat} {ds : List Nat}
    (lhsMle rhsMle : MleTable vOut)
    (tgtForTau : List Fp → SumcheckTarget ds)
    (prvForTau : List Fp → SumcheckProver ds)
    (hTargetWF : ∀ tau, (tgtForTau tau).WellFormed)
    (hTargetTrue : ∀ tau, (tgtForTau tau).claimSum = rhsMle.eval tau)
    (hMatrixFalse : lhsMle ≠ rhsMle) :
    (tuples fpAll (vOut + ds.length)).length = p61 ^ (vOut + ds.length) ∧
    countTrue (verifyTwoStageMatrixSumcheck lhsMle tgtForTau prvForTau)
        (tuples fpAll (vOut + ds.length)) ≤
      (vOut + sumDegrees ds) * p61 ^ (vOut + ds.length - 1) := by
  refine ⟨by rw [tuples_length, fpAll_spec.1], ?_⟩
  have hSz := (mle_false_matrix_caught lhsMle rhsMle hMatrixFalse).2
  have hScGood : ∀ tau ∈ tuples fpAll vOut, (lhsMle.eval tau == rhsMle.eval tau) = false →
      countTrue (fun r => verifyTwoStageMatrixSumcheck lhsMle tgtForTau prvForTau (tau ++ r))
        (tuples fpAll ds.length) ≤ sumDegrees ds * p61 ^ (ds.length - 1) := by
    intro tau hTauMem hNeB
    have hTauLen : tau.length = vOut := mem_tuples_length fpAll vOut tau hTauMem
    have hClaimNe : lhsMle.eval tau ≠ (tgtForTau tau).claimSum := by
      rw [hTargetTrue tau]; exact beq_eq_false_iff_ne.mp hNeB
    have hScBnd := sumcheck_false_claim_accept_le fpAll fpAll_spec.2
      (tgtForTau tau) (hTargetWF tau) (prvForTau tau) (lhsMle.eval tau) hClaimNe
    rw [fpAll_spec.1] at hScBnd
    have hEqFn : (fun r => verifyTwoStageMatrixSumcheck lhsMle tgtForTau prvForTau (tau ++ r)) =
        verifySumcheckRounds (tgtForTau tau) (prvForTau tau) (lhsMle.eval tau) := by
      funext r
      unfold verifyTwoStageMatrixSumcheck
      rw [List.take_left' hTauLen, List.drop_left' hTauLen]
    rw [hEqFn]; exact hScBnd
  have hComb := countTrue_appendAll_le (tuples fpAll vOut) (tuples fpAll ds.length)
    (fun tau => lhsMle.eval tau == rhsMle.eval tau)
    (verifyTwoStageMatrixSumcheck lhsMle tgtForTau prvForTau)
    (vOut * p61 ^ (vOut - 1)) (sumDegrees ds * p61 ^ (ds.length - 1))
    hSz hScGood
  rw [tuples_length, tuples_length, fpAll_spec.1] at hComb
  have h1 := mul_pow_pred_mul_pow_le p61 vOut ds.length
  have h2 := pow_mul_sumDegrees_le p61 vOut ds
  rw [tuples_add, Nat.add_mul]
  omega

/-- Specialization to a schedule of `v_k` quadratic rounds (one inner-dimension sumcheck) and
    `v_p + v_m + v_n` output coordinates: soundness error at most
    `(v_p + v_m + v_n + 2 v_k) / p61`. -/
theorem k_only_sumcheck_error_bound
    (vP vM vK vN : Nat)
    (lhsMle rhsMle : MleTable (vP + vM + vN))
    (tgtForTau : List Fp → SumcheckTarget (List.replicate vK 2))
    (prvForTau : List Fp → SumcheckProver (List.replicate vK 2))
    (hTargetWF : ∀ tau, (tgtForTau tau).WellFormed)
    (hTargetTrue : ∀ tau, (tgtForTau tau).claimSum = rhsMle.eval tau)
    (hMatrixFalse : lhsMle ≠ rhsMle) :
    (tuples fpAll (vP + vM + vN + vK)).length = p61 ^ (vP + vM + vN + vK) ∧
    countTrue (verifyTwoStageMatrixSumcheck lhsMle tgtForTau prvForTau)
        (tuples fpAll (vP + vM + vN + vK)) ≤
      (vP + vM + vN + 2 * vK) * p61 ^ (vP + vM + vN + vK - 1) := by
  have hMain := two_stage_matrix_sumcheck_soundness lhsMle rhsMle tgtForTau prvForTau
    hTargetWF hTargetTrue hMatrixFalse
  rw [List.length_replicate, sumDegrees_replicate] at hMain
  exact hMain

/-- Specialization to the shipped `sumcheck.rs` schedule (`v_p` cubic rounds, then `v_k + v_n`
    quadratic rounds) with `vOut` output coordinates: soundness error at most
    `(vOut + 3 v_p + 2 v_k + 2 v_n) / p61`. -/
theorem shipped_batch_sumcheck_error_bound
    (vOut vP vK vN : Nat)
    (lhsMle rhsMle : MleTable vOut)
    (tgtForTau : List Fp → SumcheckTarget (shippedSumcheckDegrees vP vK vN))
    (prvForTau : List Fp → SumcheckProver (shippedSumcheckDegrees vP vK vN))
    (hTargetWF : ∀ tau, (tgtForTau tau).WellFormed)
    (hTargetTrue : ∀ tau, (tgtForTau tau).claimSum = rhsMle.eval tau)
    (hMatrixFalse : lhsMle ≠ rhsMle) :
    (tuples fpAll (vOut + (vP + vK + vN))).length = p61 ^ (vOut + (vP + vK + vN)) ∧
    countTrue (verifyTwoStageMatrixSumcheck lhsMle tgtForTau prvForTau)
        (tuples fpAll (vOut + (vP + vK + vN))) ≤
      (vOut + (3 * vP + 2 * vK + 2 * vN)) * p61 ^ (vOut + (vP + vK + vN) - 1) := by
  have hMain := two_stage_matrix_sumcheck_soundness lhsMle rhsMle tgtForTau prvForTau
    hTargetWF hTargetTrue hMatrixFalse
  rw [(shippedSumcheckDegrees_sum vP vK vN).1, (shippedSumcheckDegrees_sum vP vK vN).2] at hMain
  exact hMain

/-! ### Output tensors as multilinear tables -/

/-- Little-endian `v`-bit encoding of a natural number. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | v + 1, i => (i % 2 == 1) :: natToBits v (i / 2)

/-- Little-endian bit decoding. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem natToBits_length : ∀ (v i : Nat), (natToBits v i).length = v
  | 0, _ => rfl
  | v + 1, i => by simp [natToBits, natToBits_length v (i / 2)]

theorem bitsToNat_natToBits : ∀ (v i : Nat), i < 2 ^ v → bitsToNat (natToBits v i) = i
  | 0, i, h => by
    rw [Nat.pow_zero] at h
    have hi : i = 0 := by omega
    subst hi; rfl
  | v + 1, i, h => by
    have hHalf : i / 2 < 2 ^ v := by rw [Nat.pow_succ] at h; omega
    simp only [natToBits, bitsToNat, bitsToNat_natToBits v (i / 2) hHalf]
    split <;> rename_i hc <;> simp at hc <;> omega

/-- The multilinear table whose Boolean-cube values are given by `f`. -/
def MleTable.ofFun : (k : Nat) → (List Bool → Fp) → MleTable k
  | 0, f => .leaf (f [])
  | k + 1, f => .branch (ofFun k (fun bs => f (false :: bs))) (ofFun k (fun bs => f (true :: bs)))

theorem MleTable.atBool_ofFun :
    ∀ (k : Nat) (f : List Bool → Fp) (bs : List Bool), bs.length = k → (ofFun k f).atBool bs = f bs
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | k + 1, f, false :: bs, h => atBool_ofFun k (fun bs => f (false :: bs)) bs (Nat.succ.inj h)
  | k + 1, f, true :: bs, h => atBool_ofFun k (fun bs => f (true :: bs)) bs (Nat.succ.inj h)

/-- Zero-padded cell lookup for a `P × M × N` tensor: indices outside the tensor read as `0`. -/
def padCell {P M N : Nat} (f : Fin P → Fin M → Fin N → Int) (p m n : Nat) : Int :=
  if h : p < P ∧ m < M ∧ n < N then f ⟨p, h.1⟩ ⟨m, h.2.1⟩ ⟨n, h.2.2⟩ else 0

/-- Multilinear table over `vP + vM + vN` variables of a (padded) output tensor reduced into
    `Fp61`: the first `vP` Boolean variables are the little-endian bits of the projection index
    `p`, the next `vM` those of the row `m`, the last `vN` those of the column `n`. -/
def outputMle (vP vM vN : Nat) (cell : Nat → Nat → Nat → Int) : MleTable (vP + vM + vN) :=
  MleTable.ofFun (vP + vM + vN) (fun bs =>
    Fp.ofInt (cell (bitsToNat (bs.take vP)) (bitsToNat ((bs.drop vP).take vM))
      (bitsToNat ((bs.drop vP).drop vM))))

theorem outputMle_atBool (vP vM vN : Nat) (cell : Nat → Nat → Nat → Int) (p m n : Nat)
    (hp : p < 2 ^ vP) (hm : m < 2 ^ vM) (hn : n < 2 ^ vN) :
    (outputMle vP vM vN cell).atBool (natToBits vP p ++ (natToBits vM m ++ natToBits vN n)) =
      Fp.ofInt (cell p m n) := by
  unfold outputMle
  rw [MleTable.atBool_ofFun (vP + vM + vN) _ (natToBits vP p ++ (natToBits vM m ++ natToBits vN n))
    (by simp [natToBits_length, Nat.add_assoc])]
  rw [List.take_left' (natToBits_length vP p), List.drop_left' (natToBits_length vP p),
    List.take_left' (natToBits_length vM m), List.drop_left' (natToBits_length vM m),
    bitsToNat_natToBits vP p hp, bitsToNat_natToBits vM m hm, bitsToNat_natToBits vN n hn]

/-- Equal output tables force every in-range cell to agree modulo `p61`. -/
theorem outputMle_eq_cells_mod {vP vM vN : Nat} {c₁ c₂ : Nat → Nat → Nat → Int}
    (hEq : outputMle vP vM vN c₁ = outputMle vP vM vN c₂) (p m n : Nat)
    (hp : p < 2 ^ vP) (hm : m < 2 ^ vM) (hn : n < 2 ^ vN) :
    c₁ p m n % (p61 : Int) = c₂ p m n % (p61 : Int) := by
  have hAt := congrArg (fun t => MleTable.atBool t (natToBits vP p ++ (natToBits vM m ++ natToBits vN n))) hEq
  rw [outputMle_atBool vP vM vN c₁ p m n hp hm hn, outputMle_atBool vP vM vN c₂ p m n hp hm hn] at hAt
  exact Fp.ofInt_eq_iff.mp hAt

/-- Claimed output cell `Y_c + Q5 * Z_wrap` read from the canonical `Fp61` wire words. -/
def claimedOutputCell {P M N : Nat} (Yc Zwrap : Fin P → Fin M → Fin N → UInt64) :
    Fin P → Fin M → Fin N → Int :=
  fun p m n => ((Yc p m n).toNat : Int) + (Q5 : Int) * ((Zwrap p m n).toNat : Int)

/-- Exact integer product cell `(B_c · W)[p, m, n]` with centered-decoded `B_c`. -/
def exactProductCell {P M K N : Nat} (Bc : Fin P → Fin M → Vector UInt64 K)
    (W : Fin P → Fin N → Vector Int K) : Fin P → Fin M → Fin N → Int :=
  fun p m n => intDot ((Bc p m).toList.map decodeCenteredFp61) (W p n).toList

/-- End-to-end soundness of `SETTLE_FROM_BATCH_SUMCHECK`.
    Assumptions:
    1. `settleFromBatchSumcheckGuard` accepted, which pins `BPS2` and `ZCLB` to
       `(modelRoot, promptRoot, responseRoot)` and fixes `2^vM = M`, `2^vK = K`, `2^vN = N`;
       the projection count satisfies `P ≤ 2^vP`.
    2. `ZCLB`'s `verifyZclbStaticWeights` accepted the weight bytes; every weight entry used in
       `W` is one of the decoded weights (`hWFromFlat`). The bound `|W| ≤ 128` is derived from
       the decoder, not assumed.
    3. The `verify_staged_io_matrices` range checks hold: `|B_c| ≤ H5`, `Y_c < Q5`,
       `|Z_wrap| ≤ zMax`.
    4. For every `τ`, the sumcheck target is well-formed and sums to the multilinear extension of
       the exact product tensor `B_c · W` (reduced into `Fp61`) at `τ`. The target itself is
       abstract: this hypothesis states that the summand the sumcheck runs over is the correct
       one for the product, it is not derived from a concrete summand polynomial here.
    5. Some output cell is wrong: `Y_c ≠ (B_c · W) mod Q5` or `Z_wrap ≠ (B_c · W) / Q5`.
    Conclusion: the roots are pinned, `|W| ≤ 128` holds entrywise, and the two-stage verifier,
    run with the claimed output table built from `(Y_c, Z_wrap)` and an arbitrary prover,
    accepts at most `(vOut + sumDegrees ds) * p61 ^ (vOut + |ds| - 1)` of the
    `p61 ^ (vOut + |ds|)` challenge tapes, where `vOut = vP + vM + vN`. The output tables are
    constructed concretely (`outputMle`), and their inequality is derived from the wrong cell via
    the exact mod-`Q5` lift (`batch_matrix_lift_sound`). -/
theorem end_to_end_batch_settlement_sound
    {P M K N : Nat} {ds : List Nat}
    (hKLe : K ≤ 2 ^ maxVk)
    (pinnedVerifier modelRoot promptRoot responseRoot : Digest32)
    (bpsc : Bps2SessionView) (zclb : ZclbOpeningView)
    (hGuard : settleFromBatchSumcheckGuard pinnedVerifier modelRoot promptRoot responseRoot
                M K N bpsc zclb = true)
    (hPLe : P ≤ 2 ^ bpsc.vP.toNat)
    (weightsBytes : List UInt8) (rPtFp : List Fp) (wEvalFp : Fp)
    (wFlat : List Int) (wMle : MleTable zclb.vW.toNat)
    (hZclbW : verifyZclbStaticWeights zclb.vW.toNat weightsBytes rPtFp wEvalFp = some (wFlat, wMle))
    (Bc : Fin P → Fin M → Vector UInt64 K)
    (W : Fin P → Fin N → Vector Int K)
    (hWFromFlat : ∀ p n (k : Fin K), (W p n)[k] ∈ wFlat)
    (Yc Zwrap : Fin P → Fin M → Fin N → UInt64)
    (hBIn : ∀ p m (k : Fin K), inSignedBound H5 (Bc p m)[k] = true)
    (hYIn : ∀ p m n, inUnsignedBound (Q5 - 1) (Yc p m n) = true)
    (hZIn : ∀ p m n, inSignedBound zMax (Zwrap p m n) = true)
    (tgtForTau : List Fp → SumcheckTarget ds)
    (prvForTau : List Fp → SumcheckProver ds)
    (hTargetWF : ∀ tau, (tgtForTau tau).WellFormed)
    (hTargetTrue : ∀ tau, (tgtForTau tau).claimSum =
      (outputMle bpsc.vP.toNat bpsc.vM.toNat bpsc.vN.toNat (padCell (exactProductCell Bc W))).eval tau)
    (hForgedOutput : ∃ p m n,
      ((Yc p m n).toNat : Int) ≠ exactProductCell Bc W p m n % (Q5 : Int) ∨
      decodeCenteredFp61 (Zwrap p m n) ≠ exactProductCell Bc W p m n / (Q5 : Int)) :
    bpsc.weightRoot = modelRoot ∧
    bpsc.batchBRoot = promptRoot ∧
    bpsc.batchYRoot = responseRoot ∧
    (∀ p n (k : Fin K), ((W p n)[k]).natAbs ≤ 128) ∧
    (tuples fpAll (bpsc.vP.toNat + bpsc.vM.toNat + bpsc.vN.toNat + ds.length)).length =
      p61 ^ (bpsc.vP.toNat + bpsc.vM.toNat + bpsc.vN.toNat + ds.length) ∧
    countTrue
        (verifyTwoStageMatrixSumcheck
          (outputMle bpsc.vP.toNat bpsc.vM.toNat bpsc.vN.toNat (padCell (claimedOutputCell Yc Zwrap)))
          tgtForTau prvForTau)
        (tuples fpAll (bpsc.vP.toNat + bpsc.vM.toNat + bpsc.vN.toNat + ds.length)) ≤
      (bpsc.vP.toNat + bpsc.vM.toNat + bpsc.vN.toNat + sumDegrees ds) *
        p61 ^ (bpsc.vP.toNat + bpsc.vM.toNat + bpsc.vN.toNat + ds.length - 1) := by
  have hBind := settleFromBatchSumcheck_binds_model_prompt_response
    pinnedVerifier modelRoot promptRoot responseRoot M K N bpsc zclb hGuard
  obtain ⟨_, _, _, _, _, _, hDimM, _, hDimN, hWr, _, hBr, hYr, _⟩ := hBind
  have hWProps := verifyZclbStaticWeights_enforces_w_bound_and_mle hZclbW
  have hWIn : ∀ p n (k : Fin K), ((W p n)[k]).natAbs ≤ 128 :=
    fun p n k => hWProps.2.2.1 _ (hWFromFlat p n k)
  have hMleNe :
      outputMle bpsc.vP.toNat bpsc.vM.toNat bpsc.vN.toNat (padCell (claimedOutputCell Yc Zwrap)) ≠
      outputMle bpsc.vP.toNat bpsc.vM.toNat bpsc.vN.toNat (padCell (exactProductCell Bc W)) := by
    intro hMleEq
    have hCong : ∀ (p : Fin P) (m : Fin M) (n : Fin N),
        (((Yc p m n).toNat : Int) + (Q5 : Int) * ((Zwrap p m n).toNat : Int)) % (p61 : Int) =
        (intDot ((Bc p m).toList.map decodeCenteredFp61) (W p n).toList) % (p61 : Int) := by
      intro p m n
      have hCell := outputMle_eq_cells_mod hMleEq p.val m.val n.val
        (Nat.lt_of_lt_of_le p.isLt hPLe) (Nat.lt_of_lt_of_le m.isLt hDimM) (Nat.lt_of_lt_of_le n.isLt hDimN)
      have hIn : p.val < P ∧ m.val < M ∧ n.val < N := ⟨p.isLt, m.isLt, n.isLt⟩
      simp only [padCell, hIn, and_self, dite_true] at hCell
      exact hCell
    have hExact := batch_matrix_lift_sound hKLe Bc W Yc Zwrap hBIn hWIn hYIn hZIn hCong
    obtain ⟨p, m, n, hBadY | hBadZ⟩ := hForgedOutput
    · exact hBadY (hExact p m n).1
    · exact hBadZ (hExact p m n).2
  have hSound := two_stage_matrix_sumcheck_soundness _ _ tgtForTau prvForTau
    hTargetWF hTargetTrue hMleNe
  exact ⟨hWr, hBr, hYr, hWIn, hSound.1, hSound.2⟩

/-! ## 7. Compile-Time Pinned Axiom Audit (`#guard_msgs`, Zero `Lean.ofReduceBool`!) -/

/-- info: 'Dreggference.BatchSumcheckSound.p61_is_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p61_is_prime

/-- info: 'Dreggference.BatchSumcheckSound.Fp.mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fp.mul_eq_zero

/-- info: 'Dreggference.BatchSumcheckSound.fp_poly_roots_le_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp_poly_roots_le_deg

/-- info: 'Dreggference.BatchSumcheckSound.reduceDeg2_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduceDeg2_exact

/-- info: 'Dreggference.BatchSumcheckSound.reduceDeg3_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduceDeg3_exact

/-- info: 'Dreggference.BatchSumcheckSound.mle_false_matrix_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mle_false_matrix_caught

/-- info: 'Dreggference.BatchSumcheckSound.honest_sumcheck_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honest_sumcheck_complete

/-- info: 'Dreggference.BatchSumcheckSound.sumcheck_false_claim_accept_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sumcheck_false_claim_accept_le

/-- info: 'Dreggference.BatchSumcheckSound.verifyZclbStaticWeights_enforces_w_bound_and_mle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms verifyZclbStaticWeights_enforces_w_bound_and_mle

/-- info: 'Dreggference.BatchSumcheckSound.k_only_sumcheck_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms k_only_sumcheck_error_bound

/-- info: 'Dreggference.BatchSumcheckSound.mle_nonzero_roots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mle_nonzero_roots_le

/-- info: 'Dreggference.BatchSumcheckSound.two_stage_matrix_sumcheck_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_stage_matrix_sumcheck_soundness

/-- info: 'Dreggference.BatchSumcheckSound.shipped_batch_sumcheck_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shipped_batch_sumcheck_error_bound

/-- info: 'Dreggference.BatchSumcheckSound.outputMle_eq_cells_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outputMle_eq_cells_mod

/-- info: 'Dreggference.BatchSumcheckSound.end_to_end_batch_settlement_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms end_to_end_batch_settlement_sound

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
