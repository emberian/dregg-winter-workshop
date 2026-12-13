-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Dsl
import Dsig.Crypto.PikkuFoldSound
import Dsig.Tactics.StdAxioms

/-!
# Single-Source Lean-Emitted Post-Quantum EVM Verifier (`Dreggference.Evm.PikkuFoldVerifier`)

Emits `PikkuFoldVerifier.bin` (`< 24,576 B` EIP-170, zero BN254 curves, zero Groth16 trusted setup,
zero `solc`) verifying `Standard128` (`>= 128.2b` quantum Core-SVP) `TTRP-PikkuFold` Keccak-256
(`PKFK`) proofs in a single Ethereum transaction!

## Native EVM Optimizations
1. **4-Lane SWAR `uint256` Modular `ADD`/`SUB` Packing (`4 x 49-bit` lanes inside `4 x 64-bit` slots)**:
   - Every `K_8 = F_{q_49}[Y] / (Y^8 - w32)` element (`q_49 = 2^49 - 2911`) packs into **two**
     `uint256` words (`lo = [a0, a1, a2, a3]`, `hi = [a4, a5, a6, a7]`) with **15 guard bits per lane**.
   - `add4` and `sub4` execute branchlessly across 4 lanes simultaneously (borrow-free even in `Nat`!).
   - Trace-dual Rademacher accumulation `h_t[c] = sum_{j=0}^{31} ±mu[t][j]` accumulates all 32 rows
     into 64 4-lane SWAR words via a 16-entry nibble LUT with **zero reductions inside the inner
     loop** (`32 * q_49 < 2^54 < 2^64`), followed by one branchless 4-lane SWAR reduction.
2. **Native `8-gas MULMOD` (`0x09`) & `30-gas KECCAK256` (`0x20`)**:
   - Karatsuba `K_8` multiplication (`34` `MULMOD`s), 16-pt radix-2 negacyclic CRT, 384-bit dual-Keccak
     Fiat-Shamir duplex transcript, Kronecker-TT MLE, and exact float-free Q16 `||c||_op <= 18.0` check.
3. **Direct `IDreggFiProofVerifier` Interface (`verifyReceipt(bytes32,bytes32,bytes)`)**:
   - Enforces non-zero sentinels (`vkDigest != 0`, `statementsRoot != 0`), `Standard128` `PKFK`
     envelope integrity, and full cryptographic soundness with zero classical registrar key.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

/-! ## 1. Exact `F_{q_49}` & 4-Lane SWAR Constants -/

def pkfQ49 : Nat := (1 <<< 49) - 2911             -- 562949953418401 (== Dsig.Crypto.PikkuFoldSound.q49)
def pkfQ49C : Nat := 2911
def pkfQ49Mask : Nat := (1 <<< 49) - 1
def pkfMask64 : Nat := (1 <<< 64) - 1
def pkfMask32 : Nat := (1 <<< 32) - 1
def pkfMask15 : Nat := (1 <<< 15) - 1

def pkfW32 : Nat := Dsig.Crypto.PikkuFoldSound.w32Q49
def pkfW16 : Nat := Dsig.Crypto.PikkuFoldSound.w16Q49
def pkfW32Inv : Nat := 254362286557914
def pkfW16Inv : Nat := (pkfW32Inv * pkfW32Inv) % pkfQ49
def pkfInv16 : Nat := 527765581329751
def pkfInv2 : Nat := 281474976709201

def pkfOp18MaxSq : Nat := Dsig.Crypto.PikkuFoldSound.op18Q16MaxSq.toNat -- (18 * 65536 - 57)^2
def pkfCosBias : Nat := 1 <<< 32                  -- 2^32 per-lane bias for signed Q16 sum
def pkfCosBias80 : Nat := 80 * pkfCosBias

def pkfBitrev4Packed : Nat := 0xF7B3D591E6A2C480
def pkfInvOdd16Packed : Nat := 0xF5397DB1F5397DB1

/-- Exact `Standard128` Keccak-256 initial FS digest words (`Jaune.Bytes.keccak`). -/
def pkfFsInitH0Word : Word :=
  keccak256Word (asciiBytes "dsig/pikkufold-fs/v1/lo" ++ [1] ++ asciiBytes "dsig/ttrp-pikkufold-keccak/v1")

def pkfFsInitH1Top16Word : Word :=
  let w := keccak256Word (asciiBytes "dsig/pikkufold-fs/v1/hi" ++ [1] ++ asciiBytes "dsig/ttrp-pikkufold-keccak/v1")
  (w >>> 128) <<< 128

/-- Exact epoch-0 zero-accumulator Keccak-256 digests (`keccak256("dsig/pka-{u,cm}-acc/v1" || 0^N)`). -/
def pkfZeroUAccDig : Word :=
  BitVec.ofNat 256 0x2ac06f5063aabd8059c330cb8d1d76225500fed18569589ea4bb116eb35fa590

def pkfZeroCmAccDigK4 : Word :=
  BitVec.ofNat 256 0xe985ae28b2fa030a3c8ae7f8b2f90404625ed526c9512b946f6302501128165c

def pkfZeroCmAccDigK5 : Word :=
  BitVec.ofNat 256 0xa8ea7406eb4cdef68a8c0f016ba08e9bb1f68cd0b0220bc8f4a47aeb067ccd2f

def pkfZeroCmAccDigK6 : Word :=
  BitVec.ofNat 256 0x834dc1cd2235dbede7c4c2ac7f1d7a87dba24e822719394e212e9a25eba002a1

/-- Replicate a 64-bit lane constant across all 4 lanes of a 256-bit word. -/
def swarRep4 (lane : Nat) : Nat :=
  lane + (lane <<< 64) + (lane <<< 128) + (lane <<< 192)

def swarQ49_4 : Nat := swarRep4 pkfQ49
def swarC49_4 : Nat := swarRep4 pkfQ49C
def swarBit49_4 : Nat := swarRep4 (1 <<< 49)
def swarMask49_4 : Nat := swarRep4 pkfQ49Mask
def swarMask15_4 : Nat := swarRep4 pkfMask15

/-- Pack 4 64-bit lanes `(l0, l1, l2, l3)` into one 256-bit SWAR word. -/
def swarPack4 (l0 l1 l2 l3 : Nat) : Nat :=
  l0 + (l1 <<< 64) + (l2 <<< 128) + (l3 <<< 192)

/-- Extract 64-bit lane `i ∈ {0, 1, 2, 3}` from a 256-bit SWAR word. -/
def swarLane (w : Nat) (i : Nat) : Nat :=
  (w >>> (64 * i)) % (1 <<< 64)

/-- Borrow-free branchless 4-lane SWAR modular wrap `(v + (ov >> 49) * 2911) - ov` for `v < 2 * q_49`. -/
def swarWrap4Spec (s : Nat) : Nat :=
  let ov := (s + swarC49_4) &&& swarBit49_4
  (s + (ov >>> 49) * pkfQ49C) - ov

/-- Pure-Lean model of the EVM branchless 4-lane SWAR modular addition mod `q_49`. -/
def swarAdd4Spec (a b : Nat) : Nat :=
  swarWrap4Spec (a + b)

/-- Pure-Lean model of the EVM branchless 4-lane SWAR modular subtraction mod `q_49`. -/
def swarSub4Spec (a b : Nat) : Nat :=
  swarWrap4Spec ((a + swarQ49_4) - b)

/-- Pure-Lean model of the EVM branchless 4-lane SWAR reduction for unreduced 32-term sums `< 32 * q_49`. -/
def swarReduce4Spec (s : Nat) : Nat :=
  let lo := s &&& swarMask49_4
  let hi := (s >>> 49) &&& swarMask15_4
  swarWrap4Spec (lo + hi * pkfQ49C)

/-! ## 2. Kernel-Checked SWAR Algebraic Soundness Theorems & Negative Teeth -/

private theorem land_bit49_lane (x : Nat) :
    x &&& (1 <<< 49) = if (x / (1 <<< 49)) % 2 = 1 then (1 <<< 49) else 0 := by
  have hsh : (1 <<< 49 : Nat) = 2 ^ 49 := by decide
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : i = 49
  · subst hi
    rw [decide_eq_true rfl, Bool.and_true]
    by_cases hb : (x / 2 ^ 49) % 2 = 1
    · rw [ite_eq_left hb]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hb]
    · rw [ite_eq_right hb]
      have h0 : (x / 2 ^ 49) % 2 = 0 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]
  · have hne : decide (49 = i) = false := decide_eq_false (fun h => hi h.symm)
    rw [hne, Bool.and_false]
    split
    · rw [Nat.testBit_two_pow, hne]
    · simp

private theorem land_mask_pow (x k : Nat) :
    x &&& ((1 <<< k) - 1) = x % (1 <<< k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.and_two_pow_sub_one_eq_mod x k

private theorem testBit_add_mul_two_pow (a b k i : Nat) (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [Nat.testBit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hik : i < k
  · rw [ite_eq_left hik]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hge1 : 1 ≤ k - i := by omega
    have h2div : 2 ∣ 2 ^ (k - i) := ⟨2 ^ (k - i - 1), by
      have : 2 * 2 ^ (k - i - 1) = 2 ^ (1 + (k - i - 1)) := by rw [Nat.pow_add, Nat.pow_one]
      rw [this, Nat.add_sub_cancel' hge1]⟩
    obtain ⟨m, hm⟩ := h2div
    have hmul : a + b * 2 ^ k = a + (b * (2 * m)) * 2 ^ i := by
      rw [hsplit, hm, ← Nat.mul_assoc, Nat.mul_right_comm]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hmod2 : (a / 2 ^ i + b * (2 * m)) % 2 = (a / 2 ^ i) % 2 := by
      have : b * (2 * m) = 2 * (b * m) := by rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [this, Nat.add_mul_mod_self_left]
    rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod2]
  · rw [ite_eq_right hik]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem pack4_testBit (a0 a1 a2 a3 : Nat)
    (h0 : a0 < 1 <<< 64) (h1 : a1 < 1 <<< 64) (h2 : a2 < 1 <<< 64) (h3 : a3 < 1 <<< 64) (i : Nat) :
    (swarPack4 a0 a1 a2 a3).testBit i =
      if i < 64 then a0.testBit i
      else if i < 128 then a1.testBit (i - 64)
      else if i < 192 then a2.testBit (i - 128)
      else if i < 256 then a3.testBit (i - 192)
      else false := by
  have h64pow : (1 <<< 64 : Nat) = 2 ^ 64 := by decide
  rw [h64pow] at h0 h1 h2 h3
  have hpack : swarPack4 a0 a1 a2 a3 = a0 + (a1 + (a2 + a3 * 2 ^ 64) * 2 ^ 64) * 2 ^ 64 := by
    unfold swarPack4; simp only [Nat.shiftLeft_eq]; omega
  rw [hpack, testBit_add_mul_two_pow a0 _ 64 i h0]
  by_cases h64 : i < 64
  · rw [ite_eq_left h64, ite_eq_left h64]
  · rw [ite_eq_right h64, ite_eq_right h64, testBit_add_mul_two_pow a1 _ 64 (i - 64) h1]
    by_cases h128 : i < 128
    · have hlt : i - 64 < 64 := by omega
      rw [ite_eq_left hlt, ite_eq_left h128]
    · have hge : ¬ (i - 64 < 64) := by omega
      have hsub1 : i - 64 - 64 = i - 128 := by omega
      rw [ite_eq_right hge, ite_eq_right h128, hsub1, testBit_add_mul_two_pow a2 a3 64 (i - 128) h2]
      by_cases h192 : i < 192
      · have hlt : i - 128 < 64 := by omega
        rw [ite_eq_left hlt, ite_eq_left h192]
      · have hge2 : ¬ (i - 128 < 64) := by omega
        have hsub2 : i - 128 - 64 = i - 192 := by omega
        rw [ite_eq_right hge2, ite_eq_right h192, hsub2]
        by_cases h256 : i < 256
        · rw [ite_eq_left h256]
        · rw [ite_eq_right h256]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))

private theorem pack4_land_rep4 (x0 x1 x2 x3 m : Nat)
    (hx0 : x0 < 1 <<< 64) (hx1 : x1 < 1 <<< 64) (hx2 : x2 < 1 <<< 64) (hx3 : x3 < 1 <<< 64)
    (hm : m < 1 <<< 64) :
    swarPack4 x0 x1 x2 x3 &&& swarRep4 m =
      swarPack4 (x0 &&& m) (x1 &&& m) (x2 &&& m) (x3 &&& m) := by
  have hlt_and : ∀ x, x < 1 <<< 64 → (x &&& m) < 1 <<< 64 := fun x hx =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hr : swarRep4 m = swarPack4 m m m m := rfl
  rw [hr, pack4_testBit x0 x1 x2 x3 hx0 hx1 hx2 hx3 i, pack4_testBit m m m m hm hm hm hm i,
      pack4_testBit (x0 &&& m) (x1 &&& m) (x2 &&& m) (x3 &&& m)
        (hlt_and x0 hx0) (hlt_and x1 hx1) (hlt_and x2 hx2) (hlt_and x3 hx3) i]
  by_cases h64 : i < 64
  · simp [h64, Nat.testBit_and]
  · by_cases h128 : i < 128
    · simp [h64, h128, Nat.testBit_and]
    · by_cases h192 : i < 192
      · simp [h64, h128, h192, Nat.testBit_and]
      · by_cases h256 : i < 256
        · simp [h64, h128, h192, h256, Nat.testBit_and]
        · simp [h64, h128, h192, h256]

private theorem swarPack4_add (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    swarPack4 a0 a1 a2 a3 + swarPack4 b0 b1 b2 b3 =
      swarPack4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  unfold swarPack4; simp only [Nat.shiftLeft_eq]; omega

private theorem swarPack4_sub (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (h3 : b3 ≤ a3) :
    swarPack4 a0 a1 a2 a3 - swarPack4 b0 b1 b2 b3 =
      swarPack4 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) := by
  unfold swarPack4; simp only [Nat.shiftLeft_eq]; omega

private theorem swarPack4_mul_scalar (a0 a1 a2 a3 c : Nat) :
    swarPack4 a0 a1 a2 a3 * c = swarPack4 (a0 * c) (a1 * c) (a2 * c) (a3 * c) := by
  unfold swarPack4
  simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]
  have hc1 : 2 ^ 64 * c = c * 2 ^ 64 := Nat.mul_comm _ _
  have hc2 : 2 ^ 128 * c = c * 2 ^ 128 := Nat.mul_comm _ _
  have hc3 : 2 ^ 192 * c = c * 2 ^ 192 := Nat.mul_comm _ _
  rw [hc1, hc2, hc3]

private theorem swarPack4_shr49_bits (b0 b1 b2 b3 : Nat)
    (h0 : b0 = 0 ∨ b0 = 1 <<< 49) (h1 : b1 = 0 ∨ b1 = 1 <<< 49)
    (h2 : b2 = 0 ∨ b2 = 1 <<< 49) (h3 : b3 = 0 ∨ b3 = 1 <<< 49) :
    (swarPack4 b0 b1 b2 b3) >>> 49 =
      swarPack4 (b0 / (1 <<< 49)) (b1 / (1 <<< 49)) (b2 / (1 <<< 49)) (b3 / (1 <<< 49)) := by
  unfold swarPack4
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> decide

private theorem lane_wrap_borrow_free (v : Nat) (hv : v < 2 * pkfQ49) :
    let ov := if ((v + pkfQ49C) / (1 <<< 49)) % 2 = 1 then (1 <<< 49) else 0
    ov ≤ v + (ov / (1 <<< 49)) * pkfQ49C ∧
    (v + (ov / (1 <<< 49)) * pkfQ49C) - ov = v % pkfQ49 := by
  dsimp only
  unfold pkfQ49 pkfQ49C at *
  have hsh : (1 <<< 49 : Nat) = 562949953421312 := by decide
  rw [hsh] at hv ⊢
  by_cases hlt : v < 562949953421312 - 2911
  · have hdiv : (v + 2911) / 562949953421312 = 0 := by omega
    have hcond : ¬ ((v + 2911) / 562949953421312 % 2 = 1) := by omega
    rw [ite_eq_right hcond]
    exact ⟨by omega, by rw [Nat.mod_eq_of_lt hlt]; omega⟩
  · have hdiv : (v + 2911) / 562949953421312 = 1 := by omega
    have hcond : (v + 2911) / 562949953421312 % 2 = 1 := by omega
    rw [ite_eq_left hcond]
    have hmod : v % (562949953421312 - 2911) = v - (562949953421312 - 2911) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

private theorem swar_wrap4_exact (v0 v1 v2 v3 : Nat)
    (h0 : v0 < 2 * pkfQ49) (h1 : v1 < 2 * pkfQ49)
    (h2 : v2 < 2 * pkfQ49) (h3 : v3 < 2 * pkfQ49) :
    swarWrap4Spec (swarPack4 v0 v1 v2 v3) =
      swarPack4 (v0 % pkfQ49) (v1 % pkfQ49) (v2 % pkfQ49) (v3 % pkfQ49) := by
  unfold swarWrap4Spec
  dsimp only
  have hc : swarC49_4 = swarPack4 pkfQ49C pkfQ49C pkfQ49C pkfQ49C := rfl
  rw [hc, swarPack4_add]
  have hlt0 : v0 + pkfQ49C < 1 <<< 64 := by unfold pkfQ49 pkfQ49C at *; omega
  have hlt1 : v1 + pkfQ49C < 1 <<< 64 := by unfold pkfQ49 pkfQ49C at *; omega
  have hlt2 : v2 + pkfQ49C < 1 <<< 64 := by unfold pkfQ49 pkfQ49C at *; omega
  have hlt3 : v3 + pkfQ49C < 1 <<< 64 := by unfold pkfQ49 pkfQ49C at *; omega
  have hbitLt : (1 <<< 49) < 1 <<< 64 := by decide
  unfold swarBit49_4
  rw [pack4_land_rep4 _ _ _ _ _ hlt0 hlt1 hlt2 hlt3 hbitLt]
  rw [land_bit49_lane, land_bit49_lane, land_bit49_lane, land_bit49_lane]
  have hdisj : ∀ x : Nat, (if (x / (1 <<< 49)) % 2 = 1 then 1 <<< 49 else 0) = 0 ∨
      (if (x / (1 <<< 49)) % 2 = 1 then 1 <<< 49 else 0) = 1 <<< 49 := by
    intro x; split <;> simp
  rw [swarPack4_shr49_bits _ _ _ _ (hdisj _) (hdisj _) (hdisj _) (hdisj _)]
  rw [swarPack4_mul_scalar, swarPack4_add]
  have hw0 := lane_wrap_borrow_free v0 h0
  have hw1 := lane_wrap_borrow_free v1 h1
  have hw2 := lane_wrap_borrow_free v2 h2
  have hw3 := lane_wrap_borrow_free v3 h3
  rw [swarPack4_sub _ _ _ _ _ _ _ _ hw0.1 hw1.1 hw2.1 hw3.1]
  rw [hw0.2, hw1.2, hw2.2, hw3.2]

/-- **`swar_add4_exact`**: Branchless 4-lane SWAR `ADD` computes exact `(a_i + b_i) % q_49` across
    all four 49-bit lanes inside a single `uint256` with zero cross-lane carry or borrow! -/
theorem swar_add4_exact (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (ha0 : a0 < pkfQ49) (ha1 : a1 < pkfQ49) (ha2 : a2 < pkfQ49) (ha3 : a3 < pkfQ49)
    (hb0 : b0 < pkfQ49) (hb1 : b1 < pkfQ49) (hb2 : b2 < pkfQ49) (hb3 : b3 < pkfQ49) :
    swarAdd4Spec (swarPack4 a0 a1 a2 a3) (swarPack4 b0 b1 b2 b3) =
      swarPack4 ((a0 + b0) % pkfQ49) ((a1 + b1) % pkfQ49)
                ((a2 + b2) % pkfQ49) ((a3 + b3) % pkfQ49) := by
  unfold swarAdd4Spec
  rw [swarPack4_add]
  exact swar_wrap4_exact _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- **`swar_sub4_exact`**: Branchless 4-lane SWAR `SUB` computes exact `(a_i + q_49 - b_i) % q_49`
    across all four 49-bit lanes inside a single `uint256` with zero cross-lane borrow! -/
theorem swar_sub4_exact (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (ha0 : a0 < pkfQ49) (ha1 : a1 < pkfQ49) (ha2 : a2 < pkfQ49) (ha3 : a3 < pkfQ49)
    (hb0 : b0 < pkfQ49) (hb1 : b1 < pkfQ49) (hb2 : b2 < pkfQ49) (hb3 : b3 < pkfQ49) :
    swarSub4Spec (swarPack4 a0 a1 a2 a3) (swarPack4 b0 b1 b2 b3) =
      swarPack4 ((a0 + pkfQ49 - b0) % pkfQ49) ((a1 + pkfQ49 - b1) % pkfQ49)
                ((a2 + pkfQ49 - b2) % pkfQ49) ((a3 + pkfQ49 - b3) % pkfQ49) := by
  unfold swarSub4Spec
  have hq : swarQ49_4 = swarPack4 pkfQ49 pkfQ49 pkfQ49 pkfQ49 := rfl
  rw [hq, swarPack4_add]
  rw [swarPack4_sub _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  exact swar_wrap4_exact _ _ _ _ (by omega) (by omega) (by omega) (by omega)

private theorem pack4_shr49_and_mask15 (s0 s1 s2 s3 : Nat)
    (h0 : s0 < 1 <<< 64) (h1 : s1 < 1 <<< 64) (h2 : s2 < 1 <<< 64) (h3 : s3 < 1 <<< 64) :
    ((swarPack4 s0 s1 s2 s3) >>> 49) &&& swarMask15_4 =
      swarPack4 (s0 / (1 <<< 49)) (s1 / (1 <<< 49)) (s2 / (1 <<< 49)) (s3 / (1 <<< 49)) := by
  have hsh49 : (1 <<< 49 : Nat) = 2 ^ 49 := by decide
  have hsh15 : (1 <<< 15 : Nat) = 2 ^ 15 := by decide
  have hsh64 : (1 <<< 64 : Nat) = 2 ^ 64 := by decide
  have hd : ∀ x, x < 1 <<< 64 → x / (1 <<< 49) < 2 ^ 15 := by
    intro x hx; rw [hsh64] at hx; rw [hsh49]; omega
  have hd64 : ∀ x, x < 1 <<< 64 → x / (1 <<< 49) < 1 <<< 64 := by
    intro x hx; rw [hsh64] at hx ⊢; rw [hsh49]; omega
  have hm : pkfMask15 < 1 <<< 64 := by decide
  have hmbit : ∀ j, pkfMask15.testBit j = decide (j < 15) := by
    intro j
    change (2 ^ 15 - 1).testBit j = decide (j < 15)
    rw [Nat.testBit_two_pow_sub_one]
  have hdivBitEq : ∀ x k, x.testBit (49 + k) = (x / (1 <<< 49)).testBit k := by
    intro x k
    rw [hsh49, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hr : swarMask15_4 = swarPack4 pkfMask15 pkfMask15 pkfMask15 pkfMask15 := rfl
  rw [hr, pack4_testBit s0 s1 s2 s3 h0 h1 h2 h3 (49 + i),
      pack4_testBit pkfMask15 pkfMask15 pkfMask15 pkfMask15 hm hm hm hm i,
      pack4_testBit (s0 / (1 <<< 49)) (s1 / (1 <<< 49)) (s2 / (1 <<< 49)) (s3 / (1 <<< 49))
        (hd64 s0 h0) (hd64 s1 h1) (hd64 s2 h2) (hd64 s3 h3) i]
  by_cases h64 : i < 64
  · rw [ite_eq_left h64, ite_eq_left h64, hmbit i]
    by_cases h15 : i < 15
    · have hlt64 : 49 + i < 64 := by omega
      rw [ite_eq_left hlt64, decide_eq_true h15, Bool.and_true, hdivBitEq]
    · have hge15 : (s0 / (1 <<< 49)).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hd s0 h0) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      rw [decide_eq_false h15, Bool.and_false, hge15]
  · by_cases h128 : i < 128
    · rw [ite_eq_right h64, ite_eq_left h128, ite_eq_right h64, ite_eq_left h128, hmbit (i - 64)]
      by_cases h15 : i - 64 < 15
      · have h1 : ¬ (49 + i < 64) := by omega
        have h2 : 49 + i < 128 := by omega
        have hsub : 49 + i - 64 = 49 + (i - 64) := by omega
        rw [ite_eq_right h1, ite_eq_left h2, hsub, decide_eq_true h15, Bool.and_true, hdivBitEq]
      · have hge15 : (s1 / (1 <<< 49)).testBit (i - 64) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hd s1 h1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
        rw [decide_eq_false h15, Bool.and_false, hge15]
    · by_cases h192 : i < 192
      · rw [ite_eq_right h64, ite_eq_right h128, ite_eq_left h192,
            ite_eq_right h64, ite_eq_right h128, ite_eq_left h192, hmbit (i - 128)]
        by_cases h15 : i - 128 < 15
        · have h1 : ¬ (49 + i < 64) := by omega
          have h2 : ¬ (49 + i < 128) := by omega
          have h3 : 49 + i < 192 := by omega
          have hsub : 49 + i - 128 = 49 + (i - 128) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hsub, decide_eq_true h15, Bool.and_true, hdivBitEq]
        · have hge15 : (s2 / (1 <<< 49)).testBit (i - 128) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hd s2 h2) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
          rw [decide_eq_false h15, Bool.and_false, hge15]
      · by_cases h256 : i < 256
        · rw [ite_eq_right h64, ite_eq_right h128, ite_eq_right h192, ite_eq_left h256,
              ite_eq_right h64, ite_eq_right h128, ite_eq_right h192, ite_eq_left h256, hmbit (i - 192)]
          by_cases h15 : i - 192 < 15
          · have h1 : ¬ (49 + i < 64) := by omega
            have h2 : ¬ (49 + i < 128) := by omega
            have h3 : ¬ (49 + i < 192) := by omega
            have h4 : 49 + i < 256 := by omega
            have hsub : 49 + i - 192 = 49 + (i - 192) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, hsub,
                decide_eq_true h15, Bool.and_true, hdivBitEq]
          · have hge15 : (s3 / (1 <<< 49)).testBit (i - 192) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hd s3 h3) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
            rw [decide_eq_false h15, Bool.and_false, hge15]
        · simp [h64, h128, h192, h256]

private theorem pseudo_mersenne_mod_eq (s : Nat) :
    (s % (1 <<< 49) + (s / (1 <<< 49)) * pkfQ49C) % pkfQ49 = s % pkfQ49 := by
  have h2pow : (1 <<< 49 : Nat) = pkfQ49 + pkfQ49C := by unfold pkfQ49 pkfQ49C; decide
  have hdecomp : s = (s / (1 <<< 49)) * (1 <<< 49) + s % (1 <<< 49) := by
    have := Nat.div_add_mod s (1 <<< 49)
    have hm := Nat.mul_comm (1 <<< 49) (s / (1 <<< 49))
    omega
  have hrewrite : s = (s / (1 <<< 49)) * pkfQ49 + (s % (1 <<< 49) + (s / (1 <<< 49)) * pkfQ49C) := by
    have hmul : (s / (1 <<< 49)) * (1 <<< 49) = (s / (1 <<< 49)) * pkfQ49 + (s / (1 <<< 49)) * pkfQ49C := by
      rw [h2pow, Nat.mul_add]
    omega
  have hmod := Nat.mul_add_mod_self_right (s / (1 <<< 49)) pkfQ49 (s % (1 <<< 49) + (s / (1 <<< 49)) * pkfQ49C)
  rw [← hrewrite] at hmod
  exact hmod.symm

/-- **`swar_reduce4_32sum_exact`**: One branchless 4-lane SWAR pseudo-Mersenne reduction reduces
    four unreduced 32-row Rademacher accumulators (`s_i < 32 * q_49`) simultaneously to exact
    canonical `s_i % q_49` with zero loop reductions! -/
theorem swar_reduce4_32sum_exact (s0 s1 s2 s3 : Nat)
    (h0 : s0 < 32 * pkfQ49) (h1 : s1 < 32 * pkfQ49)
    (h2 : s2 < 32 * pkfQ49) (h3 : s3 < 32 * pkfQ49) :
    swarReduce4Spec (swarPack4 s0 s1 s2 s3) =
      swarPack4 (s0 % pkfQ49) (s1 % pkfQ49) (s2 % pkfQ49) (s3 % pkfQ49) := by
  unfold swarReduce4Spec
  dsimp only
  have hlt0 : s0 < 1 <<< 64 := by unfold pkfQ49 at *; omega
  have hlt1 : s1 < 1 <<< 64 := by unfold pkfQ49 at *; omega
  have hlt2 : s2 < 1 <<< 64 := by unfold pkfQ49 at *; omega
  have hlt3 : s3 < 1 <<< 64 := by unfold pkfQ49 at *; omega
  have hm49 : pkfQ49Mask < 1 <<< 64 := by decide
  unfold swarMask49_4
  rw [pack4_land_rep4 _ _ _ _ _ hlt0 hlt1 hlt2 hlt3 hm49]
  rw [pack4_shr49_and_mask15 s0 s1 s2 s3 hlt0 hlt1 hlt2 hlt3]
  unfold pkfQ49Mask
  rw [land_mask_pow s0 49, land_mask_pow s1 49, land_mask_pow s2 49, land_mask_pow s3 49]
  rw [swarPack4_mul_scalar, swarPack4_add]
  have hbd : ∀ s, s < 32 * pkfQ49 → s % (1 <<< 49) + (s / (1 <<< 49)) * pkfQ49C < 2 * pkfQ49 := by
    intro s hs
    have hsh : (1 <<< 49 : Nat) = 562949953421312 := by decide
    unfold pkfQ49 pkfQ49C at *; rw [hsh] at hs ⊢; omega
  rw [swar_wrap4_exact _ _ _ _ (hbd s0 h0) (hbd s1 h1) (hbd s2 h2) (hbd s3 h3)]
  rw [pseudo_mersenne_mod_eq s0, pseudo_mersenne_mod_eq s1,
      pseudo_mersenne_mod_eq s2, pseudo_mersenne_mod_eq s3]

/-- **`tooth_swar_add4_unreduced_noncanonical`**: Negative refuter proving that omitting the
    branchless `q_49` wrap produces a non-canonical lane `≥ q_49` (witness: `a0 = q_49 - 1, b0 = 1`),
    whereas `swarAdd4Spec` wraps cleanly to `0`. -/
theorem tooth_swar_add4_unreduced_noncanonical :
    let a := swarPack4 (pkfQ49 - 1) 0 0 0
    let b := swarPack4 1 0 0 0
    swarLane (a + b) 0 = pkfQ49 ∧
    swarLane (a + b) 0 ≥ pkfQ49 ∧
    swarLane (swarAdd4Spec a b) 0 = 0 := by
  decide

/-! ## 3. Structured EVM Memory Layout & `MULMOD`/`ADDMOD` Helpers -/

/-- Native 8-gas `ADDMOD(a, b, m) = (a + b) mod m` (`0x08`, pops `s0=a, s1=b, s2=m`). -/
def eAddModOp (a b m : EvmStmt) : EvmStmt :=
  seqList [m, b, a, .prim (.coreOp 0x08)]

/-- Native 8-gas `MULMOD(a, b, m) = (a * b) mod m` (`0x09`, pops `s0=a, s1=b, s2=m`). -/
def eMulModOp (a b m : EvmStmt) : EvmStmt :=
  seqList [m, b, a, .prim (.coreOp 0x09)]

private def pMulMod (a b : EvmStmt) : EvmStmt := eMulModOp a b (pushNat pkfQ49)
private def pAddMod (a b : EvmStmt) : EvmStmt := eAddModOp a b (pushNat pkfQ49)
private def pSubQ49 (a b : EvmStmt) : EvmStmt := eMod (eSub (eAdd a (pushNat pkfQ49)) b) (pushNat pkfQ49)

-- Memory map (non-overlapping regions starting at 0x1000)
private def memFsSt0       : Nat := 0x1000
private def memFsSt1       : Nat := 0x1020
private def memFsCtr       : Nat := 0x1040
private def memFsBuf       : Nat := 0x1060
private def memFsUsed      : Nat := 0x1080
private def memChalkTmp    : Nat := 0x10a0 -- 64 B
private def memDotTmp      : Nat := 0x10e0 -- 96 B (i, accLo, accHi)
private def memMul4P0      : Nat := 0x1140 -- 7 * 32 = 224 B
private def memMul4P2      : Nat := 0x1240 -- 7 * 32 = 224 B
private def memMul4PS      : Nat := 0x1340 -- 7 * 32 = 224 B
private def memMul4C       : Nat := 0x1440 -- 16 * 32 = 512 B
private def memLamGrp      : Nat := 0x1640 -- 6 * 17 * 32 = 3264 B
private def memMuRow       : Nat := 0x2340 -- 6 * 32 * 32 = 6144 B
private def memTrace       : Nat := 0x3b40 -- 6 * 64 = 384 B
private def memGamma       : Nat := 0x3cc0 -- 6 * 64 = 384 B
private def memRSc         : Nat := 0x3e40 -- 20 * 64 = 1280 B
private def memPiRing      : Nat := 0x4340 -- 17 * 64 = 1088 B
private def memEqBuf       : Nat := 0x4780 -- 16 * 64 = 1024 B
private def memTtMasks     : Nat := 0x4b80 -- 17 * 32 = 544 B
private def memHBits       : Nat := 0x4dc0 -- 32 * 32 = 1024 B
private def memNibLut      : Nat := 0x51c0 -- 16 * 32 = 512 B
private def memRingU       : Nat := 0x53c0 -- 256 * 32 = 8192 B
private def memHSwar       : Nat := 0x73c0 -- 64 * 32 = 2048 B
private def memCoords      : Nat := 0x7bc0 -- 32 * 64 = 2048 B
private def memYs          : Nat := 0x83c0 -- 32 * 64 = 2048 B
private def memDftLane     : Nat := 0x8bc0 -- 16 * 32 = 512 B
private def memCrtW32      : Nat := 0x8dc0 -- 16 * 32 = 512 B
private def memCrtW32Inv   : Nat := 0x8fc0 -- 16 * 32 = 512 B
private def memCrtFwdW     : Nat := 0x91c0 -- 32 * 32 = 1024 B
private def memCrtInvW     : Nat := 0x95c0 -- 32 * 32 = 1024 B
private def memCrtScale    : Nat := 0x99c0 -- 128 * 32 = 4096 B
private def memCrtScaleInv : Nat := 0xa9c0 -- 128 * 32 = 4096 B
private def memChalPerm    : Nat := 0xb9c0 -- 256 B
private def memChalItems   : Nat := 0xbac0 -- 80 * 32 = 2560 B
private def memCosQuarter  : Nat := 0xc4c0 -- 129 * 32 = 4128 B
private def memCosSin      : Nat := 0xd500 -- 512 * 32 = 16384 B -> 0x11500
private def memFsScratch   : Nat := 0x11600 -- variable-length FS absorb buffer

-- Subroutine DAG indices (`fns[i]` only calls `j < i`)
private def fnIdxBswap64   : Nat := 0
private def fnIdxAdd4      : Nat := 1
private def fnIdxSub4      : Nat := 2
private def fnIdxReduce4   : Nat := 3
private def fnIdxMulBaseK8 : Nat := 4
private def fnIdxMul4Poly  : Nat := 5
private def fnIdxMulK8     : Nat := 6
private def fnIdxFsAbsorb  : Nat := 7
private def fnIdxFsNextU64 : Nat := 8
private def fnIdxFsChalFq  : Nat := 9
private def fnIdxFsChalK8  : Nat := 10
private def fnIdxUnpackK8  : Nat := 11
private def fnIdxDft16     : Nat := 12
private def fnIdxInitTbls  : Nat := 13
private def fnIdxRingToK8  : Nat := 14
private def fnIdxDualK8    : Nat := 15
private def fnIdxDotK8_32  : Nat := 16
private def fnIdxChalOp18  : Nat := 17

/-- Call `fn[0] = bswap64(x)` -> `var 43`. -/
private def callBswap64 (x : EvmStmt) : EvmStmt :=
  seqList [setVar 42 x, .callFn fnIdxBswap64]

/-- Call `fn[1] = swarAdd4(a, b)` -> `var 43`. -/
private def callAdd4 (a b : EvmStmt) : EvmStmt :=
  seqList [setVar 40 a, setVar 41 b, .callFn fnIdxAdd4]

/-- Call `fn[2] = swarSub4(a, b)` -> `var 43`. -/
private def callSub4 (a b : EvmStmt) : EvmStmt :=
  seqList [setVar 40 a, setVar 41 b, .callFn fnIdxSub4]

/-- Call `fn[3] = swarReduce4(s)` -> `var 43`. -/
private def callReduce4 (s : EvmStmt) : EvmStmt :=
  seqList [setVar 40 s, .callFn fnIdxReduce4]

/-- Call `fn[6] = mulK8(aLo, aHi, bLo, bHi)` -> `(var 46, var 47)`. -/
private def callMulK8 (aLo aHi bLo bHi : EvmStmt) : EvmStmt :=
  seqList [setVar 32 aLo, setVar 33 aHi, setVar 34 bLo, setVar 35 bHi, .callFn fnIdxMulK8]

/-- Call `fn[4] = mulBaseK8(lo, hi, s)` -> `(var 46, var 47)`. -/
private def callMulBaseK8 (lo hi s : EvmStmt) : EvmStmt :=
  seqList [setVar 32 lo, setVar 33 hi, setVar 34 s, .callFn fnIdxMulBaseK8]

/-- Extract 64-bit lane `k ∈ 0..3` from SWAR word `w`. -/
private def eSwarLane (w : EvmStmt) (k : Nat) : EvmStmt :=
  if k == 0 then eAnd w (pushNat pkfMask64)
  else eAnd (eShr w (pushNat (64 * k))) (pushNat pkfMask64)

/-- Pack 4 expressions `(l0, l1, l2, l3)` into a 4-lane SWAR word. -/
private def ePack4 (l0 l1 l2 l3 : EvmStmt) : EvmStmt :=
  eOr l0 (eOr (eShl l1 (pushNat 64)) (eOr (eShl l2 (pushNat 128)) (eShl l3 (pushNat 192))))

/-- `fn[0] = _bswap64`: `var 42` (low 64 bits) -> `var 43` byte-reversed 64-bit unsigned integer. -/
private def pkfFnBswap64 : EvmFn := {
  name := "_bswap64"
  body := seqList [
    setVar 43 (eAnd (getVar 42) (pushNat pkfMask64)),
    setVar 44 (pushNat 0x00ff00ff00ff00ff),
    setVar 43 (eOr (eShl (eAnd (getVar 43) (getVar 44)) (pushNat 8))
                   (eAnd (eShr (getVar 43) (pushNat 8)) (getVar 44))),
    setVar 44 (pushNat 0x0000ffff0000ffff),
    setVar 43 (eOr (eShl (eAnd (getVar 43) (getVar 44)) (pushNat 16))
                   (eAnd (eShr (getVar 43) (pushNat 16)) (getVar 44))),
    setVar 43 (eOr (eShl (eAnd (getVar 43) (pushNat pkfMask32)) (pushNat 32))
                   (eShr (getVar 43) (pushNat 32)))
  ]
}

/-- `fn[1] = _swarAdd4`: `var 40, var 41` -> `var 43 = swarAdd4Spec(var 40, var 41)`. -/
private def pkfFnAdd4 : EvmFn := {
  name := "_swarAdd4"
  body := seqList [
    setVar 43 (eAdd (getVar 40) (getVar 41)),
    setVar 44 (eAnd (eAdd (getVar 43) (pushNat swarC49_4)) (pushNat swarBit49_4)),
    setVar 43 (eSub (eAdd (getVar 43) (eMul (eShr (getVar 44) (pushNat 49)) (pushNat pkfQ49C))) (getVar 44))
  ]
}

/-- `fn[2] = _swarSub4`: `var 40, var 41` -> `var 43 = swarSub4Spec(var 40, var 41)`. -/
private def pkfFnSub4 : EvmFn := {
  name := "_swarSub4"
  body := seqList [
    setVar 43 (eSub (eAdd (getVar 40) (pushNat swarQ49_4)) (getVar 41)),
    setVar 44 (eAnd (eAdd (getVar 43) (pushNat swarC49_4)) (pushNat swarBit49_4)),
    setVar 43 (eSub (eAdd (getVar 43) (eMul (eShr (getVar 44) (pushNat 49)) (pushNat pkfQ49C))) (getVar 44))
  ]
}

/-- `fn[3] = _swarReduce4`: `var 40` (`< 32 * q_49` per lane) -> `var 43 = swarReduce4Spec(var 40)`. -/
private def pkfFnReduce4 : EvmFn := {
  name := "_swarReduce4"
  body := seqList [
    setVar 43 (eAdd (eAnd (getVar 40) (pushNat swarMask49_4))
                    (eMul (eAnd (eShr (getVar 40) (pushNat 49)) (pushNat swarMask15_4)) (pushNat pkfQ49C))),
    setVar 44 (eAnd (eAdd (getVar 43) (pushNat swarC49_4)) (pushNat swarBit49_4)),
    setVar 43 (eSub (eAdd (getVar 43) (eMul (eShr (getVar 44) (pushNat 49)) (pushNat pkfQ49C))) (getVar 44))
  ]
}

/-- `fn[4] = _mulBaseK8`: `(lo=var 32, hi=var 33, s=var 34)` -> `(var 46, var 47)` using 8 `MULMOD`s. -/
private def pkfFnMulBaseK8 : EvmFn := {
  name := "_mulBaseK8"
  body := seqList [
    setVar 46 (ePack4
      (pMulMod (eSwarLane (getVar 32) 0) (getVar 34))
      (pMulMod (eSwarLane (getVar 32) 1) (getVar 34))
      (pMulMod (eSwarLane (getVar 32) 2) (getVar 34))
      (pMulMod (eSwarLane (getVar 32) 3) (getVar 34))),
    setVar 47 (ePack4
      (pMulMod (eSwarLane (getVar 33) 0) (getVar 34))
      (pMulMod (eSwarLane (getVar 33) 1) (getVar 34))
      (pMulMod (eSwarLane (getVar 33) 2) (getVar 34))
      (pMulMod (eSwarLane (getVar 33) 3) (getVar 34)))
  ]
}

/-- `fn[5] = _mul4Poly`: Karatsuba degree-3 polynomial multiply over `F_{q_49}` (`9` `MULMOD`s).
    Inputs: `var 28 = pack4(a0..a3)`, `var 29 = pack4(b0..b3)`, `var 30 = dst` (writes 7 words). -/
private def pkfFnMul4Poly : EvmFn :=
  let a0 := eSwarLane (getVar 28) 0
  let a1 := eSwarLane (getVar 28) 1
  let a2 := eSwarLane (getVar 28) 2
  let a3 := eSwarLane (getVar 28) 3
  let b0 := eSwarLane (getVar 29) 0
  let b1 := eSwarLane (getVar 29) 1
  let b2 := eSwarLane (getVar 29) 2
  let b3 := eSwarLane (getVar 29) 3
  let dstW (k : Nat) (v : EvmStmt) : EvmStmt := mstore (eAdd (getVar 30) (pushNat (32 * k))) v
  { name := "_mul4Poly"
    body := seqList [
      -- p00 = a0*b0 (var 36), p02 = a1*b1 (var 37), p01 (var 38)
      setVar 36 (pMulMod a0 b0),
      setVar 37 (pMulMod a1 b1),
      setVar 38 (pSubQ49 (pSubQ49 (pMulMod (eAdd a0 a1) (eAdd b0 b1)) (getVar 36)) (getVar 37)),
      -- p20 = a2*b2 (var 39), p22 = a3*b3 (var 40), p21 (var 41)
      setVar 39 (pMulMod a2 b2),
      setVar 40 (pMulMod a3 b3),
      setVar 41 (pSubQ49 (pSubQ49 (pMulMod (eAdd a2 a3) (eAdd b2 b3)) (getVar 39)) (getVar 40)),
      -- q0 = (a0+a2)*(b0+b2) (var 42), q2 = (a1+a3)*(b1+b3) (var 43), q1 (var 44)
      setVar 42 (pMulMod (eAdd a0 a2) (eAdd b0 b2)),
      setVar 43 (pMulMod (eAdd a1 a3) (eAdd b1 b3)),
      setVar 44 (pSubQ49 (pSubQ49 (pMulMod (eAdd (eAdd a0 a2) (eAdd a1 a3)) (eAdd (eAdd b0 b2) (eAdd b1 b3))) (getVar 42)) (getVar 43)),
      dstW 0 (getVar 36),
      dstW 1 (getVar 38),
      dstW 2 (pAddMod (getVar 37) (pSubQ49 (pSubQ49 (getVar 42) (getVar 36)) (getVar 39))),
      dstW 3 (pSubQ49 (pSubQ49 (getVar 44) (getVar 38)) (getVar 41)),
      dstW 4 (pAddMod (pSubQ49 (pSubQ49 (getVar 43) (getVar 37)) (getVar 40)) (getVar 39)),
      dstW 5 (getVar 41),
      dstW 6 (getVar 40)
    ] }

/-- `fn[6] = _mulK8`: Karatsuba multiplication in `K_8 = F_{q_49}[Y]/(Y^8 - w32)` (`34` `MULMOD`s
    + 2 SWAR `add4`s!). Inputs: `var 32..35 = (aLo, aHi, bLo, bHi)` -> `(var 46, var 47)`. -/
private def pkfFnMulK8 : EvmFn :=
  let cAt (k : Nat) : EvmStmt := eMload (pushNat (memMul4C + 32 * k))
  let redK (k : Nat) : EvmStmt := pAddMod (cAt k) (pMulMod (cAt (k + 8)) (pushNat pkfW32))
  { name := "_mulK8"
    body := seqList [
      -- P0 = mul4(aLo, bLo)
      setVar 28 (getVar 32), setVar 29 (getVar 34), setVar 30 (pushNat memMul4P0), .callFn fnIdxMul4Poly,
      -- P2 = mul4(aHi, bHi)
      setVar 28 (getVar 33), setVar 29 (getVar 35), setVar 30 (pushNat memMul4P2), .callFn fnIdxMul4Poly,
      -- PS = mul4(add4(aLo, aHi), add4(bLo, bHi))
      callAdd4 (getVar 32) (getVar 33), setVar 28 (getVar 43),
      callAdd4 (getVar 34) (getVar 35), setVar 29 (getVar 43),
      setVar 30 (pushNat memMul4PS), .callFn fnIdxMul4Poly,
      -- Zero c[0..14] then accumulate P0[i], PS[i]-P0[i]-P2[i] at i+4, P2[i] at i+8
      setVar 36 (pushNat 0),
      whileDo (eLt (getVar 36) (pushNat 15)) (seqList [
        mstore (eAdd (pushNat memMul4C) (eShl (getVar 36) (pushNat 5))) (pushNat 0),
        setVar 36 (eAdd (getVar 36) (pushNat 1))
      ]),
      setVar 36 (pushNat 0),
      whileDo (eLt (getVar 36) (pushNat 7)) (seqList [
        setVar 37 (eShl (getVar 36) (pushNat 5)),
        setVar 38 (eMload (eAdd (pushNat memMul4P0) (getVar 37))),
        setVar 39 (eMload (eAdd (pushNat memMul4P2) (getVar 37))),
        setVar 40 (eMload (eAdd (pushNat memMul4PS) (getVar 37))),
        -- c[i] += p0[i]
        mstore (eAdd (pushNat memMul4C) (getVar 37))
          (pAddMod (eMload (eAdd (pushNat memMul4C) (getVar 37))) (getVar 38)),
        -- mid = ps[i] - p0[i] - p2[i]; c[i+4] += mid
        setVar 41 (pSubQ49 (pSubQ49 (getVar 40) (getVar 38)) (getVar 39)),
        mstore (eAdd (pushNat (memMul4C + 128)) (getVar 37))
          (pAddMod (eMload (eAdd (pushNat (memMul4C + 128)) (getVar 37))) (getVar 41)),
        -- c[i+8] += p2[i]
        mstore (eAdd (pushNat (memMul4C + 256)) (getVar 37))
          (pAddMod (eMload (eAdd (pushNat (memMul4C + 256)) (getVar 37))) (getVar 39)),
        setVar 36 (eAdd (getVar 36) (pushNat 1))
      ]),
      setVar 46 (ePack4 (redK 0) (redK 1) (redK 2) (redK 3)),
      setVar 47 (ePack4 (redK 4) (redK 5) (redK 6) (cAt 7))
    ] }

/-- `fn[7] = _fsAbsorb`: 384-bit dual-Keccak256 `FsTranscript::absorb_tagged(tag=var 32, len=var 33)`
    with payload bytes ALREADY placed at `memFsScratch + 55 .. memFsScratch + 55 + byteLen`. -/
private def pkfFnFsAbsorb : EvmFn := {
  name := "_fsAbsorb"
  body := seqList [
    -- Write header bytes `0..55` strictly before payload at `55` (zero overlap!)
    mstore8 (pushNat memFsScratch) (pushNat 0x41),               -- 'A'
    mstore8 (pushNat (memFsScratch + 1)) (getVar 32),           -- tag
    mstore8 (pushNat (memFsScratch + 2)) (pushNat 0),           -- lane 0
    mstore (pushNat (memFsScratch + 3)) (eMload (pushNat memFsSt0)),
    -- Write top 16 bytes of state[32..48] at offset 35..51 via 16-byte mstore (writes 35..67,
    -- so we only write the 16 bytes using two 8-byte chunks? Wait: payload at 55 is ALREADY written!
    -- NEVER overwrite bytes 55..67! Write bytes 35..54 byte-safely by copying 16 bytes + 4-byte len_le!)
    -- Even cleaner: write 20 bytes (35..54) via 20 `mstore8`? No, 16-iter loop takes 16 bytes of code!
    setVar 36 (eMload (pushNat memFsSt1)),
    setVar 37 (pushNat 0),
    whileDo (eLt (getVar 37) (pushNat 16)) (seqList [
      mstore8 (eAdd (pushNat (memFsScratch + 35)) (getVar 37))
        (eAnd (eShr (getVar 36) (eSub (pushNat 248) (eShl (getVar 37) (pushNat 3)))) (pushNat 0xff)),
      setVar 37 (eAdd (getVar 37) (pushNat 1))
    ]),
    -- 4-byte LE length at offsets 51..54
    mstore8 (pushNat (memFsScratch + 51)) (eAnd (getVar 33) (pushNat 0xff)),
    mstore8 (pushNat (memFsScratch + 52)) (eAnd (eShr (getVar 33) (pushNat 8)) (pushNat 0xff)),
    mstore8 (pushNat (memFsScratch + 53)) (eAnd (eShr (getVar 33) (pushNat 16)) (pushNat 0xff)),
    mstore8 (pushNat (memFsScratch + 54)) (eAnd (eShr (getVar 33) (pushNat 24)) (pushNat 0xff)),
    setVar 38 (eAdd (pushNat 55) (getVar 33)),
    setVar 39 (eKeccakMem (pushNat memFsScratch) (getVar 38)), -- h0
    mstore8 (pushNat (memFsScratch + 2)) (pushNat 1),           -- lane 1
    setVar 40 (eKeccakMem (pushNat memFsScratch) (getVar 38)), -- h1
    mstore (pushNat memFsSt0) (getVar 39),
    mstore (pushNat memFsSt1) (eShl (eShr (getVar 40) (pushNat 128)) (pushNat 128)),
    mstore (pushNat memFsCtr) (pushNat 0),
    mstore (pushNat memFsUsed) (pushNat 32)
  ]
}

/-- `fn[8] = _fsNextU64`: `FsTranscript::next_u64() -> var 47`. -/
private def pkfFnFsNextU64 : EvmFn := {
  name := "_fsNextU64"
  body := seqList [
    whenDo (eGe (eMload (pushNat memFsUsed)) (pushNat 32)) (seqList [
      -- Squeeze block: `'S' || state[0..48] || ctr_le8` (`57 B`) at `0x0600`!
      mstore8 (pushNat 0x0600) (pushNat 0x53),
      mstore (pushNat 0x0601) (eMload (pushNat memFsSt0)),
      mstore (pushNat 0x0621) (eMload (pushNat memFsSt1)),
      callBswap64 (eMload (pushNat memFsCtr)),
      mstore (pushNat 0x0631) (eShl (getVar 43) (pushNat 192)),
      mstore (pushNat memFsBuf) (eKeccakMem (pushNat 0x0600) (pushNat 57)),
      mstore (pushNat memFsCtr) (eAdd (eMload (pushNat memFsCtr)) (pushNat 1)),
      mstore (pushNat memFsUsed) (pushNat 0)
    ]),
    setVar 36 (eMload (pushNat memFsUsed)),
    setVar 37 (eAnd (eShr (eMload (pushNat memFsBuf)) (eSub (pushNat 192) (eShl (getVar 36) (pushNat 3)))) (pushNat pkfMask64)),
    mstore (pushNat memFsUsed) (eAdd (getVar 36) (pushNat 8)),
    callBswap64 (getVar 37),
    setVar 47 (getVar 43)
  ]
}

/-- `fn[9] = _fsChalFq49`: rejection-sampled uniform `F_{q_49}` -> `var 47`. -/
private def pkfFnFsChalFq : EvmFn := {
  name := "_fsChalFq49"
  body := seqList [
    setVar 35 (pushNat 1),
    whileDo (getVar 35) (seqList [
      .callFn fnIdxFsNextU64,
      setVar 47 (eAnd (getVar 47) (pushNat pkfQ49Mask)),
      whenDo (eLt (getVar 47) (pushNat pkfQ49)) (setVar 35 (pushNat 0))
    ])
  ]
}

/-- `fn[10] = _fsChalK8`: draw 8 `F_{q_49}` challenges -> `(var 46, var 47)` in 4-lane SWAR! -/
private def pkfFnFsChalK8 : EvmFn := {
  name := "_fsChalK8"
  body := seqList [
    mstore (pushNat memChalkTmp) (pushNat 0),
    mstore (pushNat (memChalkTmp + 32)) (pushNat 0),
    setVar 32 (pushNat 0),
    whileDo (eLt (getVar 32) (pushNat 8)) (seqList [
      .callFn fnIdxFsChalFq,
      ifThenElse (eLt (getVar 32) (pushNat 4))
        (mstore (pushNat memChalkTmp)
          (eOr (eMload (pushNat memChalkTmp)) (eShl (getVar 47) (eShl (getVar 32) (pushNat 6)))))
        (mstore (pushNat (memChalkTmp + 32))
          (eOr (eMload (pushNat (memChalkTmp + 32))) (eShl (getVar 47) (eShl (eSub (getVar 32) (pushNat 4)) (pushNat 6))))),
      setVar 32 (eAdd (getVar 32) (pushNat 1))
    ]),
    setVar 46 (eMload (pushNat memChalkTmp)),
    setVar 47 (eMload (pushNat (memChalkTmp + 32)))
  ]
}

/-- `fn[11] = _unpackK8`: unpack canonical `49 B` `K_8` at calldata `var 32` -> `(var 46, var 47)`,
    `var 45 = 1` iff all 8 limbs are `< Q49`. -/
private def pkfFnUnpackK8 : EvmFn := {
  name := "_unpackK8"
  body := seqList [
    setVar 45 (pushNat 1),
    setVar 46 (pushNat 0),
    setVar 47 (pushNat 0),
    setVar 33 (pushNat 0),
    whileDo (eLt (getVar 33) (pushNat 8)) (seqList [
      setVar 34 (eMul (getVar 33) (pushNat 49)),          -- bitPos
      setVar 35 (eDiv (getVar 34) (pushNat 8)),           -- byteOff
      setVar 36 (eAnd (getVar 34) (pushNat 7)),           -- bitShift
      callBswap64 (eShr (eCalldataLoad (eAdd (getVar 32) (getVar 35))) (pushNat 192)),
      setVar 37 (eAnd (eShr (getVar 43) (getVar 36)) (pushNat pkfQ49Mask)),
      whenDo (eGe (getVar 37) (pushNat pkfQ49)) (setVar 45 (pushNat 0)),
      ifThenElse (eLt (getVar 33) (pushNat 4))
        (setVar 46 (eOr (getVar 46) (eShl (getVar 37) (eShl (getVar 33) (pushNat 6)))))
        (setVar 47 (eOr (getVar 47) (eShl (getVar 37) (eShl (eSub (getVar 33) (pushNat 4)) (pushNat 6))))),
      setVar 33 (eAdd (getVar 33) (pushNat 1))
    ])
  ]
}

/-- `fn[12] = _dft16`: in-place 4-stage radix-2 16-pt DFT on `memDftLane`, twiddles at `var 32`. -/
private def pkfFnDft16 : EvmFn := {
  name := "_dft16"
  body := seqList [
    setVar 33 (pushNat 0), -- s = 0..3
    whileDo (eLt (getVar 33) (pushNat 4)) (seqList [
      setVar 34 (eShl (pushNat 1) (getVar 33)),           -- half = 1 << s
      setVar 35 (eShl (getVar 34) (pushNat 1)),           -- stride = 2 * half
      setVar 36 (pushNat 0),                              -- base = 0
      whileDo (eLt (getVar 36) (pushNat 16)) (seqList [
        setVar 37 (pushNat 0),                            -- j = 0
        whileDo (eLt (getVar 37) (getVar 34)) (seqList [
          setVar 38 (eAdd (pushNat memDftLane) (eShl (eAdd (getVar 36) (getVar 37)) (pushNat 5))),
          setVar 39 (eAdd (getVar 38) (eShl (getVar 34) (pushNat 5))),
          setVar 40 (eMload (getVar 38)),                 -- u
          setVar 41 (eMload (eAdd (getVar 32) (eShl (eAdd (eShl (getVar 33) (pushNat 3)) (getVar 37)) (pushNat 5)))),
          setVar 42 (pMulMod (eMload (getVar 39)) (getVar 41)), -- v
          mstore (getVar 38) (pAddMod (getVar 40) (getVar 42)),
          mstore (getVar 39) (pSubQ49 (getVar 40) (getVar 42)),
          setVar 37 (eAdd (getVar 37) (pushNat 1))
        ]),
        setVar 36 (eAdd (getVar 36) (getVar 35))
      ]),
      setVar 33 (eAdd (getVar 33) (pushNat 1))
    ])
  ]
}

/-- Pack 16 `u16` values big-endian into one 256-bit word (for compact `COS_Q16_QUARTER` storage). -/
private def pack16u16 (xs : List Nat) : Word :=
  BitVec.ofNat 256 (xs.foldl (fun acc v => (acc <<< 16) + v) 0)

private def cosQuarterWords : List Word := [
  pack16u16 [65531, 65516, 65492, 65457, 65413, 65358, 65294, 65220, 65137, 65043, 64940, 64827, 64704, 64571, 64429, 64277],
  pack16u16 [64115, 63944, 63763, 63572, 63372, 63162, 62943, 62714, 62476, 62228, 61971, 61705, 61429, 61145, 60851, 60547],
  pack16u16 [60235, 59914, 59583, 59244, 58896, 58538, 58172, 57798, 57414, 57022, 56621, 56212, 55794, 55368, 54934, 54491],
  pack16u16 [54040, 53581, 53114, 52639, 52156, 51665, 51166, 50660, 50146, 49624, 49095, 48559, 48015, 47464, 46906, 46341],
  pack16u16 [45769, 45190, 44604, 44011, 43412, 42806, 42194, 41576, 40951, 40320, 39683, 39040, 38391, 37736, 37076, 36410],
  pack16u16 [35738, 35062, 34380, 33692, 33000, 32303, 31600, 30893, 30182, 29466, 28745, 28020, 27291, 26558, 25821, 25080],
  pack16u16 [24335, 23586, 22834, 22078, 21320, 20557, 19792, 19024, 18253, 17479, 16703, 15924, 15143, 14359, 13573, 12785],
  pack16u16 [11996, 11204, 10411, 9616,  8820,  8022,  7224,  6424,  5623,  4821,  4019,  3216,  2412,  1608,  804,   0]
]

/-- `fn[13] = _initTables`: populate `CRT16` (`w32_pows`, `w32_inv_pows_div16`, `fwd_stage_w`,
    `inv_stage_w`, `scale_even`, `scale_even_inv`) and `512`-entry `memCosSin` in linear memory. -/
private def pkfFnInitTables : EvmFn :=
  let unpackCosWords : List EvmStmt :=
    (cosQuarterWords.zipIdx).map fun (w, blk) =>
      seqList [
        setVar 38 (pushWord w),
        setVar 39 (pushNat 0),
        whileDo (eLt (getVar 39) (pushNat 16)) (seqList [
          setVar 40 (eAnd (eShr (getVar 38) (eSub (pushNat 240) (eShl (getVar 39) (pushNat 4)))) (pushNat 0xffff)),
          mstore (eAdd (pushNat (memCosQuarter + 32 + blk * 512)) (eShl (getVar 39) (pushNat 5))) (getVar 40),
          setVar 39 (eAdd (getVar 39) (pushNat 1))
        ])
      ]
  { name := "_initTables"
    body := seqList ([
      -- 1. `w32_pows[0..15]` and `w32_inv_pows_div16[0..15]`
      setVar 28 (pushNat 1),
      setVar 29 (pushNat pkfInv16),
      setVar 30 (pushNat 0),
      whileDo (eLt (getVar 30) (pushNat 16)) (seqList [
        mstore (eAdd (pushNat memCrtW32) (eShl (getVar 30) (pushNat 5))) (getVar 28),
        mstore (eAdd (pushNat memCrtW32Inv) (eShl (getVar 30) (pushNat 5))) (getVar 29),
        setVar 28 (pMulMod (getVar 28) (pushNat pkfW32)),
        setVar 29 (pMulMod (getVar 29) (pushNat pkfW32Inv)),
        setVar 30 (eAdd (getVar 30) (pushNat 1))
      ]),
      -- 2. `fwd_stage_w[s][j]` and `inv_stage_w[s][j]`
      setVar 30 (pushNat 0), -- s = 0..3
      whileDo (eLt (getVar 30) (pushNat 4)) (seqList [
        setVar 31 (eShl (pushNat 1) (getVar 30)),          -- half = 1 << s
        setVar 32 (eDiv (pushNat 8) (getVar 31)),          -- step = 16 / (2 * half) = 8 / half
        -- wf = W16^step, wi = W16Inv^step (step in {8, 4, 2, 1})
        setVar 33 (pushNat 1),
        setVar 34 (pushNat 1),
        setVar 35 (pushNat 0),
        whileDo (eLt (getVar 35) (getVar 32)) (seqList [
          setVar 33 (pMulMod (getVar 33) (pushNat pkfW16)),
          setVar 34 (pMulMod (getVar 34) (pushNat pkfW16Inv)),
          setVar 35 (eAdd (getVar 35) (pushNat 1))
        ]),
        setVar 36 (pushNat 1),
        setVar 37 (pushNat 1),
        setVar 35 (pushNat 0),
        whileDo (eLt (getVar 35) (getVar 31)) (seqList [
          setVar 38 (eShl (eAdd (eShl (getVar 30) (pushNat 3)) (getVar 35)) (pushNat 5)),
          mstore (eAdd (pushNat memCrtFwdW) (getVar 38)) (getVar 36),
          mstore (eAdd (pushNat memCrtInvW) (getVar 38)) (getVar 37),
          setVar 36 (pMulMod (getVar 36) (getVar 33)),
          setVar 37 (pMulMod (getVar 37) (getVar 34)),
          setVar 35 (eAdd (getVar 35) (pushNat 1))
        ]),
        setVar 30 (eAdd (getVar 30) (pushNat 1))
      ]),
      -- 3. `scale_even[m][k]` & `scale_even_inv[m][k]` (m = 0..15, k = 0..7)
      setVar 30 (pushNat 0), -- m
      setVar 31 (pushNat pkfW32),    -- wm = W32^(2m+1)
      setVar 32 (pushNat pkfW32Inv), -- wmInv = W32Inv^(2m+1)
      whileDo (eLt (getVar 30) (pushNat 16)) (seqList [
        setVar 33 (eAdd (eShl (getVar 30) (pushNat 1)) (pushNat 1)),                 -- odd = 2m + 1
        setVar 34 (eAnd (eShr (pushNat pkfInvOdd16Packed) (eShl (getVar 30) (pushNat 2))) (pushNat 15)), -- sm
        setVar 35 (eAnd (eDiv (eSub (eMul (getVar 33) (getVar 34)) (pushNat 1)) (pushNat 16)) (pushNat 1)), -- t & 1
        ifThenElse (eIsZero (getVar 35))
          (seqList [setVar 36 (pushNat 1), setVar 37 (pushNat 1)])
          (seqList [setVar 36 (pushNat pkfW16), setVar 37 (pushNat pkfW16Inv)]),     -- (cm, cmInv)
        setVar 38 (pushNat 1), -- cm^k
        setVar 39 (pushNat 1), -- cmInv^k
        setVar 40 (pushNat 0), -- k = 0..7
        whileDo (eLt (getVar 40) (pushNat 8)) (seqList [
          setVar 41 (eShr (eMul (getVar 34) (getVar 40)) (pushNat 3)),               -- q_exp = (sm * k) >> 3
          setVar 42 (getVar 38),
          setVar 43 (getVar 39),
          setVar 44 (pushNat 0),
          whileDo (eLt (getVar 44) (getVar 41)) (seqList [
            setVar 42 (pMulMod (getVar 42) (getVar 31)),
            setVar 43 (pMulMod (getVar 43) (getVar 32)),
            setVar 44 (eAdd (getVar 44) (pushNat 1))
          ]),
          setVar 44 (eShl (eAdd (eShl (getVar 30) (pushNat 3)) (getVar 40)) (pushNat 5)),
          mstore (eAdd (pushNat memCrtScale) (getVar 44)) (getVar 42),
          mstore (eAdd (pushNat memCrtScaleInv) (getVar 44)) (getVar 43),
          setVar 38 (pMulMod (getVar 38) (getVar 36)),
          setVar 39 (pMulMod (getVar 39) (getVar 37)),
          setVar 40 (eAdd (getVar 40) (pushNat 1))
        ]),
        setVar 31 (pMulMod (getVar 31) (pushNat pkfW16)),
        setVar 32 (pMulMod (getVar 32) (pushNat pkfW16Inv)),
        setVar 30 (eAdd (getVar 30) (pushNat 1))
      ]),
      -- 4. Unpack `COS_Q16_QUARTER[0..128]` and build 512-entry `memCosSin`
      mstore (pushNat memCosQuarter) (pushNat 65536)
    ] ++ unpackCosWords ++ [
      -- Fill `memCosSin[t]` with `((cos_q16(t) + BIAS) << 64) | (sin_q16(t) + BIAS)` for `t = 0..511`
      setVar 30 (pushNat 0),
      whileDo (eLt (getVar 30) (pushNat 512)) (seqList [
        -- Evaluate cos_q16(t) + BIAS into var 31
        ifThenElse (eLe (getVar 30) (pushNat 128))
          (setVar 31 (eAdd (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (getVar 30) (pushNat 5))))))
          (ifThenElse (eLe (getVar 30) (pushNat 256))
            (setVar 31 (eSub (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (eSub (pushNat 256) (getVar 30)) (pushNat 5))))))
            (ifThenElse (eLe (getVar 30) (pushNat 384))
              (setVar 31 (eSub (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (eSub (getVar 30) (pushNat 256)) (pushNat 5))))))
              (setVar 31 (eAdd (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (eSub (pushNat 512) (getVar 30)) (pushNat 5)))))))),
        -- Evaluate sin_q16(t) + BIAS = cos_q16((t + 384) & 511) + BIAS into var 32
        setVar 33 (eAnd (eAdd (getVar 30) (pushNat 384)) (pushNat 511)),
        ifThenElse (eLe (getVar 33) (pushNat 128))
          (setVar 32 (eAdd (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (getVar 33) (pushNat 5))))))
          (ifThenElse (eLe (getVar 33) (pushNat 256))
            (setVar 32 (eSub (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (eSub (pushNat 256) (getVar 33)) (pushNat 5))))))
            (ifThenElse (eLe (getVar 33) (pushNat 384))
              (setVar 32 (eSub (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (eSub (getVar 33) (pushNat 256)) (pushNat 5))))))
              (setVar 32 (eAdd (pushNat pkfCosBias) (eMload (eAdd (pushNat memCosQuarter) (eShl (eSub (pushNat 512) (getVar 33)) (pushNat 5)))))))),
        mstore (eAdd (pushNat memCosSin) (eShl (getVar 30) (pushNat 5)))
          (eOr (eShl (getVar 31) (pushNat 64)) (getVar 32)),
        setVar 30 (eAdd (getVar 30) (pushNat 1))
      ])
    ])
  }

/-- `fn[14] = _ringToK8`: `ring_to_k8_coords(memRingU -> memCoords)`. -/
private def pkfFnRingToK8 : EvmFn := {
  name := "_ringToK8"
  body := seqList [
    setVar 28 (pushNat 0),
    whileDo (eLt (getVar 28) (pushNat 64)) (seqList [
      mstore (eAdd (pushNat memCoords) (eShl (getVar 28) (pushNat 5))) (pushNat 0),
      setVar 28 (eAdd (getVar 28) (pushNat 1))
    ]),
    setVar 28 (pushNat 0), -- r = 0..15
    whileDo (eLt (getVar 28) (pushNat 16)) (seqList [
      setVar 29 (pushNat 0), -- q = 0..15
      whileDo (eLt (getVar 29) (pushNat 16)) (seqList [
        setVar 30 (eAnd (eShr (pushNat pkfBitrev4Packed) (eShl (getVar 29) (pushNat 2))) (pushNat 15)),
        setVar 31 (eMload (eAdd (pushNat memRingU) (eShl (eAdd (eShl (getVar 29) (pushNat 4)) (getVar 28)) (pushNat 5)))),
        mstore (eAdd (pushNat memDftLane) (eShl (getVar 30) (pushNat 5)))
          (pMulMod (getVar 31) (eMload (eAdd (pushNat memCrtW32) (eShl (getVar 29) (pushNat 5))))),
        setVar 29 (eAdd (getVar 29) (pushNat 1))
      ]),
      setVar 32 (pushNat memCrtFwdW),
      .callFn fnIdxDft16,
      setVar 29 (pushNat 0), -- m = 0..15
      whileDo (eLt (getVar 29) (pushNat 16)) (seqList [
        setVar 30 (eAnd (eMul (eAdd (eShl (getVar 29) (pushNat 1)) (pushNat 1)) (eShr (getVar 28) (pushNat 1))) (pushNat 7)), -- k
        setVar 31 (pMulMod
          (eMload (eAdd (pushNat memDftLane) (eShl (getVar 29) (pushNat 5))))
          (eMload (eAdd (pushNat memCrtScaleInv) (eShl (eAdd (eShl (getVar 29) (pushNat 3)) (getVar 30)) (pushNat 5))))),
        -- Target K8 index = 2*m + (r & 1), slot k
        setVar 33 (eAdd (pushNat memCoords) (eShl (eAdd (eShl (getVar 29) (pushNat 1)) (eAnd (getVar 28) (pushNat 1))) (pushNat 6))),
        ifThenElse (eLt (getVar 30) (pushNat 4))
          (mstore (getVar 33) (eOr (eMload (getVar 33)) (eShl (getVar 31) (eShl (getVar 30) (pushNat 6)))))
          (mstore (eAdd (getVar 33) (pushNat 32))
            (eOr (eMload (eAdd (getVar 33) (pushNat 32))) (eShl (getVar 31) (eShl (eSub (getVar 30) (pushNat 4)) (pushNat 6))))),
        setVar 29 (eAdd (getVar 29) (pushNat 1))
      ]),
      setVar 28 (eAdd (getVar 28) (pushNat 1))
    ])
  ]
}

/-- `fn[15] = _dualK8`: `dual_k8_functional(memHSwar -> memYs)` reading `h[c]` directly from the
    64 4-lane SWAR words at `memHSwar`! -/
private def pkfFnDualK8 : EvmFn := {
  name := "_dualK8"
  body := seqList [
    setVar 28 (pushNat 0),
    whileDo (eLt (getVar 28) (pushNat 64)) (seqList [
      mstore (eAdd (pushNat memYs) (eShl (getVar 28) (pushNat 5))) (pushNat 0),
      setVar 28 (eAdd (getVar 28) (pushNat 1))
    ]),
    setVar 28 (pushNat 0), -- r = 0..15
    whileDo (eLt (getVar 28) (pushNat 16)) (seqList [
      setVar 29 (pushNat 0), -- q = 0..15
      whileDo (eLt (getVar 29) (pushNat 16)) (seqList [
        setVar 30 (eAnd (eShr (pushNat pkfBitrev4Packed) (eShl (getVar 29) (pushNat 2))) (pushNat 15)),
        -- idx = 16*q + r; SWAR word = idx >> 2, lane = idx & 3 = r & 3!
        setVar 31 (eAdd (eShl (getVar 29) (pushNat 4)) (getVar 28)),
        setVar 33 (eAnd (eShr (eMload (eAdd (pushNat memHSwar) (eShl (eShr (getVar 31) (pushNat 2)) (pushNat 5))))
                              (eShl (eAnd (getVar 28) (pushNat 3)) (pushNat 6)))
                        (pushNat pkfMask64)),
        mstore (eAdd (pushNat memDftLane) (eShl (getVar 30) (pushNat 5)))
          (pMulMod (getVar 33) (eMload (eAdd (pushNat memCrtW32Inv) (eShl (getVar 29) (pushNat 5))))),
        setVar 29 (eAdd (getVar 29) (pushNat 1))
      ]),
      setVar 32 (pushNat memCrtInvW),
      .callFn fnIdxDft16,
      setVar 29 (pushNat 0), -- m = 0..15
      whileDo (eLt (getVar 29) (pushNat 16)) (seqList [
        setVar 30 (eAnd (eMul (eAdd (eShl (getVar 29) (pushNat 1)) (pushNat 1)) (eShr (getVar 28) (pushNat 1))) (pushNat 7)), -- k
        setVar 31 (pMulMod
          (eMload (eAdd (pushNat memDftLane) (eShl (getVar 29) (pushNat 5))))
          (eMload (eAdd (pushNat memCrtScale) (eShl (eAdd (eShl (getVar 29) (pushNat 3)) (getVar 30)) (pushNat 5))))),
        ifThenElse (eIsZero (getVar 30))
          (setVar 33 (pushNat 0))
          (seqList [setVar 33 (eSub (pushNat 8) (getVar 30)), setVar 31 (pMulMod (getVar 31) (pushNat pkfW32Inv))]),
        setVar 34 (eAdd (pushNat memYs) (eShl (eAdd (eShl (getVar 29) (pushNat 1)) (eAnd (getVar 28) (pushNat 1))) (pushNat 6))),
        ifThenElse (eLt (getVar 33) (pushNat 4))
          (mstore (getVar 34) (eOr (eMload (getVar 34)) (eShl (getVar 31) (eShl (getVar 33) (pushNat 6)))))
          (mstore (eAdd (getVar 34) (pushNat 32))
            (eOr (eMload (eAdd (getVar 34) (pushNat 32))) (eShl (getVar 31) (eShl (eSub (getVar 33) (pushNat 4)) (pushNat 6))))),
        setVar 29 (eAdd (getVar 29) (pushNat 1))
      ]),
      setVar 28 (eAdd (getVar 28) (pushNat 1))
    ])
  ]
}

/-- `fn[16] = _dotK8_32`: `<memCoords[0..31], memYs[0..31]>` in `K_8` -> `(var 46, var 47)`. -/
private def pkfFnDotK8_32 : EvmFn := {
  name := "_dotK8_32"
  body := seqList [
    mstore (pushNat memDotTmp) (pushNat 0),
    mstore (pushNat (memDotTmp + 32)) (pushNat 0),
    mstore (pushNat (memDotTmp + 64)) (pushNat 0),
    whileDo (eLt (eMload (pushNat memDotTmp)) (pushNat 32)) (seqList [
      setVar 31 (eShl (eMload (pushNat memDotTmp)) (pushNat 6)),
      callMulK8
        (eMload (eAdd (pushNat memCoords) (getVar 31)))
        (eMload (eAdd (pushNat (memCoords + 32)) (getVar 31)))
        (eMload (eAdd (pushNat memYs) (getVar 31)))
        (eMload (eAdd (pushNat (memYs + 32)) (getVar 31))),
      callAdd4 (eMload (pushNat (memDotTmp + 32))) (getVar 46),
      mstore (pushNat (memDotTmp + 32)) (getVar 43),
      callAdd4 (eMload (pushNat (memDotTmp + 64))) (getVar 47),
      mstore (pushNat (memDotTmp + 64)) (getVar 43),
      mstore (pushNat memDotTmp) (eAdd (eMload (pushNat memDotTmp)) (pushNat 1))
    ]),
    setVar 46 (eMload (pushNat (memDotTmp + 32))),
    setVar 47 (eMload (pushNat (memDotTmp + 64)))
  ]
}

/-- `fn[17] = _chalOp18`: deterministically sample `C_{80,0}` challenge from `(var 32 = chalSeed,
    var 33 = rejNonce)` and run the exact float-free Q16 spectral check across all 128 primitive
    512th roots -> `var 45 = 1` iff `max_{j<128} (re^2 + im^2) <= 1391434927281`. -/
private def pkfFnChalOp18 : EvmFn :=
  let hashC80Block (blkIdx : EvmStmt) : EvmStmt :=
    seqList [
      -- "dsig/c80/v1" (11 B) || chalSeed (32 B) || trial (1 B) || blkIdx_le4 (4 B) = 48 B at 0x0600
      mstore (pushNat 0x0600) (pushWord (bytesToWordBE (asciiBytes "dsig/c80/v1" ++ List.replicate 21 0))),
      mstore (pushNat 0x060b) (getVar 32),
      mstore8 (pushNat 0x062b) (getVar 33),
      mstore8 (pushNat 0x062c) (eAnd blkIdx (pushNat 0xff)),
      mstore8 (pushNat 0x062d) (eAnd (eShr blkIdx (pushNat 8)) (pushNat 0xff)),
      mstore8 (pushNat 0x062e) (eAnd (eShr blkIdx (pushNat 16)) (pushNat 0xff)),
      mstore8 (pushNat 0x062f) (eAnd (eShr blkIdx (pushNat 24)) (pushNat 0xff)),
      setVar 35 (eKeccakMem (pushNat 0x0600) (pushNat 48))
    ]
  { name := "_chalOp18"
    body := seqList [
      -- 1. Init Fisher-Yates `perm[0..255] = 0..255`
      setVar 28 (pushNat 0),
      whileDo (eLt (getVar 28) (pushNat 256)) (seqList [
        mstore8 (eAdd (pushNat memChalPerm) (getVar 28)) (getVar 28),
        setVar 28 (eAdd (getVar 28) (pushNat 1))
      ]),
      -- 2. Draw `80` unbiased distinct indices via Fisher-Yates
      setVar 34 (pushNat 0), -- blk_idx
      hashC80Block (getVar 34), -- sets var 35 = blk
      setVar 36 (pushNat 0), -- boff
      setVar 28 (pushNat 0), -- k = 0..79
      whileDo (eLt (getVar 28) (pushNat 80)) (seqList [
        setVar 29 (eSub (pushNat 256) (getVar 28)),        -- rem = 256 - k
        setVar 30 (eMul (eDiv (pushNat 65535) (getVar 29)) (getVar 29)), -- limit
        setVar 31 (pushNat 1),                             -- loop flag
        setVar 37 (pushNat 0),                             -- r
        whileDo (getVar 31) (seqList [
          whenDo (eGt (eAdd (getVar 36) (pushNat 2)) (pushNat 32)) (seqList [
            setVar 34 (eAdd (getVar 34) (pushNat 1)),
            hashC80Block (getVar 34),
            setVar 36 (pushNat 0)
          ]),
          -- LE u16 from blk[boff..boff+2]
          setVar 38 (eAnd (eShr (getVar 35) (eSub (pushNat 248) (eShl (getVar 36) (pushNat 3)))) (pushNat 0xff)),
          setVar 39 (eAnd (eShr (getVar 35) (eSub (pushNat 240) (eShl (getVar 36) (pushNat 3)))) (pushNat 0xff)),
          setVar 38 (eOr (getVar 38) (eShl (getVar 39) (pushNat 8))),
          setVar 36 (eAdd (getVar 36) (pushNat 2)),
          whenDo (eLt (getVar 38) (getVar 30)) (seqList [
            setVar 37 (eMod (getVar 38) (getVar 29)),
            setVar 31 (pushNat 0)
          ])
        ]),
        -- Swap perm[k] and perm[k + r]
        setVar 38 (eAdd (getVar 28) (getVar 37)),          -- pick = k + r
        setVar 39 (eAnd (eShr (eMload (eAdd (pushNat memChalPerm) (getVar 28))) (pushNat 248)) (pushNat 0xff)),
        setVar 40 (eAnd (eShr (eMload (eAdd (pushNat memChalPerm) (getVar 38))) (pushNat 248)) (pushNat 0xff)),
        mstore8 (eAdd (pushNat memChalPerm) (getVar 28)) (getVar 40),
        mstore8 (eAdd (pushNat memChalPerm) (getVar 38)) (getVar 39),
        mstore (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5))) (getVar 40),
        setVar 28 (eAdd (getVar 28) (pushNat 1))
      ]),
      -- 3. Draw 80 unbiased signs: "dsig/c80/signs/v1" (17 B) || chalSeed (32 B) || trial (1 B) = 50 B
      mstore (pushNat 0x0600) (pushWord (bytesToWordBE (asciiBytes "dsig/c80/signs/v1" ++ List.replicate 15 0))),
      mstore (pushNat 0x0611) (getVar 32),
      mstore8 (pushNat 0x0631) (getVar 33),
      setVar 35 (eKeccakMem (pushNat 0x0600) (pushNat 50)), -- sign_blk
      setVar 28 (pushNat 0),
      whileDo (eLt (getVar 28) (pushNat 80)) (seqList [
        setVar 36 (eAnd (eShr (getVar 35) (eSub (pushNat 248) (eShl (eShr (getVar 28) (pushNat 3)) (pushNat 3)))) (pushNat 0xff)),
        setVar 37 (eAnd (eShr (getVar 36) (eAnd (getVar 28) (pushNat 7))) (pushNat 1)), -- 1 => pos (+0), 0 => neg (+256)
        setVar 38 (eMload (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5)))),
        ifThenElse (getVar 37)
          (mstore (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5))) (eShl (getVar 38) (pushNat 16)))
          (mstore (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5))) (eOr (eShl (getVar 38) (pushNat 16)) (pushNat 256))),
        setVar 28 (eAdd (getVar 28) (pushNat 1))
      ]),
      -- 4. Branchless packed `(re, im)` Q16 spectral check across all 128 primitive 512th roots!
      setVar 45 (pushNat 1),
      setVar 28 (pushNat 0), -- j = 0..127
      whileDo (eAnd (getVar 45) (eLt (getVar 28) (pushNat 128))) (seqList [
        setVar 29 (eAdd (eShl (getVar 28) (pushNat 1)) (pushNat 1)), -- step = 2j + 1
        setVar 30 (pushNat 0),                                       -- acc = (reSum << 64) | imSum
        setVar 31 (pushNat 0),                                       -- k = 0..79
        whileDo (eLt (getVar 31) (pushNat 80)) (seqList [
          setVar 36 (eMload (eAdd (pushNat memChalItems) (eShl (getVar 31) (pushNat 5)))),
          setVar 37 (eAnd (eAdd (eMul (eShr (getVar 36) (pushNat 16)) (getVar 29)) (eAnd (getVar 36) (pushNat 511))) (pushNat 511)),
          setVar 30 (eAdd (getVar 30) (eMload (eAdd (pushNat memCosSin) (eShl (getVar 37) (pushNat 5))))),
          setVar 31 (eAdd (getVar 31) (pushNat 1))
        ]),
        -- Unbias `re` and `im` and check `re^2 + im^2 <= OP18_Q16_MAX_SQ`
        setVar 36 (eShr (getVar 30) (pushNat 64)),
        setVar 37 (eAnd (getVar 30) (pushNat pkfMask64)),
        ifThenElse (eGe (getVar 36) (pushNat pkfCosBias80))
          (setVar 36 (eSub (getVar 36) (pushNat pkfCosBias80)))
          (setVar 36 (eSub (pushNat pkfCosBias80) (getVar 36))),
        ifThenElse (eGe (getVar 37) (pushNat pkfCosBias80))
          (setVar 37 (eSub (getVar 37) (pushNat pkfCosBias80)))
          (setVar 37 (eSub (pushNat pkfCosBias80) (getVar 37))),
        whenDo (eGt (eAdd (eMul (getVar 36) (getVar 36)) (eMul (getVar 37) (getVar 37))) (pushNat pkfOp18MaxSq))
          (setVar 45 (pushNat 0)),
        setVar 28 (eAdd (getVar 28) (pushNat 1))
      ])
    ] }

/-! ## 4. Main `verifyReceipt(bytes32,bytes32,bytes)` Entrypoint -/

/-- Helper: write `descriptor_bytes` (`16 B`) for `Standard128` (`projMode`, `vRings`, `kappa`,
    `g=17`, `n_tr=6`, `t_max=64`, `b_fresh_max`) at memory address `dst`. -/
private def writeDescriptor16 (dst : Nat) (projMode vRings kappa bFreshMax : EvmStmt) : EvmStmt :=
  seqList [
    mstore8 (pushNat dst) (pushNat 1),                   -- tier = Standard128 (1)
    mstore8 (pushNat (dst + 1)) projMode,
    mstore8 (pushNat (dst + 2)) vRings,
    mstore8 (pushNat (dst + 3)) kappa,
    mstore8 (pushNat (dst + 4)) (pushNat 17),            -- g_groups = 17
    mstore8 (pushNat (dst + 5)) (pushNat 6),             -- n_trace = 6
    mstore8 (pushNat (dst + 6)) (pushNat 64),            -- t_max_lo = 64
    mstore8 (pushNat (dst + 7)) (pushNat 0),             -- t_max_hi = 0
    callBswap64 bFreshMax,
    -- Write 8-byte LE `bFreshMax` at `dst + 8..15` via `mstore8` loop (safe against tail overwrite!)
    setVar 36 (pushNat 0),
    whileDo (eLt (getVar 36) (pushNat 8)) (seqList [
      mstore8 (eAdd (pushNat (dst + 8)) (getVar 36))
        (eAnd (eShr bFreshMax (eShl (getVar 36) (pushNat 3))) (pushNat 0xff)),
      setVar 36 (eAdd (getVar 36) (pushNat 1))
    ])
  ]

/-- Helper: absorb `byteLen` bytes from calldata offset `cdOff` into `FsTranscript` with `tag`. -/
private def fsAbsorbCalldata (tag : Nat) (cdOff byteLen : EvmStmt) : EvmStmt :=
  seqList [
    calldataCopy (pushNat (memFsScratch + 55)) cdOff byteLen,
    setVar 32 (pushNat tag),
    setVar 33 byteLen,
    .callFn fnIdxFsAbsorb
  ]

/-- Helper: absorb a single 32-byte word `w` into `FsTranscript` with `tag`. -/
private def fsAbsorbWord32 (tag : Nat) (w : EvmStmt) : EvmStmt :=
  seqList [
    mstore (pushNat (memFsScratch + 55)) w,
    setVar 32 (pushNat tag),
    setVar 33 (pushNat 32),
    .callFn fnIdxFsAbsorb
  ]

/-- Helper: `FsTranscript::squeeze_32(domainTag)` -> `var 47`. -/
private def fsSqueeze32 (domain : String) : EvmStmt :=
  let bs := asciiBytes domain
  let dLen := bs.length
  let padded := bs ++ List.replicate (32 - dLen) 0
  let domWord := bytesToWordBE (padded.take 32)
  seqList [
    -- 'D' (1 B) || domain (dLen B) || state[0..48] (48 B) || ctr_le8 (8 B) at 0x0600
    mstore8 (pushNat 0x0600) (pushNat 0x44),
    mstore (pushNat 0x0601) (pushWord domWord),
    mstore (pushNat (0x0601 + dLen)) (eMload (pushNat memFsSt0)),
    mstore (pushNat (0x0621 + dLen)) (eMload (pushNat memFsSt1)),
    callBswap64 (eMload (pushNat memFsCtr)),
    mstore (pushNat (0x0631 + dLen)) (eShl (getVar 43) (pushNat 192)),
    mstore (pushNat memFsCtr) (eAdd (eMload (pushNat memFsCtr)) (pushNat 1)),
    setVar 47 (eKeccakMem (pushNat 0x0600) (pushNat (1 + dLen + 56)))
  ]

private def pkfReturnFalse : EvmStmt := returnWords [pushNat 0]

/-- Complete single-tx `Standard128` `PikkuFoldKeccak` verifier body for
    `verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes proof) returns (bool)`. -/
private def pkfVerifyReceipt : EvmStmt :=
  seqList [
    require (eIsZero eCallvalue) "TransferFailed()",
    requireCalldataMin 132,
    setVar 1 (eCalldataLoad (pushNat 4)),    -- vkDigest
    setVar 2 (eCalldataLoad (pushNat 36)),   -- statementsRoot
    setVar 22 (eCalldataLoad (pushNat 68)),  -- proofRelOff (from byte 4)
    require
      (eAnd (eGe (getVar 22) (pushNat 96))
        (eAnd (eLe (getVar 22) (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) (getVar 22)) eCalldataSize)))
      "InvalidTerms()",
    setVar 4 (eCalldataLoad (eAdd (pushNat 4) (getVar 22))), -- proofLen
    setVar 3 (eAdd (pushNat 36) (getVar 22)),                -- proofBase
    require
      (eAnd (eLe (getVar 4) (pushNat 0x100000))
        (eLe (eAdd (getVar 3) (getVar 4)) eCalldataSize))
      "InvalidTerms()",
    -- Non-zero sentinel guard (`vkDigest != 0`, `statementsRoot != 0`, Nomad defense!)
    whenDo (eOr (eIsZero (getVar 1)) (eIsZero (getVar 2))) pkfReturnFalse,

    -- Locate `(projMode, vRings, kappa)` by probing the 3 valid Standard128 ranks `kappa ∈ {4, 5, 6}`!
    setVar 7 (pushNat 0), -- matched kappa (0 = none)
    setVar 22 (pushNat 4),
    whileDo (eAnd (eIsZero (getVar 7)) (eLe (getVar 22) (pushNat 6))) (seqList [
      setVar 10 (eAdd (eAdd (getVar 3) (pushNat 32)) (eMul (getVar 22) (pushNat 1568))),
      whenDo (eLe (eAdd (getVar 10) (pushNat 64)) (eAdd (getVar 3) (getVar 4))) (seqList [
        setVar 23 (eCalldataLoad (getVar 10)),
        -- Magic "PKFK" = 0x504b464b at bytes 0..3, tier = 1 at byte 4
        whenDo (eAnd (eEq (eShr (getVar 23) (pushNat 224)) (pushNat 0x504b464b))
                     (eEq (eAnd (eShr (getVar 23) (pushNat 216)) (pushNat 0xff)) (pushNat 1))) (seqList [
          setVar 5 (eAnd (eShr (getVar 23) (pushNat 208)) (pushNat 0xff)), -- projMode
          setVar 6 (eAnd (eShr (getVar 23) (pushNat 200)) (pushNat 0xff)), -- vRings
          whenDo (eAnd (eLe (getVar 5) (pushNat 1))
                       (eAnd (eGe (getVar 6) (pushNat 1)) (eLe (getVar 6) (pushNat 20)))) (seqList [
            -- Expected kappa for (Standard128, projMode, vRings, t_max=64) under TTRP's sound
            -- `S_JL = 1024` (`W5_09 H1`: both projMode 0 and 1 execute TTRP so never under-size
            -- kappa = 4 at vRings = 20!): vRings <= 12 -> 4; vRings <= 18 -> 5; vRings <= 20 -> 6!
            ifThenElse (eLe (getVar 6) (pushNat 12))
              (setVar 24 (pushNat 4))
              (ifThenElse (eLe (getVar 6) (pushNat 18))
                (setVar 24 (pushNat 5))
                (setVar 24 (pushNat 6))),
            -- Expected total envelope length = 32 + kappa*1568 + 64 + 6*49 + vRings*98 + 544*4 + 3136
            --                                = 5702 + kappa*1568 + vRings*98
            setVar 25 (eAdd (pushNat 5702) (eAdd (eMul (getVar 24) (pushNat 1568)) (eMul (getVar 6) (pushNat 98)))),
            whenDo (eAnd (eEq (getVar 24) (getVar 22)) (eEq (getVar 4) (getVar 25)))
              (setVar 7 (getVar 24))
          ])
        ])
      ]),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),
    whenDo (eIsZero (getVar 7)) pkfReturnFalse,

    -- Exact offsets & header checks (`pkfOff`, `rejNonce < 64`, `epoch == 0`, `0 < bFresh <= bFreshMax`)
    setVar 10 (eAdd (eAdd (getVar 3) (pushNat 32)) (eMul (getVar 7) (pushNat 1568))),
    setVar 23 (eCalldataLoad (getVar 10)),
    setVar 9 (eAnd (eShr (getVar 23) (pushNat 192)) (pushNat 0xff)), -- rejNonce
    whenDo (eGe (getVar 9) (pushNat 64)) pkfReturnFalse,
    -- proof_epoch (bytes 8..11) MUST be 0
    whenDo (eNe (eAnd (eShr (getVar 23) (pushNat 160)) (pushNat pkfMask32)) (pushNat 0)) pkfReturnFalse,
    -- bFresh (bytes 12..19 LE)
    callBswap64 (eAnd (eShr (getVar 23) (pushNat 96)) (pushNat pkfMask64)),
    setVar 8 (getVar 43),
    -- bFreshMax = 1 << ((vRings + 9) / 2)
    setVar 24 (eShl (pushNat 1) (eDiv (eAdd (getVar 6) (pushNat 9)) (pushNat 2))),
    whenDo (eOr (eIsZero (getVar 8)) (eGt (getVar 8) (getVar 24))) pkfReturnFalse,

    -- Verify `vkDigest == keccak256("DRGFI/PKFK/VK/v1" || crs_seed || descriptor_bytes)` (`64 B` at `0x0600`)
    mstore (pushNat 0x0600) (pushWord (bytesToWordBE (asciiBytes "DRGFI/PKFK/VK/v1" ++ List.replicate 16 0))),
    mstore (pushNat 0x0610) (eCalldataLoad (getVar 3)),
    writeDescriptor16 0x0630 (getVar 5) (getVar 6) (getVar 7) (getVar 24),
    whenDo (eNe (eKeccakMem (pushNat 0x0600) (pushNat 64)) (getVar 1)) pkfReturnFalse,

    -- Verify `cm_fresh_dig == keccak256("dsig/cm-fresh/v1" || cm_fresh_packed)` matches `proof[20..52]`
    setVar 25 (eMul (getVar 7) (pushNat 1568)), -- cm_bytes
    mstore (pushNat memFsScratch) (pushWord (bytesToWordBE (asciiBytes "dsig/cm-fresh/v1" ++ List.replicate 16 0))),
    calldataCopy (pushNat (memFsScratch + 16)) (eAdd (getVar 3) (pushNat 32)) (getVar 25),
    setVar 26 (eKeccakMem (pushNat memFsScratch) (eAdd (pushNat 16) (getVar 25))), -- cm_fresh_dig
    whenDo (eNe (getVar 26) (eCalldataLoad (eAdd (getVar 10) (pushNat 20)))) pkfReturnFalse,

    -- W5_09 M6: verify header bytes `52..64` equal `statementsRoot[..12]` (zero header malleability!)
    whenDo
      (eNe (eShr (eCalldataLoad (eAdd (getVar 10) (pushNat 52))) (pushNat 160))
           (eShr (getVar 2) (pushNat 160)))
      pkfReturnFalse,

    -- W5_09 M8: canonical-validate ALL `kappa * 256` 49-bit limbs (`< pkfQ49`) of `cm_fresh_packed`!
    -- Keep `var 24` (`bFreshMax`) and `var 26` (`cm_fresh_dig`) intact for Fiat-Shamir absorption.
    setVar 22 (pushNat 0),
    setVar 27 (eShl (getVar 7) (pushNat 8)),
    whileDo (eLt (getVar 22) (getVar 27)) (seqList [
      setVar 23 (eMul (getVar 22) (pushNat 49)),
      callBswap64 (eShr (eCalldataLoad (eAdd (eAdd (getVar 3) (pushNat 32)) (eDiv (getVar 23) (pushNat 8)))) (pushNat 192)),
      setVar 25 (eAnd (eShr (getVar 43) (eAnd (getVar 23) (pushNat 7))) (pushNat pkfQ49Mask)),
      whenDo (eGe (getVar 25) (pushNat pkfQ49)) pkfReturnFalse,
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Compute section offsets inside `pkfk_proof`
    setVar 11 (eAdd (getVar 10) (pushNat 64)),                          -- offTrace
    setVar 12 (eAdd (getVar 11) (pushNat 294)),                         -- offSc (6 * 49)
    setVar 13 (eAdd (getVar 12) (eMul (getVar 6) (pushNat 98))),        -- offJl (vRings * 2 * 49)
    setVar 14 (eAdd (getVar 13) (pushNat 2176)),                        -- offUAcc (544 * 4)
    setVar 15 (eAdd (getVar 14) (pushNat 1568)),                        -- offUFresh

    -- Check exact integer JL `l_2^2` norm bound: `sum_{i<544} p_JL[i]^2 <= 544 * bFresh^2`
    setVar 22 (pushNat 0), -- jl_norm_sq
    setVar 23 (pushNat 0), -- idx = 0..543
    whileDo (eLt (getVar 23) (pushNat 544)) (seqList [
      callBswap64 (eShr (eCalldataLoad (eAdd (getVar 13) (eShl (getVar 23) (pushNat 2)))) (pushNat 192)),
      setVar 25 (eAnd (getVar 43) (pushNat pkfMask32)), -- u32 LE
      whenDo (eGe (getVar 25) (pushNat (1 <<< 31)))
        (setVar 25 (eSub (pushNat (1 <<< 32)) (getVar 25))), -- abs_v
      setVar 22 (eAdd (getVar 22) (eMul (getVar 25) (getVar 25))),
      setVar 23 (eAdd (getVar 23) (pushNat 1))
    ]),
    whenDo (eGt (getVar 22) (eMul (pushNat 544) (eMul (getVar 8) (getVar 8)))) pkfReturnFalse,

    -- Initialize 384-bit dual-Keccak256 `FsTranscript`
    mstore (pushNat memFsSt0) (pushWord pkfFsInitH0Word),
    mstore (pushNat memFsSt1) (pushWord pkfFsInitH1Top16Word),
    mstore (pushNat memFsCtr) (pushNat 0),
    mstore (pushNat memFsUsed) (pushNat 32),

    -- Absorb tags `0x01 .. 0x0A`
    -- 0x01: descriptor (16 B)
    writeDescriptor16 (memFsScratch + 55) (getVar 5) (getVar 6) (getVar 7) (getVar 24),
    setVar 32 (pushNat 0x01), setVar 33 (pushNat 16), .callFn fnIdxFsAbsorb,
    -- 0x02: crs_seed (32 B)
    fsAbsorbWord32 0x02 (eCalldataLoad (getVar 3)),
    -- 0x03: cur_epoch = 0 (4 B LE)
    mstore (pushNat (memFsScratch + 55)) (pushNat 0),
    setVar 32 (pushNat 0x03), setVar 33 (pushNat 4), .callFn fnIdxFsAbsorb,
    -- 0x04: zero cm_acc_dig(kappa) (32 B)
    ifThenElse (eEq (getVar 7) (pushNat 4))
      (setVar 22 (pushWord pkfZeroCmAccDigK4))
      (ifThenElse (eEq (getVar 7) (pushNat 5))
        (setVar 22 (pushWord pkfZeroCmAccDigK5))
        (setVar 22 (pushWord pkfZeroCmAccDigK6))),
    fsAbsorbWord32 0x04 (getVar 22),
    -- 0x05: zero u_acc_dig (32 B)
    fsAbsorbWord32 0x05 (pushWord pkfZeroUAccDig),
    -- 0x06: zero r_acc (vRings * 49 zero bytes)
    setVar 22 (eMul (getVar 6) (pushNat 49)),
    setVar 23 (pushNat 0),
    whileDo (eLt (getVar 23) (getVar 22)) (seqList [
      mstore (eAdd (pushNat (memFsScratch + 55)) (getVar 23)) (pushNat 0),
      setVar 23 (eAdd (getVar 23) (pushNat 32))
    ]),
    setVar 32 (pushNat 0x06), setVar 33 (getVar 22), .callFn fnIdxFsAbsorb,
    -- 0x07: b_acc_prev = 0 (8 B)
    mstore (pushNat (memFsScratch + 55)) (pushNat 0),
    setVar 32 (pushNat 0x07), setVar 33 (pushNat 8), .callFn fnIdxFsAbsorb,
    -- 0x08: cm_fresh_dig (32 B)
    fsAbsorbWord32 0x08 (getVar 26),
    -- 0x09: b_fresh (8 B LE)
    callBswap64 (getVar 8),
    mstore (pushNat (memFsScratch + 55)) (eShl (getVar 43) (pushNat 192)),
    setVar 32 (pushNat 0x09), setVar 33 (pushNat 8), .callFn fnIdxFsAbsorb,
    -- 0x0A: statementsRoot (32 B)
    fsAbsorbWord32 0x0A (getVar 2),

    -- Squeeze `tt_seed` & absorb `0x10` (`p_JL`, `2176 B`)
    fsSqueeze32 "ttrp-seed",
    setVar 16 (getVar 47),
    fsAbsorbCalldata 0x10 (getVar 13) (pushNat 2176),

    -- Draw `N_tr = 6` trace challenges `(lam_grp, mu_row)` and verify `const_term(T_t) == <lam_t, p_JL>`
    setVar 22 (pushNat 0), -- t = 0..5
    whileDo (eLt (getVar 22) (pushNat 6)) (seqList [
      setVar 23 (pushNat 0), -- g = 0..16
      whileDo (eLt (getVar 23) (pushNat 17)) (seqList [
        .callFn fnIdxFsChalFq,
        mstore (eAdd (pushNat memLamGrp) (eShl (eAdd (eMul (getVar 22) (pushNat 17)) (getVar 23)) (pushNat 5))) (getVar 47),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      setVar 23 (pushNat 0), -- j = 0..31
      whileDo (eLt (getVar 23) (pushNat 32)) (seqList [
        .callFn fnIdxFsChalFq,
        mstore (eAdd (pushNat memMuRow) (eShl (eAdd (eShl (getVar 22) (pushNat 5)) (getVar 23)) (pushNat 5))) (getVar 47),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      -- Unpack canonical `T_t`
      setVar 32 (eAdd (getVar 11) (eMul (getVar 22) (pushNat 49))),
      .callFn fnIdxUnpackK8,
      whenDo (eIsZero (getVar 45)) pkfReturnFalse,
      mstore (eAdd (pushNat memTrace) (eShl (getVar 22) (pushNat 6))) (getVar 46),
      mstore (eAdd (pushNat (memTrace + 32)) (eShl (getVar 22) (pushNat 6))) (getVar 47),
      -- Compute `rhs = sum_g lam[t][g] * sum_j mu[t][j] * p_JL[g*32 + j] mod Q49`
      setVar 24 (pushNat 0), -- rhs
      setVar 23 (pushNat 0), -- g = 0..16
      whileDo (eLt (getVar 23) (pushNat 17)) (seqList [
        setVar 25 (pushNat 0), -- row_sum
        setVar 26 (pushNat 0), -- j = 0..31
        whileDo (eLt (getVar 26) (pushNat 32)) (seqList [
          setVar 27 (eAdd (eShl (getVar 23) (pushNat 5)) (getVar 26)),
          callBswap64 (eShr (eCalldataLoad (eAdd (getVar 13) (eShl (getVar 27) (pushNat 2)))) (pushNat 192)),
          setVar 27 (eAnd (getVar 43) (pushNat pkfMask32)),
          whenDo (eGe (getVar 27) (pushNat (1 <<< 31)))
            (setVar 27 (eSub (pushNat pkfQ49) (eSub (pushNat (1 <<< 32)) (getVar 27)))),
          setVar 25 (pAddMod (getVar 25) (pMulMod
            (eMload (eAdd (pushNat memMuRow) (eShl (eAdd (eShl (getVar 22) (pushNat 5)) (getVar 26)) (pushNat 5))))
            (getVar 27))),
          setVar 26 (eAdd (getVar 26) (pushNat 1))
        ]),
        setVar 24 (pAddMod (getVar 24) (pMulMod
          (eMload (eAdd (pushNat memLamGrp) (eShl (eAdd (eMul (getVar 22) (pushNat 17)) (getVar 23)) (pushNat 5))))
          (getVar 25))),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      whenDo (eNe (eAnd (eMload (eAdd (pushNat memTrace) (eShl (getVar 22) (pushNat 6)))) (pushNat pkfMask64)) (getVar 24))
        pkfReturnFalse,
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),
    fsAbsorbCalldata 0x11 (getVar 11) (pushNat 294),

    -- Draw `gamma_tr[0..5]`, `gamma_acc`, `alpha_acc` & initialize `claim = sum_t gamma_tr[t] * T_t`
    setVar 17 (pushNat 0),
    setVar 18 (pushNat 0),
    setVar 22 (pushNat 0),
    whileDo (eLt (getVar 22) (pushNat 6)) (seqList [
      .callFn fnIdxFsChalK8,
      mstore (eAdd (pushNat memGamma) (eShl (getVar 22) (pushNat 6))) (getVar 46),
      mstore (eAdd (pushNat (memGamma + 32)) (eShl (getVar 22) (pushNat 6))) (getVar 47),
      callMulK8 (getVar 46) (getVar 47)
        (eMload (eAdd (pushNat memTrace) (eShl (getVar 22) (pushNat 6))))
        (eMload (eAdd (pushNat (memTrace + 32)) (eShl (getVar 22) (pushNat 6)))),
      callAdd4 (getVar 17) (getVar 46), setVar 17 (getVar 43),
      callAdd4 (getVar 18) (getVar 47), setVar 18 (getVar 43),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),
    .callFn fnIdxFsChalK8, -- gamma_acc (unused at epoch 0, still drawn for FS alignment)
    .callFn fnIdxFsChalK8, -- alpha_acc

    -- Run `v_rings` degree-2 sumcheck rounds (`reduce_deg2_k`)
    setVar 22 (pushNat 0), -- rd = 0..vRings-1
    whileDo (eLt (getVar 22) (getVar 6)) (seqList [
      setVar 23 (eAdd (getVar 12) (eMul (getVar 22) (pushNat 98))), -- ro
      setVar 32 (getVar 23), .callFn fnIdxUnpackK8,
      whenDo (eIsZero (getVar 45)) pkfReturnFalse,
      setVar 24 (getVar 46), setVar 25 (getVar 47), -- y0
      setVar 32 (eAdd (getVar 23) (pushNat 49)), .callFn fnIdxUnpackK8,
      whenDo (eIsZero (getVar 45)) pkfReturnFalse,
      setVar 26 (getVar 46), setVar 27 (getVar 47), -- y2
      fsAbsorbCalldata 0x20 (getVar 23) (pushNat 98),
      .callFn fnIdxFsChalK8, -- r = (var 46, var 47)
      mstore (eAdd (pushNat memRSc) (eShl (getVar 22) (pushNat 6))) (getVar 46),
      mstore (eAdd (pushNat (memRSc + 32)) (eShl (getVar 22) (pushNat 6))) (getVar 47),
      -- Save y0, y2 in memTrace[0..1] (no longer needed after claim init!)
      mstore (pushNat memTrace) (getVar 24),
      mstore (pushNat (memTrace + 32)) (getVar 25),
      -- y1 = claim - y0 -> memTrace + 64
      callSub4 (getVar 17) (getVar 24), mstore (pushNat (memTrace + 64)) (getVar 43),
      callSub4 (getVar 18) (getVar 25), mstore (pushNat (memTrace + 96)) (getVar 43),
      -- d1 = y1 - y0 -> memTrace + 128
      callSub4 (eMload (pushNat (memTrace + 64))) (getVar 24), mstore (pushNat (memTrace + 128)) (getVar 43),
      callSub4 (eMload (pushNat (memTrace + 96))) (getVar 25), mstore (pushNat (memTrace + 160)) (getVar 43),
      -- d2 = (y2 - y1) - d1
      callSub4 (getVar 26) (eMload (pushNat (memTrace + 64))), setVar 24 (getVar 43),
      callSub4 (getVar 27) (eMload (pushNat (memTrace + 96))), setVar 25 (getVar 43),
      callSub4 (getVar 24) (eMload (pushNat (memTrace + 128))), setVar 24 (getVar 43),
      callSub4 (getVar 25) (eMload (pushNat (memTrace + 160))), setVar 25 (getVar 43),
      -- half_d2 = d2 * INV2
      callMulBaseK8 (getVar 24) (getVar 25) (pushNat pkfInv2),
      setVar 24 (getVar 46), setVar 25 (getVar 47),
      -- r_m1 = r - 1
      callSub4 (eMload (eAdd (pushNat memRSc) (eShl (getVar 22) (pushNat 6)))) (pushNat 1), setVar 26 (getVar 43),
      setVar 27 (eMload (eAdd (pushNat (memRSc + 32)) (eShl (getVar 22) (pushNat 6)))),
      -- inner = d1 + r_m1 * half_d2
      callMulK8 (getVar 26) (getVar 27) (getVar 24) (getVar 25),
      callAdd4 (eMload (pushNat (memTrace + 128))) (getVar 46), setVar 24 (getVar 43),
      callAdd4 (eMload (pushNat (memTrace + 160))) (getVar 47), setVar 25 (getVar 43),
      -- claim = y0 + r * inner
      callMulK8
        (eMload (eAdd (pushNat memRSc) (eShl (getVar 22) (pushNat 6))))
        (eMload (eAdd (pushNat (memRSc + 32)) (eShl (getVar 22) (pushNat 6))))
        (getVar 24) (getVar 25),
      callAdd4 (eMload (pushNat memTrace)) (getVar 46), setVar 17 (getVar 43),
      callAdd4 (eMload (pushNat (memTrace + 32))) (getVar 47), setVar 18 (getVar 43),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Absorb `0x30` (`u_acc || u_fresh`, `3136 B`) & squeeze `chal_seed`
    fsAbsorbCalldata 0x30 (getVar 14) (pushNat 3136),
    fsSqueeze32 "pikkufold-chal-c80",
    setVar 21 (getVar 47),

    -- Epoch 0: enforce `u_acc` (`1568 B = 49 * 32 B`) is identically zero!
    setVar 22 (pushNat 0),
    whileDo (eLt (getVar 22) (pushNat 49)) (seqList [
      whenDo (eNe (eCalldataLoad (eAdd (getVar 14) (eShl (getVar 22) (pushNat 5)))) (pushNat 0)) pkfReturnFalse,
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Unpack canonical `u_fresh` (`256` 49-bit limbs `< Q49`) into `memRingU`
    setVar 22 (pushNat 0),
    whileDo (eLt (getVar 22) (pushNat 256)) (seqList [
      setVar 23 (eMul (getVar 22) (pushNat 49)),
      callBswap64 (eShr (eCalldataLoad (eAdd (getVar 15) (eDiv (getVar 23) (pushNat 8)))) (pushNat 192)),
      setVar 24 (eAnd (eShr (getVar 43) (eAnd (getVar 23) (pushNat 7))) (pushNat pkfQ49Mask)),
      whenDo (eGe (getVar 24) (pushNat pkfQ49)) pkfReturnFalse,
      mstore (eAdd (pushNat memRingU) (eShl (getVar 22) (pushNat 5))) (getVar 24),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Init CRT16 & COS_SIN tables, then transform `u_fresh` -> `memCoords`
    .callFn fnIdxInitTbls,
    .callFn fnIdxRingToK8,

    -- Derive Kronecker-TT core masks (`17` groups) & evaluate `pi_ring[0..16]`
    setVar 22 (pushNat 0), -- g = 0..16
    whileDo (eLt (getVar 22) (pushNat 17)) (seqList [
      -- "dsig/ttrp-ring-core/v1" (22 B) || tt_seed (32 B) || g_le4 (4 B) = 58 B at 0x0600
      mstore (pushNat 0x0600) (pushWord (bytesToWordBE (asciiBytes "dsig/ttrp-ring-core/v1" ++ List.replicate 10 0))),
      mstore (pushNat 0x0616) (getVar 16),
      mstore8 (pushNat 0x0636) (getVar 22),
      mstore8 (pushNat 0x0637) (pushNat 0),
      mstore8 (pushNat 0x0638) (pushNat 0),
      mstore8 (pushNat 0x0639) (pushNat 0),
      mstore (eAdd (pushNat memTtMasks) (eShl (getVar 22) (pushNat 5))) (eKeccakMem (pushNat 0x0600) (pushNat 58)),
      mstore (eAdd (pushNat memPiRing) (eShl (getVar 22) (pushNat 6))) (pushNat 1),
      mstore (eAdd (pushNat (memPiRing + 32)) (eShl (getVar 22) (pushNat 6))) (pushNat 0),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),
    setVar 22 (pushNat 0), -- s = 0..n_cores-1
    setVar 23 (eDiv (eAdd (getVar 6) (pushNat 3)) (pushNat 4)), -- n_cores
    whileDo (eLt (getVar 22) (getVar 23)) (seqList [
      setVar 24 (eShl (getVar 22) (pushNat 2)), -- start = 4 * s
      setVar 25 (eAdd (getVar 24) (pushNat 4)),
      whenDo (eGt (getVar 25) (getVar 6)) (setVar 25 (getVar 6)), -- end = min(start + 4, vRings)
      -- Build `memEqBuf[0..core_len-1]`
      mstore (pushNat memEqBuf) (pushNat 1),
      mstore (pushNat (memEqBuf + 32)) (pushNat 0),
      setVar 26 (pushNat 1), -- len = 1
      setVar 27 (getVar 24), -- b = start..end-1
      whileDo (eLt (getVar 27) (getVar 25)) (seqList [
        -- Store `rb` at `memTrace`, `one_minus = 1 - rb` at `memTrace + 64`
        mstore (pushNat memTrace) (eMload (eAdd (pushNat memRSc) (eShl (getVar 27) (pushNat 6)))),
        mstore (pushNat (memTrace + 32)) (eMload (eAdd (pushNat (memRSc + 32)) (eShl (getVar 27) (pushNat 6)))),
        callSub4 (pushNat 1) (eMload (pushNat memTrace)), mstore (pushNat (memTrace + 64)) (getVar 43),
        callSub4 (pushNat 0) (eMload (pushNat (memTrace + 32))), mstore (pushNat (memTrace + 96)) (getVar 43),
        mstore (pushNat memDotTmp) (pushNat 0), -- j = 0..len-1
        whileDo (eLt (eMload (pushNat memDotTmp)) (getVar 26)) (seqList [
          mstore (pushNat (memDotTmp + 32)) (eShl (eMload (pushNat memDotTmp)) (pushNat 6)),
          mstore (pushNat (memDotTmp + 64)) (eShl (eAdd (eMload (pushNat memDotTmp)) (getVar 26)) (pushNat 6)),
          -- Save v = eq[j] at `memTrace + 128`
          mstore (pushNat (memTrace + 128)) (eMload (eAdd (pushNat memEqBuf) (eMload (pushNat (memDotTmp + 32))))),
          mstore (pushNat (memTrace + 160)) (eMload (eAdd (pushNat (memEqBuf + 32)) (eMload (pushNat (memDotTmp + 32))))),
          -- eq[j + len] = v * rb
          callMulK8 (eMload (pushNat (memTrace + 128))) (eMload (pushNat (memTrace + 160)))
                    (eMload (pushNat memTrace)) (eMload (pushNat (memTrace + 32))),
          mstore (eAdd (pushNat memEqBuf) (eMload (pushNat (memDotTmp + 64)))) (getVar 46),
          mstore (eAdd (pushNat (memEqBuf + 32)) (eMload (pushNat (memDotTmp + 64)))) (getVar 47),
          -- eq[j] = v * (1 - rb)
          callMulK8 (eMload (pushNat (memTrace + 128))) (eMload (pushNat (memTrace + 160)))
                    (eMload (pushNat (memTrace + 64))) (eMload (pushNat (memTrace + 96))),
          mstore (eAdd (pushNat memEqBuf) (eMload (pushNat (memDotTmp + 32)))) (getVar 46),
          mstore (eAdd (pushNat (memEqBuf + 32)) (eMload (pushNat (memDotTmp + 32)))) (getVar 47),
          mstore (pushNat memDotTmp) (eAdd (eMload (pushNat memDotTmp)) (pushNat 1))
        ]),
        setVar 26 (eShl (getVar 26) (pushNat 1)),
        setVar 27 (eAdd (getVar 27) (pushNat 1))
      ]),
      -- Fold core `s` into all `17` groups (`core_len = var 26`)
      setVar 27 (pushNat 0), -- gg = 0..16
      whileDo (eLt (getVar 27) (pushNat 17)) (seqList [
        -- Extract 16-bit LE mask `masks[gg][s]` from `memTtMasks[gg]` at byte `2*s`
        setVar 24 (eMload (eAdd (pushNat memTtMasks) (eShl (getVar 27) (pushNat 5)))),
        setVar 25 (eShl (getVar 22) (pushNat 4)), -- 16 * s bits
        setVar 24 (eOr (eAnd (eShr (getVar 24) (eSub (pushNat 248) (getVar 25))) (pushNat 0xff))
                       (eShl (eAnd (eShr (getVar 24) (eSub (pushNat 240) (getVar 25))) (pushNat 0xff)) (pushNat 8))),
        -- sum = (0, 0) in `memTrace + 0..32`
        mstore (pushNat memTrace) (pushNat 0),
        mstore (pushNat (memTrace + 32)) (pushNat 0),
        setVar 25 (pushNat 0), -- a = 0..core_len-1
        whileDo (eLt (getVar 25) (getVar 26)) (seqList [
          ifThenElse (eIsZero (eAnd (eShr (getVar 24) (getVar 25)) (pushNat 1)))
            (seqList [
              callAdd4 (eMload (pushNat memTrace)) (eMload (eAdd (pushNat memEqBuf) (eShl (getVar 25) (pushNat 6)))),
              mstore (pushNat memTrace) (getVar 43),
              callAdd4 (eMload (pushNat (memTrace + 32))) (eMload (eAdd (pushNat (memEqBuf + 32)) (eShl (getVar 25) (pushNat 6)))),
              mstore (pushNat (memTrace + 32)) (getVar 43)
            ])
            (seqList [
              callSub4 (eMload (pushNat memTrace)) (eMload (eAdd (pushNat memEqBuf) (eShl (getVar 25) (pushNat 6)))),
              mstore (pushNat memTrace) (getVar 43),
              callSub4 (eMload (pushNat (memTrace + 32))) (eMload (eAdd (pushNat (memEqBuf + 32)) (eShl (getVar 25) (pushNat 6)))),
              mstore (pushNat (memTrace + 32)) (getVar 43)
            ]),
          setVar 25 (eAdd (getVar 25) (pushNat 1))
        ]),
        callMulK8
          (eMload (eAdd (pushNat memPiRing) (eShl (getVar 27) (pushNat 6))))
          (eMload (eAdd (pushNat (memPiRing + 32)) (eShl (getVar 27) (pushNat 6))))
          (eMload (pushNat memTrace)) (eMload (pushNat (memTrace + 32))),
        mstore (eAdd (pushNat memPiRing) (eShl (getVar 27) (pushNat 6))) (getVar 46),
        mstore (eAdd (pushNat (memPiRing + 32)) (eShl (getVar 27) (pushNat 6))) (getVar 47),
        setVar 27 (eAdd (getVar 27) (pushNat 1))
      ]),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Precompute all `32` Rademacher coefficient rows `h_bits[0..31]` ONCE (`32` `KECCAK256` calls!)
    setVar 22 (pushNat 0),
    whileDo (eLt (getVar 22) (pushNat 32)) (seqList [
      -- "dsig/ttrp-h-coeff/v1" (20 B) || tt_seed (32 B) || j_le4 (4 B) = 56 B at 0x0600
      mstore (pushNat 0x0600) (pushWord (bytesToWordBE (asciiBytes "dsig/ttrp-h-coeff/v1" ++ List.replicate 12 0))),
      mstore (pushNat 0x0614) (getVar 16),
      mstore8 (pushNat 0x0634) (getVar 22),
      mstore8 (pushNat 0x0635) (pushNat 0),
      mstore8 (pushNat 0x0636) (pushNat 0),
      mstore8 (pushNat 0x0637) (pushNat 0),
      mstore (eAdd (pushNat memHBits) (eShl (getVar 22) (pushNat 5))) (eKeccakMem (pushNat 0x0600) (pushNat 56)),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Evaluate all `6` trace-dual terms and accumulate `expected = (var 19, var 20)`!
    setVar 19 (pushNat 0),
    setVar 20 (pushNat 0),
    setVar 22 (pushNat 0), -- t = 0..5
    whileDo (eLt (getVar 22) (pushNat 6)) (seqList [
      -- 1. `pi_t = sum_{g<17} pi_ring[g] * lam_grp[t][g]` in `memTrace + 0..32`
      mstore (pushNat memTrace) (pushNat 0),
      mstore (pushNat (memTrace + 32)) (pushNat 0),
      setVar 23 (pushNat 0),
      whileDo (eLt (getVar 23) (pushNat 17)) (seqList [
        callMulBaseK8
          (eMload (eAdd (pushNat memPiRing) (eShl (getVar 23) (pushNat 6))))
          (eMload (eAdd (pushNat (memPiRing + 32)) (eShl (getVar 23) (pushNat 6))))
          (eMload (eAdd (pushNat memLamGrp) (eShl (eAdd (eMul (getVar 22) (pushNat 17)) (getVar 23)) (pushNat 5)))),
        callAdd4 (eMload (pushNat memTrace)) (getVar 46), mstore (pushNat memTrace) (getVar 43),
        callAdd4 (eMload (pushNat (memTrace + 32))) (getVar 47), mstore (pushNat (memTrace + 32)) (getVar 43),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      -- 2. Build `h_t` in `64` 4-lane SWAR words (`memHSwar[0..63]`) with ZERO inner reductions!
      setVar 23 (pushNat 0),
      whileDo (eLt (getVar 23) (pushNat 64)) (seqList [
        mstore (eAdd (pushNat memHSwar) (eShl (getVar 23) (pushNat 5))) (pushNat 0),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      setVar 23 (pushNat 0), -- j = 0..31
      whileDo (eLt (getVar 23) (pushNat 32)) (seqList [
        setVar 24 (eMload (eAdd (pushNat memMuRow) (eShl (eAdd (eShl (getVar 22) (pushNat 5)) (getVar 23)) (pushNat 5)))), -- muj
        ifThenElse (eIsZero (getVar 24))
          (setVar 25 (pushNat 0))
          (setVar 25 (eSub (pushNat pkfQ49) (getVar 24))), -- neg_muj
        -- Populate 16-entry nibble LUT `memNibLut[0..15]` for this `(muj, neg_muj)`
        setVar 26 (pushNat 0),
        whileDo (eLt (getVar 26) (pushNat 16)) (seqList [
          setVar 27 (pushNat 0),
          ifThenElse (eAnd (getVar 26) (pushNat 1)) (setVar 27 (getVar 25)) (setVar 27 (getVar 24)),
          ifThenElse (eAnd (getVar 26) (pushNat 2))
            (setVar 27 (eOr (getVar 27) (eShl (getVar 25) (pushNat 64))))
            (setVar 27 (eOr (getVar 27) (eShl (getVar 24) (pushNat 64)))),
          ifThenElse (eAnd (getVar 26) (pushNat 4))
            (setVar 27 (eOr (getVar 27) (eShl (getVar 25) (pushNat 128))))
            (setVar 27 (eOr (getVar 27) (eShl (getVar 24) (pushNat 128)))),
          ifThenElse (eAnd (getVar 26) (pushNat 8))
            (setVar 27 (eOr (getVar 27) (eShl (getVar 25) (pushNat 192))))
            (setVar 27 (eOr (getVar 27) (eShl (getVar 24) (pushNat 192)))),
          mstore (eAdd (pushNat memNibLut) (eShl (getVar 26) (pushNat 5))) (getVar 27),
          setVar 26 (eAdd (getVar 26) (pushNat 1))
        ]),
        -- Unreduced 4-lane SWAR accumulation across all 64 words (`32 * Q49 < 2^54 < 2^64`)!
        setVar 24 (eMload (eAdd (pushNat memHBits) (eShl (getVar 23) (pushNat 5)))), -- wBits
        setVar 26 (pushNat 0), -- k = 0..63
        whileDo (eLt (getVar 26) (pushNat 64)) (seqList [
          setVar 27 (eAnd (eShr (getVar 24) (eAdd (eSub (pushNat 248) (eShl (eShr (getVar 26) (pushNat 1)) (pushNat 3)))
                                                  (eShl (eAnd (getVar 26) (pushNat 1)) (pushNat 2)))) (pushNat 15)),
          setVar 25 (eAdd (pushNat memHSwar) (eShl (getVar 26) (pushNat 5))),
          mstore (getVar 25) (eAdd (eMload (getVar 25)) (eMload (eAdd (pushNat memNibLut) (eShl (getVar 27) (pushNat 5))))),
          setVar 26 (eAdd (getVar 26) (pushNat 1))
        ]),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      -- Single branchless 4-lane SWAR reduction across all 64 words!
      setVar 23 (pushNat 0),
      whileDo (eLt (getVar 23) (pushNat 64)) (seqList [
        setVar 25 (eAdd (pushNat memHSwar) (eShl (getVar 23) (pushNat 5))),
        callReduce4 (eMload (getVar 25)),
        mstore (getVar 25) (getVar 43),
        setVar 23 (eAdd (getVar 23) (pushNat 1))
      ]),
      -- 3. `dual_k8_functional(memHSwar -> memYs)` + `dot_k8_32(memCoords, memYs)`
      .callFn fnIdxDualK8,
      .callFn fnIdxDotK8_32,
      -- 4. `expected += gamma_tr[t] * pi_t * dual_val`
      mstore (pushNat (memTrace + 64)) (getVar 46),
      mstore (pushNat (memTrace + 96)) (getVar 47),
      callMulK8
        (eMload (eAdd (pushNat memGamma) (eShl (getVar 22) (pushNat 6))))
        (eMload (eAdd (pushNat (memGamma + 32)) (eShl (getVar 22) (pushNat 6))))
        (eMload (pushNat memTrace)) (eMload (pushNat (memTrace + 32))),
      callMulK8 (getVar 46) (getVar 47)
        (eMload (pushNat (memTrace + 64))) (eMload (pushNat (memTrace + 96))),
      callAdd4 (getVar 19) (getVar 46), setVar 19 (getVar 43),
      callAdd4 (getVar 20) (getVar 47), setVar 20 (getVar 43),
      setVar 22 (eAdd (getVar 22) (pushNat 1))
    ]),

    -- Terminal sumcheck boundary: `claim == expected`!
    whenDo (eOr (eNe (getVar 17) (getVar 19)) (eNe (getVar 18) (getVar 20))) pkfReturnFalse,

    -- Exact float-free Q16 `C_{80,0}` spectral-norm check (`||c||_op <= 18.0`)!
    setVar 32 (getVar 21),
    setVar 33 (getVar 9),
    .callFn fnIdxChalOp18,
    returnWords [getVar 45]
  ]

/-- Helper view `pkfkVkDigest(bytes32 crsSeed, uint8 projMode, uint8 vRings) returns (bytes32)`. -/
private def pkfVkDigestView : EvmStmt :=
  seqList [
    require (eIsZero eCallvalue) "TransferFailed()",
    requireCalldataMin 100,
    setVar 1 (eCalldataLoad (pushNat 4)),
    decodeAbiUintToVar 8 (pushNat 36) 5,
    decodeAbiUintToVar 8 (pushNat 68) 6,
    require (eAnd (eLe (getVar 5) (pushNat 1))
                  (eAnd (eGe (getVar 6) (pushNat 1)) (eLe (getVar 6) (pushNat 20)))) "InvalidTerms()",
    ifThenElse (eLe (getVar 6) (pushNat 12))
      (setVar 7 (pushNat 4))
      (ifThenElse (eLe (getVar 6) (pushNat 18))
        (setVar 7 (pushNat 5))
        (setVar 7 (pushNat 6))),
    setVar 24 (eShl (pushNat 1) (eDiv (eAdd (getVar 6) (pushNat 9)) (pushNat 2))),
    mstore (pushNat 0x0600) (pushWord (bytesToWordBE (asciiBytes "DRGFI/PKFK/VK/v1" ++ List.replicate 16 0))),
    mstore (pushNat 0x0610) (getVar 1),
    writeDescriptor16 0x0630 (getVar 5) (getVar 6) (getVar 7) (getVar 24),
    returnWords [eKeccakMem (pushNat 0x0600) (pushNat 64)]
  ]

/-- Guard enforcing all 4 64-bit SWAR lanes in `varIdx` are strictly canonical `< pkfQ49`
    (discharging the preconditions of `swar_add4_exact` / `swar_sub4_exact` on public calldata,
    `W5_08 #6`). -/
private def requireSwarCanonical4 (varIdx : Nat) : EvmStmt :=
  seqList [
    require (eLt (eAnd (getVar varIdx) (pushNat pkfMask64)) (pushNat pkfQ49)) "InvalidTerms()",
    require (eLt (eAnd (eShr (getVar varIdx) (pushNat 64)) (pushNat pkfMask64)) (pushNat pkfQ49)) "InvalidTerms()",
    require (eLt (eAnd (eShr (getVar varIdx) (pushNat 128)) (pushNat pkfMask64)) (pushNat pkfQ49)) "InvalidTerms()",
    require (eLt (eAnd (eShr (getVar varIdx) (pushNat 192)) (pushNat pkfMask64)) (pushNat pkfQ49)) "InvalidTerms()"
  ]

/-- Single-source structured EVM program for `PikkuFoldVerifier` (`Standard128` `PikkuFoldKeccak`). -/
def pikkuFoldVerifierProg : EvmProg := {
  fns := #[
    pkfFnBswap64,
    pkfFnAdd4,
    pkfFnSub4,
    pkfFnReduce4,
    pkfFnMulBaseK8,
    pkfFnMul4Poly,
    pkfFnMulK8,
    pkfFnFsAbsorb,
    pkfFnFsNextU64,
    pkfFnFsChalFq,
    pkfFnFsChalK8,
    pkfFnUnpackK8,
    pkfFnDft16,
    pkfFnInitTables,
    pkfFnRingToK8,
    pkfFnDualK8,
    pkfFnDotK8_32,
    pkfFnChalOp18
  ]
  main := ifThenElse (eLt eCalldataSize (pushNat 4))
    (revertErr "InvalidTerms()")
    (seqList [
      setVar 0 eCallSelector,
      -- Share one copy of `pkfVerifyReceipt` for both `verifyReceipt` and `verifyPikkuFold`!
      ifThenElse
        (eOr (eEq (getVar 0) (pushU32 (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)")))
             (eEq (getVar 0) (pushU32 (abiSelector32 "verifyPikkuFold(bytes32,bytes32,bytes)"))))
        pkfVerifyReceipt
        (ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 "pkfkVkDigest(bytes32,uint8,uint8)")))
          pkfVkDigestView
          (ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 "swarAdd4(uint256,uint256)")))
            (seqList [
              require (eIsZero eCallvalue) "TransferFailed()",
              requireCalldataMin 68,
              setVar 1 (eCalldataLoad (pushNat 4)),
              setVar 2 (eCalldataLoad (pushNat 36)),
              requireSwarCanonical4 1,
              requireSwarCanonical4 2,
              callAdd4 (getVar 1) (getVar 2),
              returnWords [getVar 43]
            ])
            (ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 "swarSub4(uint256,uint256)")))
              (seqList [
                require (eIsZero eCallvalue) "TransferFailed()",
                requireCalldataMin 68,
                setVar 1 (eCalldataLoad (pushNat 4)),
                setVar 2 (eCalldataLoad (pushNat 36)),
                requireSwarCanonical4 1,
                requireSwarCanonical4 2,
                callSub4 (getVar 1) (getVar 2),
                returnWords [getVar 43]
              ])
              (revertErr "InvalidTerms()"))))
    ])
}

/-! ## 6. Mechanized Bridge to `Dsig.Crypto.PikkuFoldSound` (`W5_08 #1`) -/

/-- Exact sound Module-SIS rank `kappa` enforced by `PikkuFoldVerifier` for every admitted
    `vRings ∈ 1..20` under TTRP's `S_JL = 1024`. -/
def pkfExpectedKappa (vRings : Nat) : Nat :=
  if vRings ≤ 12 then 4 else if vRings ≤ 18 then 5 else 6

/-- Exact `b_fresh` ceiling `1 << ((vRings + 9) / 2)` enforced by `PikkuFoldVerifier`. -/
def pkfExpectedBFreshMax (vRings : Nat) : Nat :=
  1 <<< ((vRings + 9) / 2)

/-- Exact `Dsig.Crypto.PikkuFoldSound.PikkuFoldParamsSpec` corresponding to EVM `PikkuFoldVerifier`
    at any admitted `vRings ∈ 1..20`. -/
def pkfParamsForVRings (vRings : Nat) : Dsig.Crypto.PikkuFoldSound.PikkuFoldParamsSpec :=
  { tier := .Standard128
    degree := 256
    modulus := pkfQ49
    log2QX100 := 4899
    kappa := pkfExpectedKappa vRings
    gGroups := 17
    nTrace := 6
    extDeg := 8
    fsBits := 384
    tMax := 64
    opBound := 18
    bFresh := pkfExpectedBFreshMax vRings
    jlSlack := 1024 }

/-- Exact wire envelope byte length enforced by `PikkuFoldVerifier` (`5702 + kappa*1568 + vRings*98`). -/
def pkfEnvelopeByteLen (vRings : Nat) : Nat :=
  5702 + pkfExpectedKappa vRings * 1568 + vRings * 98

/-- **Single-Source Constant & Parameter Parity (`pkf_constants_match_soundness`, `W5_08 #1`):**
    EVM `PikkuFoldVerifier` shares `q49`, `w32`, `w16`, `op18Q16MaxSq`, and `deployedStandard128_n28`
    definitionally/propositionally with `Dsig.Crypto.PikkuFoldSound` (zero constant drift!). -/
theorem pkf_constants_match_soundness :
    pkfQ49 = Dsig.Crypto.PikkuFoldSound.q49 ∧
    pkfW32 = Dsig.Crypto.PikkuFoldSound.w32Q49 ∧
    pkfW16 = Dsig.Crypto.PikkuFoldSound.w16Q49 ∧
    (pkfOp18MaxSq : Int) = Dsig.Crypto.PikkuFoldSound.op18Q16MaxSq ∧
    pkfParamsForVRings 20 = Dsig.Crypto.PikkuFoldSound.deployedStandard128_n28 := by
  decide

/-- **All 20 Admitted Ranks Satisfy `Standard128` Core-SVP (`pkf_all_admitted_ranks_satisfy_standard128_sis`):**
    Kernel-verified across EVERY admitted `vRings ∈ 1..20`: `sisRankOkPow2 (pkfParamsForVRings vRings) .Standard128 = true`,
    `extractedBetaSis < q49 / 2`, AND every envelope fits within `12,072 .. 17,070` bytes (`≤ 0x8000`)! -/
theorem pkf_all_admitted_ranks_satisfy_standard128_sis :
    ∀ vRings : Nat, 1 ≤ vRings → vRings ≤ 20 →
      Dsig.Crypto.PikkuFoldSound.sisRankOkPow2 (pkfParamsForVRings vRings) .Standard128 = true ∧
      (pkfParamsForVRings vRings).extractedBetaSis < (pkfParamsForVRings vRings).modulus / 2 ∧
      12072 ≤ pkfEnvelopeByteLen vRings ∧ pkfEnvelopeByteLen vRings ≤ 17070 := by
  have hAll :
      ((List.range 20).all fun k =>
        let v := k + 1
        let p := pkfParamsForVRings v
        Dsig.Crypto.PikkuFoldSound.sisRankOkPow2 p .Standard128 &&
        decide (p.extractedBetaSis < p.modulus / 2) &&
        decide (12072 ≤ pkfEnvelopeByteLen v) &&
        decide (pkfEnvelopeByteLen v ≤ 17070)) = true := by
    decide +kernel
  intro vRings hLo hHi
  have hMem : vRings - 1 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have hStep := List.all_eq_true.mp hAll (vRings - 1) hMem
  have hEq : vRings - 1 + 1 = vRings := by omega
  rw [hEq] at hStep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hStep
  exact ⟨hStep.1.1.1, hStep.1.1.2, hStep.1.2, hStep.2⟩

/-- Concrete functional wire-verifier acceptance specification mirroring every guard of
    `pkfVerifyReceipt` (`vkDigest ≠ 0`, `statementsRoot ≠ 0`, `vRings ∈ 1..20`, sound `kappa`,
    exact envelope length, `epoch = 0`, `rejNonce < 64`, `0 < bFresh ≤ bFreshMax`, header
    `52..64` binding, canonical `< q49` `cm_fresh` limbs, integer JL norm, terminal sumcheck
    equality, and Q16 spectral operator norm `≤ pkfOp18MaxSq`). -/
structure PkfkWireAcceptance where
  vkDigest : Word
  statementsRoot : Word
  projMode : Nat
  vRings : Nat
  kappa : Nat
  envelopeLen : Nat
  epoch : Nat
  rejNonce : Nat
  bFresh : Nat
  headerBindMatches : Bool
  cmFreshCanonical : Bool
  jlNormSq : Nat
  sumcheckMatches : Bool
  chalOpNormSq : Nat

def PkfkWireAcceptance.accepted (a : PkfkWireAcceptance) : Prop :=
  a.vkDigest ≠ 0 ∧
  a.statementsRoot ≠ 0 ∧
  a.projMode ≤ 1 ∧
  1 ≤ a.vRings ∧ a.vRings ≤ 20 ∧
  a.kappa = pkfExpectedKappa a.vRings ∧
  a.envelopeLen = pkfEnvelopeByteLen a.vRings ∧
  a.epoch = 0 ∧
  a.rejNonce < 64 ∧
  0 < a.bFresh ∧ a.bFresh ≤ pkfExpectedBFreshMax a.vRings ∧
  a.headerBindMatches = true ∧
  a.cmFreshCanonical = true ∧
  a.jlNormSq ≤ 544 * a.bFresh * a.bFresh ∧
  a.sumcheckMatches = true ∧
  a.chalOpNormSq ≤ pkfOp18MaxSq

/-- **EVM Acceptance -> `Dsig.Crypto.PikkuFoldSound` Module-SIS Extraction Soundness (`W5_08 #1`):**
    For ANY accepted EVM `PikkuFoldVerifier` wire envelope `acc` (at ANY admitted `vRings ∈ 1..20`),
    its deployed parameter spec `p = pkfParamsForVRings acc.vRings` satisfies `Standard128` Core-SVP
    and `extractedBetaSis < q49 / 2`; therefore any two distinct JL-bounded witness openings
    `z1 ≠ z2` of the same commitment under `A` yield a **nonzero-mod-`q49` Module-SIS solution**
    `extractSisCollision z1 z2` of norm `≤ p.extractedBetaSis`! -/
theorem pkf_evm_accepted_implies_module_sis_soundness
    (acc : PkfkWireAcceptance) (hAcc : acc.accepted)
    (n : Nat) (A : Nat → Nat → Nat → Int) (z1 z2 cm : Nat → Nat → Int)
    (hOpen1 : Dsig.Crypto.PikkuFoldSound.Opens 256 n acc.kappa pkfQ49 A z1 cm)
    (hOpen2 : Dsig.Crypto.PikkuFoldSound.Opens 256 n acc.kappa pkfQ49 A z2 cm)
    (hNorm1 : Dsig.Crypto.PikkuFoldSound.mnorm 256 n z1 ≤
      (((pkfParamsForVRings acc.vRings).jlSlack * (pkfParamsForVRings acc.vRings).maxBAcc : Nat) : Int) *
      (((pkfParamsForVRings acc.vRings).jlSlack * (pkfParamsForVRings acc.vRings).maxBAcc : Nat) : Int))
    (hNorm2 : Dsig.Crypto.PikkuFoldSound.mnorm 256 n z2 ≤
      (((pkfParamsForVRings acc.vRings).jlSlack * (pkfParamsForVRings acc.vRings).maxBAcc : Nat) : Int) *
      (((pkfParamsForVRings acc.vRings).jlSlack * (pkfParamsForVRings acc.vRings).maxBAcc : Nat) : Int))
    (hDistinct : ∃ j, j < n ∧ ∃ k, k < 256 ∧ z1 j k ≠ z2 j k) :
    let p := pkfParamsForVRings acc.vRings
    Dsig.Crypto.PikkuFoldSound.Opens 256 n acc.kappa p.modulus A
      (Dsig.Crypto.PikkuFoldSound.extractSisCollision z1 z2) (fun _ _ => 0) ∧
    Dsig.Crypto.PikkuFoldSound.mnorm 256 n
      (Dsig.Crypto.PikkuFoldSound.extractSisCollision z1 z2) ≤
      (p.extractedBetaSis : Int) * (p.extractedBetaSis : Int) ∧
    (∃ j, j < n ∧ ∃ k, k < 256 ∧
      ¬ (p.modulus : Int) ∣ Dsig.Crypto.PikkuFoldSound.extractSisCollision z1 z2 j k) ∧
    Dsig.Crypto.PikkuFoldSound.sisRankOkPow2 p .Standard128 = true := by
  have hVR := pkf_all_admitted_ranks_satisfy_standard128_sis acc.vRings hAcc.2.2.2.1 hAcc.2.2.2.2.1
  exact Dsig.Crypto.PikkuFoldSound.extractSisCollision_sound_for_deployed_params
    (pkfParamsForVRings acc.vRings) .Standard128 hVR.1 hVR.2.1
    256 n acc.kappa A z1 z2 cm hOpen1 hOpen2 hNorm1 hNorm2 hDistinct

/-- **Non-Vacuity & Adversarial Acceptance Teeth (`pkf_acceptance_inhabited_and_refuters`):**
    1. Honest `N = 2^28` (`vRings = 20, kappa = 6, len = 17,070 B`) witness satisfies `accepted`;
    2. Under-sized `kappa = 4` at `vRings = 20` (`W5_09 H1`) FAILS `accepted`;
    3. Non-canonical `cm_fresh` limb (`W5_09 M8`) FAILS `accepted`;
    4. Nomad zero sentinel (`vkDigest = 0`) FAILS `accepted`. -/
theorem pkf_acceptance_inhabited_and_refuters :
    let honest : PkfkWireAcceptance :=
      { vkDigest := BitVec.ofNat 256 1
        statementsRoot := BitVec.ofNat 256 2
        projMode := 1
        vRings := 20
        kappa := 6
        envelopeLen := 17070
        epoch := 0
        rejNonce := 0
        bFresh := 16384
        headerBindMatches := true
        cmFreshCanonical := true
        jlNormSq := 544 * 16384 * 16384
        sumcheckMatches := true
        chalOpNormSq := pkfOp18MaxSq }
    honest.accepted ∧
    ¬ ({ honest with kappa := 4 } : PkfkWireAcceptance).accepted ∧
    ¬ ({ honest with cmFreshCanonical := false } : PkfkWireAcceptance).accepted ∧
    ¬ ({ honest with vkDigest := 0 } : PkfkWireAcceptance).accepted := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl,
            by decide, by decide, by decide, rfl, rfl, by decide, rfl, Nat.le_refl _⟩
  · intro h; have := h.2.2.2.2.2.1; revert this; decide
  · intro h; cases h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro h; exact h.1 rfl

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.swar_add4_exact
  Dreggference.Evm.swar_sub4_exact
  Dreggference.Evm.swar_reduce4_32sum_exact
  Dreggference.Evm.tooth_swar_add4_unreduced_noncanonical
  Dreggference.Evm.pkf_constants_match_soundness
  Dreggference.Evm.pkf_all_admitted_ranks_satisfy_standard128_sis
  Dreggference.Evm.pkf_evm_accepted_implies_module_sis_soundness
  Dreggference.Evm.pkf_acceptance_inhabited_and_refuters
