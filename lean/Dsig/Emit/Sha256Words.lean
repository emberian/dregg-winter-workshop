import Dsig.Emit.RealCryptoDescriptors

/-!
# `Dsig.Emit.RealCrypto.Words`: 32-bit words as bit functions

`ofBits f` is the `UInt32` whose bit `j` is `f j`. Each FIPS 180-4 word function of
`Dsig.Emit.RealCrypto` is characterised on `ofBits` by the bit function the descriptor's gates
compute: rotations and shifts re-index, `Σ`, `σ`, `Ch`, `Maj` act bitwise. `bz` embeds a bit in
`ℤ`, and the `*Z` lemmas say the gate polynomials agree with the Boolean functions on bits.
-/

namespace Dsig.Emit.RealCrypto.Words

open Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## Bits to numbers -/

/-- `Σ_{j < n} 2^j f(j)`. -/
def bitsVal : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => bitsVal n f + 2 ^ n * (f n).toNat

theorem bitsVal_lt : ∀ (n : Nat) (f : Nat → Bool), bitsVal n f < 2 ^ n
  | 0, _ => by simp [bitsVal]
  | n + 1, f => by
    have ih := bitsVal_lt n f
    have hb : (f n).toNat ≤ 1 := by cases f n <;> decide
    have : 2 ^ n * (f n).toNat ≤ 2 ^ n := by
      calc 2 ^ n * (f n).toNat ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ hb
        _ = 2 ^ n := Nat.mul_one _
    simp only [bitsVal, Nat.pow_succ]
    omega

theorem testBit_bitsVal : ∀ (n : Nat) (f : Nat → Bool) (j : Nat),
    (bitsVal n f).testBit j = (decide (j < n) && f j)
  | 0, _, j => by simp [bitsVal]
  | n + 1, f, j => by
    have ih := testBit_bitsVal n f j
    simp only [bitsVal]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitsVal_lt n f)]
    by_cases h : j < n
    · simp only [h, ite_true, ih]
      have : j < n + 1 := by omega
      simp [this]
    · simp only [h, ite_false, Nat.testBit_bool_toNat]
      by_cases he : j = n
      · subst he; simp
      · have h1 : ¬ j < n + 1 := by omega
        have h2 : ¬ j - n = 0 := by omega
        simp [h1, h2]

theorem bitsVal_congr {n : Nat} {f g : Nat → Bool} (h : ∀ j, j < n → f j = g j) :
    bitsVal n f = bitsVal n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitsVal]
    rw [ih fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)]

/-- The word with bits `f 0 .. f 31`, least significant first. -/
def ofBits (f : Nat → Bool) : UInt32 := UInt32.ofNat (bitsVal 32 f)

theorem toNat_ofBits (f : Nat → Bool) : (ofBits f).toNat = bitsVal 32 f := by
  simp only [ofBits, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (bitsVal_lt 32 f)

theorem getLsbD_ofBits (f : Nat → Bool) (j : Nat) (hj : j < 32) :
    (ofBits f).toBitVec.getLsbD j = f j := by
  simp only [ofBits, UInt32.toBitVec_ofNat', BitVec.getLsbD_ofNat, testBit_bitsVal, hj,
    decide_true, Bool.true_and]

theorem ofBits_congr {f g : Nat → Bool} (h : ∀ j, j < 32 → f j = g j) : ofBits f = ofBits g := by
  simp only [ofBits, bitsVal_congr h]

theorem ext_bits {x y : UInt32}
    (h : ∀ j, j < 32 → x.toBitVec.getLsbD j = y.toBitVec.getLsbD j) : x = y :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

/-- A word is `ofBits` of its own bits. -/
theorem ofBits_getLsbD (x : UInt32) : ofBits (fun j => x.toBitVec.getLsbD j) = x :=
  ext_bits fun j hj => getLsbD_ofBits _ j hj

theorem eq_ofBits_iff (x : UInt32) (f : Nat → Bool) :
    x = ofBits f ↔ ∀ j, j < 32 → x.toBitVec.getLsbD j = f j := by
  constructor
  · intro h j hj; rw [h]; exact getLsbD_ofBits f j hj
  · intro h; exact ext_bits fun j hj => by rw [h j hj, getLsbD_ofBits f j hj]

/-! ## The word functions on bits -/

theorem shiftAmt_toNat (r : UInt32) (h32 : r.toNat < 32) : (r.toBitVec % 32).toNat = r.toNat := by
  rw [BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt h32

theorem toBitVec_shr (x r : UInt32) (h32 : r.toNat < 32) :
    (x >>> r).toBitVec = x.toBitVec >>> r.toNat := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', shiftAmt_toNat r h32]

theorem toBitVec_shl (x r : UInt32) (h32 : r.toNat < 32) :
    (x <<< r).toBitVec = x.toBitVec <<< r.toNat := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', shiftAmt_toNat r h32]

theorem rotr_bit (x r : UInt32) (n : Nat) (hn : r.toNat = n) (h0 : 0 < n) (h32 : n < 32)
    (j : Nat) (hj : j < 32) :
    (rotr x r).toBitVec.getLsbD j = x.toBitVec.getLsbD ((j + n) % 32) := by
  subst hn
  have hle : r ≤ 32 := by
    show r.toNat ≤ (32 : UInt32).toNat
    exact Nat.le_of_lt h32
  have hsub : (32 - r).toNat = 32 - r.toNat := UInt32.toNat_sub_of_le 32 r hle
  have e : (rotr x r).toBitVec = x.toBitVec >>> r.toNat ||| x.toBitVec <<< (32 - r.toNat) := by
    rw [rotr, UInt32.toBitVec_or, toBitVec_shr x r h32, toBitVec_shl x (32 - r) (by omega), hsub]
  rw [e, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hc : j + r.toNat < 32
  · have h1 : j < 32 - r.toNat := by omega
    rw [Nat.mod_eq_of_lt hc, Nat.add_comm]
    simp [h1]
  · have h1 : ¬ j < 32 - r.toNat := by omega
    have h2 : (j + r.toNat) % 32 = j - (32 - r.toNat) := by omega
    have h3 : x.toBitVec.getLsbD (r.toNat + j) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    rw [h2, h3]
    simp [h1, hj]

theorem shr_bit (x r : UInt32) (n : Nat) (hn : r.toNat = n) (h32 : n < 32) (j : Nat) :
    (x >>> r).toBitVec.getLsbD j = (decide (j + n < 32) && x.toBitVec.getLsbD (j + n)) := by
  subst hn
  rw [toBitVec_shr x r h32, BitVec.getLsbD_ushiftRight, Nat.add_comm]
  by_cases hc : j + r.toNat < 32
  · simp [hc]
  · have : x.toBitVec.getLsbD (j + r.toNat) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hc, this]

/-- `rotr r1 ^ rotr r2 ^ rotr r3` on bits. -/
def sigBig (r1 r2 r3 : Nat) (f : Nat → Bool) (j : Nat) : Bool :=
  f ((j + r1) % 32) ^^ f ((j + r2) % 32) ^^ f ((j + r3) % 32)

/-- `rotr r1 ^ rotr r2 ^ (· >>> s)` on bits. -/
def sigSmall (r1 r2 s : Nat) (f : Nat → Bool) (j : Nat) : Bool :=
  f ((j + r1) % 32) ^^ f ((j + r2) % 32) ^^ (decide (j + s < 32) && f (j + s))

def chBit (e f g : Nat → Bool) (j : Nat) : Bool := (e j && f j) ^^ (!e j && g j)

def majBit (a b c : Nat → Bool) (j : Nat) : Bool := (a j && b j) ^^ (a j && c j) ^^ (b j && c j)

theorem mod32_lt (n : Nat) : n % 32 < 32 := Nat.mod_lt n (by decide)

theorem rotr_ofBits_bit (f : Nat → Bool) (r : UInt32) (n : Nat) (hn : r.toNat = n) (h0 : 0 < n)
    (h32 : n < 32) (j : Nat) (hj : j < 32) :
    (rotr (ofBits f) r).toBitVec.getLsbD j = f ((j + n) % 32) := by
  rw [rotr_bit _ r n hn h0 h32 j hj, getLsbD_ofBits f _ (mod32_lt _)]

theorem shr_ofBits_bit (f : Nat → Bool) (r : UInt32) (n : Nat) (hn : r.toNat = n) (h32 : n < 32)
    (j : Nat) :
    (ofBits f >>> r).toBitVec.getLsbD j = (decide (j + n < 32) && f (j + n)) := by
  rw [shr_bit _ r n hn h32 j]
  by_cases hc : j + n < 32
  · rw [getLsbD_ofBits f _ hc]
  · simp [hc]

theorem bigSigma0_ofBits (f : Nat → Bool) : bigSigma0 (ofBits f) = ofBits (sigBig 2 13 22 f) := by
  rw [eq_ofBits_iff]
  intro j hj
  rw [bigSigma0, UInt32.toBitVec_xor, UInt32.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    rotr_ofBits_bit f 2 2 rfl (by decide) (by decide) j hj,
    rotr_ofBits_bit f 13 13 rfl (by decide) (by decide) j hj,
    rotr_ofBits_bit f 22 22 rfl (by decide) (by decide) j hj]
  rfl

theorem bigSigma1_ofBits (f : Nat → Bool) : bigSigma1 (ofBits f) = ofBits (sigBig 6 11 25 f) := by
  rw [eq_ofBits_iff]
  intro j hj
  rw [bigSigma1, UInt32.toBitVec_xor, UInt32.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    rotr_ofBits_bit f 6 6 rfl (by decide) (by decide) j hj,
    rotr_ofBits_bit f 11 11 rfl (by decide) (by decide) j hj,
    rotr_ofBits_bit f 25 25 rfl (by decide) (by decide) j hj]
  rfl

theorem smallSigma0_ofBits (f : Nat → Bool) : smallSigma0 (ofBits f) = ofBits (sigSmall 7 18 3 f) := by
  rw [eq_ofBits_iff]
  intro j hj
  rw [smallSigma0, UInt32.toBitVec_xor, UInt32.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    rotr_ofBits_bit f 7 7 rfl (by decide) (by decide) j hj,
    rotr_ofBits_bit f 18 18 rfl (by decide) (by decide) j hj,
    shr_ofBits_bit f 3 3 rfl (by decide) j]
  rfl

theorem smallSigma1_ofBits (f : Nat → Bool) : smallSigma1 (ofBits f) = ofBits (sigSmall 17 19 10 f) := by
  rw [eq_ofBits_iff]
  intro j hj
  rw [smallSigma1, UInt32.toBitVec_xor, UInt32.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    rotr_ofBits_bit f 17 17 rfl (by decide) (by decide) j hj,
    rotr_ofBits_bit f 19 19 rfl (by decide) (by decide) j hj,
    shr_ofBits_bit f 10 10 rfl (by decide) j]
  rfl

theorem chF_ofBits (e f g : Nat → Bool) :
    chF (ofBits e) (ofBits f) (ofBits g) = ofBits (chBit e f g) := by
  rw [eq_ofBits_iff]
  intro j hj
  simp only [chF, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, chBit, hj, decide_true, Bool.true_and,
    getLsbD_ofBits e j hj, getLsbD_ofBits f j hj, getLsbD_ofBits g j hj]

theorem majF_ofBits (a b c : Nat → Bool) :
    majF (ofBits a) (ofBits b) (ofBits c) = ofBits (majBit a b c) := by
  rw [eq_ofBits_iff]
  intro j hj
  simp only [majF, UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, majBit, getLsbD_ofBits a j hj, getLsbD_ofBits b j hj, getLsbD_ofBits c j hj]

/-! ## Bits in `ℤ` -/

/-- A bit as an integer. -/
def bz (b : Bool) : Int := if b then 1 else 0

theorem bz_nonneg (b : Bool) : 0 ≤ bz b := by cases b <;> decide
theorem bz_le_one (b : Bool) : bz b ≤ 1 := by cases b <;> decide

theorem eq_bz_of_bit {z : Int} (h : z = 0 ∨ z = 1) : z = bz (decide (z = 1)) := by
  rcases h with h | h <;> subst h <;> rfl

/-- `Σ_{j < 32} 2^j b(j)` as a list sum, the shape `evalZ` gives a packed word. -/
def wordZ (b : Nat → Int) : Int := ((List.range 32).map fun j => (2 : Int) ^ j * b j).sum

theorem sum_range_bz (f : Nat → Bool) : ∀ n : Nat,
    ((List.range n).map fun j => (2 : Int) ^ j * bz (f j)).sum = ((bitsVal n f : Nat) : Int)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_bz f n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, bitsVal,
      Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    cases f n <;> simp [bz]

/-- A packed word of bits is the value of `ofBits`. -/
theorem wordZ_bz (f : Nat → Bool) : wordZ (fun j => bz (f j)) = (((ofBits f).toNat : Nat) : Int) := by
  rw [toNat_ofBits]; exact sum_range_bz f 32

theorem wordZ_congr {b c : Nat → Int} (h : ∀ j, j < 32 → b j = c j) : wordZ b = wordZ c := by
  simp only [wordZ]
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.mp hj)]

/-- `x ⊕ y ⊕ z` as the polynomial of `xor3E`. -/
theorem xor3_bz (x y z : Bool) :
    bz x + (bz y + (bz z + (-(2 * ((bz x * (bz y * 1) + (bz y * (bz z * 1) + (bz x * (bz z * 1) + 0))) * 1)) +
      (4 * (bz x * (bz y * (bz z * 1))) + 0)))) = bz (x ^^ y ^^ z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- `x ⊕ y` as the polynomial of `xor2E`. -/
theorem xor2_bz (x y : Bool) :
    bz x + (bz y + 0) - 2 * (bz x * (bz y * 1)) = bz (x ^^ y) := by
  cases x <;> cases y <;> rfl

theorem ch_bz (e f g : Bool) :
    bz e * (bz f * 1) + ((1 - bz e) * (bz g * 1) + 0) = bz ((e && f) ^^ (!e && g)) := by
  cases e <;> cases f <;> cases g <;> rfl

theorem maj_bz (x y z : Bool) :
    bz x * (bz y * 1) + (bz x * (bz z * 1) + (bz y * (bz z * 1) + 0)) -
      2 * (bz x * (bz y * (bz z * 1))) = bz ((x && y) ^^ (x && z) ^^ (y && z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem toNat_lt (x : UInt32) : x.toNat < 4294967296 := x.toBitVec.isLt

end Dsig.Emit.RealCrypto.Words
