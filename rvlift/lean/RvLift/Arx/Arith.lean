import RvLift.Arx.Bits
import Dsig.Compiler.Arx
import Dsig.Tactics.StdAxioms

/-!
# The values behind the lifter's shifts by a register, signed high products and divisions

What `RvLift.Arx.Lift` computes for `sll srl sra` and their W forms, `slt`, `mulh mulhsu` and
`div divu rem remu` and their W forms, as equations between 64-bit words and the operator
functions of `RvLift.Isa.Instr`:

* a shift by a register is the shifts by `2^k` for the set bits `k` of the amount, in turn
  (`barrelV_sll`, …);
* the order of signed words is the unsigned order with the sign bits flipped (`slt_eq_ult`);
* the signed high words are the unsigned one less the operands the signs select (`mulh_eq`,
  `mulhsu_eq`);
* a word `q` with `q * b < 2^64`, `q * b ≤ a` and `a - q * b < b` is `a / b`, and `a - q * b` is
  `a % b` (`udiv_unique`); signed division is that on magnitudes with the signs put back
  (`divS_eq`, `remS_eq`), division by zero and the overflow `-2^63 / -1` included; the W forms are
  the 64-bit divisions of the extended operands (`divw_eq`, …).
-/

namespace RvLift.Arx
open RvLift.Isa
open Dsig.Compiler.Arx (mulHigh)

set_option autoImplicit false

theorem or0 (x : Word) : x ||| 0 = x := BitVec.or_zero
theorem orOnes (x : Word) : x ||| BitVec.allOnes 64 = BitVec.allOnes 64 := BitVec.or_allOnes
theorem ones_and (x : Word) : BitVec.allOnes 64 &&& x = x := BitVec.allOnes_and

/-! ## Signs -/

/-- All ones when `x` is negative, else zero. -/
def signV (x : Word) : Word := x.sshiftRight 63

theorem signV_eq (x : Word) : signV x = if x.msb then BitVec.allOnes 64 else 0 := by
  ext i hi
  simp only [signV, BitVec.getElem_sshiftRight]
  by_cases h0 : 63 + i < 64
  · obtain rfl : i = 0 := by omega
    cases h : x.msb <;> simp [BitVec.msb_eq_getLsbD_last] at h ⊢ <;> exact h
  · cases h : x.msb
    · simp [h0]
    · simp only [h0, ↓reduceDIte, ↓reduceIte]; exact (BitVec.getElem_allOnes i hi).symm

/-- The magnitude: `x`, or `-x` when `x` is negative. -/
def absV (x : Word) : Word := (x ^^^ signV x) - signV x

/-- `x` with the sign `s` (all ones or zero) put on: `-x` when `s` is all ones. -/
def negIf (s x : Word) : Word := (x ^^^ s) - s

theorem negIf_ones (x : Word) : negIf (BitVec.allOnes 64) x = -x := by
  unfold negIf
  rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add]
  rw [BitVec.sub_eq_add_neg]; rfl

theorem negIf_zero (x : Word) : negIf 0 x = x := by simp [negIf]

theorem absV_eq (x : Word) : absV x = if x.msb then -x else x := by
  show negIf (signV x) x = _
  rw [signV_eq]; split
  · exact negIf_ones x
  · exact negIf_zero x

theorem min_bit (i : Nat) (hi : i < 64) : (BitVec.intMin 64)[i] = decide (i = 63) := by
  rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_intMin]
  by_cases h : i = 63
  · subst h; rfl
  · simp [h]

theorem xor_min_add {y : Word} (h : y.msb = false) : y ^^^ BitVec.intMin 64 = y + BitVec.intMin 64 := by
  symm
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_xor, min_bit]
    by_cases h0 : i = 63
    · subst h0; simp [BitVec.msb_eq_getLsbD_last] at h; simp [h]
    · simp [h0]
  · ext i hi
    simp only [BitVec.getElem_and, min_bit]
    by_cases h0 : i = 63
    · subst h0; simp [BitVec.msb_eq_getLsbD_last] at h; simp [h]
    · simp [h0]

theorem xor_min_toNat (x : Word) :
    (x ^^^ BitVec.intMin 64).toNat = if x.msb then x.toNat - 2 ^ 63 else x.toNat + 2 ^ 63 := by
  have hx := x.isLt
  have hm : (BitVec.intMin 64).toNat = 2 ^ 63 := by decide
  cases h : x.msb
  · have : x.toNat < 2 ^ 63 := by rw [BitVec.msb_eq_decide] at h; simp at h; omega
    rw [xor_min_add h, BitVec.toNat_add, hm]; simp; omega
  · have hge : 2 ^ 63 ≤ x.toNat := by rw [BitVec.msb_eq_decide] at h; simp at h; omega
    have hy : (x ^^^ BitVec.intMin 64).msb = false := by simp [BitVec.msb_xor, h, BitVec.msb_intMin]
    have e := congrArg BitVec.toNat (xor_min_add hy)
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_add, hm] at e
    have := (x ^^^ BitVec.intMin 64).isLt
    simp only [↓reduceIte]; omega

/-- The signed order is the unsigned order with the sign bits flipped. -/
theorem slt_eq_flip (x y : Word) : x.slt y = (x ^^^ BitVec.intMin 64).ult (y ^^^ BitVec.intMin 64) := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.slt_eq_ult, BitVec.ult_eq_decide, BitVec.ult_eq_decide, xor_min_toNat, xor_min_toNat]
  have mx := BitVec.msb_eq_decide x; have my := BitVec.msb_eq_decide y
  cases h1 : x.msb <;> cases h2 : y.msb <;> rw [h1] at mx <;> rw [h2] at my <;>
    simp at mx my ⊢ <;> first | omega | (apply Bool.eq_iff_iff.2; simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega)

/-! ## Shifts by a register -/

/-- The shift of the family `op`. -/
def shV : SOp → Word → Nat → Word
  | .slli, x, k => x <<< k
  | .srli, x, k => x >>> k
  | .srai, x, k => x.sshiftRight k

theorem shV_zero (op : SOp) (x : Word) : shV op x 0 = x := by cases op <;> simp [shV]

theorem shV_add (op : SOp) (x : Word) (a b : Nat) : shV op (shV op x a) b = shV op x (a + b) := by
  cases op
  · exact (BitVec.shiftLeft_add x a b).symm
  · exact (BitVec.shiftRight_add x a b).symm
  · exact BitVec.sshiftRight_add.symm

/-- `x` shifted by `2^k` for each `k` of `ks` whose bit of `a` is set, in turn. -/
def barrelV (op : SOp) (a : Word) : List Nat → Word → Word
  | [], x => x
  | k :: ks, x => barrelV op a ks (if a.getLsbD k then shV op x (2 ^ k) else x)

/-- The sum of `2^k` over the `k` of `ks` whose bit of `a` is set. -/
def amtOf (a : Word) : List Nat → Nat
  | [] => 0
  | k :: ks => (if a.getLsbD k then 2 ^ k else 0) + amtOf a ks

theorem barrelV_eq (op : SOp) (a : Word) : ∀ (ks : List Nat) (x : Word), barrelV op a ks x = shV op x (amtOf a ks)
  | [], x => (shV_zero op x).symm
  | k :: ks, x => by
    simp only [barrelV, amtOf]
    rw [barrelV_eq op a ks]
    split
    · rw [shV_add]
    · rw [Nat.zero_add]

theorem amtOf6 (a : Word) : amtOf a [0, 1, 2, 3, 4, 5] = (a.extractLsb' 0 6).toNat := by
  have h : ∀ v : BitVec 6, ([0, 1, 2, 3, 4, 5].foldr (fun k s => (if v.getLsbD k then 2 ^ k else 0) + s) 0) = v.toNat := by
    decide
  rw [← h]
  simp [amtOf, BitVec.getLsbD_extractLsb']

theorem amtOf5 (a : Word) : amtOf a [0, 1, 2, 3, 4] = (a.extractLsb' 0 5).toNat := by
  have h : ∀ v : BitVec 5, ([0, 1, 2, 3, 4].foldr (fun k s => (if v.getLsbD k then 2 ^ k else 0) + s) 0) = v.toNat := by
    decide
  rw [← h]
  simp [amtOf, BitVec.getLsbD_extractLsb']

/-- `srlw` by any amount below 32: the low word at the top, shifted down, then its sign extension. -/
theorem srlw_sar (x : Word) (k : Nat) (hk : k < 32) :
    sext32 (lo32 x >>> k) = ((x <<< 32) >>> k).sshiftRight 32 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [BitVec.ushiftRight_zero]; exact sext_lo x
  · rw [srliw_eq x k hk0 hk, Nat.add_comm, BitVec.shiftRight_add, BitVec.sshiftRight_eq_of_msb_false]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ushiftRight]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

/-! ## Signed high words -/

/-- Adding `2^64 * k` to a 128-bit number adds `k` to its high word. -/
theorem high_add (P k : Nat) : (P + 2 ^ 64 * k) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 = (P / 2 ^ 64 + k) % 2 ^ 64 := by
  omega

theorem sext128_toNat (x : Word) : (x.signExtend 128).toNat = x.toNat + if x.msb then 2 ^ 64 * (2 ^ 64 - 1) else 0 := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  try cases x.msb <;> simp

theorem sel_toNat (x y : Word) : (signV x &&& y).toNat = if x.msb then y.toNat else 0 := by
  rw [signV_eq]; split
  · rw [ones_and]
  · simp

theorem mulh_eq (a b : Word) :
    MOp.eval .mulh a b = mulHigh a b - (signV a &&& b) - (signV b &&& a) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [MOp.eval, BitVec.extractLsb'_toNat, BitVec.toNat_mul, sext128_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub, sel_toNat, mulHigh, BitVec.toNat_ofNat]
  have hP : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul; exact Nat.mul_lt_mul'' ha hb
  generalize hq : a.toNat * b.toNat = P at *
  cases a.msb <;> cases b.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · rw [hq]; omega
  · rw [Nat.mul_add, hq, show a.toNat * (2 ^ 64 * (2 ^ 64 - 1)) = 2 ^ 64 * (a.toNat * (2 ^ 64 - 1)) by
      rw [Nat.mul_left_comm], high_add]; omega
  · rw [Nat.add_mul, hq, Nat.mul_assoc, high_add]; omega
  · rw [Nat.mul_add, Nat.add_mul, hq, Nat.mul_assoc, Nat.add_assoc,
      show 2 ^ 64 * ((2 ^ 64 - 1) * b.toNat) + (a.toNat + 2 ^ 64 * (2 ^ 64 - 1)) * (2 ^ 64 * (2 ^ 64 - 1)) =
        2 ^ 64 * ((2 ^ 64 - 1) * b.toNat + (a.toNat + 2 ^ 64 * (2 ^ 64 - 1)) * (2 ^ 64 - 1)) by
        rw [Nat.mul_add, Nat.mul_left_comm (a.toNat + _)], high_add]; omega

theorem mulhsu_eq (a b : Word) : MOp.eval .mulhsu a b = mulHigh a b - (signV a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [MOp.eval, BitVec.extractLsb'_toNat, BitVec.toNat_mul, sext128_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub, sel_toNat, mulHigh, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 128 by omega)]
  have hP : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul; exact Nat.mul_lt_mul'' ha hb
  generalize hq : a.toNat * b.toNat = P at *
  cases a.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · rw [hq]; omega
  · rw [Nat.add_mul, hq, Nat.mul_assoc, high_add]; omega

/-! ## Division -/

/-- All ones when `b` is zero, else zero: what an undefined quotient is or'ed with. -/
def zeroV (b : Word) : Word := if b = 0 then BitVec.allOnes 64 else 0

/-- **The quotient is determined.** If the product of `q` and `b` has high word zero, its low word
does not exceed `a`, and what is left of `a` is less than `b` exactly when `b` is not zero, then
`q` (or'ed with all ones when `b` is zero) and what is left are the quotient and the remainder. -/
theorem udiv_unique {a b q : Word} (h1 : mulHigh q b = 0) (h2 : a.ult (q * b) = false)
    (h3 : (a - q * b).ult b = (0 : Word).ult b) : q ||| zeroV b = divU a b ∧ a - q * b = remU a b := by
  unfold zeroV divU remU
  by_cases hb : b = 0
  · subst hb; exact ⟨orOnes q, by simp⟩
  simp only [hb, ↓reduceIte]
  have hb0 : 0 < b.toNat := by
    rcases Nat.eq_zero_or_pos b.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hb
    · exact h
  have h1' := congrArg BitVec.toNat h1
  simp only [mulHigh, BitVec.toNat_ofNat] at h1'
  have hP : q.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul; exact Nat.mul_lt_mul'' q.isLt b.isLt
  have hlt : q.toNat * b.toNat < 2 ^ 64 := by
    rw [Nat.mod_eq_of_lt hP, show (0 : Word).toNat = 0 from rfl] at h1'; omega
  have hlo : (q * b).toNat = q.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
  have h2' : q.toNat * b.toNat ≤ a.toNat := by
    rw [BitVec.ult_eq_decide, hlo] at h2; simpa using h2
  have ha := a.isLt
  have hr : (a - q * b).toNat = a.toNat - q.toNat * b.toNat := by
    rw [BitVec.toNat_sub, hlo]; omega
  have h3' : a.toNat - q.toNat * b.toNat < b.toNat := by
    rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, hr] at h3
    have : (0 : Word).toNat < b.toNat := hb0
    rw [show decide ((0 : Word).toNat < b.toNat) = true from decide_eq_true this] at h3; exact of_decide_eq_true h3
  have key : a.toNat = (a.toNat - q.toNat * b.toNat) + b.toNat * q.toNat := by
    rw [Nat.mul_comm b.toNat]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [or0, BitVec.toNat_udiv]
    conv => rhs; rw [key]
    rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt h3', Nat.zero_add]
  · apply BitVec.eq_of_toNat_eq
    rw [hr, BitVec.toNat_umod]
    conv => rhs; rw [key]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3']

theorem divS_sdiv {n : Nat} (a b : BitVec n) : divS a b = if b = 0 then BitVec.allOnes n else a.sdiv b := by
  unfold divS
  split
  · rfl
  · split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      rw [← BitVec.neg_one_eq_allOnes]; exact BitVec.intMin_sdiv_neg_one.symm
    · rfl

theorem remS_srem {n : Nat} (a b : BitVec n) : remS a b = if b = 0 then a else a.srem b := by
  unfold remS
  split
  · rfl
  · split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      symm; apply BitVec.srem_zero_of_dvd
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by simp [BitVec.toInt_of_zero_length]⟩
      · rw [BitVec.toInt_allOnes, ite_eq_left hn]; exact ⟨-(BitVec.intMin n).toInt, by omega⟩
    · rfl

theorem absV_zero {b : Word} : absV b = 0 ↔ b = 0 := by
  rw [absV_eq]; split
  · exact BitVec.neg_eq_zero_iff
  · rfl

/-- **Signed division on magnitudes**: the quotient of the magnitudes with the product of the signs
put on, all ones when `b` is zero. The overflow `-2^63 / -1` is `2^63 / 1`, the word `-2^63`. -/
theorem divS_eq (a b : Word) :
    divS a b = negIf (signV a ^^^ signV b) (divU (absV a) (absV b)) ||| zeroV b := by
  rw [divS_sdiv]
  unfold divU zeroV
  simp only [absV_zero]
  split
  · rw [orOnes]
  · rw [BitVec.sdiv_eq, or0, signV_eq, signV_eq, absV_eq, absV_eq]
    have z : ∀ x : Word, negIf 0#64 x = x := negIf_zero
    have o : ∀ x : Word, negIf 18446744073709551615#64 x = -x := negIf_ones
    cases a.msb <;> cases b.msb <;> simp [z, o]

/-- **Signed remainder on magnitudes**: the magnitudes' remainder with the sign of the dividend. -/
theorem remS_eq (a b : Word) : remS a b = negIf (signV a) (remU (absV a) (absV b)) := by
  rw [remS_srem]
  unfold remU
  simp only [absV_zero]
  split
  · rw [signV_eq, absV_eq]; split
    · rw [negIf_ones, BitVec.neg_neg]
    · rw [negIf_zero]
  · rw [BitVec.srem_eq, signV_eq, absV_eq, absV_eq]
    have z : ∀ x : Word, negIf 0#64 x = x := negIf_zero
    have o : ∀ x : Word, negIf 18446744073709551615#64 x = -x := negIf_ones
    cases a.msb <;> cases b.msb <;> simp [z, o]

/-! ### The W forms -/

theorem lo32_toNat (x : Word) : (lo32 x).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth ..

theorem divuw_eq (x y : BitVec 32) : lo32 (divU (x.setWidth 64) (y.setWidth 64)) = divU x y := by
  have hx := x.isLt; have hy := y.isLt
  have hz : (y.setWidth 64 = 0) ↔ y = 0 := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at this; simp at this ⊢; omega
    · rintro rfl; rfl
  unfold divU
  simp only [hz]
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [lo32_toNat, BitVec.toNat_udiv, BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)

theorem remuw_eq (x y : BitVec 32) : lo32 (remU (x.setWidth 64) (y.setWidth 64)) = remU x y := by
  have hx := x.isLt; have hy := y.isLt
  have hz : (y.setWidth 64 = 0) ↔ y = 0 := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at this; simp at this ⊢; omega
    · rintro rfl; rfl
  unfold remU
  simp only [hz]
  split
  · apply BitVec.eq_of_toNat_eq
    rw [lo32_toNat, BitVec.toNat_setWidth]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [lo32_toNat, BitVec.toNat_umod, BitVec.toNat_umod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)

theorem lo32_toInt (v : Word) : (lo32 v).toInt = v.toInt.bmod (2 ^ 32) := by
  rw [lo32, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (by decide)]

theorem sext32_toInt (x : BitVec 32) : (sext32 x).toInt = x.toInt := by
  exact BitVec.toInt_signExtend_of_le (by decide)

theorem sext32_zero {y : BitVec 32} : sext32 y = 0 ↔ y = 0 := by
  constructor
  · intro h; apply BitVec.eq_of_toInt_eq; rw [← sext32_toInt, h]; rfl
  · rintro rfl; rfl

theorem divw_eq (x y : BitVec 32) : lo32 (divS (sext32 x) (sext32 y)) = divS x y := by
  rw [divS_sdiv, divS_sdiv]
  simp only [sext32_zero]
  split
  · rfl
  · apply BitVec.eq_of_toInt_eq
    rw [lo32_toInt, BitVec.toInt_sdiv, BitVec.toInt_sdiv, sext32_toInt, sext32_toInt,
      Int.bmod_bmod_of_dvd (by decide)]

theorem remw_eq (x y : BitVec 32) : lo32 (remS (sext32 x) (sext32 y)) = remS x y := by
  rw [remS_srem, remS_srem]
  simp only [sext32_zero]
  split
  · apply BitVec.eq_of_toInt_eq
    rw [lo32_toInt, sext32_toInt]; exact BitVec.toInt_bmod_cancel x
  · apply BitVec.eq_of_toInt_eq
    rw [lo32_toInt, BitVec.toInt_srem, BitVec.toInt_srem, sext32_toInt, sext32_toInt]
    rw [← BitVec.toInt_srem]; exact BitVec.toInt_bmod_cancel _

#assert_std_axioms slt_eq_flip barrelV_eq amtOf6 amtOf5 srlw_sar mulh_eq mulhsu_eq udiv_unique divS_eq remS_eq
  divuw_eq remuw_eq divw_eq remw_eq

end RvLift.Arx
