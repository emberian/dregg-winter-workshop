import SailBridge.Alu

/-!
# The M extension's operator laws

Sail computes MUL/MULH/MULHSU/MULHU, DIV/DIVU, REM/REMU and the W forms on `Int`
(`mult_to_bits_half`, `Int.tdiv`, `Int.tmod`, `to_bits_truncate`); `RvLift.Isa` on `BitVec`
(products of sign- or zero-extended operands, `divS`/`divU`/`remS`/`remU` with the manual's
division-by-zero and overflow cases). These are the laws between the two, at every width, each
left-hand side in the normal form of `derive_sem`'s recipe; the thirteen instructions are derived
with them in `SailBridge.DeriveM`.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-- Sail's truncation of an integer to `l` bits. -/
theorem sail_to_bits_truncate {l : Nat} (n : Int) : to_bits_truncate (l := l) n = BitVec.ofInt l n := by
  apply BitVec.eq_of_toNat_eq
  simp only [to_bits_truncate, get_slice_int, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  have h1 : (0 : Int) < 2 ^ (0 + l + 1) := by exact_mod_cast Nat.two_pow_pos _
  have h2 : (0 : Int) < 2 ^ l := by exact_mod_cast Nat.two_pow_pos _
  apply Int.ofNat_inj.1
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.emod_emod_of_dvd n ⟨2, by rw [Nat.zero_add, Int.pow_succ]⟩

/-- A signed operand at another width. -/
theorem ofInt_toInt_signExtend {w v : Nat} (x : BitVec w) : BitVec.ofInt v x.toInt = x.signExtend v := rfl

/-- An unsigned operand at another width. -/
theorem ofInt_toNatInt {w v : Nat} (x : BitVec w) : BitVec.ofInt v (BitVec.toNatInt x) = x.setWidth v := by
  simp [BitVec.toNatInt, BitVec.ofNat_toNat]

/-- Sail's slice that starts above bit 0 (the high half of a product). -/
theorem sail_extractLsb_pos {w : Nat} (x : BitVec w) (hi lo : Nat) (_ : 0 < lo) :
    Sail.BitVec.extractLsb x hi lo = x.extractLsb' lo (hi - lo + 1) := rfl

theorem ofInt_neg_one (w : Nat) : BitVec.ofInt w (-1) = BitVec.allOnes w := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_ofNat, ← BitVec.neg_one_eq_allOnes]

theorem toInt_zero' (w : Nat) : (0 : BitVec w).toInt = 0 := BitVec.toInt_zero

theorem toInt_intMin' {w : Nat} (hw : 0 < w) : (BitVec.intMin w).toInt = -(2 : Int) ^ (w - 1) := by
  rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  push_cast; rfl

theorem two_pow_pos (w : Nat) : (0 : Int) < 2 ^ (w - 1) := by
  have := Nat.two_pow_pos (w - 1)
  exact_mod_cast this

/-- Sail's signed division: by zero -1, the overflow quotient `K = 2 ^ (w - 1)` replaced by `-K`. -/
theorem sail_divS {w : Nat} {K : Int} (a b : BitVec w) (hw : 0 < w) (hK : K = (2 : Int) ^ (w - 1)) :
    BitVec.ofInt w (if K ≤ (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt)
      then -K else (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt)) =
      divS a b := by
  subst hK
  have hp := two_pow_pos w
  unfold divS
  by_cases hb : b = 0
  · subst hb
    simp only [toInt_zero', ite_true]
    rw [if_neg (by omega), ofInt_neg_one]
  · have hb' : b.toInt ≠ 0 := fun e => hb (BitVec.eq_of_toInt_eq (by rw [e, toInt_zero']))
    simp only [hb', ite_false, hb]
    by_cases ho : a = BitVec.intMin w ∧ b = BitVec.allOnes w
    · obtain ⟨rfl, rfl⟩ := ho
      simp only [true_and, ite_true, and_self]
      rw [toInt_intMin' hw, BitVec.toInt_allOnes, if_pos hw, Int.neg_tdiv_neg, Int.tdiv_one,
        if_pos (Int.le_refl _), ← toInt_intMin' hw, BitVec.ofInt_toInt]
    · rw [if_neg ho]
      have hne : a ≠ BitVec.intMin w ∨ b ≠ -1#w := by
        rw [BitVec.neg_one_eq_allOnes]
        by_cases h1 : a = BitVec.intMin w
        · exact Or.inr (fun e => ho ⟨h1, e⟩)
        · exact Or.inl h1
      have hq := BitVec.toInt_sdiv_of_ne_or_ne a b hne
      have hlt := BitVec.toInt_lt (x := a.sdiv b)
      rw [← hq, if_neg (by omega), BitVec.ofInt_toInt]

theorem ofNat_toNat_self {w : Nat} (a : BitVec w) : BitVec.ofNat w a.toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Sail's unsigned division: by zero -1. -/
theorem sail_divU {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (if BitVec.toNatInt b = 0 then -1 else (BitVec.toNatInt a).tdiv (BitVec.toNatInt b)) =
      divU a b := by
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, Int.natCast_eq_zero, Int.natCast_tdiv_eq_ediv]
  unfold divU
  by_cases hb : b = 0
  · subst hb; simp [ofInt_neg_one]
  · have hb' : b.toNat ≠ 0 := by
      intro e; apply hb; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [if_neg hb', if_neg hb, ← Int.natCast_ediv, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_udiv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

/-- Sail's signed remainder: by zero the dividend (`tmod` gives 0 for the overflow case). -/
theorem sail_remS {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    BitVec.ofInt w (if b.toInt = 0 then a.toInt else a.toInt.tmod b.toInt) = remS a b := by
  unfold remS
  by_cases hb : b = 0
  · subst hb; simp [toInt_zero']
  · have hb' : b.toInt ≠ 0 := fun e => hb (BitVec.eq_of_toInt_eq (by rw [e, toInt_zero']))
    rw [if_neg hb', if_neg hb, ← BitVec.toInt_srem, BitVec.ofInt_toInt]
    split
    · rename_i ho
      obtain ⟨rfl, rfl⟩ := ho
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_srem, toInt_intMin' hw, BitVec.toInt_allOnes, if_pos hw, Int.tmod_neg,
        Int.tmod_one, toInt_zero']
    · rfl

/-- Sail's unsigned remainder: by zero the dividend. -/
theorem sail_remU {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (if BitVec.toNatInt b = 0 then BitVec.toNatInt a else (BitVec.toNatInt a).tmod (BitVec.toNatInt b)) =
      remU a b := by
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, Int.natCast_eq_zero]
  unfold remU
  by_cases hb : b = 0
  · subst hb; simp [ofNat_toNat_self]
  · have hb' : b.toNat ≠ 0 := by
      intro e; apply hb; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [if_neg hb', if_neg hb, ← Int.ofNat_tmod, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_umod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]

end RvLift.SailBridge
