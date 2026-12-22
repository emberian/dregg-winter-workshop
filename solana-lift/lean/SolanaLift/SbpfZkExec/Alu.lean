-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Rel

/-!
# The word machine's arithmetic is trjitt's

For every operand, version and operation, the evaluators of `PanZk.Zkvm.SbpfWordSem` and of
`Trjitt.Sbpf` give the same result, and fail on the same operands.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

theorem u64_ext {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b := UInt64.toBitVec_inj.mp h

theorem u32_ext {a b : UInt32} (h : a.toBitVec = b.toBitVec) : a = b := UInt32.toBitVec_inj.mp h

/-! ## Sign extension -/

theorem sext32_toBitVec (i : Int32) :
    (Sbpf.sext32To64 i).toBitVec = i.toBitVec.signExtend 64 := by
  show BitVec.ofInt 64 i.toBitVec.toInt = _
  rfl

theorem sext32_refines (i : BitVec 32) :
    Trjitt.Sbpf.sext32To64 (Int32.ofBitVec i) = UInt64.ofBitVec (SbpfWordSem.sext32 i) :=
  u64_ext (sext32_toBitVec _)

theorem sext16_refines (o : BitVec 16) :
    Int64.toUInt64 (Int64.ofInt (Int16.ofBitVec o).toInt) = UInt64.ofBitVec (SbpfWordSem.sext16 o) :=
  rfl

/-! ## Shifts -/

theorem arsh_bits {w : Nat} (x : BitVec w) (s : Nat) (hs : s < w) :
    x.sshiftRight s =
      if x.msb && decide (0 < s) then (x >>> s) ||| (BitVec.allOnes w <<< (w - s)) else x >>> s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases hm : x.msb = true
  · by_cases h0 : 0 < s
    · simp only [hm, h0, decide_true, Bool.and_self, ↓reduceIte, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      by_cases h : s + i < w
      · have : i < w - s := by omega
        simp [h, this, hi, Nat.not_le.mpr hi]
      · have : ¬ i < w - s := by omega
        have h2 : i - (w - s) < w := by omega
        simp [h, this, hi, h2, Nat.not_le.mpr hi]
    · have : s = 0 := by omega
      subst this
      simp [hi, Nat.not_le.mpr hi]
  · have hm' : x.msb = false := by simpa using hm
    simp only [hm', Bool.false_and, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ushiftRight]
    by_cases h : s + i < w
    · simp [h, Nat.not_le.mpr hi]
    · simp [h, Nat.not_le.mpr hi, BitVec.getLsbD_of_ge x (s + i) (by omega)]

theorem msb_mask64 (x : BitVec 64) : ((x &&& 0x8000000000000000#64) != 0#64) = x.msb := by
  have h : (0x8000000000000000#64) = BitVec.twoPow 64 63 := by decide
  rw [h, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
  cases x.getLsbD 63 <;> simp <;> decide

theorem msb_mask32 (x : BitVec 32) : ((x &&& 0x80000000#32) != 0#32) = x.msb := by
  have h : (0x80000000#32) = BitVec.twoPow 32 31 := by decide
  rw [h, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
  cases x.getLsbD 31 <;> simp <;> decide

theorem and63_lt (b : BitVec 64) : (b &&& 63#64).toNat < 64 := by
  have : (b &&& 63#64).toNat ≤ 63 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega

theorem and31_toNat (b : BitVec 64) :
    (b &&& 31#64).toNat = (b.setWidth 32 &&& 31#32).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth]
  have h (n : Nat) : n &&& 31 = n % 32 := Nat.and_two_pow_sub_one_eq_mod n 5
  show b.toNat &&& 31 = b.toNat % 2 ^ 32 &&& 31
  rw [h, h]; omega

theorem and31_lt (b : BitVec 64) : (b &&& 31#64).toNat < 32 := by
  have : (b &&& 31#64).toNat ≤ 31 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega

theorem arsh64_refines (a b : UInt64) :
    (Sbpf.arsh64 a b).toBitVec = a.toBitVec.sshiftRight' (b.toBitVec &&& 63#64) := by
  have hs := and63_lt b.toBitVec
  have e : (b &&& 63).toNat = (b.toBitVec &&& 63#64).toNat := rfl
  rw [BitVec.sshiftRight', arsh_bits _ _ hs]
  unfold Sbpf.arsh64
  rw [e]
  generalize (b.toBitVec &&& 63#64).toNat = s at hs
  have hc : ((a &&& 0x8000000000000000) != 0) = a.toBitVec.msb := by
    rw [← msb_mask64, Bool.eq_iff_iff]
    simp [← UInt64.toBitVec_inj]
  simp only [hc]
  have h1 : (a >>> s.toUInt64).toBitVec = a.toBitVec >>> s := by
    rw [UInt64.toBitVec_shiftRight]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show s < 18446744073709551616 by omega), Nat.mod_eq_of_lt hs]
  have h2 : 0 < s → ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toBitVec
      = BitVec.allOnes 64 <<< (64 - s) := by
    intro h0
    rw [UInt64.toBitVec_shiftLeft]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show 64 - s < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show 64 - s < 64 by omega)]
  by_cases h0 : 0 < s
  · cases a.toBitVec.msb <;> simp [h0, h1, h2 h0]
  · simp [h0, h1]

theorem arsh32_refines (a b : UInt64) :
    (Sbpf.arsh32 a b).toBitVec =
      ((a.toBitVec.setWidth 32).sshiftRight' (b.toBitVec.setWidth 32 &&& 31#32)).setWidth 64 := by
  have hs := and31_lt b.toBitVec
  have e : (b &&& 31).toNat = (b.toBitVec &&& 31#64).toNat := rfl
  rw [BitVec.sshiftRight', ← and31_toNat, arsh_bits _ _ hs]
  unfold Sbpf.arsh32
  rw [e]
  generalize (b.toBitVec &&& 31#64).toNat = s at hs
  have hc : ((a.toUInt32 &&& 0x80000000) != 0) = (a.toBitVec.setWidth 32).msb := by
    rw [← msb_mask32, Bool.eq_iff_iff]
    simp [← UInt32.toBitVec_inj]
  simp only [hc, UInt32.toBitVec_toUInt64]
  congr 1
  have h1 : (a.toUInt32 >>> s.toUInt32).toBitVec = a.toBitVec.setWidth 32 >>> s := by
    rw [UInt32.toBitVec_shiftRight]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show s < 4294967296 by omega), Nat.mod_eq_of_lt hs]
  have h2 : 0 < s → ((0xFFFFFFFF : UInt32) <<< (32 - s).toUInt32).toBitVec
      = BitVec.allOnes 32 <<< (32 - s) := by
    intro h0
    rw [UInt32.toBitVec_shiftLeft]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show 32 - s < 4294967296 by omega),
      Nat.mod_eq_of_lt (show 32 - s < 32 by omega)]
  by_cases h0 : 0 < s
  · cases (a.toBitVec.setWidth 32).msb <;> simp [h0, h1, h2 h0]
  · simp [h0, h1]

theorem shl64_refines (a b : UInt64) :
    (a <<< (b &&& 63)).toBitVec = a.toBitVec <<< (b.toBitVec &&& 63#64) := by
  have hs := and63_lt b.toBitVec
  rw [UInt64.toBitVec_shiftLeft]
  apply BitVec.eq_of_toNat_eq
  have e : (b &&& 63).toBitVec = b.toBitVec &&& 63#64 := rfl
  rw [e]
  generalize b.toBitVec &&& 63#64 = s at hs
  simp [BitVec.shiftLeft_eq', Nat.mod_eq_of_lt hs]

theorem shr64_refines (a b : UInt64) :
    (a >>> (b &&& 63)).toBitVec = a.toBitVec >>> (b.toBitVec &&& 63#64) := by
  have hs := and63_lt b.toBitVec
  rw [UInt64.toBitVec_shiftRight]
  apply BitVec.eq_of_toNat_eq
  have e : (b &&& 63).toBitVec = b.toBitVec &&& 63#64 := rfl
  rw [e]
  generalize b.toBitVec &&& 63#64 = s at hs
  simp [BitVec.ushiftRight_eq', Nat.mod_eq_of_lt hs]

theorem and31_lt' (b : BitVec 32) : (b &&& 31#32).toNat < 32 := by
  have : (b &&& 31#32).toNat ≤ 31 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  omega

theorem shl32_refines (a b : UInt32) :
    (a <<< (b &&& 31)).toBitVec = a.toBitVec <<< (b.toBitVec &&& 31#32) := by
  have hs := and31_lt' b.toBitVec
  rw [UInt32.toBitVec_shiftLeft]
  apply BitVec.eq_of_toNat_eq
  have e : (b &&& 31).toBitVec = b.toBitVec &&& 31#32 := rfl
  rw [e]
  generalize b.toBitVec &&& 31#32 = s at hs
  simp [BitVec.shiftLeft_eq', Nat.mod_eq_of_lt hs]

theorem shr32_refines (a b : UInt32) :
    (a >>> (b &&& 31)).toBitVec = a.toBitVec >>> (b.toBitVec &&& 31#32) := by
  have hs := and31_lt' b.toBitVec
  rw [UInt32.toBitVec_shiftRight]
  apply BitVec.eq_of_toNat_eq
  have e : (b &&& 31).toBitVec = b.toBitVec &&& 31#32 := rfl
  rw [e]
  generalize b.toBitVec &&& 31#32 = s at hs
  simp [BitVec.ushiftRight_eq', Nat.mod_eq_of_lt hs]

/-! ## Signed division -/

theorem toInt_beq_zero {w : Nat} (b : BitVec w) : (b.toInt == 0) = decide (b = 0#w) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; exact BitVec.eq_of_toInt_eq (by simpa using h)
  · rintro rfl; simp

theorem ofInt_tdiv {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (a.toInt.tdiv b.toInt) = a.sdiv b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

theorem ofInt_tmod {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (a.toInt.tmod b.toInt) = a.srem b := by
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

/-- trjitt's guard on a signed division, on words. -/
theorem sguard64 (a b : UInt64) (x y : UInt64) (h : x = y) :
    (if ((Int64.ofUInt64 b).toInt == 0) = true then none
      else if (a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF) = true then none else some x) =
    if b.toBitVec = 0#64 ∨ (a.toBitVec = BitVec.intMin 64 ∧ b.toBitVec = BitVec.allOnes 64)
      then none else some y := by
  subst h
  have h0 : ((Int64.ofUInt64 b).toInt == 0) = decide (b.toBitVec = 0#64) := toInt_beq_zero _
  have h1 : a.toBitVec = BitVec.intMin 64 ↔ a = 0x8000000000000000 := by
    rw [← UInt64.toBitVec_inj]; exact Iff.rfl
  have h2 : b.toBitVec = BitVec.allOnes 64 ↔ b = 0xFFFFFFFFFFFFFFFF := by
    rw [← UInt64.toBitVec_inj]; exact Iff.rfl
  simp only [h0, h1, h2]
  by_cases p : b.toBitVec = 0#64 <;>
    by_cases q : a = 0x8000000000000000 ∧ b = 0xFFFFFFFFFFFFFFFF <;> simp [p, q]

theorem sguard32 (a b : UInt32) (x y : UInt32) (h : x = y) :
    (if ((Int32.ofUInt32 b).toInt == 0) = true then none
      else if (a == 0x80000000 && b == 0xFFFFFFFF) = true then none else some x) =
    if b.toBitVec = 0#32 ∨ (a.toBitVec = BitVec.intMin 32 ∧ b.toBitVec = BitVec.allOnes 32)
      then none else some y := by
  subst h
  have h0 : ((Int32.ofUInt32 b).toInt == 0) = decide (b.toBitVec = 0#32) := toInt_beq_zero _
  have h1 : a.toBitVec = BitVec.intMin 32 ↔ a = 0x80000000 := by
    rw [← UInt32.toBitVec_inj]; exact Iff.rfl
  have h2 : b.toBitVec = BitVec.allOnes 32 ↔ b = 0xFFFFFFFF := by
    rw [← UInt32.toBitVec_inj]; exact Iff.rfl
  simp only [h0, h1, h2]
  by_cases p : b.toBitVec = 0#32 <;>
    by_cases q : a = 0x80000000 ∧ b = 0xFFFFFFFF <;> simp [p, q]

theorem sdiv64_refines (a b : UInt64) :
    Sbpf.sdiv64Checked a b =
      if b.toBitVec = 0#64 ∨ (a.toBitVec = BitVec.intMin 64 ∧ b.toBitVec = BitVec.allOnes 64)
      then none else some (UInt64.ofBitVec (a.toBitVec.sdiv b.toBitVec)) :=
  sguard64 a b _ _ (u64_ext (ofInt_tdiv a.toBitVec b.toBitVec))

theorem smod64_refines (a b : UInt64) :
    Sbpf.smod64Checked a b =
      if b.toBitVec = 0#64 ∨ (a.toBitVec = BitVec.intMin 64 ∧ b.toBitVec = BitVec.allOnes 64)
      then none else some (UInt64.ofBitVec (a.toBitVec.srem b.toBitVec)) :=
  sguard64 a b _ _ (u64_ext (ofInt_tmod a.toBitVec b.toBitVec))

theorem sdiv32_refines (a b : UInt32) :
    Sbpf.sdiv32Checked a b =
      if b.toBitVec = 0#32 ∨ (a.toBitVec = BitVec.intMin 32 ∧ b.toBitVec = BitVec.allOnes 32)
      then none else some (UInt32.ofBitVec (a.toBitVec.sdiv b.toBitVec)) :=
  sguard32 a b _ _ (u32_ext (ofInt_tdiv a.toBitVec b.toBitVec))

theorem smod32_refines (a b : UInt32) :
    Sbpf.smod32Checked a b =
      if b.toBitVec = 0#32 ∨ (a.toBitVec = BitVec.intMin 32 ∧ b.toBitVec = BitVec.allOnes 32)
      then none else some (UInt32.ofBitVec (a.toBitVec.srem b.toBitVec)) :=
  sguard32 a b _ _ (u32_ext (ofInt_tmod a.toBitVec b.toBitVec))

/-! ## The evaluators -/

theorem swapSubImm_ver (v : SbpfWordSem.Version) : (ver v).swapSubImm = v.swapSubImm := by
  cases v <;> rfl
theorem enablePqr_ver (v : SbpfWordSem.Version) : (ver v).enablePqr = v.enablePqr := by
  cases v <;> rfl
theorem explicitSignExt_ver (v : SbpfWordSem.Version) :
    (ver v).explicitSignExt = v.explicitSignExt := by
  cases v <;> rfl

theorem map_ite_none {α β : Type} (c : Prop) [Decidable c] (x : α) (f : α → β) :
    (if c then none else some x).map f = if c then none else some (f x) := by
  split <;> rfl

theorem u64_beq_zero (d : UInt64) : ((d == 0) = true) = (d.toBitVec = 0#64) := by
  rw [beq_iff_eq, ← UInt64.toBitVec_inj]; rfl

theorem u32_beq_zero (d : UInt32) : ((d == 0) = true) = (d.toBitVec = 0#32) := by
  rw [beq_iff_eq, ← UInt32.toBitVec_inj]; rfl

theorem evalAlu64_refines (v : SbpfWordSem.Version) (op : SbpfWordSem.AluOp) (isImm : Bool)
    (a b : UInt64) :
    Trjitt.Sbpf.evalAlu64 (ver v) (aluOp op) isImm a b =
      (SbpfWordSem.evalAlu64 v op isImm a.toBitVec b.toBitVec).map UInt64.ofBitVec := by
  cases op
  case sub =>
    simp only [aluOp, Sbpf.evalAlu64, SbpfWordSem.evalAlu64, swapSubImm_ver]
    split <;> rfl
  case div =>
    simp only [aluOp, Sbpf.evalAlu64, SbpfWordSem.evalAlu64, enablePqr_ver, map_ite_none,
      u64_beq_zero]
    split <;> rfl
  case mod =>
    simp only [aluOp, Sbpf.evalAlu64, SbpfWordSem.evalAlu64, enablePqr_ver, map_ite_none,
      u64_beq_zero]
    split <;> rfl
  case sdiv =>
    simp only [aluOp, Sbpf.evalAlu64, SbpfWordSem.evalAlu64, map_ite_none, sdiv64_refines]
  case smod =>
    simp only [aluOp, Sbpf.evalAlu64, SbpfWordSem.evalAlu64, map_ite_none, smod64_refines]
  case lsh => exact congrArg some (u64_ext (shl64_refines a b))
  case rsh => exact congrArg some (u64_ext (shr64_refines a b))
  case arsh => exact congrArg some (u64_ext (arsh64_refines a b))
  case uhmul => cases isImm <;> rfl
  case hor64 =>
    refine congrArg some (u64_ext ?_)
    rfl
  all_goals rfl

theorem evalAlu32_refines (v : SbpfWordSem.Version) (op : SbpfWordSem.AluOp) (isImm : Bool)
    (a b : UInt64) :
    Trjitt.Sbpf.evalAlu32 (ver v) (aluOp op) isImm a b =
      (SbpfWordSem.evalAlu32 v op isImm a.toBitVec b.toBitVec).map UInt64.ofBitVec := by
  cases op
  case div =>
    simp only [aluOp, Sbpf.evalAlu32, SbpfWordSem.evalAlu32, map_ite_none, u32_beq_zero]
    rfl
  case mod =>
    simp only [aluOp, Sbpf.evalAlu32, SbpfWordSem.evalAlu32, map_ite_none, u32_beq_zero]
    rfl
  case sdiv =>
    simp only [aluOp, Sbpf.evalAlu32, SbpfWordSem.evalAlu32, map_ite_none, sdiv32_refines]
    rfl
  case smod =>
    simp only [aluOp, Sbpf.evalAlu32, SbpfWordSem.evalAlu32, map_ite_none, smod32_refines]
    rfl
  case lsh =>
    exact congrArg some (u64_ext (congrArg (BitVec.setWidth 64) (shl32_refines a.toUInt32 b.toUInt32)))
  case rsh =>
    exact congrArg some (u64_ext (congrArg (BitVec.setWidth 64) (shr32_refines a.toUInt32 b.toUInt32)))
  case arsh => exact congrArg some (u64_ext (arsh32_refines a b))
  all_goals first | rfl | (cases v <;> first | rfl | (cases isImm <;> rfl))

theorem shl64_lit (x : UInt64) (n : UInt64) (h : n.toNat < 64) :
    (x <<< n).toBitVec = x.toBitVec <<< n.toNat := by
  rw [UInt64.toBitVec_shiftLeft]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.shiftLeft_eq', Nat.mod_eq_of_lt h]

theorem shr64_lit (x : UInt64) (n : UInt64) (h : n.toNat < 64) :
    (x >>> n).toBitVec = x.toBitVec >>> n.toNat := by
  rw [UInt64.toBitVec_shiftRight]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.ushiftRight_eq', Nat.mod_eq_of_lt h]

theorem bswap16_refines (x : UInt64) :
    (Sbpf.bswap16 x).toBitVec = SbpfWordSem.bswap16 x.toBitVec := by
  simp only [Sbpf.bswap16, UInt64.toBitVec_or]
  rw [shl64_lit _ 8 (by decide), shr64_lit _ 8 (by decide)]
  rfl

theorem bswap32_refines (x : UInt64) :
    (Sbpf.bswap32 x).toBitVec = SbpfWordSem.bswap32 x.toBitVec := by
  simp only [Sbpf.bswap32, UInt64.toBitVec_or]
  rw [shl64_lit _ 24 (by decide), shl64_lit _ 8 (by decide), shr64_lit _ 8 (by decide),
    shr64_lit _ 24 (by decide)]
  rfl

theorem bswap64_refines (x : UInt64) :
    (Sbpf.bswap64 x).toBitVec = SbpfWordSem.bswap64 x.toBitVec := by
  simp only [Sbpf.bswap64, UInt64.toBitVec_or]
  rw [shl64_lit _ 32 (by decide), bswap32_refines, bswap32_refines, shr64_lit _ 32 (by decide)]
  rfl

theorem evalEndian_refines (k : SbpfWordSem.EndianKind) (x : UInt64) :
    Trjitt.Sbpf.evalEndian (endianKind k) x =
      UInt64.ofBitVec (SbpfWordSem.evalEndian k x.toBitVec) := by
  cases k
  case be16 => exact u64_ext (bswap16_refines x)
  case be32 => exact u64_ext (bswap32_refines x)
  case be64 => exact u64_ext (bswap64_refines x)
  all_goals rfl

theorem evalJcc64_refines (c : SbpfWordSem.JmpCond) (a b : UInt64) :
    Trjitt.Sbpf.evalJcc64 (jmpCond c) a b =
      SbpfWordSem.evalJcc64 c a.toBitVec b.toBitVec := by
  cases c <;> rw [Bool.eq_iff_iff] <;>
    simp [jmpCond, Sbpf.evalJcc64, SbpfWordSem.evalJcc64, SbpfWordSem.evalJcc,
      ← UInt64.toBitVec_inj, UInt64.lt_iff_toBitVec_lt, UInt64.le_iff_toBitVec_le,
      BitVec.ult_iff_lt, BitVec.ule_iff_le, Int64.lt_iff_toBitVec_slt, Int64.le_iff_toBitVec_sle] <;> rfl

theorem evalJcc32_refines (c : SbpfWordSem.JmpCond) (a b : UInt64) :
    Trjitt.Sbpf.evalJcc32 (jmpCond c) a b =
      SbpfWordSem.evalJcc32 c a.toBitVec b.toBitVec := by
  cases c <;> rw [Bool.eq_iff_iff] <;>
    simp [jmpCond, Sbpf.evalJcc32, SbpfWordSem.evalJcc32, SbpfWordSem.evalJcc,
      ← UInt32.toBitVec_inj, UInt32.lt_iff_toBitVec_lt, UInt32.le_iff_toBitVec_le,
      BitVec.ult_iff_lt, BitVec.ule_iff_le, Int32.lt_iff_toBitVec_slt, Int32.le_iff_toBitVec_sle] <;> rfl

end SolanaLift.SbpfZkExec
