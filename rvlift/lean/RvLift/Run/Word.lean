import RvLift.Isa.Exec
import Std.Tactic.BVDecide

/-!
# The operations on machine words

The compiled runner (`RvLift.Run.Machine`) keeps registers as `UInt64`, which the
compiler holds unboxed; `BitVec 64` is a `Nat` at run time and allocates above 2^63.
Each operation of `RvLift.Isa.Instr` gets a `UInt64` version here and a theorem that
its `toBitVec` is the specification's value, for all operands. Operations that are rare
in programs (the signed high products, division and remainder) run the specification's
`BitVec` definition itself through `UInt64.ofBitVec`.
-/

namespace RvLift.Run
open RvLift.Isa

/-- Sign-extend the low `n` bits held in a `UInt64` whose higher bits are zero. -/
@[inline] def sextLow (v : UInt64) (signBit high : UInt64) : UInt64 :=
  if v &&& signBit = 0 then v else v ||| high

@[inline] def sext8 (v : UInt64) : UInt64 := sextLow (v &&& 0xff) 0x80 0xffffffffffffff00
@[inline] def sext16 (v : UInt64) : UInt64 := sextLow (v &&& 0xffff) 0x8000 0xffffffffffff0000
@[inline] def sext32U (v : UInt64) : UInt64 :=
  sextLow (v &&& 0xffffffff) 0x80000000 0xffffffff00000000

theorem toBitVec_sext8 (v : UInt64) : (sext8 v).toBitVec = (v.toBitVec.setWidth 8).signExtend 64 := by
  simp only [sext8, sextLow]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or] at * <;> bv_decide

theorem toBitVec_sext16 (v : UInt64) :
    (sext16 v).toBitVec = (v.toBitVec.setWidth 16).signExtend 64 := by
  simp only [sext16, sextLow]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or] at * <;> bv_decide

theorem toBitVec_sext32U (v : UInt64) :
    (sext32U v).toBitVec = (v.toBitVec.setWidth 32).signExtend 64 := by
  simp only [sext32U, sextLow]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or] at * <;> bv_decide

/-- A `BitVec w` field (`w ≤ 64`) as a `UInt64`, zero-extended. -/
@[inline] def ofField {w : Nat} (b : BitVec w) : UInt64 := b.toNat.toUInt64

theorem toBitVec_ofField {w : Nat} (b : BitVec w) (h : w ≤ 64) :
    (ofField b).toBitVec = b.setWidth 64 := by
  have : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h)
  apply BitVec.eq_of_toNat_eq
  show (UInt64.ofNat b.toNat).toNat = _
  rw [UInt64.toNat_ofNat', BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

/-- The sign-extended immediates of the I/S, B, J formats and the U-type value. -/
@[inline] def immI64 (i : BitVec 12) : UInt64 := sextLow (ofField i) 0x800 0xfffffffffffff000
@[inline] def immB64 (i : BitVec 13) : UInt64 := sextLow (ofField i) 0x1000 0xffffffffffffe000
@[inline] def immJ64 (i : BitVec 21) : UInt64 := sextLow (ofField i) 0x100000 0xffffffffffe00000
@[inline] def immU64 (i : BitVec 20) : UInt64 := sext32U (ofField i <<< 12)

theorem toBitVec_immI64 (i : BitVec 12) : (immI64 i).toBitVec = i.signExtend 64 := by
  have := toBitVec_ofField i (by decide)
  simp only [immI64, sextLow]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or, this] at * <;>
    bv_decide

theorem toBitVec_immB64 (i : BitVec 13) : (immB64 i).toBitVec = i.signExtend 64 := by
  have := toBitVec_ofField i (by decide)
  simp only [immB64, sextLow]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or, this] at * <;>
    bv_decide

theorem toBitVec_immJ64 (i : BitVec 21) : (immJ64 i).toBitVec = i.signExtend 64 := by
  have := toBitVec_ofField i (by decide)
  simp only [immJ64, sextLow]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or, this] at * <;>
    bv_decide

theorem toBitVec_immU64 (i : BitVec 20) : (immU64 i).toBitVec = uimm i := by
  have := toBitVec_ofField i (by decide)
  simp only [immU64, toBitVec_sext32U, UInt64.toBitVec_shiftLeft, this, uimm, sext32]
  bv_decide

/-- Signed less-than on two's complement words: flip the sign bits, compare unsigned. -/
@[inline] def sltU (a b : UInt64) : Bool :=
  (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)

theorem sltU_eq (a b : UInt64) : sltU a b = a.toBitVec.slt b.toBitVec := by
  simp only [sltU, UInt64.lt_iff_toBitVec_lt, UInt64.toBitVec_xor]
  have : ∀ x y : BitVec 64, decide (x ^^^ 0x8000000000000000#64 < y ^^^ 0x8000000000000000#64)
      = x.slt y := by intro x y; bv_decide
  simpa using this a.toBitVec b.toBitVec

theorem ultU_eq (a b : UInt64) : decide (a < b) = a.toBitVec.ult b.toBitVec := by
  simp [UInt64.lt_iff_toBitVec_lt, BitVec.ult, BitVec.lt_def]

/-- Arithmetic shift right by `s mod 64`. -/
@[inline] def sraU (a s : UInt64) : UInt64 :=
  if a >>> 63 = 0 then a >>> s else ~~~((~~~a) >>> s)

theorem toBitVec_sraU (a s : UInt64) :
    (sraU a s).toBitVec = a.toBitVec.sshiftRight' (s.toBitVec.extractLsb' 0 6) := by
  simp only [sraU]; split <;> rename_i h <;>
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_shiftRight, UInt64.toBitVec_not] at * <;>
    bv_decide

@[inline] def bitU (c : Bool) : UInt64 := if c then 1 else 0

theorem toBitVec_bitU (c : Bool) : (bitU c).toBitVec = bit c := by
  cases c <;> rfl

def _root_.RvLift.Isa.ROp.evalU : ROp → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .sll, a, b => a <<< b
  | .slt, a, b => bitU (sltU a b)
  | .sltu, a, b => bitU (a < b)
  | .xor, a, b => a ^^^ b
  | .srl, a, b => a >>> b
  | .sra, a, b => sraU a b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

theorem toBitVec_ROp_evalU (op : ROp) (a b : UInt64) :
    (op.evalU a b).toBitVec = op.eval a.toBitVec b.toBitVec := by
  cases op <;> simp only [ROp.evalU, ROp.eval, toBitVec_bitU, sltU_eq, ultU_eq, toBitVec_sraU,
    UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_xor, UInt64.toBitVec_or,
    UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  · bv_decide
  · bv_decide

def _root_.RvLift.Isa.IOp.evalU : IOp → UInt64 → UInt64 → UInt64
  | .addi, a, i => a + i
  | .slti, a, i => bitU (sltU a i)
  | .sltiu, a, i => bitU (a < i)
  | .xori, a, i => a ^^^ i
  | .ori, a, i => a ||| i
  | .andi, a, i => a &&& i

theorem toBitVec_IOp_evalU (op : IOp) (a : UInt64) (i : BitVec 12) :
    (op.evalU a (immI64 i)).toBitVec = op.eval a.toBitVec i := by
  cases op <;> simp only [IOp.evalU, IOp.eval, toBitVec_bitU, sltU_eq, ultU_eq, toBitVec_immI64,
    UInt64.toBitVec_add, UInt64.toBitVec_xor, UInt64.toBitVec_or, UInt64.toBitVec_and]

def _root_.RvLift.Isa.SOp.evalU : SOp → UInt64 → UInt64 → UInt64
  | .slli, a, s => a <<< s
  | .srli, a, s => a >>> s
  | .srai, a, s => sraU a s

theorem toBitVec_SOp_evalU (op : SOp) (a : UInt64) (s : BitVec 6) :
    (op.evalU a (ofField s)).toBitVec = op.eval a.toBitVec s := by
  have h := toBitVec_ofField s (by decide)
  cases op <;> simp only [SOp.evalU, SOp.eval, toBitVec_sraU, h, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight] <;> bv_decide

def _root_.RvLift.Isa.SOp.evalWU : SOp → UInt64 → UInt64 → UInt64
  | .slli, a, s => sext32U (a <<< s)
  | .srli, a, s => sext32U ((a &&& 0xffffffff) >>> s)
  | .srai, a, s => sext32U (sraU (sext32U a) s)

theorem toBitVec_SOp_evalWU (op : SOp) (a : UInt64) (s : BitVec 5) :
    (op.evalWU a (ofField s)).toBitVec = op.evalW a.toBitVec s := by
  have h := toBitVec_ofField s (by decide)
  cases op <;> simp only [SOp.evalWU, SOp.evalW, toBitVec_sraU, toBitVec_sext32U, h,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, sext32, lo32] <;>
    bv_decide

def _root_.RvLift.Isa.RWOp.evalU : RWOp → UInt64 → UInt64 → UInt64
  | .addw, a, b => sext32U (a + b)
  | .subw, a, b => sext32U (a - b)
  | .sllw, a, b => sext32U (a <<< (b &&& 31))
  | .srlw, a, b => sext32U ((a &&& 0xffffffff) >>> (b &&& 31))
  | .sraw, a, b => sext32U (sraU (sext32U a) (b &&& 31))

theorem toBitVec_RWOp_evalU (op : RWOp) (a b : UInt64) :
    (op.evalU a b).toBitVec = op.eval a.toBitVec b.toBitVec := by
  cases op <;> simp only [RWOp.evalU, RWOp.eval, toBitVec_sraU, toBitVec_sext32U,
    UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_and, sext32, lo32] <;> bv_decide

@[inline] def addiwU (a i : UInt64) : UInt64 := sext32U (a + i)

theorem toBitVec_addiwU (a : UInt64) (i : BitVec 12) :
    (addiwU a (immI64 i)).toBitVec = addiwEval a.toBitVec i := by
  simp only [addiwU, toBitVec_sext32U, UInt64.toBitVec_add, toBitVec_immI64, addiwEval, sext32,
    lo32]
  bv_decide

def _root_.RvLift.Isa.BOp.condU : BOp → UInt64 → UInt64 → Bool
  | .beq, a, b => a == b
  | .bne, a, b => a != b
  | .blt, a, b => sltU a b
  | .bge, a, b => !sltU a b
  | .bltu, a, b => a < b
  | .bgeu, a, b => !(a < b)

theorem beq_toBitVec (a b : UInt64) : (a == b) = (a.toBitVec == b.toBitVec) := by
  rw [Bool.eq_iff_iff]; simp [UInt64.toBitVec_inj]

theorem _root_.RvLift.Isa.BOp.condU_eq (op : BOp) (a b : UInt64) :
    op.condU a b = op.cond a.toBitVec b.toBitVec := by
  cases op <;> simp only [BOp.condU, BOp.cond, sltU_eq, ultU_eq, beq_toBitVec, bne]

/-- The high 64 bits of the unsigned 128-bit product, through `Nat`. -/
@[inline] def mulhuU (a b : UInt64) : UInt64 := ((a.toNat * b.toNat) >>> 64).toUInt64

theorem toBitVec_mulhuU (a b : UInt64) :
    (mulhuU a b).toBitVec = (a.toBitVec.setWidth 128 * b.toBitVec.setWidth 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hab : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' ha hb
    simpa [← Nat.pow_add] using this
  show (UInt64.ofNat ((a.toNat * b.toNat) >>> 64)).toNat = _
  simp only [UInt64.toNat_ofNat', BitVec.extractLsb'_toNat, BitVec.toNat_mul,
    BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (by decide)), Nat.mod_eq_of_lt hab]

def _root_.RvLift.Isa.MOp.evalU : MOp → UInt64 → UInt64 → UInt64
  | .mul, a, b => a * b
  | .mulhu, a, b => mulhuU a b
  | .divu, a, b => if b = 0 then 0xffffffffffffffff else a / b
  | .remu, a, b => if b = 0 then a else a % b
  | op, a, b => UInt64.ofBitVec (op.eval a.toBitVec b.toBitVec)

theorem toBitVec_MOp_evalU (op : MOp) (a b : UInt64) :
    (op.evalU a b).toBitVec = op.eval a.toBitVec b.toBitVec := by
  cases op
  case mul => exact UInt64.toBitVec_mul
  case mulhu => exact toBitVec_mulhuU a b
  case mulh | mulhsu | div | rem => rfl
  all_goals
    by_cases h : b = 0
    · subst h; rfl
    · have h' : b.toBitVec ≠ 0#64 := fun e => h (UInt64.toBitVec_inj.1 e)
      simp [MOp.evalU, MOp.eval, divU, remU, h, h', UInt64.toBitVec_div, UInt64.toBitVec_mod]

def _root_.RvLift.Isa.MWOp.evalU : MWOp → UInt64 → UInt64 → UInt64
  | op, a, b => UInt64.ofBitVec (op.eval a.toBitVec b.toBitVec)

theorem toBitVec_MWOp_evalU (op : MWOp) (a b : UInt64) :
    (op.evalU a b).toBitVec = op.eval a.toBitVec b.toBitVec := rfl

end RvLift.Run
