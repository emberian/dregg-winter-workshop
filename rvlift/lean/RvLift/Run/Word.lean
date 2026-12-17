import RvLift.Isa.Exec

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

/-- Sign-extend the low `n` bits of `v`: `mask = 2^n - 1`, `sb = 2^(n-1)`, `hi = 2^64 - 2^n`. -/
@[inline] def sextN (v mask sb hi : UInt64) : UInt64 :=
  if v &&& mask < sb then v &&& mask else (v &&& mask) + hi

theorem toNat_and_mask (v : UInt64) (n : Nat) (mask : UInt64) (hm : mask.toNat = 2 ^ n - 1) :
    (v &&& mask).toNat = v.toNat % 2 ^ n := by
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem toBitVec_sextN (v mask sb hi : UInt64) (n : Nat) (hn : 1 ≤ n) (hn' : n ≤ 63)
    (hm : mask.toNat = 2 ^ n - 1) (hs : sb.toNat = 2 ^ (n - 1)) (hh : hi.toNat = 2 ^ 64 - 2 ^ n) :
    (sextN v mask sb hi).toBitVec = (v.toBitVec.setWidth n).signExtend 64 := by
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp' : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hn'
  have hx := toNat_and_mask v n mask hm
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  simp only [UInt64.toNat_toBitVec]
  have hX : v.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  generalize v.toNat % 2 ^ n = X at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (n - 1) = Q at *
  have h64 : X % 2 ^ 64 = X := Nat.mod_eq_of_lt (by omega)
  rw [h64]
  unfold sextN
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, hx, hs] at h
    rw [hx]
    simp [show ¬ Q ≤ X by omega]
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, hx, hs] at h
    rw [UInt64.toNat_add, hx, hh]
    simp only [show Q ≤ X by omega, decide_true, ite_true]
    omega

@[inline] def sext8 (v : UInt64) : UInt64 := sextN v 0xff 0x80 0xffffffffffffff00
@[inline] def sext16 (v : UInt64) : UInt64 := sextN v 0xffff 0x8000 0xffffffffffff0000
@[inline] def sext32U (v : UInt64) : UInt64 := sextN v 0xffffffff 0x80000000 0xffffffff00000000

theorem toBitVec_sext8 (v : UInt64) : (sext8 v).toBitVec = (v.toBitVec.setWidth 8).signExtend 64 :=
  toBitVec_sextN v _ _ _ 8 (by decide) (by decide) rfl rfl rfl

theorem toBitVec_sext16 (v : UInt64) :
    (sext16 v).toBitVec = (v.toBitVec.setWidth 16).signExtend 64 :=
  toBitVec_sextN v _ _ _ 16 (by decide) (by decide) rfl rfl rfl

theorem toBitVec_sext32U (v : UInt64) :
    (sext32U v).toBitVec = (v.toBitVec.setWidth 32).signExtend 64 :=
  toBitVec_sextN v _ _ _ 32 (by decide) (by decide) rfl rfl rfl

/-- A `BitVec w` field (`w ≤ 64`) as a `UInt64`, zero-extended. -/
@[inline] def ofField {w : Nat} (b : BitVec w) : UInt64 := b.toNat.toUInt64

theorem toBitVec_ofField {w : Nat} (b : BitVec w) (h : w ≤ 64) :
    (ofField b).toBitVec = b.setWidth 64 := by
  have : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) h)
  apply BitVec.eq_of_toNat_eq
  show (UInt64.ofNat b.toNat).toNat = _
  rw [UInt64.toNat_ofNat', BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

/-- The sign-extended immediates of the I/S, B, J formats and the U-type value. -/
@[inline] def immI64 (i : BitVec 12) : UInt64 := sextN (ofField i) 0xfff 0x800 0xfffffffffffff000
@[inline] def immB64 (i : BitVec 13) : UInt64 := sextN (ofField i) 0x1fff 0x1000 0xffffffffffffe000
@[inline] def immJ64 (i : BitVec 21) : UInt64 :=
  sextN (ofField i) 0x1fffff 0x100000 0xffffffffffe00000
@[inline] def immU64 (i : BitVec 20) : UInt64 := sext32U (ofField i <<< 12)

theorem setWidth_ofField {w : Nat} (i : BitVec w) (h : w ≤ 64) :
    (ofField i).toBitVec.setWidth w = i := by
  rw [toBitVec_ofField i h, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem toBitVec_immI64 (i : BitVec 12) : (immI64 i).toBitVec = i.signExtend 64 := by
  rw [immI64, toBitVec_sextN _ _ _ _ 12 (by decide) (by decide) rfl rfl rfl,
    setWidth_ofField i (by decide)]

theorem toBitVec_immB64 (i : BitVec 13) : (immB64 i).toBitVec = i.signExtend 64 := by
  rw [immB64, toBitVec_sextN _ _ _ _ 13 (by decide) (by decide) rfl rfl rfl,
    setWidth_ofField i (by decide)]

theorem toBitVec_immJ64 (i : BitVec 21) : (immJ64 i).toBitVec = i.signExtend 64 := by
  rw [immJ64, toBitVec_sextN _ _ _ _ 21 (by decide) (by decide) rfl rfl rfl,
    setWidth_ofField i (by decide)]

theorem toBitVec_immU64 (i : BitVec 20) : (immU64 i).toBitVec = uimm i := by
  rw [immU64, toBitVec_sext32U, uimm, sext32]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := i.isLt
  simp only [BitVec.toNat_setWidth, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
    BitVec.toNat_shiftLeft, toBitVec_ofField i (by decide), BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_umod, Nat.shiftLeft_eq]
  have h12 : (UInt64.toBitVec 12).toNat = 12 := rfl
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  have h0 : (0 : BitVec 12).toNat = 0 := rfl
  simp only [h12, h64, h0, Nat.reduceMod, Nat.reducePow, Nat.zero_mod, Nat.add_zero]
  omega

/-- Signed less-than on two's complement words: add 2^63 (flip the sign bit), compare
unsigned. -/
@[inline] def sltU (a b : UInt64) : Bool :=
  a + 0x8000000000000000 < b + 0x8000000000000000

theorem sltU_eq (a b : UInt64) : sltU a b = a.toBitVec.slt b.toBitVec := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [sltU, BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add, UInt64.toNat_add]
  have hc : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  rw [hc]
  split <;> split <;> omega

theorem ultU_eq (a b : UInt64) : decide (a < b) = a.toBitVec.ult b.toBitVec := by
  simp [UInt64.lt_iff_toBitVec_lt, BitVec.ult, BitVec.lt_def]

/-- Arithmetic shift right by `s mod 64`. -/
@[inline] def sraU (a s : UInt64) : UInt64 :=
  if a >>> 63 = 0 then a >>> s else ~~~((~~~a) >>> s)

theorem amount6 (s : UInt64) : (s.toBitVec % 64).toNat = (s.toBitVec.extractLsb' 0 6).toNat := by
  simp only [BitVec.toNat_umod, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; rfl

theorem toBitVec_sraU (a s : UInt64) :
    (sraU a s).toBitVec = a.toBitVec.sshiftRight' (s.toBitVec.extractLsb' 0 6) := by
  rw [BitVec.sshiftRight_eq']
  have hm : (a >>> 63 = 0) ↔ a.toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide, ← UInt64.toNat_inj]
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_toBitVec]
    have : (63 : UInt64).toNat % 64 = 63 := rfl
    rw [this, Nat.shiftRight_eq_div_pow]
    have := a.toNat_lt
    simp only [UInt64.toNat_zero, Nat.add_one_sub_one, decide_eq_false_iff_not, Nat.not_le]
    omega
  unfold sraU
  split
  · rename_i h
    rw [BitVec.sshiftRight_eq_of_msb_false (hm.1 h), UInt64.toBitVec_shiftRight,
      BitVec.ushiftRight_eq', amount6]
  · rename_i h
    have h' : a.toBitVec.msb = true := by
      cases hb : a.toBitVec.msb
      · exact absurd (hm.2 hb) h
      · rfl
    rw [BitVec.sshiftRight_eq_of_msb_true h', UInt64.toBitVec_not, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_not, BitVec.ushiftRight_eq', amount6]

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
  · rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', amount6]
  · rw [BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', amount6]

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

/-- A shift amount field of at most 6 bits, as the `UInt64` shift reads it. -/
theorem amountField {w : Nat} (s : BitVec w) (hw : w ≤ 6) :
    ((ofField s).toBitVec % 64).toNat = s.toNat := by
  have hs : s.toNat < 64 := Nat.lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by decide) hw)
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  rw [BitVec.toNat_umod, h64, toBitVec_ofField s (by omega), BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : s.toNat < 2 ^ 64), Nat.mod_eq_of_lt hs]

theorem amountField' {w : Nat} (s : BitVec w) (hw : w ≤ 6) :
    ((ofField s).toBitVec.extractLsb' 0 6).toNat = s.toNat := by
  rw [← amount6 (ofField s)]; exact amountField s hw

theorem toBitVec_SOp_evalU (op : SOp) (a : UInt64) (s : BitVec 6) :
    (op.evalU a (ofField s)).toBitVec = op.eval a.toBitVec s := by
  cases op <;> simp only [SOp.evalU, SOp.eval, toBitVec_sraU, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight]
  · rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', amountField s (by decide)]
  · rw [BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', amountField s (by decide)]
  · rw [BitVec.sshiftRight_eq', BitVec.sshiftRight_eq', amountField' s (by decide)]

theorem setWidth_shl (x : BitVec 64) (n : Nat) : (x <<< n).setWidth 32 = x.setWidth 32 <<< n :=
  BitVec.setWidth_shiftLeft_of_le (by decide)

theorem lo_shr (a : UInt64) (n : Nat) :
    ((a &&& 0xffffffff).toBitVec >>> n).setWidth 32 = a.toBitVec.setWidth 32 >>> n := by
  apply BitVec.eq_of_toNat_eq
  have hx := toNat_and_mask a 32 0xffffffff rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, hx,
    Nat.shiftRight_eq_div_pow]
  have h1 : a.toNat % 2 ^ 32 / 2 ^ n < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt h1]

/-- An arithmetic shift of a sign-extended 32-bit value, truncated, is the 32-bit
arithmetic shift. -/
theorem sext_sshr (x : BitVec 32) (n : Nat) (hn : n < 32) :
    ((x.signExtend 64).sshiftRight n).setWidth 32 = x.sshiftRight n := by
  ext i hi
  rw [BitVec.getElem_setWidth, BitVec.getElem_sshiftRight hi]
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend]
  by_cases h : n + i < 32
  · simp [h, show ¬ 64 ≤ i by omega, show n + i < 64 by omega, BitVec.getLsbD_eq_getElem]
  · simp [h, show ¬ 64 ≤ i by omega, show n + i < 64 by omega]



def _root_.RvLift.Isa.SOp.evalWU : SOp → UInt64 → UInt64 → UInt64
  | .slli, a, s => sext32U (a <<< s)
  | .srli, a, s => sext32U ((a &&& 0xffffffff) >>> s)
  | .srai, a, s => sext32U (sraU (sext32U a) s)

theorem toBitVec_SOp_evalWU (op : SOp) (a : UInt64) (s : BitVec 5) :
    (op.evalWU a (ofField s)).toBitVec = op.evalW a.toBitVec s := by
  cases op <;> simp only [SOp.evalWU, SOp.evalW, toBitVec_sext32U, sext32, lo32] <;> congr 1
  · rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', amountField s (by decide), setWidth_shl,
      BitVec.shiftLeft_eq']
  · rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', amountField s (by decide), lo_shr,
      BitVec.ushiftRight_eq']
  · rw [toBitVec_sraU, toBitVec_sext32U, BitVec.sshiftRight_eq', amountField' s (by decide),
      sext_sshr _ _ s.isLt, BitVec.sshiftRight_eq']

def _root_.RvLift.Isa.RWOp.evalU : RWOp → UInt64 → UInt64 → UInt64
  | .addw, a, b => sext32U (a + b)
  | .subw, a, b => sext32U (a - b)
  | .sllw, a, b => sext32U (a <<< (b &&& 31))
  | .srlw, a, b => sext32U ((a &&& 0xffffffff) >>> (b &&& 31))
  | .sraw, a, b => sext32U (sraU (sext32U a) (b &&& 31))

theorem toBitVec_RWOp_evalU (op : RWOp) (a b : UInt64) :
    (op.evalU a b).toBitVec = op.eval a.toBitVec b.toBitVec := by
  have h5 : ((b &&& 31).toBitVec % 64).toNat = (b.toBitVec.extractLsb' 0 5).toNat := by
    rw [amount6]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, UInt64.toNat_toBitVec,
      toNat_and_mask b 5 31 rfl]
    omega
  have h5' : ((b &&& 31).toBitVec.extractLsb' 0 6).toNat = (b.toBitVec.extractLsb' 0 5).toNat := by
    rw [← amount6, h5]
  have hlt : (b.toBitVec.extractLsb' 0 5).toNat < 32 := (b.toBitVec.extractLsb' 0 5).isLt
  cases op <;> simp only [RWOp.evalU, RWOp.eval, toBitVec_sext32U, sext32, lo32] <;> congr 1
  · rw [UInt64.toBitVec_add, BitVec.setWidth_add _ _ (by decide)]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, UInt64.toBitVec_sub, BitVec.toNat_sub]
    omega
  · rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h5, setWidth_shl, BitVec.shiftLeft_eq']
  · rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', h5, lo_shr, BitVec.ushiftRight_eq']
  · rw [toBitVec_sraU, toBitVec_sext32U, BitVec.sshiftRight_eq', h5', sext_sshr _ _ hlt,
      BitVec.sshiftRight_eq']

@[inline] def addiwU (a i : UInt64) : UInt64 := sext32U (a + i)

theorem toBitVec_addiwU (a : UInt64) (i : BitVec 12) :
    (addiwU a (immI64 i)).toBitVec = addiwEval a.toBitVec i := by
  simp only [addiwU, toBitVec_sext32U, UInt64.toBitVec_add, toBitVec_immI64, addiwEval, sext32,
    lo32]
  congr 1
  rw [BitVec.setWidth_add _ _ (by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have := i.isLt
  split <;> simp <;> omega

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
