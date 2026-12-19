import SailBridge.Alu

/-!
# The M extension against Sail

Sail computes MUL/MULH/MULHSU/MULHU, DIV/DIVU, REM/REMU and the W forms on `Int`
(`mult_to_bits_half`, `Int.tdiv`, `Int.tmod`, `to_bits_truncate`); `RvLift.Isa` on `BitVec`
(products of sign- or zero-extended operands, `divS`/`divU`/`remS`/`remU` with the manual's
division-by-zero and overflow cases). `mul_agrees`, `mulw_agrees`: Sail retires with the
register `exec` writes, for every operand value.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

def sailMulOp : MOp → mul_op
  | .mulh => { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed }
  | .mulhsu => { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned }
  | .mulhu => { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
  | _ => { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }

theorem low_ofInt129 (n : Int) : BitVec.extractLsb' 0 128 (BitVec.ofInt 129 n) = BitVec.ofInt 128 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.reducePow]
  omega

theorem low_ofInt65 (n : Int) : BitVec.extractLsb' 0 64 (BitVec.ofInt 65 n) = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.reducePow]
  omega

theorem low_ofInt33 (n : Int) : BitVec.extractLsb' 0 32 (BitVec.ofInt 33 n) = BitVec.ofInt 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.reducePow]
  omega

theorem trunc32 (n : Int) : to_bits_truncate (l := 32) n = BitVec.ofInt 32 n := by
  simp only [to_bits_truncate, get_slice_int]; exact low_ofInt33 n

theorem low_ofInt128 (n : Int) : BitVec.extractLsb' 0 64 (BitVec.ofInt 128 n) = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.reducePow]
  omega

theorem ofInt_toInt_signExtend (a : BitVec 64) : BitVec.ofInt 128 a.toInt = a.signExtend 128 := by
  conv => rhs; rw [← BitVec.ofInt_toInt (x := a.signExtend 128)]
  rw [BitVec.toInt_signExtend_of_le (by decide)]

theorem ofInt_toNatInt (b : BitVec 64) : BitVec.ofInt 128 (BitVec.toNatInt b) = b.setWidth 128 := by
  simp [BitVec.toNatInt, BitVec.ofNat_toNat]

theorem mult_eq (a b : BitVec 64) (op : MOp)
    (h : op = .mul ∨ op = .mulh ∨ op = .mulhsu ∨ op = .mulhu) :
    mult_to_bits_half (l := 64) (sailMulOp op).signed_rs1 (sailMulOp op).signed_rs2 a b
      (sailMulOp op).result_part = op.eval a b := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [mult_to_bits_half, sailMulOp, MOp.eval, to_bits_truncate, get_slice_int,
      Sail.BitVec.extractLsb, low_ofInt129]
  · show BitVec.extractLsb' 0 64 _ = _
    rw [low_ofInt128, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  all_goals
    show BitVec.extractLsb' 64 64 _ = _
    rw [BitVec.ofInt_mul]
    simp only [ofInt_toInt_signExtend, ofInt_toNatInt]

theorem ofInt_neg_one (w : Nat) : BitVec.ofInt w (-1) = BitVec.allOnes w := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_ofNat, ← BitVec.neg_one_eq_allOnes]

theorem toInt_zero' (w : Nat) : (0 : BitVec w).toInt = 0 := BitVec.toInt_zero

theorem toInt_intMin' {w : Nat} (hw : 0 < w) : (BitVec.intMin w).toInt = -(2 : Int) ^ (w - 1) := by
  rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  push_cast; rfl

theorem two_pow_pos (w : Nat) : (0 : Int) < 2 ^ (w - 1) := by
  have := Nat.two_pow_pos (w - 1)
  exact_mod_cast this

/-- Sail's signed division: by zero -1, the overflow quotient 2^(w-1) replaced by -2^(w-1). -/
theorem sail_divS {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    BitVec.ofInt w (if (2 : Int) ^ (w - 1) ≤ (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt)
      then -(2 : Int) ^ (w - 1) else (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt)) =
      divS a b := by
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
    BitVec.ofInt w (if b.toNat = 0 then -1 else (a.toNat : Int) / (b.toNat : Int)) =
      divU a b := by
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
    BitVec.ofInt w (if b.toNat = 0 then (a.toNat : Int) else (a.toNat : Int).tmod (b.toNat : Int)) =
      remU a b := by
  unfold remU
  by_cases hb : b = 0
  · subst hb; simp [ofNat_toNat_self]
  · have hb' : b.toNat ≠ 0 := by
      intro e; apply hb; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [if_neg hb', if_neg hb, ← Int.ofNat_tmod, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_umod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]

theorem execute_DIV_eq (σ : SState) (s : State) (h : Agrees σ s) (u : Bool) (rd rs1 rs2 : Reg) :
    seq (execute_DIV (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) u) σ =
      .ok RETIRE_SUCCESS (setX σ rd (if u then divU (s.reg rs1) (s.reg rs2) else divS (s.reg rs1) (s.reg rs2))) := by
  cases u <;> simp [execute_DIV, rX_bits_eq σ s h, wX_bits_eq, seq_bind, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind, pure, EStateM.pure,
    to_bits_truncate, get_slice_int, low_ofInt65, LeanRV64D.not, LeanRV64D.Functions.xlen,
    BitVec.toNatInt] <;> congr 1
  · exact sail_divS (by decide) _ _
  · exact sail_divU _ _

theorem execute_REM_eq (σ : SState) (s : State) (h : Agrees σ s) (u : Bool) (rd rs1 rs2 : Reg) :
    seq (execute_REM (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) u) σ =
      .ok RETIRE_SUCCESS (setX σ rd (if u then remU (s.reg rs1) (s.reg rs2) else remS (s.reg rs1) (s.reg rs2))) := by
  cases u <;> simp [execute_REM, rX_bits_eq σ s h, wX_bits_eq, seq_bind, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind, pure, EStateM.pure,
    to_bits_truncate, get_slice_int, low_ofInt65, BitVec.toNatInt] <;> congr 1
  · exact sail_remS (by decide) _ _
  · exact sail_remU _ _

theorem execute_MUL_eq (σ : SState) (s : State) (h : Agrees σ s) (op : MOp) (rd rs1 rs2 : Reg)
    (hop : op = .mul ∨ op = .mulh ∨ op = .mulhsu ∨ op = .mulhu) :
    seq (execute_MUL (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailMulOp op)) σ =
      .ok RETIRE_SUCCESS (setX σ rd (op.eval (s.reg rs1) (s.reg rs2))) := by
  simp only [execute_MUL, rX_bits_eq σ s h, wX_bits_eq, seq_bind, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.Functions.xlen]
  exact congrArg (fun v => EStateM.Result.ok RETIRE_SUCCESS (setX σ rd v)) (mult_eq _ _ op hop)

theorem execute_MULW_eq (σ : SState) (s : State) (h : Agrees σ s) (rd rs1 rs2 : Reg) :
    seq (execute_MULW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))) σ =
      .ok RETIRE_SUCCESS (setX σ rd (MWOp.eval .mulw (s.reg rs1) (s.reg rs2))) := by
  simp only [execute_MULW, MWOp.eval, rX_bits_eq σ s h, wX_bits_eq, seq_bind, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind, pure,
    EStateM.pure, lo32_eq, trunc32, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  rfl

/-- `sail_divS` at width 32, in the shape DIVW states it (`≥ 2 ^ 31`). -/
theorem sail_divS32 (a b : BitVec 32) :
    BitVec.ofInt 32 (if (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt) ≥ 2 ^ 31 then -2 ^ 31
      else if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt) = divS a b :=
  sail_divS (by decide) a b

/-- Sail's W-form result as the 32-bit operation on the low words. -/
macro "sail_w32" : tactic => `(tactic| (
  simp only [Bool.false_eq_true, ite_false, ite_true, beq_iff_eq, Bool.not_false, Bool.true_and,
    Bool.not_true, Bool.false_and, decide_eq_true_eq, Int.ofNat_eq_natCast, Int.natCast_eq_zero,
    Int.natCast_tdiv_eq_ediv]))

theorem execute_DIVW_eq (σ : SState) (s : State) (h : Agrees σ s) (u : Bool) (rd rs1 rs2 : Reg) :
    seq (execute_DIVW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) u) σ =
      .ok RETIRE_SUCCESS (setX σ rd (if u then MWOp.eval .divuw (s.reg rs1) (s.reg rs2)
        else MWOp.eval .divw (s.reg rs1) (s.reg rs2))) := by
  cases u <;> simp only [execute_DIVW, MWOp.eval, rX_bits_eq σ s h, wX_bits_eq, seq_bind, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind,
    pure, EStateM.pure, lo32_eq, trunc32, LeanRV64D.not, BitVec.toNatInt, lo32, sext32,
    sign_extend, Sail.BitVec.signExtend, Bool.false_eq_true, ite_false, ite_true] <;>
    generalize BitVec.setWidth 32 (s.reg rs1) = x <;> generalize BitVec.setWidth 32 (s.reg rs2) = y <;>
    sail_w32
  · exact congrArg (fun v => EStateM.Result.ok RETIRE_SUCCESS (setX σ rd (BitVec.signExtend 64 v)))
      (sail_divS32 x y)
  · rw [sail_divU]

theorem execute_REMW_eq (σ : SState) (s : State) (h : Agrees σ s) (u : Bool) (rd rs1 rs2 : Reg) :
    seq (execute_REMW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) u) σ =
      .ok RETIRE_SUCCESS (setX σ rd (if u then MWOp.eval .remuw (s.reg rs1) (s.reg rs2)
        else MWOp.eval .remw (s.reg rs1) (s.reg rs2))) := by
  cases u <;> simp only [execute_REMW, MWOp.eval, rX_bits_eq σ s h, wX_bits_eq, seq_bind, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind,
    pure, EStateM.pure, lo32_eq, trunc32, BitVec.toNatInt, lo32, sext32, sign_extend,
    Sail.BitVec.signExtend, Bool.false_eq_true, ite_false, ite_true] <;>
    generalize BitVec.setWidth 32 (s.reg rs1) = x <;> generalize BitVec.setWidth 32 (s.reg rs2) = y <;>
    sail_w32
  · rw [sail_remS (by decide)]
  · rw [sail_remU]

/-! ## Agreement with `exec` -/

/-- Sail's execute for an M-extension instruction (MUL, DIV and REM are three Sail
constructors). -/
def sailM (op : MOp) (rd rs1 rs2 : Reg) : SailM ExecutionResult :=
  match op with
  | .div => execute_DIV (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  | .divu => execute_DIV (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  | .rem => execute_REM (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  | .remu => execute_REM (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  | op => execute_MUL (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailMulOp op)

theorem mul_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : MOp) (rd rs1 rs2 : Reg) :
    Retires (sailM op rd rs1 rs2) σ (exec (.mul op rd rs1 rs2) s) := by
  cases op
  · exact ⟨_, execute_MUL_eq σ s h .mul rd rs1 rs2 (by simp), retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_MUL_eq σ s h .mulh rd rs1 rs2 (by simp), retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_MUL_eq σ s h .mulhsu rd rs1 rs2 (by simp), retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_MUL_eq σ s h .mulhu rd rs1 rs2 (by simp), retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_DIV_eq σ s h false rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_DIV_eq σ s h true rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_REM_eq σ s h false rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_REM_eq σ s h true rd rs1 rs2, retire_agrees h rd _ _ rfl⟩

/-- Sail's execute for an M-extension W instruction. -/
def sailMW (op : MWOp) (rd rs1 rs2 : Reg) : SailM ExecutionResult :=
  match op with
  | .mulw => execute_MULW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
  | .divw => execute_DIVW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  | .divuw => execute_DIVW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  | .remw => execute_REMW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  | .remuw => execute_REMW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true

theorem mulw_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : MWOp) (rd rs1 rs2 : Reg) :
    Retires (sailMW op rd rs1 rs2) σ (exec (.mulw op rd rs1 rs2) s) := by
  cases op
  · exact ⟨_, execute_MULW_eq σ s h rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_DIVW_eq σ s h false rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_DIVW_eq σ s h true rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_REMW_eq σ s h false rd rs1 rs2, retire_agrees h rd _ _ rfl⟩
  · exact ⟨_, execute_REMW_eq σ s h true rd rs1 rs2, retire_agrees h rd _ _ rfl⟩

end RvLift.SailBridge
