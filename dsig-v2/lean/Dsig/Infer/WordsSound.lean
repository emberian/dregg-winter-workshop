import Dsig.Infer.Words
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.FutamuraSlabEmit
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Infer.WordsSound`: what the rows of `Dsig.Infer.Words` mean

The row layer of the lowering, for every witness `w`:

* `Opd.shl_ok`: every operand `Opd.shl l k` the lowering builds has its doubled form equal to
  its value shifted left by one, for every location and shift.
* `addRow_sat_iff`: the addition row holds exactly when `s = x + y` modulo `2^64`.
* `mux_sat_iff`: the mux row holds exactly when `s = x ⊕ (m &&& (x ⊕ y))`.
* `negMask_eval`: `negMask t` is all ones when `w t` is negative as a signed word, else zero.
* `bv_add`, `bv_sub`, `bv_toInt`, `bv_sar`: two's complement words of integers below `2^63`
  in absolute value add, subtract and shift as the integers do (`⌊z / 2^s⌋` for the shift).

These are the facts each gadget of `Dsig.Infer.Words` composes. The induction that joins them
over a whole program (every register's word is `bv` of `Prog.regs`) is not written here.
-/
namespace Dsig.Infer.Words

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.FutamuraSlabEmit (Add64Eq add64_sound add64_complete)

set_option autoImplicit false

/-! ## Operands -/

theorem sllOp_eval (k : Nat) (x : BitVec 64) : (sllOp k).eval x = x <<< k := by
  unfold sllOp
  split
  · subst_vars
    simp [eval_id]
  · have hm : (UInt8.ofNat (min k 64)).toNat = min k 64 := by
      show (min k 64) % 2 ^ 8 = min k 64
      exact Nat.mod_eq_of_lt (by omega)
    show (if (UInt8.ofNat (min k 64)).toNat ≥ 64 then 0#64 else x <<< (UInt8.ofNat (min k 64)).toNat) = _
    rw [hm]
    split
    · rw [BitVec.shiftLeft_eq_zero (by omega)]
    · rw [Nat.min_eq_left (by omega)]

/-- The doubled form of an operand is its value shifted left by one. -/
def Opd.Ok (w : Nat → BitVec 64) (o : Opd) : Prop := o.d.eval w = o.v.eval w <<< 1

theorem mul2_bits (x : BitVec 64) : x * 2#64 = x <<< 1 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem bv_shl1 (z : Int) : bv (z * 2) = bv z <<< 1 := by
  unfold bv
  rw [BitVec.ofInt_mul]
  exact mul2_bits _

theorem Opd.shl_ok (w : Nat → BitVec 64) (l : Loc) (k : Nat) : (Opd.shl l k).Ok w := by
  cases l with
  | word i =>
    simp only [Opd.Ok, Opd.shl, lsh, eval_shift, sllOp_eval]
    rw [BitVec.shiftLeft_add]
  | const c =>
    simp only [Opd.Ok, Opd.shl, lc, eval_const]
    rw [Int.pow_succ, ← Int.mul_assoc, bv_shl1]

/-! ## Rows -/

theorem add_bits (x y s x2 y2 s2 : BitVec 64) (hx : x2 = x <<< 1) (hy : y2 = y <<< 1)
    (hs : s2 = s <<< 1) :
    ((y2 ^^^ s2) &&& (x2 ^^^ s2)) ^^^ (((x2 ^^^ y2) ^^^ s2) ^^^ ((x ^^^ y) ^^^ s)) = 0#64 ↔
      s = x + y := by
  subst hx hy hs
  have e : ((y <<< 1 ^^^ s <<< 1) &&& (x <<< 1 ^^^ s <<< 1)) ^^^
      (((x <<< 1 ^^^ y <<< 1) ^^^ s <<< 1) ^^^ ((x ^^^ y) ^^^ s)) =
      (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^ ((x ^^^ y ^^^ s) <<< 1) ^^^ (x ^^^ y ^^^ s) := by
    simp only [BitVec.shiftLeft_xor_distrib, BitVec.xor_assoc]
  rw [e]
  exact ⟨fun h => add64_sound h, fun h => h ▸ add64_complete x y⟩

/-- **The addition row** holds exactly when `s = x + y` modulo `2^64`. -/
theorem addRow_sat_iff (w : Nat → BitVec 64) (x y s : Opd) (hx : x.Ok w) (hy : y.Ok w)
    (hs : s.Ok w) : (addRow x y s).Sat w ↔ s.v.eval w = x.v.eval w + y.v.eval w := by
  unfold SlabAndRow.Sat addRow
  simp only [eval_xor]
  exact add_bits _ _ _ _ _ _ hx hy hs

theorem mux_bits (m x y s : BitVec 64) :
    (m &&& (x ^^^ y)) ^^^ (s ^^^ x) = 0#64 ↔ s = x ^^^ (m &&& (x ^^^ y)) := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hb := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
    revert hb
    cases m.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> decide
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases m.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **The mux row** `⟨m, x ⊕ y, s ⊕ x⟩` holds exactly when `s = x ⊕ (m &&& (x ⊕ y))`. -/
theorem mux_sat_iff (w : Nat → BitVec 64) (m x y : SlabLin) (s : Nat) :
    (SlabAndRow.mk m (x.xor y) ((lw s).xor x)).Sat w ↔
      w s = x.eval w ^^^ (m.eval w &&& (x.eval w ^^^ y.eval w)) := by
  unfold SlabAndRow.Sat
  simp only [eval_xor, lw, eval_word]
  exact mux_bits _ _ _ _

theorem sar63_bits (x : BitVec 64) :
    x.sshiftRight 63 = if x.msb then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have key : (x.sshiftRight 63).getLsbD i = x.msb := by
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    by_cases h0 : i = 0
    · subst h0
      rfl
    · simp only [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, decide_false,
        Bool.not_false, Bool.true_and, ite_false]
  rw [key]
  cases x.msb <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero,
      hi, decide_true]

/-- `negMask t` is all ones exactly where `w t` is negative. -/
theorem negMask_eval (w : Nat → BitVec 64) (t : Nat) :
    (negMask t).eval w = if (w t).msb then BitVec.allOnes 64 else 0#64 := by
  unfold negMask lsh
  rw [eval_shift]
  show (w t).sshiftRight (min (UInt8.ofNat 63).toNat 63) = _
  exact sar63_bits _

/-! ## Integers in words -/

/-- Integers the circuit handles: below `2^63` in absolute value. -/
def Fits (z : Int) : Prop := -(2 ^ 63) ≤ z ∧ z < 2 ^ 63

theorem bv_add (a b : Int) : bv (a + b) = bv a + bv b := BitVec.ofInt_add a b

theorem bv_sub (a b : Int) : bv (a - b) = bv a - bv b := by
  unfold bv
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem bv_toInt (z : Int) (h : Fits z) : (bv z).toInt = z :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

theorem bv_inj (a b : Int) (ha : Fits a) (hb : Fits b) (h : bv a = bv b) : a = b := by
  rw [← bv_toInt a ha, ← bv_toInt b hb, h]

theorem bv_msb (z : Int) (h : Fits z) : (bv z).msb = decide (z < 0) := by
  rw [BitVec.msb_eq_toInt, bv_toInt z h]

/-- Floor division by a positive integer keeps an integer inside `Fits`. -/
theorem fits_div (z d : Int) (h : Fits z) (hd : 0 < d) : Fits (z / d) := by
  have h1 := Int.ediv_mul_le z (Int.ne_of_gt hd)
  have h2 := Int.lt_ediv_add_one_mul_self z hd
  generalize z / d = q at h1 h2 ⊢
  unfold Fits at h ⊢
  have e1 : (q + 1) * d = (q + 1) * (d - 1) + (q + 1) := by rw [Int.mul_sub, Int.mul_one]; omega
  have e2 : q * d = q * (d - 1) + q := by rw [Int.mul_sub, Int.mul_one]; omega
  constructor
  · rcases Int.lt_or_le q (-(2 ^ 63)) with hc | hc
    · have : (q + 1) * (d - 1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · exact hc
  · rcases Int.lt_or_le q (2 ^ 63) with hc | hc
    · exact hc
    · have : 0 ≤ q * (d - 1) := Int.mul_nonneg (by omega) (by omega)
      omega

theorem bv_sar (z : Int) (h : Fits z) (s : Nat) : (bv z).sshiftRight s = bv (z / 2 ^ s) := by
  apply BitVec.eq_of_toInt_eq
  have hd : (0 : Int) < 2 ^ s := Int.pow_pos (by decide)
  rw [BitVec.toInt_sshiftRight, bv_toInt z h, Int.shiftRight_eq_div_pow,
    bv_toInt _ (by exact_mod_cast fits_div z _ h (by exact_mod_cast hd))]
  norm_cast

#assert_std_axioms Opd.shl_ok
#assert_std_axioms addRow_sat_iff
#assert_std_axioms mux_sat_iff
#assert_std_axioms negMask_eval
#assert_std_axioms bv_sar
#assert_std_axioms bv_msb

end Dsig.Infer.Words
