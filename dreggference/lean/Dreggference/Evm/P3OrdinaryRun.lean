-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3WideTimes
import Dreggference.Evm.P3NativeOrdinary
import Dreggference.Evm.P3OrdinaryTape

/-!
# The ordinary interpreter, instruction by instruction

`P3NativeOrdinary.progLayout` runs the tape of `P3OrdinaryTape.encode`. This file proves what
one tape instruction does. An instruction is four tape bytes, two big-endian 16-bit register
numbers; `decode_hi` and `decode_lo` show that `operand` recovers each number (below `2^15`)
times 32 from the word `MLOAD` reads at the instruction. `step_xor` and `step_mul` state, for
each of the sixteen slots of the unrolled run body, that `step kind i` writes the `XOR` or the
`P3Wide.times` product of the two registers the instruction names into register
`dst + 32 i`, changing no other memory than that register and, for a product, the 96 bytes of
scratch `times` uses.
-/

namespace Dreggference.Evm.P3OrdinaryRun
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3WideTimes
open Dreggference.Evm.P3WideField (productNat)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-! ## Words in memory -/

/-- The word `MLOAD` reads at `a`. -/
def val (F : Nat → UInt8) (a : Nat) : Nat := Bytes.toNat (rd F a 32)

theorem rd_length (F : Nat → UInt8) (a n : Nat) : (rd F a n).length = n := by simp [rd]

theorem val_lt (F : Nat → UInt8) (a : Nat) : val F a < 2 ^ 256 := by
  have := Bytes.toNat_lt (rd F a 32)
  rwa [rd_length] at this

theorem val_upd_same (F : Nat → UInt8) (a : Nat) {v : Nat} (hv : v < 2 ^ 256) :
    val (upd F a (word v)) a = v := by
  rw [val, rd_upd_word, toNat_word hv]

theorem val_upd_apart (F : Nat → UInt8) {a b : Nat} (bs : List UInt8) (hb : bs.length = 32)
    (h : b + 32 ≤ a ∨ a + 32 ≤ b) : val (upd F a bs) b = val F b := by
  rw [val, val, rd_upd_apart _ _ _ _ _ (by rw [hb]; exact h)]

/-- The address `add` computes from a word `v` and a constant `k`. -/
def addr (v k : Nat) : Nat := if k = 0 then v else (v + k) % 2 ^ 256

theorem addr_eq {v : Nat} (hv : v < 2 ^ 256) (k : Nat) : addr v k = (v + k) % 2 ^ 256 := by
  unfold addr; split
  · subst k; rw [Nat.add_zero, Nat.mod_eq_of_lt hv]
  · rfl

/-! ## Decoding an instruction -/

/-- A 16-bit number as two big-endian bytes, as `P3OrdinaryTape.pushU16BE` writes it. -/
def u16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v % 256)]

theorem rd_split (F : Nat → UInt8) (a m n : Nat) : rd F a (m + n) = rd F a m ++ rd F (a + m) n := by
  simp only [rd, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, Nat.add_assoc]

theorem go_append (acc : Nat) (xs ys : Bytes) :
    Bytes.toNat.go acc (xs ++ ys) = Bytes.toNat.go (Bytes.toNat.go acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih _

theorem toNat_append (xs ys : Bytes) :
    Bytes.toNat (xs ++ ys) = Bytes.toNat xs * 256 ^ ys.length + Bytes.toNat ys := by
  show Bytes.toNat.go 0 (xs ++ ys) = _
  rw [go_append, toNat_go]; rfl

theorem toNat_u16u16 {A B : Nat} (hA : A < 2 ^ 16) (hB : B < 2 ^ 16) :
    Bytes.toNat (u16 A ++ u16 B) = A * 2 ^ 16 + B := by
  simp only [u16, List.cons_append, List.nil_append, toNat_cons', List.length_cons, List.length_nil,
    UInt8.toNat_ofNat']
  simp [Bytes.toNat, Bytes.toNat.go]
  omega

theorem testBit_mask (j : Nat) : Nat.testBit 0xfffe0 j = decide (5 ≤ j ∧ j < 20) := by
  by_cases h : j < 20
  · have key : ∀ k : Fin 20, Nat.testBit 0xfffe0 k.val = decide (5 ≤ k.val ∧ k.val < 20) := by decide
    exact key ⟨j, h⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0xfffe0 : Nat) < 2 ^ 20)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp; omega

theorem and_mask (x : Nat) : x &&& 0xfffe0 = (x >>> 5) % 2 ^ 15 * 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_mask, show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mul_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : 5 ≤ j
  · rw [show 5 + (j - 5) = j by omega]
    by_cases h2 : j < 20
    · simp [h1, h2, show j - 5 < 15 by omega]
    · simp [h1, h2, show ¬ j - 5 < 15 by omega]
  · simp [h1]

/-- The word `MLOAD` reads at an instruction, from its four bytes. -/
theorem val_instr {F : Nat → UInt8} {p A B : Nat} (h : rd F p 4 = u16 A ++ u16 B) (hA : A < 2 ^ 16)
    (hB : B < 2 ^ 16) : ∃ r, r < 2 ^ 224 ∧ val F p = (A * 2 ^ 16 + B) * 2 ^ 224 + r := by
  refine ⟨Bytes.toNat (rd F (p + 4) 28), ?_, ?_⟩
  · have := Bytes.toNat_lt (rd F (p + 4) 28); rwa [rd_length] at this
  · rw [val, show (32 : Nat) = 4 + 28 from rfl, rd_split, toNat_append, h, toNat_u16u16 hA hB,
      rd_length]

theorem shift_top {T r : Nat} (hr : r < 2 ^ 224) (k : Nat) :
    (T * 2 ^ 224 + r) >>> (224 + k) = T >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm T, Nat.mul_add_div (Nat.two_pow_pos 224), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- `operand i 235` reads the first register number. -/
theorem decode_hi {F : Nat → UInt8} {p A B : Nat} (h : rd F p 4 = u16 A ++ u16 B) (hA : A < 2 ^ 16)
    (hB : B < 2 ^ 16) : (val F p >>> 235) &&& 0xfffe0 = A % 2 ^ 15 * 32 := by
  obtain ⟨r, hr, e⟩ := val_instr h hA hB
  rw [and_mask, e, ← Nat.shiftRight_add, show 235 + 5 = 224 + 16 from rfl, shift_top hr,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm A, Nat.mul_add_div (Nat.two_pow_pos 16),
    Nat.div_eq_of_lt hB, Nat.add_zero]

/-- `operand i 219` reads the second. -/
theorem decode_lo {F : Nat → UInt8} {p A B : Nat} (h : rd F p 4 = u16 A ++ u16 B) (hA : A < 2 ^ 16)
    (hB : B < 2 ^ 16) : (val F p >>> 219) &&& 0xfffe0 = B % 2 ^ 15 * 32 := by
  obtain ⟨r, hr, e⟩ := val_instr h hA hB
  rw [and_mask, e, ← Nat.shiftRight_add, show 219 + 5 = 224 + 0 from rfl, shift_top hr,
    Nat.shiftRight_zero, show A * 2 ^ 16 + B = B + (2 * A) * 2 ^ 15 by
      rw [show (2 : Nat) ^ 16 = 2 * 2 ^ 15 from rfl]; rw [Nat.mul_assoc, Nat.mul_comm A]; omega,
    Nat.add_mul_mod_self_right]

/-! ## One step -/

/-- The register address `operand i off` computes from memory `F`. -/
def opnd (F : Nat → UInt8) (i off : Nat) : Nat :=
  (val F (addr (val F 0x400) (4 * i)) >>> off) &&& 0xfffe0

/-- The two operand loads of slot `i`. -/
def ldA (i : Nat) : EvmStmt := EvmDsl.eMload (P3NativeOrdinary.operand i 235)
def ldB (i : Nat) : EvmStmt := EvmDsl.eMload (P3NativeOrdinary.operand i 219)

/-- The statement after the value in `mstore`. -/
def tailOf : EvmStmt → EvmStmt
  | .seq _ t => t
  | s => s

theorem step_mul_eq (i : Nat) :
    P3NativeOrdinary.step true i = .seq (P3Wide.times (ldA i) (ldB i)) (tailOf (P3NativeOrdinary.step true i)) :=
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem step_xor_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (P3NativeOrdinary.step false i) (F, st) =
      some (upd F (addr (val F 0x420) (32 * i)) (word (val F (opnd F i 235) ^^^ val F (opnd F i 219))), st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ldA_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (ldA i) (F, st) = some (F, val F (opnd F i 235) :: st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ldB_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (ldB i) (F, st) = some (F, val F (opnd F i 219) :: st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tail_run (cd : Bytes) (F : Nat → UInt8) (v : Nat) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (tailOf (P3NativeOrdinary.step true i)) (F, v :: st) =
      some (upd F (addr (val F 0x420) (32 * i)) (word v), st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

/-- Register `r`'s address, `P3NativeOrdinary.reg r`. -/
def regAt (r : Nat) : Nat := (P3OrdinaryTape.regBase + r) * 32

theorem regAt_eq (r : Nat) : P3NativeOrdinary.reg r = regAt r := by
  simp only [P3NativeOrdinary.reg, P3NativeOrdinary.regs, regAt, P3OrdinaryTape.regBase]; omega

/-- Slot `i` of an instruction run: the instruction at `P + 4 i` names registers `a` and `b`. -/
structure Slot (F : Nat → UInt8) (i a b : Nat) : Prop where
  bound : val F 0x400 + 4 * i < 2 ^ 256
  code : rd F (val F 0x400 + 4 * i) 4 =
    u16 (P3OrdinaryTape.regBase + a) ++ u16 (P3OrdinaryTape.regBase + b)
  ha : P3OrdinaryTape.regBase + a < 2 ^ 15
  hb : P3OrdinaryTape.regBase + b < 2 ^ 15

theorem Slot.opnd_a {F : Nat → UInt8} {i a b : Nat} (h : Slot F i a b) : opnd F i 235 = regAt a := by
  unfold opnd
  rw [addr_eq (val_lt F _), Nat.mod_eq_of_lt h.bound,
    decode_hi h.code (Nat.lt_trans h.ha (by decide)) (Nat.lt_trans h.hb (by decide)),
    Nat.mod_eq_of_lt h.ha]
  rfl

theorem Slot.opnd_b {F : Nat → UInt8} {i a b : Nat} (h : Slot F i a b) : opnd F i 219 = regAt b := by
  unfold opnd
  rw [addr_eq (val_lt F _), Nat.mod_eq_of_lt h.bound,
    decode_lo h.code (Nat.lt_trans h.ha (by decide)) (Nat.lt_trans h.hb (by decide)),
    Nat.mod_eq_of_lt h.hb]
  rfl

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **An XOR slot**: register `dst + 32 i` receives the `XOR` of the two named registers. -/
theorem step_xor (hR : HaltOk R) {i : Nat} (hi : i < 16) {F : Nat → UInt8} {a b : Nat}
    (h : Slot F i a b) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st)
      (Line w (upd F (addr (val F 0x420) (32 * i)) (word (val F (regAt a) ^^^ val F (regAt b)))) st) R
      (P3NativeOrdinary.step false i) := by
  have e := step_xor_run ctx.calldata F st i hi
  rw [h.opnd_a, h.opnd_b] at e
  exact prun_sound hR _ e

theorem val_scratch (F : Nat → UInt8) (x y : Nat) {a : Nat} (ha : 96 ≤ a) :
    val (scratch F x y) a = val F a := by
  unfold val rd
  congr 1
  apply List.map_congr_left
  intro k _
  exact scratch_frame F x y _ (by omega)

/-- **A product slot**: register `dst + 32 i` receives the `P3Wide.times` product of the two
named registers; `times` also writes its 96 scratch bytes. -/
theorem step_mul (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {i : Nat} (hi : i < 16) {F : Nat → UInt8} {a b : Nat} (h : Slot F i a b) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st)
      (Line w (upd (scratch F (val F (regAt a)) (val F (regAt b))) (addr (val F 0x420) (32 * i))
        (word (productNat (val F (regAt a)) (val F (regAt b))))) st) R
      (P3NativeOrdinary.step true i) := by
  rw [step_mul_eq]
  have ea := ldA_run ctx.calldata F st i hi
  have eb := ldB_run ctx.calldata F (val F (regAt a) :: st) i hi
  rw [h.opnd_a] at ea
  rw [h.opnd_b] at eb
  have et := tail_run ctx.calldata (scratch F (val F (regAt a)) (val F (regAt b)))
    (productNat (val F (regAt a)) (val F (regAt b))) st i hi
  rw [val_scratch _ _ _ (by decide)] at et
  exact hoare_seq (times_words hR hfn hrank (val_lt _ _) (val_lt _ _) (prun_sound hR _ ea)
    (prun_sound hR _ eb)) (prun_sound hR _ et)

#assert_std_axioms decode_hi decode_lo step_xor step_mul

end Dreggference.Evm.P3OrdinaryRun
