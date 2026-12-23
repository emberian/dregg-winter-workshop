-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.GF2_64
import Dsig.Compiler.SlabDsl
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabGf64` — products of `GF(2^64)` in a word circuit

`mulW a b` is the product of two words in `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`
(`GF2_64`), by Horner's rule over the bits of `a`: one AND row and one word a bit. A bit spread over a
word and a multiplication by `X` are both linear in the words they read, so neither costs a row.
-/

namespace Dsig.Compiler.SlabGf64

open Dsig.BinField Dsig.BinField.GF64
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-- Every bit of the result is bit `n` of the word. -/
def spreadOp (n : Nat) : SlabShiftOp :=
  .rsm ⟨(n + 1) % 64, Nat.mod_lt _ (by decide)⟩ 63 ⟨6, 0, 63⟩

theorem spreadOp_bit (n : Nat) (hn : n < 64) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    ((spreadOp n).eval x).getLsbD i = x.getLsbD n := by
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi]
  have hm : (⟨6, 0, 63⟩ : MaskCode).bit i = true := by
    have h : (i + 64 - 0) % 2 ^ 6 < 2 ^ 6 := Nat.mod_lt _ (by decide)
    exact decide_eq_true (Nat.le_of_lt_succ h)
  simp only [spreadOp, SlabShiftOp.src, hm, ite_true, Option.elim]
  congr 1
  show (min (i + 63) 63 + (n + 1) % 64) % 64 = n
  omega

/-- Bits `0 1` and bits `3 4` of a word whose other bits are zero, each a copy of the top bit. -/
def topPair (start : Fin 64) : SlabShiftOp := .rsm 0 63 ⟨6, start, 1⟩

/-- `X r`: shifted up, and `X^64 = X^4 + X^3 + X + 1` where the top bit falls off. -/
def mulXLin (r : Nat) : SlabLin :=
  ((SlabLin.shift r (.sll 1)).xor (SlabLin.shift r (topPair 0))).xor (SlabLin.shift r (topPair 3))

theorem topPair_bit (x : BitVec 64) (start : Fin 64) (i : Nat) (hi : i < 64) :
    ((topPair start).eval x).getLsbD i = (decide ((i + 64 - start.val) % 64 ≤ 1) && x.getLsbD 63) := by
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi]
  show ((if MaskCode.bit ⟨6, start, 1⟩ i then some ((min (i + 63) 63 + 0) % 64) else none) : Option Nat).elim false _ = _
  rw [show min (i + 63) 63 = 63 by omega]
  show ((if decide ((i + 64 - start.val) % 64 ≤ 1) = true then some 63 else none) : Option Nat).elim false _ = _
  by_cases h : (i + 64 - start.val) % 64 ≤ 1 <;> simp [h]

theorem reduce_bit (i : Nat) (hi : i < 64) :
    (0x1b : Nat).testBit i = (decide ((i + 64 - 0) % 64 ≤ 1) ^^ decide ((i + 64 - 3) % 64 ≤ 1)) := by
  revert i; decide

theorem mulXLin_toNat (w : Nat → BitVec 64) (r : Nat) :
    ((mulXLin r).eval w).toNat = mulX (w r).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · show ((mulXLin r).eval w).getLsbD i = _
    rw [mulXLin, eval_xor, eval_xor, eval_shift, eval_shift, eval_shift, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      topPair_bit _ _ _ hi, topPair_bit _ _ _ hi, eval_sll _ _ (by decide), BitVec.getLsbD_shiftLeft,
      mulX, Nat.testBit_xor, shl64, mask64, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and, Bool.and_true, Bool.xor_assoc]
    congr 1
    · show (!decide (i < 1) && (w r).toNat.testBit (i - 1)) = _
      by_cases h : 1 ≤ i <;> simp [h, show (i < 1) = ¬ (1 ≤ i) by simp]
    · show _ = Nat.testBit (if (w r).getLsbD 63 = true then 0x1b else 0) i
      have hb := reduce_bit i hi
      cases (w r).getLsbD 63
      · simp
      · simp only [Bool.and_true, ite_true, hb]; rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mulX_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## The product -/

/-- `r' = X r + (bit n of a) b`. -/
def stepRow (a b n r r' : Nat) : SlabAndRow :=
  ⟨SlabLin.shift a (spreadOp n), SlabLin.word b, (SlabLin.word r').xor (mulXLin r)⟩

theorem spread_and (a b : BitVec 64) (n : Nat) (hn : n < 64) :
    ((spreadOp n).eval a &&& b).toNat = if a.toNat.testBit n then b.toNat else 0 := by
  have h : (spreadOp n).eval a &&& b = if a.getLsbD n then b else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, spreadOp_bit n hn a i hi]
    cases a.getLsbD n <;> simp
  rw [h]
  show _ = if a.getLsbD n = true then b.toNat else 0
  cases a.getLsbD n <;> rfl

theorem stepRow_sound {w : Nat → BitVec 64} {a b n r r' : Nat} (hn : n < 64) (h : (stepRow a b n r r').Sat w) :
    (w r').toNat = mulX (w r).toNat ^^^ (if (w a).toNat.testBit n then (w b).toNat else 0) := by
  have h' : ((spreadOp n).eval (w a) &&& w b) ^^^ (w r' ^^^ (mulXLin r).eval w) = 0#64 := by
    have := h
    simpa only [SlabAndRow.Sat, stepRow, eval_shift, eval_word, eval_xor] using this
  have e : w r' = (mulXLin r).eval w ^^^ ((spreadOp n).eval (w a) &&& w b) := by
    have := BitVec.xor_eq_zero_iff.1 h'
    rw [this, BitVec.xor_comm (w r'), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [e, BitVec.toNat_xor, mulXLin_toNat, spread_and _ _ _ hn]

/-- The bits `n - 1 .. 0` of `a`, from the accumulator `r`. -/
def mulGoW (a b : WWord) : Nat → WWord → SlabM WWord
  | 0, r => pure r
  | n + 1, r => do
    let r' ← allocPrivWord
    emitRow (stepRow a.idx b.idx n r.idx r'.idx)
    mulGoW a b n r'

theorem mulGoW_pubIoRev (a b : WWord) : ∀ (n : Nat) (r : WWord) (s : SlabSt),
    ((mulGoW a b n r).run s).2.pubIoRev = s.pubIoRev
  | 0, _, _ => rfl
  | n + 1, r, s => by
    simp only [mulGoW, SlabM.run_bind]
    rw [mulGoW_pubIoRev a b n]; rfl

theorem mulGoW_sound (w : Nat → BitVec 64) (a b : WWord) : ∀ (n : Nat), n ≤ 64 → ∀ r : WWord,
    SlabSound w (mulGoW a b n r) fun p => (p.val w).toNat = hmul (b.val w).toNat n (a.val w).toNat (r.val w).toNat
  | 0, _, r => SlabSound.pure w r rfl
  | n + 1, hn, r => by
    unfold mulGoW
    apply (allocPrivWord_sound w).step; intro r' _
    apply (emitRow_sound w _).step; intro _ hrow
    refine (mulGoW_sound w a b n (by omega) r').weaken fun p hp => ?_
    rw [hp, hmul]
    exact congrArg _ (stepRow_sound (by omega) hrow)

/-- The product of `a` and `b` in `GF(2^64)`: 64 words and rows. -/
def mulW (a b : WWord) : SlabM WWord := do
  let r ← allocPrivWord
  emitRow ⟨SlabLin.shift a.idx (spreadOp 63), b.lin, r.lin⟩
  mulGoW a b 63 r

@[simp] theorem mulW_pubIoRev (a b : WWord) (s : SlabSt) : ((mulW a b).run s).2.pubIoRev = s.pubIoRev := by
  simp only [mulW, SlabM.run_bind]
  rw [mulGoW_pubIoRev]; rfl

theorem mulW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (mulW a b) fun p =>
      GF2_64.ofNat (p.val w).toNat =
        Dsig.Piop.CommRingOps.mul (GF2_64.ofNat (a.val w).toNat) (GF2_64.ofNat (b.val w).toNat) := by
  unfold mulW
  apply (allocPrivWord_sound w).step; intro r _
  apply (emitRow_sound w _).step; intro _ hrow
  refine (mulGoW_sound w a b 63 (by decide) r).weaken fun p hp => ?_
  have hr : (r.val w).toNat = mulX 0 ^^^ (if (a.val w).toNat.testBit 63 then (b.val w).toNat else 0) := by
    have h' : (spreadOp 63).eval (w a.idx) &&& w b.idx = w r.idx := by
      have := hrow
      simp only [SlabAndRow.Sat, eval_shift, WWord.eval_lin] at this
      exact BitVec.xor_eq_zero_iff.1 this
    show (w r.idx).toNat = _
    rw [← h', spread_and _ _ _ (by decide), show mulX 0 = 0 by decide, Nat.zero_xor]; rfl
  have hg : (p.val w).toNat = gmul (a.val w).toNat (b.val w).toNat := by rw [hp, hr]; rfl
  apply GF2_64.ext
  show (p.val w).toNat % 2 ^ 64 = rmul ((a.val w).toNat % 2 ^ 64) ((b.val w).toNat % 2 ^ 64)
  rw [Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), hg,
    rmul_eq_gmul (BitVec.isLt _) (BitVec.isLt _)]

#assert_std_axioms Dsig.Compiler.SlabGf64.mulW_sound

end Dsig.Compiler.SlabGf64
