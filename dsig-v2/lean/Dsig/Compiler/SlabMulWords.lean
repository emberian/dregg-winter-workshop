-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabDsl

/-!
# Multiplication rows written as word rows

The verifier of a hiding slab proof that runs as a program (`dsig_slab::slab_circuit::machine`) reads AND rows and public wiring, and no
multiplication rows. `expand` takes a circuit whose multiplication rows have the high word zero and writes each of them as a schoolbook
product: for each bit of the second factor a mask, the first factor shifted under that mask, and a sum that does not overflow.

`expand_sound`: a trace of the result is a trace of the circuit it was made of, on the same words. So whatever is proved of the circuit
holds of both.

The words that a row adds, in their order: the two factors, a zero, and for each bit the mask, the shifted factor and the sum so far.
-/

namespace Dsig.Compiler.SlabMulWords

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-- `x` shifted down by `i < 64`. -/
def down (x : WWord) (i : Nat) : SlabLin := x.shift (.srl (UInt8.ofNat i))
/-- `x` shifted up by `i < 64`. -/
def up (x : WWord) (i : Nat) : SlabLin := x.shift (.sll (UInt8.ofNat i))

/-- One bit of `y`: `acc + (if bit i of y then x * 2 ^ i else 0)`, where neither the shift nor the sum loses a bit. -/
def stepM (x y acc : WWord) (i : Nat) : SlabM WWord := do
  let m ← allocPrivWord
  assertBoolW m
  emitRow ⟨SlabLin.const 1#64, m.lin.xor (down y i), SlabLin.zero⟩
  emitRow ⟨m.lin, if i = 0 then SlabLin.zero else down x (64 - i), SlabLin.zero⟩
  let term ← allocPrivWord
  emitRow ⟨m.lin, up x i, term.lin⟩
  addNoOverflowW acc term

/-- The sum over the bits below `n`. -/
def loopM (x y zero : WWord) : Nat → SlabM WWord
  | 0 => pure zero
  | n + 1 => do
    let acc ← loopM x y zero n
    stepM x y acc n

/-- A multiplication row whose high word is zero, as AND rows. -/
def rowM (r : SlabMul64Row) : SlabM Unit := do
  let x ← allocPrivWord
  emitRow (SlabAndRow.eqLin x.lin r.lhs)
  let y ← allocPrivWord
  emitRow (SlabAndRow.eqLin y.lin r.rhs)
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let q ← loopM x y zero 64
  emitRow (SlabAndRow.eqLin q.lin r.lo)

def rowsM : List SlabMul64Row → SlabM Unit
  | [] => pure ()
  | r :: rs => do
    rowM r
    rowsM rs

private theorem small {i : Nat} (hi : i < 64) : (UInt8.ofNat i).toNat = i := by
  simp only [UInt8.toNat_ofNat']; omega

theorem eval_down (w : Nat → BitVec 64) (x : WWord) {i : Nat} (hi : i < 64) : (down x i).eval w = x.val w >>> i := by
  simp only [down, WWord.eval_shift, SlabShiftOp.eval, small hi, ite_eq_right (Nat.not_le.2 hi)]

theorem eval_up (w : Nat → BitVec 64) (x : WWord) {i : Nat} (hi : i < 64) : (up x i).eval w = x.val w <<< i := by
  simp only [up, WWord.eval_shift, SlabShiftOp.eval, small hi, ite_eq_right (Nat.not_le.2 hi)]

private theorem bit_of {m v : BitVec 64} (h : 1#64 &&& (m ^^^ v) = 0#64) : m.getLsbD 0 = v.getLsbD 0 := by
  have e := congrArg (fun x => x.getLsbD 0) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, show (1#64).getLsbD 0 = true from rfl, Bool.true_and] at e
  cases a : m.getLsbD 0 <;> cases b : v.getLsbD 0 <;> simp_all

private theorem low (v : BitVec 64) : v.toNat % 2 = (v.getLsbD 0).toNat := by
  rw [BitVec.getLsbD, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one v.toNat with h | h <;> simp [h]

private theorem split_low (y n : Nat) : y % 2 ^ (n + 1) = y % 2 ^ n + y / 2 ^ n % 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ n)]

private theorem shift_up {x : BitVec 64} {i : Nat} (hi : i < 64) (fits : i = 0 ∨ x >>> (64 - i) = 0#64) :
    (x <<< i).toNat = x.toNat * 2 ^ i := by
  have lt : x.toNat * 2 ^ i < 2 ^ 64 := by
    rcases fits with rfl | h
    · simpa using x.isLt
    · have e := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64 : BitVec 64).toNat = 0 from rfl] at e
      have hx : x.toNat < 2 ^ (64 - i) := by
        rcases Nat.lt_or_ge x.toNat (2 ^ (64 - i)) with h | h
        · exact h
        · have := Nat.div_pos h (Nat.two_pow_pos _)
          omega
      have := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos i)
      rwa [← Nat.pow_add, show 64 - i + i = 64 by omega] at this
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt]

theorem stepM_sound (w : Nat → BitVec 64) (x y acc : WWord) {i : Nat} (hi : i < 64)
    (h : (acc.val w).toNat = (x.val w).toNat * ((y.val w).toNat % 2 ^ i)) :
    SlabSound w (stepM x y acc i) (fun q => (q.val w).toNat = (x.val w).toNat * ((y.val w).toNat % 2 ^ (i + 1))) := by
  unfold stepM
  apply (allocPrivWord_sound w).step; intro m _
  apply (assertBoolW_sound w m).step; intro _ bool
  apply (emitRow_sound w _).step; intro _ bit
  apply (emitRow_sound w _).step; intro _ fits
  apply (allocPrivWord_sound w).step; intro term _
  apply (emitRow_sound w _).step; intro _ ht
  refine (addNoOverflowW_sound w acc term).weaken fun q hq => ?_
  rw [andZero_sat_iff, eval_const, eval_xor, WWord.eval_lin, eval_down w y hi] at bit
  rw [andZero_sat_iff, WWord.eval_lin] at fits
  have term_eq : term.val w = m.val w &&& x.val w <<< i := by
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_up w x hi] at ht
    exact (BitVec.xor_eq_zero_iff.1 ht).symm
  have yi : (y.val w >>> i).toNat = (y.val w).toNat / 2 ^ i := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have b := low (y.val w >>> i)
  rw [← bit_of bit, yi] at b
  rw [split_low, Nat.mul_add, ← h, ← hq, b, term_eq]
  rcases bool with z | o
  · simp [z]
  · rw [o, BitVec.allOnes_and]
    have f : i = 0 ∨ x.val w >>> (64 - i) = 0#64 := by
      by_cases e : i = 0
      · exact .inl e
      · rw [ite_eq_right e, eval_down w x (by omega)] at fits
        rw [o, BitVec.allOnes_and] at fits
        exact .inr fits
    rw [shift_up hi f, show ((BitVec.allOnes 64).getLsbD 0).toNat = 1 from rfl, Nat.one_mul]

theorem loopM_sound (w : Nat → BitVec 64) (x y zero : WWord) (hz : zero.val w = 0#64) : ∀ n, n ≤ 64 →
    SlabSound w (loopM x y zero n) (fun q => (q.val w).toNat = (x.val w).toNat * ((y.val w).toNat % 2 ^ n))
  | 0, _ => SlabSound.pure w _ (by simp [hz, Nat.mod_one])
  | n + 1, h => by
    unfold loopM
    apply (loopM_sound w x y zero hz n (by omega)).step; intro acc ha
    exact stepM_sound w x y acc (by omega) ha

theorem rowM_sound (w : Nat → BitVec 64) (r : SlabMul64Row) (hi : r.hi = SlabLin.zero) : SlabSound w (rowM r) (fun _ => r.Sat w) := by
  unfold rowM
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ hx
  apply (allocPrivWord_sound w).step; intro y _
  apply (emitRow_sound w _).step; intro _ hy
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w zero 0#64).step; intro _ hz
  apply (loopM_sound w x y zero hz 64 (Nat.le_refl _)).step; intro q hq
  refine (emitRow_sound w _).weaken fun _ hl => ?_
  rw [eqLin_sat_iff, WWord.eval_lin] at hx hy hl
  rw [Nat.mod_eq_of_lt (y.val w).isLt, hx, hy, hl] at hq
  simp only [SlabMul64Row.Sat, hi, eval_zero]
  simpa using hq.symm

theorem rowsM_sound (w : Nat → BitVec 64) : ∀ rs : List SlabMul64Row, (∀ r ∈ rs, r.hi = SlabLin.zero) →
    SlabSound w (rowsM rs) (fun _ => ∀ r ∈ rs, r.Sat w)
  | [], _ => SlabSound.pure w _ (by simp)
  | r :: rs, h => by
    unfold rowsM
    apply (rowM_sound w r (h r List.mem_cons_self)).step; intro _ hr
    refine (rowsM_sound w rs fun x m => h x (List.mem_cons_of_mem _ m)).weaken fun _ hs => ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hr
    · exact hs x hx

/-- What the rows of `c` become, built after the words of `c`. -/
def after (c : SlabCircuit) : SlabSt := ((rowsM c.mulRows).run { nextWord := c.numWords }).2

/-- `c` with its multiplication rows written as AND rows. `none` when one of them has a high word. -/
def expand (c : SlabCircuit) : Option SlabCircuit :=
  if c.mulRows.all (fun r => r.hi == SlabLin.zero) then
    some { c with numWords := (after c).nextWord, andRows := c.andRows ++ (after c).rowsRev.reverse, mulRows := (after c).mulRowsRev.reverse }
  else none

/-- **A trace of the expanded circuit is one of the circuit.** -/
theorem expand_sound {c d : SlabCircuit} (h : expand c = some d) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (sat : d.Sat pubIo w) :
    c.Sat pubIo w := by
  unfold expand at h
  split at h
  · next hi =>
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨len, pub, rows, muls, reads⟩ := sat
    simp only [SlabCircuit.allAndRows, List.mem_append] at rows
    have zero : ∀ r ∈ c.mulRows, r.hi = SlabLin.zero := fun r m => by simpa using List.all_eq_true.1 hi r m
    have all : (after c).RowsSat w := ⟨fun r m => rows r (.inr (.inr (List.mem_reverse.2 m))), fun r m => muls r (List.mem_reverse.2 m)⟩
    refine ⟨len, pub, fun r m => rows r ?_, (rowsM_sound w c.mulRows zero).hold _ all, reads⟩
    simp only [SlabCircuit.allAndRows, List.mem_append] at m
    exact m.imp id .inl
  · exact absurd h (by simp)

#assert_std_axioms stepM_sound loopM_sound rowsM_sound expand_sound

end Dsig.Compiler.SlabMulWords
