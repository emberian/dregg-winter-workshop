-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleOpening
import Dsig.Sheetpan.Successor
import Dsig.Sheetpan.WeightSound

/-!
# The last check of a child's query phase: each draw's fold against the final codeword

`BinPcsVerify.queryPhase` ends by comparing each draw's last fold with the final
codeword at the draw's position in the last tree. In a cycle key three things
make that comparison:

* the rows of `Dsig.Sheetpan.Successor.reads` give each read port the address
  `slot * 2 ^ 13 + ((raw >>> shift) mod 2 ^ 13)` (`Successor.address`);
* the key's pointer-link coprocessor makes the port's value the codeword table's
  entry at that address (`hlook`), as its Keccak coprocessor makes outputs
  permutations (`CyclePaths.Permuted`);
* the key's FFT-GKR coprocessor makes block `slot` of the table the final
  codeword (`hcode`).

`draw_final`: with those, the final codeword at the draw's place in the last
tree is the draw's last fold, which `route` copies to the port.
-/

namespace PanZk.Zkvm.CycleReads

open Dsig.Sheetpan Dsig.Sheetpan.Fibers Dsig.Sheetpan.FibersSound
open Dsig.Sheetpan.WeightSound (at')
open PanZk.Zkvm.CycleOpening (Slot segs draw_opens)

set_option autoImplicit false
set_option maxRecDepth 8000

theorem xor_disjoint (a p k : Nat) (hp : p < 2 ^ k) : (a * 2 ^ k) ^^^ p = a * 2 ^ k + p := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mul_two_pow, show a * 2 ^ k + p = 2 ^ k * a + p from by rw [Nat.mul_comm],
    Nat.testBit_two_pow_mul_add a hp i]
  by_cases hi : i < k
  · simp [hi, show ¬ k ≤ i by omega]
  · have hpi : p.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hpi, show k ≤ i by omega]

/-- The read port of a draw holds its last fold. -/
theorem port_value (t : Slot) (h : t.Holds) (slot : Nat) (hport : t.port = 8 * (128 * slot)) (q : Nat) (hq : q < t.draws) :
    at' t.reads ((128 * slot + q) * 8) = slotOf t.fib 8 q (foldAt 2) := by
  have last := (draw_opens t h q hq).2.2.2.2
  have g : ∀ j, j < 5 → t.reads ((128 * slot + q) * 8 + j) = t.fib ((q * 2 ^ 8 + foldAt 2) * 8 + j) := by
    intro j hj
    have i1 : (128 * slot + q) * 8 + j = t.port + q * 8 + j := by rw [hport]; omega
    have i2 : 8 * foldAt 2 + q * 2 ^ 11 + j = (q * 2 ^ 8 + foldAt 2) * 8 + j := by
      rw [show (2 : Nat) ^ 11 = 2048 from rfl, show (2 : Nat) ^ 8 = 256 from rfl]; omega
    rw [i1, last j hj, i2]
  have g0 : t.reads ((128 * slot + q) * 8) = t.fib ((q * 2 ^ 8 + foldAt 2) * 8) := g 0 (by decide)
  show at' t.reads ((128 * slot + q) * 8) = at' t.fib ((q * 2 ^ 8 + foldAt 2) * 8)
  unfold at'
  rw [g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]

/-- The port's address as a number: the slot's block and the draw's place in the last tree. -/
theorem address_nat (t : Slot) (h : t.Holds) (slot shared start rv : Nat) (hslot : slot < 4)
    (hw : (Successor.reads.piece [rv, slot, t.draws, 13, t.sched.steps - t.sched.k0, t.raw, shared, start]).WordsHold
      CycleWork.ops (segs [t.data, t.reads, t.root]))
    (hl : ∀ l ∈ (Successor.reads.piece [rv, slot, t.draws, 13, t.sched.steps - t.sched.k0, t.raw, shared, start]).links,
      l.Holds (segs [t.data, t.reads, t.root]))
    (q : Nat) (hq : q < t.draws) :
    t.place q 2 < 2 ^ 13 ∧ (t.reads ((128 * slot + q) * 8 + 5)).toNat = slot * 2 ^ 13 + t.place q 2 := by
  have hg := good_of t.sel h.known
  have hs : t.sched.steps ≤ 13 := hg.small
  have hk : t.sched.k0 ≤ t.sched.steps := by simp only [Sched.steps, Sched.start]; omega
  have shift : t.sched.steps - t.sched.k0 < 64 := by omega
  have addr := Successor.address (seg := segs [t.data, t.reads, t.root]) rv slot t.draws 13 (t.sched.steps - t.sched.k0)
    t.raw shared start CycleFibers.shifts.id (fun v => CycleFibers.shifts.srl _ v shift) hw hl q hq
  replace addr : UInt64.ofNat (slot * 2 ^ 13) ^^^ t.reads ((128 * slot + q) * 8 + 5) =
      UInt64.ofNat (2 ^ 13 - 1) &&& (t.data (t.raw + q) >>> UInt64.ofNat (t.sched.steps - t.sched.k0)) := addr
  generalize t.reads ((128 * slot + q) * 8 + 5) = a at addr ⊢
  generalize hy : t.data (t.raw + q) >>> UInt64.ofNat (t.sched.steps - t.sched.k0) = y at addr
  have ha : a = UInt64.ofNat (slot * 2 ^ 13) ^^^ (UInt64.ofNat (2 ^ 13 - 1) &&& y) := by
    have addr : UInt64.ofNat (slot * 2 ^ 13) ^^^ a = UInt64.ofNat (2 ^ 13 - 1) &&& y := addr
    rw [← addr, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  have m13 : (UInt64.ofNat (2 ^ 13 - 1)).toNat = 2 ^ 13 - 1 := rfl
  have pos : (UInt64.ofNat (2 ^ 13 - 1) &&& y).toNat = t.place q 2 := by
    rw [← hy, UInt64.toNat_and, UInt64.toNat_shiftRight, m13,
      UInt64.toNat_ofNat_of_lt' (show t.sched.steps - t.sched.k0 < 2 ^ 64 by omega), Nat.mod_eq_of_lt shift,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    simp only [Slot.place, index]
    have e3 : t.sched.start 3 = t.sched.steps := rfl
    have ed : t.sched.dom - t.sched.k0 = (t.sched.steps - t.sched.k0) + 13 := by simp only [Sched.dom]; omega
    rw [e3, ed, Nat.pow_add, Nat.mod_mul_right_div_self]
  have hplace : t.place q 2 < 2 ^ 13 := by
    rw [← pos, UInt64.toNat_and, m13]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
  refine ⟨hplace, ?_⟩
  have hs13 : (UInt64.ofNat (slot * 2 ^ 13)).toNat = slot * 2 ^ 13 :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (m := 32768) (by rw [show (2 : Nat) ^ 13 = 8192 from rfl]; omega) (by decide))
  rw [ha, UInt64.toNat_xor, hs13, pos, xor_disjoint _ _ _ hplace]

/-- **The final codeword at a draw.** `slot` is the slot's number among the
    children, `shared` whether the coefficients are shared, `start` their
    word. `Code` is the codeword table by address, `fcw` the final codeword. -/
theorem draw_final (t : Slot) (h : t.Holds) (slot shared start rv : Nat) (hslot : slot < 4)
    (hport : t.port = 8 * (128 * slot))
    (hw : (Successor.reads.piece [rv, slot, t.draws, 13, t.sched.steps - t.sched.k0, t.raw, shared, start]).WordsHold
      CycleWork.ops (segs [t.data, t.reads, t.root]))
    (hl : ∀ l ∈ (Successor.reads.piece [rv, slot, t.draws, 13, t.sched.steps - t.sched.k0, t.raw, shared, start]).links,
      l.Holds (segs [t.data, t.reads, t.root]))
    (Code : Nat → E)
    (hlook : ∀ i, i < t.draws → at' t.reads ((128 * slot + i) * 8) = Code (t.reads ((128 * slot + i) * 8 + 5)).toNat)
    (fcw : Nat → E) (hcode : ∀ a, a < 2 ^ 13 → Code (slot * 2 ^ 13 + a) = fcw a)
    (q : Nat) (hq : q < t.draws) :
    fcw (t.place q 2) = slotOf t.fib 8 q (foldAt 2) := by
  obtain ⟨hplace, an⟩ := address_nat t h slot shared start rv hslot hw hl q hq
  rw [← hcode _ hplace, ← an, ← hlook q hq, port_value t h slot hport q hq]

#assert_std_axioms port_value address_nat draw_final

end PanZk.Zkvm.CycleReads
