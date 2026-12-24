-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSem
import PanZk.Zkvm.TransparentOpeningLeaf0
import Dsig.Tactics.StdAxioms

/-! # Reading a register

`tri_readReg`: the three values that `readReg` returns are the three words of the heap from the first word of the
register's cell, when the reader is enabled and the cell is even. The second cell is named with `xor`, which on an even
cell is addition. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_xorI)
open PanZk.Zkvm.TransparentOpeningLeaf0 (tri_consReadI)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)

set_option autoImplicit false

/-- On an even number, `xor` with `1` is addition. -/
theorem ofNat_xor_one (p : Nat) (h2 : 2 ∣ p) : BitVec.ofNat 64 p ^^^ 1#64 = BitVec.ofNat 64 (p + 1) := by
  have hd : (p ^^^ 1) / 2 ^ 1 = p / 2 ^ 1 ^^^ 1 / 2 ^ 1 := Nat.xor_div_two_pow
  have hm : (p ^^^ 1) % 2 ^ 1 = p % 2 ^ 1 ^^^ 1 % 2 ^ 1 := Nat.xor_mod_two_pow
  rw [show 1 / 2 ^ 1 = 0 from rfl, Nat.xor_zero] at hd
  rw [show p % 2 ^ 1 = 0 by omega, Nat.zero_xor] at hm
  rw [show p + 1 = p ^^^ 1 by omega, BitVec.ofNat_xor]

theorem heap_word (heap : Heap) (c : Nat) :
    (heap (BitVec.ofNat 64 c)).1 = word heap (2 * c) ∧ (heap (BitVec.ofNat 64 c)).2 = word heap (2 * c + 1) := by
  unfold word heapStream
  rw [show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega, show 2 * c % 2 = 0 by omega,
    show (2 * c + 1) % 2 = 1 by omega, BitVec.zero_add]
  exact ⟨rfl, rfl⟩

/-- **A register read**: three values, which are the heap's words from word `2 t`, `t` the register's cell. -/
theorem tri_readReg (E : Env) (I : List Nat) (en p : Nat) (hen : en ∈ I) (hp : p ∈ I) :
    Tri E (fun n _ => Ids I n) (readReg en p) (fun ws n _ => Ids (ws ++ I) n ∧ (ws.length = 3 ∧
      ((E.w en).getLsbD 0 = true → ∀ t, E.w p = BitVec.ofNat 64 t → 2 ∣ t → t < 2 ^ 60 →
        ∀ j < 3, E.w (ws.getD j 0) = word E.heap (2 * t + j)))) := by
  unfold readReg
  refine tri_thenK E (tri_constI E I 1#64) fun c1 => ?_
  refine tri_thenK E (tri_consReadI E _ en p (by simp [hen]) (by simp [hp])) fun r0 => ?_
  rcases r0 with ⟨w0, w1⟩
  dsimp only
  refine tri_thenK E (tri_xorI E _ p c1 (by simp [hp]) (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_consReadI E _ en p1 (by simp [hen]) (by simp)) fun r1 => ?_
  rcases r1 with ⟨w2, w3⟩
  dsimp only
  refine tri_ret E _ fun n _ hI => ?_
  intro h1 hp1 h0 hc1
  refine ⟨ids_mono hI fun x hx => ?_, rfl, fun hb t ht h2 _ j hj => ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hx ⊢
    rcases hx with h | h | h | h <;> simp [h]
  · have e1 : E.w p1 = BitVec.ofNat 64 (t + 1) := by rw [hp1, hc1, ht]; exact ofNat_xor_one t h2
    have a0 := h0 hb
    have a1 := h1 hb
    rw [ht, (heap_word _ _).1, (heap_word _ _).2] at a0
    rw [e1, (heap_word _ _).1] at a1
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact a0.1
    · exact a0.2
    · exact a1.1

#assert_std_axioms ofNat_xor_one heap_word tri_readReg

end PanZk.Zkvm.TransparentMachine
