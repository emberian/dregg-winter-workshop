-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSem
import PanZk.Zkvm.TransparentOpeningLeaf0
import Dsig.Tactics.StdAxioms

/-! # Reading a register

`tri_readReg`: the five values that `readReg` returns are the five words of the heap from the first word of the
register's cell, when the reader is enabled and the cell is a multiple of four. The cells after the first are named with
`xor`, which on such a cell is addition. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_xorI)
open PanZk.Zkvm.TransparentOpeningLeaf0 (tri_consReadI)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)

set_option autoImplicit false

theorem xor_low (p c : Nat) (h4 : 4 ∣ p) (hc : c < 4) : p ^^^ c = p + c := by
  have hd : (p ^^^ c) / 2 ^ 2 = p / 2 ^ 2 ^^^ c / 2 ^ 2 := Nat.xor_div_two_pow
  have hm : (p ^^^ c) % 2 ^ 2 = p % 2 ^ 2 ^^^ c % 2 ^ 2 := Nat.xor_mod_two_pow
  rw [show c / 2 ^ 2 = 0 by omega, Nat.xor_zero] at hd
  rw [show p % 2 ^ 2 = 0 by omega, Nat.zero_xor] at hm
  omega

/-- On a multiple of four, `xor` with a number below four is addition. -/
theorem ofNat_xor_low (p c : Nat) (h4 : 4 ∣ p) (hc : c < 4) :
    BitVec.ofNat 64 p ^^^ BitVec.ofNat 64 c = BitVec.ofNat 64 (p + c) := by
  rw [← BitVec.ofNat_xor, xor_low p c h4 hc]

theorem heap_word (heap : Heap) (c : Nat) :
    (heap (BitVec.ofNat 64 c)).1 = word heap (2 * c) ∧ (heap (BitVec.ofNat 64 c)).2 = word heap (2 * c + 1) := by
  unfold word heapStream
  rw [show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega, show 2 * c % 2 = 0 by omega,
    show (2 * c + 1) % 2 = 1 by omega, BitVec.zero_add]
  exact ⟨rfl, rfl⟩

/-- **A register read**: five values, which are the heap's words from word `2 t`, `t` the register's cell. -/
theorem tri_readReg (E : Env) (I : List Nat) (en p : Nat) (hen : en ∈ I) (hp : p ∈ I) :
    Tri E (fun n _ => Ids I n) (readReg en p) (fun ws n _ => Ids (ws ++ I) n ∧ (ws.length = 5 ∧
      ((E.w en).getLsbD 0 = true → ∀ t, E.w p = BitVec.ofNat 64 t → 4 ∣ t → t < 2 ^ 60 →
        ∀ j < 5, E.w (ws.getD j 0) = word E.heap (2 * t + j)))) := by
  unfold readReg
  refine tri_thenK E (tri_constI E I 1#64) fun c1 => ?_
  refine tri_thenK E (tri_constI E _ 2#64) fun c2 => ?_
  refine tri_thenK E (tri_consReadI E _ en p (by simp [hen]) (by simp [hp])) fun r0 => ?_
  rcases r0 with ⟨w0, w1⟩
  dsimp only
  refine tri_thenK E (tri_xorI E _ p c1 (by simp [hp]) (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_consReadI E _ en p1 (by simp [hen]) (by simp)) fun r1 => ?_
  rcases r1 with ⟨w2, w3⟩
  dsimp only
  refine tri_thenK E (tri_xorI E _ p c2 (by simp [hp]) (by simp)) fun p2 => ?_
  refine tri_thenK E (tri_consReadI E _ en p2 (by simp [hen]) (by simp)) fun r2 => ?_
  rcases r2 with ⟨w4, w5⟩
  dsimp only
  refine tri_ret E _ fun n _ hI => ?_
  intro h2 hp2 h1 hp1 h0 hc2 hc1
  refine ⟨ids_mono hI fun x hx => ?_, rfl, fun hb t ht h4 _ j hj => ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hx ⊢
    rcases hx with h | h | h | h | h | h <;> simp [h]
  · have e1 : E.w p1 = BitVec.ofNat 64 (t + 1) := by rw [hp1, hc1, ht]; exact ofNat_xor_low t 1 h4 (by omega)
    have e2 : E.w p2 = BitVec.ofNat 64 (t + 2) := by rw [hp2, hc2, ht]; exact ofNat_xor_low t 2 h4 (by omega)
    have a0 := h0 hb
    have a1 := h1 hb
    have a2 := h2 hb
    rw [ht, (heap_word _ _).1, (heap_word _ _).2] at a0
    rw [e1, (heap_word _ _).1, (heap_word _ _).2] at a1
    rw [e2, (heap_word _ _).1] at a2
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    · exact a0.1
    · exact a0.2
    · exact a1.1
    · exact a1.2
    · exact a2.1

#assert_std_axioms xor_low ofNat_xor_low heap_word tri_readReg

end PanZk.Zkvm.TransparentMachine
