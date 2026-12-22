-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The region of a tree's path meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem step_down {n : Word} (h : n ≠ 0#64) : ∃ k, n.toNat = k + 1 ∧ (n - 1#64).toNat = k := by
  have : n.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have := n.isLt
  exact ⟨n.toNat - 1, by omega, by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega⟩

theorem half (x : Word) : (x >>> 1).toNat = x.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem odd_bit (x : Word) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

/-- What `climb` proves of the words it is handed. -/
theorem climb_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) climbSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hi : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hv : DW.v V (dwAt 3) = dgAt cs 1 := Dg.ext (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide))
  have hw : DW.v V (dwAt 7) = dgAt cs 5 := Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ climbProg (fun r _ _ => Climbs H Q (cs.getD 0 0#64).toNat a1.toNat (dgAt cs 1) (dgAt cs 5)
    (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2))
  rw [← hi, ← hv, ← hw]
  unfold climbProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  bstep zero h4
  bstep one h5
  bstep more h6
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with s h7
  bstep odd h8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l h9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r h10
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro v' _ _ _ ⟨_, hv', h11⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l' h12
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r' h13
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro w' _ _ _ ⟨_, hw', h14⟩
  have ⟨_, _, _, _⟩ := hv'
  have ⟨_, _, _, _⟩ := hw'
  bstep idx' h15
  bstep p' h16
  bstep n' h17
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, h18, _⟩
  bstep last h19
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h20⟩
  bfrag allocD_bwp (by dlt) with x h21
  bfrag allocD_bwp (by dlt) with y h22
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h23, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h24⟩
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V idx.id = V 2 := by assumption
  rw [h2] at h6 h17
  rw [h3] at h8 h15 h20
  rw [h6, maskOf_getLsbD_zero] at h24
  rw [h24]
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h19, h6, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h23 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have e₁ : recAt mem (mem (V e.id)).1 = DW.v V (dwAt 3) := by rw [c]; exact h21 t
    have e₂ : recAt mem (mem (V e.id)).2 = DW.v V (dwAt 7) := by rw [c]; exact h22 t
    refine ⟨[], rfl, ⟨?_, e₁.symm⟩, ⟨?_, e₂.symm⟩⟩ <;> (rw [h20 t, h4]; rfl)
  · have on : (V more.id).getLsbD 0 = true := by rw [h6, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := h18 t rfl
    dsimp only at c
    rw [h5] at c
    change Climbs H Q (V idx'.id).toNat (V n'.id).toNat (v'.v V) (w'.v V) _ _ at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h17, h5, hj', h15] at c
    rw [show (V 2 >>> (1 : UInt8).toNat).toNat = (V 2).toNat / 2 from half _] at c
    obtain ⟨sibs, hl, p₁, p₂⟩ := c
    obtain ⟨a₁, q₁⟩ := h11 t
    obtain ⟨a₂, q₂⟩ := h14 t
    rw [h9, h10, h8, maskOf_getLsbD_zero, odd_bit] at a₁ q₁
    rw [h12, h13, h8, maskOf_getLsbD_zero, odd_bit] at a₂ q₂
    refine ⟨s.v V :: sibs, by rw [List.length_cons, hl, hj], ?_, ?_⟩
    · unfold Path
      by_cases m : (V 2).toNat % 2 = 1
      · simp only [m, decide_true, ite_true] at a₁ q₁ ⊢
        exact ⟨q₁, by rw [← a₁]; exact p₁⟩
      · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₁ q₁ ⊢
        exact ⟨q₁, by rw [← a₁]; exact p₁⟩
    · unfold Path
      by_cases m : (V 2).toNat % 2 = 1
      · simp only [m, decide_true, ite_true] at a₂ q₂ ⊢
        exact ⟨q₂, by rw [← a₂]; exact p₂⟩
      · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₂ q₂ ⊢
        exact ⟨q₂, by rw [← a₂]; exact p₂⟩

#assert_std_axioms climb_region

end PanZk.Zkvm.SolanaSquared.Book
