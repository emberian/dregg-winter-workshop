-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsClimb

/-! # The region of a one-time signature meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem shr1_eq (m : Dg) :
    (⟨m.a >>> (1 : UInt8).toNat ||| m.b <<< (63 : UInt8).toNat, m.b >>> (1 : UInt8).toNat ||| m.c <<< (63 : UInt8).toNat,
      m.c >>> (1 : UInt8).toNat ||| m.d <<< (63 : UInt8).toNat, m.d >>> (1 : UInt8).toNat⟩ : Dg) = shr1 m := rfl

set_option maxHeartbeats 1000000 in
/-- What `sig` proves of the words it is handed. -/
theorem sig_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) sigSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hm : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ha : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hk : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hi : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ sigProg (fun _ _ _ => SigLeft H Q a1.toNat (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (cs.getD 12 0#64).toNat)
  rw [← hm, ← ha, ← hk, ← hi]
  unfold sigProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  (try dsimp only)
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro i _ _ _ ⟨_, _, _, _, h3⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro sib _ _ _ ⟨_, _, _, _, _⟩
  bstep zero h4
  bstep one h5
  bstep two h6
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with x h8
  bstep q h9
  bfrag readD_bwp (by wlt) with y h10
  bfrag hashD_bwp hs (by dlt) (by dlt) with h h11
  bstep bit h12
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l h13
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r h14
  bfrag hashD_bwp hs (by dlt) (by dlt) with a₁ h15
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro a₂ _ _ _ ⟨_, ha₂, h16⟩
  have ⟨_, _, _, _⟩ := ha₂
  bstep b0 h17
  bstep b1 h18
  bstep ma h19
  bstep b2 h20
  bstep b3 h21
  bstep mb h22
  bstep b4 h23
  bstep b5 h24
  bstep mc h25
  bstep md h26
  bstep p' h27
  bstep n' h28
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)
  intro next _ _ _ ⟨_, _, h29, _⟩
  bstep last h30
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine SemBWP.step (climbM_bwp (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, h31⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h32⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ _
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V i.id = V 14 := by assumption
  rw [h2] at h7 h28
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h30, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    obtain ⟨sibs, hl, p₁, _⟩ := h31 t
    rw [h32 t, h3] at p₁
    exact ⟨[], sibs, by rw [z]; rfl, hl, p₁⟩
  · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h29 t rfl
    dsimp only at c
    rw [h6] at c
    change SigLeft H Q (V n'.id).toNat ⟨V ma.id, V mb.id, V mc.id, V md.id⟩ (a₂.v V) (DW.v V (dwAt 10)) (V i.id).toNat at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h28, h5, hj', h3, h19, h22, h25, h17, h18, h20, h21, h23, h24, h26] at c
    obtain ⟨ps, path, hl, hp, hk⟩ := c
    refine ⟨(x.v V, y.v V) :: ps, path, by rw [List.length_cons, hl, hj], hp, ?_⟩
    have e : a₂.v V = if (V 2).getLsbD 0 then H (H (DW.v V (dwAt 6)) (y.v V)) (H (x.v V) Dg.zero)
        else H (H (DW.v V (dwAt 6)) (H (x.v V) Dg.zero)) (y.v V) := by
      rw [(h16 t).1, (h15 t).1, h13, h14, h12, maskOf_getLsbD_zero, (h11 t).1, dw0 h4]
      show H (H _ (if (V 2).getLsbD 0 then _ else _)) (if (V 2).getLsbD 0 then _ else _) = _
      split <;> rfl
    rw [e] at hk
    exact hk

#assert_std_axioms sig_region

end PanZk.Zkvm.SolanaSquared.Book
