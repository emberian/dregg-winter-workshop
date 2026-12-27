-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsRules

/-!
# The lane of a cell in the rights' book
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

theorem toInt_change {own : Bool} {a b : Word} (ha : Side own a) (hb : Side own b) : Small (a - b) ∧ (a - b).toInt = a.toInt - b.toInt := by
  have := a.isLt
  have := b.isLt
  cases own <;> simp only [Side, lim, ite_true, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ha hb
  all_goals
    rw [small_iff]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
    refine ⟨by omega, ?_⟩
    split <;> split <;> split <;> omega

set_option maxHeartbeats 4000000 in
/-- **A cell.** -/
theorem cell_region (hs : IsComp H Q sponge) (hp : IsPerm P sponge) : RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) cellSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hin : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hho : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hla : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  have hk : V 18 = cs.getD 16 0#64 := hvc 16 (by decide)
  have hsum : V 19 = cs.getD 17 0#64 := hvc 17 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ cellProg (fun r _ _ => cs.length = 18 ∧ (a1 ≠ 0#64 → Small (cs.getD 17 0#64) →
    CellsTo H Q P mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (dgAt cs 12) (cs.getD 16 0#64) (cs.getD 17 0#64).toInt (rowsAt mem a0 a1.toNat) (V r.id)))
  rw [← ha, ← hin, ← hho, ← hla, ← hk, ← hsum]
  unfold cellProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro k₀ _ _ _ ⟨_, _, _, _, h3⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s₀ _ _ _ ⟨_, _, _, _, h4⟩
  (try dsimp only)
  bstep zero h0
  bstep one h5
  bstep three h6
  bstep four h7
  bfrag readD_bwp (by wlt) with tx j1
  bstep ow j2
  bstep sl j3
  bfrag readD_bwp (by wlt) with home i1
  bstep p₁ i2
  bstep x i3
  bstep p₂ i4
  bstep y₀ i5
  bstep p₃ i6
  bstep u i7
  bstep u0 o0
  bstep t t1
  bstep at_ t5
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, ho, t6⟩
  have t6 := t6 rfl
  obtain ⟨_, _, _, _⟩ := ho
  refine SemBWP.step (eqD_bwp (by dlt) (by dlt)) ?_
  intro own _ _ _ ⟨_, _, b0⟩
  bstep nb b1
  bstep na b2
  bstep b b3
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, b4⟩
  have b4 := b4 rfl
  bstep c b5
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, b6⟩
  have b6 := b6 rfl
  bstep d b7
  bstep moves b8
  bstep u1 b9
  refine SemBWP.step (eqD_bwp (by dlt) (by dlt)) ?_
  intro e₁ _ _ _ ⟨_, _, g1⟩
  bstep e₂ g2
  bstep same g3
  bstep base g4
  bstep ends g5
  bstep u2 g6
  bstep s g7
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, g8⟩
  have g8 := g8 rfl
  refine SemBWP.step (rightVkM_bwp hp (by dlt) (by wlt) (by wlt) h0) ?_
  intro vk _ _ _ ⟨_, _, w1⟩
  bstep five w2
  bfrag chainM_bwp hs _ (by dlt) (by dall) with key w3
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y w4
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w5
  bfrag hashD_bwp hs (by dlt) (by dlt) with names' w6
  bstep n' q10
  bstep more m1
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep self r1
  bstep p' r2
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (cell_carry (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, _, c1, _⟩
  bstep done m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, f1⟩
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · rcases List.mem_append.1 hw with hw | hw
      · exact wires_lt (x := acc') (by dlt) _ hw
      · exact wires_lt (x := dwAt 6) (by dlt) _ hw
    · exact wires_lt (x := names') (by dlt) _ hw
  intro e _ _ _ ⟨_, _, c2, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, o1⟩
  refine ⟨hcs, fun z sm => ?_⟩
  have h1 : V p.id = a0 := h1.2.trans e0
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V k₀.id = V 18 := by assumption
  have h4 : V s₀.id = V 19 := by assumption
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [h2, h5] at q10
  rw [← q10] at hj'
  rw [hj]
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  let R := rowAt mem a0
  have tx' : tx.v V = rTxAt mem := by rw [j1, h0]; rfl
  have ow1 : V ow.1.id = (rOwnersAt mem).1 := by rw [j2.1]; show (mem (V three.id)).1 = _; rw [h6]; rfl
  have ow2 : V ow.2.id = (rOwnersAt mem).2 := by rw [j2.2]; show (mem (V three.id)).2 = _; rw [h6]; rfl
  have slot' : V sl.1.id = rSlotAt mem := by rw [j3.1]; show (mem (V four.id)).1 = _; rw [h7]; rfl
  have k1 : home.v V = R.home := by rw [i1, h1]; rfl
  have k2 : V x.1.id = R.kind := by rw [i3.1]; show (mem (V p₁.id)).1 = _; rw [i2, h1]; rfl
  have k3 : V x.2.id = R.before := by rw [i3.2]; show (mem (V p₁.id)).2 = _; rw [i2, h1]; rfl
  have k4 : V y₀.1.id = R.after := by rw [i5.1]; show (mem (V p₂.id)).1 = _; rw [i4, h1]; rfl
  have k5 : V y₀.2.id = R.nonce := by rw [i5.2]; show (mem (V p₂.id)).2 = _; rw [i4, h1]; rfl
  have k6 : V u.1.id = R.who := by rw [i7.1]; show (mem (V p₃.id)).1 = _; rw [i6, h1]; rfl
  rw [k6, ow2] at o0
  have ko : o.v V = ownerKey mem R.who := by
    rw [t6, t5, t1, k6, ow1]; rfl
  have kd : V d.id = R.units := by rw [b7, k3, k4]; rfl
  -- The bounds.
  have sb : Side (decide (ownerKey mem R.who = R.home)) R.before := by
    rw [b3, b0, b1, ko, k1, k3, h0] at b4
    exact b4
  have sa : Side (decide (ownerKey mem R.who = R.home)) R.after := by
    rw [b5, b0, b2, ko, k1, k4, h0] at b6
    exact b6
  obtain ⟨smd, intd⟩ := toInt_change sa sb
  have nz : R.units ≠ 0#64 := by rw [← kd]; exact ne_of_mask b8 b9
  -- The claim.
  have vk' : vk.v V = rightVk P R.home R.kind := by rw [w1, k1, k2]
  have o' : ownerKey mem R.who = ⟨V o.a.id, V o.b.id, V o.c.id, V o.d.id⟩ := ko.symm
  simp only [List.map_cons, List.map_nil, vz, dwv, vk', w2, h0] at w3
  have hkey : ChainIn H Q Dg.zero (cellHome (rightVk P R.home R.kind) (ownerKey mem R.who)) := by rw [o']; exact w3.2
  have ekey : key.v V = chain H (cellHome (rightVk P R.home R.kind) (ownerKey mem R.who)) := by rw [o']; exact w3.1
  simp only [List.map_cons, List.map_nil, vz, dwv, tx', ekey, vk', slot', k3, k4, k5, h0, h5] at w4
  have hleg : ChainIn H Q Dg.zero (R.leg H P (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem) (ownerKey mem R.who)) := by
    have := w4.2
    unfold Row.leg
    simp only [cellCom]
    rw [show (ownerKey mem R.who).b = V o.b.id by rw [o'], show (ownerKey mem R.who).c = V o.c.id by rw [o'], show (ownerKey mem R.who).d = V o.d.id by rw [o']]
    exact this
  have eleg : y.v V = chain H (R.leg H P (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem) (ownerKey mem R.who)) := by
    have := w4.1
    unfold Row.leg
    simp only [cellCom]
    rw [show (ownerKey mem R.who).b = V o.b.id by rw [o'], show (ownerKey mem R.who).c = V o.c.id by rw [o'], show (ownerKey mem R.who).d = V o.d.id by rw [o']]
    exact this
  rw [eleg] at w5
  rw [ekey] at w6
  have good : R.Good H Q P (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem) (ownerKey mem R.who) := ⟨sb, sa, nz, hkey, hleg⟩
  -- The sum.
  have hsame : (V same.id).getLsbD 0 = decide (R.home = DW.v V (dwAt 14) ∧ R.kind = V 18) := by
    rw [g3, BitVec.getLsbD_and, g1, g2, maskOf_getLsbD_zero, k1, k2, h3, Bool.decide_and]
  rw [hsame] at g4 g5
  rw [g6, h0] at g5
  have rest : CellsTo H Q P mem (DW.v V (dwAt 6)) (acc'.v V) (names'.v V) R.home R.kind (V s.id).toInt (rowsAt mem (a0 + 6#64) j) (V out.id) := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V done.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      have f1 := f1 (by rw [on]; rfl)
      have c := c2 (by rw [on]; rfl) rfl
      dsimp only at c
      rw [h7] at c
      have c : RightsEnd H Q mem (DW.v V (dwAt 6)) (acc'.v V) (names'.v V) (V e.id) := c.2
      rw [o1, off]
      refine ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, trivial, trivial, ?_, c⟩
      show (V s.id).toInt = 0
      rw [f1, h0]; rfl
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have c := c1 (by rw [on]; rfl) rfl
      dsimp only at c
      rw [r1, r2, h1] at c
      have c := c.2 z' g8
      rw [hj'] at c
      have c : CellsTo H Q P mem (DW.v V (dwAt 6)) (acc'.v V) (names'.v V) (home.v V) (V x.1.id) (V s.id).toInt (rowsAt mem (a0 + 6#64) j) (V r.id) := c
      rw [k1, k2] at c
      rw [o1, on]
      exact c
  have sums : RightSums (DW.v V (dwAt 14)) (V 18) (V 19).toInt (R :: rowsAt mem (a0 + 6#64) j) := by
    unfold RightSums
    rw [← intd]
    by_cases sg : R.home = DW.v V (dwAt 14) ∧ R.kind = V 18
    · rw [ite_eq_left sg]
      have eb : V base.id = V 19 := by rw [g4]; simp only [sg, and_self, decide_true, ite_true]; exact h4
      have es : (V s.id).toInt = (V 19).toInt + (R.after - R.before).toInt := by
        rw [g7, eb, kd]; exact small_add sm smd
      rw [← es, ← sg.1, ← sg.2]
      exact rest.sums
    · rw [ite_eq_right sg]
      have eb : V base.id = 0#64 := by rw [g4]; simp only [sg, decide_false, Bool.false_eq_true, ite_false]; exact h0
      have en : V 19 = 0#64 := by
        simp only [sg, decide_false, Bool.false_eq_true, ite_false] at g5
        rw [← h4]; exact g5.symm
      have es : (V s.id).toInt = (R.after - R.before).toInt := by rw [g7, eb, kd, BitVec.zero_add]; rfl
      rw [en]
      refine ⟨rfl, ?_⟩
      rw [← es]
      exact rest.sums
  have claims := rest.claims
  have fin := rest.ends
  have named := rest.named
  rw [w6.1] at named fin
  rw [w5.1] at claims fin
  exact ⟨List.forall_mem_cons.2 ⟨o0, rest.owned⟩, List.forall_mem_cons.2 ⟨good, rest.good⟩, ⟨w5.2, claims⟩, ⟨w6.2, named⟩, sums, fin⟩

#assert_std_axioms toInt_change cell_region

end PanZk.Zkvm.SolanaSquared.Book
