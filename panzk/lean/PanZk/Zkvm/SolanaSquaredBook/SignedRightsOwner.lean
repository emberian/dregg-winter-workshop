-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsRules

/-!
# The lane of an owner in the rights' book
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-- After one that signs there is no program. -/
theorem no_programs : ∀ (os : List RightOwner) (w : Word), Rising true w os → programsOf os = []
  | [], _, _ => rfl
  | o :: l, _, h => by
    have s : o.signs = true := h.1 rfl
    have r : Rising true o.key.a l := by have r := h.2.2; rwa [s] at r
    have ih := no_programs l _ r
    unfold programsOf at ih ⊢
    simp only [List.filter_cons, s, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ih

set_option maxHeartbeats 4000000 in
/-- **The leg of an owner.** -/
theorem owner_region (hs : IsComp H Q sponge) : RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) ownerSrc := by
  refine regionSatisfiesContract_of_bwp rightsBook sponge (rightsContracts H Q P) rOwner "ssq_right_owner" 1 23 ownerProg ?_
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hin : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hsa : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hna : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  have hpe : DW.v V (dwAt 18) = dgAt cs 16 := Dg.ext (hvc 16 (by decide)) (hvc 17 (by decide)) (hvc 18 (by decide)) (hvc 19 (by decide))
  have hi : V 22 = cs.getD 20 0#64 := hvc 20 (by decide)
  have hl : V 23 = cs.getD 21 0#64 := hvc 21 (by decide)
  have hw : V 24 = cs.getD 22 0#64 := hvc 22 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ ownerProg (fun r _ _ => cs.length = 23 ∧ (a1 ≠ 0#64 → (rRowsAt mem).2 ≠ 0#64 →
    OwnersTo H Q P mem (dgAt cs 4) (dgAt cs 16) (dgAt cs 0) (dgAt cs 8) (dgAt cs 12) (cs.getD 20 0#64) (cs.getD 21 0#64) ((cs.getD 22 0#64).getLsbD 0) (ownsAt mem a0 a1.toNat) (V r.id)))
  rw [← ha, ← hin, ← hsa, ← hna, ← hpe, ← hi, ← hl, ← hw]
  unfold ownerProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro i _ _ _ ⟨_, _, _, _, h3⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro last _ _ _ ⟨_, _, _, _, h4⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro was _ _ _ ⟨_, _, _, _, h8⟩
  (try dsimp only)
  bstep zero h0
  bstep one h5
  bstep two h6
  bstep four h7
  bfrag readD_bwp (by wlt) with tx j1
  bstep rows j2
  bstep sl j3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro key _ _ _ ⟨_, hkey, i1⟩
  have i1 := i1 rfl
  obtain ⟨_, _, _, _⟩ := hkey
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with com i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with before i5
  bstep p₃ i6
  bfrag readD_bwp (by wlt) with vk i7
  bstep p₄ i8
  bstep x i9
  bstep p₅ i10
  bstep y₀ i11
  bstep p₆ i12
  bstep u i13
  bstep p₇ i14
  bstep w₀ i15
  bstep p₈ i16
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro shapes _ _ _ ⟨_, hshapes, i17⟩
  have i17 := i17 rfl
  obtain ⟨_, _, _, _⟩ := hshapes
  bstep p₉ i18
  bfrag readD_bwp (by wlt) with terms i19
  bfrag chainM_bwp hs _ (by dlt) (by dall) with u₁ q0
  bfrag hashD_bwp hs (by dlt) (by dlt) with y q1
  bstep vec q2
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
  intro q _ _ _ ⟨_, _, c0, _⟩
  (try dsimp only)
  have c0 := c0 rfl rfl
  bfrag readD_bwp (by wlt) with v q3
  bstep signs q4
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, s0⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro msg _ _ _ ⟨_, _, s1⟩
  refine (signedM_bwp (C := rightsContracts H Q P) rfl rfl hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)).weaken ?_
  intro _ _ _ _ ⟨_, s2⟩
  bstep runs s3
  bstep old b1
  bstep new b2
  bstep first b3
  bstep more₀ b4
  refine bwp_withGuard_bind (by wlt) fun g₅ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, b5⟩
  refine bwp_withGuard_bind (by wlt) fun g₆ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, b6⟩
  bstep late b7
  bstep fine b8
  bstep u0 b9
  bstep mark t1
  bstep head t2
  bstep tail t3
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro names _ _ _ ⟨_, _, s4⟩
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (List.forall_mem_append.2 ⟨by dall, fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩⟩)) ?_
  intro k _ _ _ ⟨_, _, s5⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, s6⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' q8
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt' q7
  bfrag hashD_bwp hs (by dlt) (by dlt) with names' q6
  bstep i' q9
  bstep n' q10
  bstep more m1
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  bstep self r1
  bstep p' r2
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (owner_carry (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, _, c1, _⟩
  bstep done m2
  refine bwp_withGuard_bind (by wlt) fun g₄ _ _ _ _ => ?_
  refine bwp_withGuard_bind (by wlt) fun g₇ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, f1⟩
  bstep ten f2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro sd _ _ _ ⟨_, _, f3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f4⟩
  bstep cell r3
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (cell_carry (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt))).weaken ?_
  intro e _ _ _ ⟨_, _, c2, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, o1⟩
  refine ⟨hcs, fun z m0 => ?_⟩
  have h1 : V p.id = a0 := h1.2.trans e0
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V i.id = V 22 := by assumption
  have h4 : V last.id = V 23 := by assumption
  have h8 : V was.id = V 24 := by assumption
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [h2, h5] at q10
  rw [← q10] at hj'
  rw [hj]
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  let O := ownAt mem a0
  have tx' : tx.v V = rTxAt mem := by rw [j1, h0]; rfl
  have rows1 : V rows.1.id = (rRowsAt mem).1 := by rw [j2.1]; show (mem (V two.id)).1 = _; rw [h6]; rfl
  have rows2 : V rows.2.id = (rRowsAt mem).2 := by rw [j2.2]; show (mem (V two.id)).2 = _; rw [h6]; rfl
  have slot' : V sl.1.id = rSlotAt mem := by rw [j3.1]; show (mem (V four.id)).1 = _; rw [h7]; rfl
  have k1 : key.v V = O.key := by rw [i1, h1]; rfl
  have k2 : com.v V = O.com := by rw [i3, i2, h1]; rfl
  have k3 : before.v V = O.before := by rw [i5, i4, h1]; rfl
  have k4 : vk.v V = O.vk := by rw [i7, i6, h1]; rfl
  have k5 : V x.1.id = O.d0 := by rw [i9.1]; show (mem (V p₄.id)).1 = _; rw [i8, h1]; rfl
  have k6 : V x.2.id = O.a := by rw [i9.2]; show (mem (V p₄.id)).2 = _; rw [i8, h1]; rfl
  have k7 : V y₀.1.id = O.d1 := by rw [i11.1]; show (mem (V p₅.id)).1 = _; rw [i10, h1]; rfl
  have k8 : V y₀.2.id = O.nonce := by rw [i11.2]; show (mem (V p₅.id)).2 = _; rw [i10, h1]; rfl
  have k9 : V u.1.id = O.how := by rw [i13.1]; show (mem (V p₆.id)).1 = _; rw [i12, h1]; rfl
  have k10 : shapes.v V = O.shapes := by rw [i17, i16, h1]; rfl
  have k12 : V shapes.a.id = O.until := by rw [RightOwner.until, ← k10]; rfl
  have k11 : terms.v V = O.terms := by rw [i19, i18, h1]; rfl
  have ka : V key.a.id = O.key.a := by rw [← k1]; rfl
  -- The leg, and the owner's changes.
  simp only [List.map_cons, List.map_nil, vz, dwv, tx', k1, k2, k3, k4, k5, k6, k7, h0] at q0
  simp only [dwv, slot', k8, h0, h5] at q1
  have leg_ : ∀ s : Word, O.leg (rTxAt mem) (DW.v V (dwAt 6)) s = [rTxAt mem, O.key, O.com, ⟨O.d0, O.a, O.d1, 0#64⟩, O.before, O.vk, DW.v V (dwAt 6)] ++ [⟨1#64, O.nonce, s, 0#64⟩] := fun _ => rfl
  have ey : y.v V = chain H (O.leg (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem)) := by
    rw [leg_, chain, chainFrom_append, ← q0.1]; exact q1.1
  have hy : ChainIn H Q Dg.zero (O.leg (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem)) := by
    rw [leg_]; exact ChainIn.append.2 ⟨q0.2, by rw [← q0.1]; exact ⟨q1.2, trivial⟩⟩
  dsimp only at c0
  rw [q2, rows1, rows2] at c0
  have c0 : ChainIn H Q (DW.v V ⟨zero, zero, zero, zero⟩) (rightsOf (V i.id) (allRows mem)) ∧
      recAt mem (V q.id) = chainFrom H (DW.v V ⟨zero, zero, zero, zero⟩) (rightsOf (V i.id) (allRows mem)) := c0.2 m0
  rw [vz, h3] at c0
  have ev : v.v V = chain H (rightsOf (V 22) (allRows mem)) := q3.trans c0.2
  have bit : (V signs.id).getLsbD 0 = O.signs := by rw [q4, maskOf_getLsbD_zero, k9]; rfl
  have good : O.Good H Q (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem) (allRows mem) (V 22) := by
    refine ⟨hy, c0.1, fun sg => ?_, fun sg => ?_⟩
    · have on : (true && (V signs.id).getLsbD 0) = true := by rw [bit, sg]; rfl
      obtain ⟨few, s, path, ok⟩ := s2 on
      have s0 := s0 on
      have s1 := s1 on
      simp only [dwv, k8, k12, h0, h5] at s1
      have em : msg.v V = chain H (O.leg (rTxAt mem) (DW.v V (dwAt 6)) O.until) := by
        rw [leg_, chain, chainFrom_append, ← q0.1]; exact s1.1
      rw [k4, k8, em] at ok
      rw [k8] at few
      rw [slot', k12] at s0
      exact ⟨few, s0, s, path, ok⟩
    · have on : (true && (V runs.id).getLsbD 0) = true := by rw [s3]; simp only [BitVec.getLsbD_not]; rw [bit, sg]; rfl
      have s4 := s4 on
      have s5 := s5 on
      have s6 := s6 on
      simp only [dwv, h0, t1, k10] at s4
      have headv : DW.v V ⟨head, x.2, zero, zero⟩ = ⟨23#64, O.a, 0#64, 0#64⟩ := by simp only [DW.v, t2, k6, h0]
      have tailv : DW.v V ⟨tail, zero, zero, zero⟩ = ⟨19#64, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, t3, h0]
      rw [List.map_append, List.map_replicate, tailv, headv] at s5
      simp only [List.map_cons, List.map_nil, s4.1, k11] at s5
      exact ⟨by rw [← k4, ← s6]; exact s5.1, s4.2, s5.2⟩
  rw [ey] at q8
  rw [k1] at q6
  simp only [List.map_cons, List.map_nil, k1, ev] at q7
  -- The order: after one that signed nobody but one that signs.
  have rbit : (V runs.id).getLsbD 0 = !O.signs := by rw [s3, BitVec.getLsbD_not]; simp only [bit]; simp
  have obit : (V old.id).getLsbD 0 = (V 24).getLsbD 0 := by rw [b1, maskOf_getLsbD_zero, h8]
  have fbit : (V first.id).getLsbD 0 = (O.signs && !(V 24).getLsbD 0) := by rw [b3, BitVec.getLsbD_and, bit, b2, BitVec.getLsbD_not, obit]; simp
  have order : (V 24).getLsbD 0 = true → O.signs = true := by
    intro w
    have b9 : (V fine.id).getLsbD 0 = true := b9
    rw [b8, BitVec.getLsbD_not, b7, BitVec.getLsbD_and, rbit, obit, w] at b9
    simpa using b9
  have rises : O.signs = (V 24).getLsbD 0 → (V 23).toNat < O.key.a.toNat := by
    intro e
    have on : (true && (V more₀.id).getLsbD 0) = true := by rw [b4, BitVec.getLsbD_not, fbit, e]; simp
    have b6 := b6 on
    rwa [h4, ka] at b6
  have here : O.signs = true → (V 24).getLsbD 0 = false → DW.v V (dwAt 2) = DW.v V (dwAt 18) := fun e w => b5 (by rw [fbit, e, w]; rfl)
  have rest : OwnersTo H Q P mem (DW.v V (dwAt 6)) (DW.v V (dwAt 18)) (acc'.v V) (salt'.v V) (names'.v V) (V i'.id) (V key.a.id) ((V u.1.id).getLsbD 0) (ownsAt mem (a0 + 16#64) j) (V out.id) := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V done.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      have tt : (true && (V done.id).getLsbD 0) = true := by rw [on]; rfl
      have f3 := f3 tt
      have f4 := f4 tt
      have c := c2 tt rfl
      dsimp only at c
      rw [r3, rows1, rows2] at c
      have c := c.2 m0 (by show Small (V zero.id); rw [h0]; exact small_of_lt (by decide))
      have c : CellsTo H Q P mem (DW.v V (dwAt 6)) (acc'.v V) (names'.v V) (DW.v V ⟨zero, zero, zero, zero⟩) (V zero.id) (V zero.id).toInt (allRows mem) (V e.id) := c
      rw [vz, h0] at c
      rw [o1, off]
      refine ⟨trivial, trivial, trivial, fun e => ?_, trivial, ?_, trivial, c⟩
      · have e : O.signs = false := by rw [← e, k9]; rfl
        exact f1 (by rw [on, rbit, e]; rfl)
      · show salt'.v V = _
        rw [f4, f3, f2]; rfl
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have c := c1 (by rw [on]; rfl) rfl
      dsimp only at c
      rw [r1, r2, h1] at c
      have c := c.2 z' m0
      rw [hj'] at c
      rw [o1, on]
      exact c
  rw [q8.1, q7.1, q6.1, q9, h3, h5, ka, k9] at rest
  refine ⟨⟨good, rest.good⟩, ⟨order, rises, rest.rising⟩, ⟨q8.2, rest.claims⟩, fun w => ?_, ⟨q7.2.1, q7.2.2.1, rest.record⟩, rest.salted, ⟨q6.2, rest.named⟩, rest.cells⟩
  show chainFrom H _ (ownClaims H (rTxAt mem) (DW.v V (dwAt 6)) (rSlotAt mem) (programsOf (O :: ownsAt mem (a0 + 16#64) j))) = _
  cases sg : O.signs
  · have e : programsOf (O :: ownsAt mem (a0 + 16#64) j) = O :: programsOf (ownsAt mem (a0 + 16#64) j) := by simp [programsOf, sg]
    rw [e]
    exact rest.before sg
  · have e : programsOf (O :: ownsAt mem (a0 + 16#64) j) = [] := by
      show List.filter _ _ = _
      rw [List.filter_cons, sg]
      have r := rest.rising
      rw [show O.how.getLsbD 0 = true from sg] at r
      exact no_programs _ _ r
    rw [e]
    exact here sg w

#assert_std_axioms no_programs owner_region

end PanZk.Zkvm.SolanaSquared.Book
