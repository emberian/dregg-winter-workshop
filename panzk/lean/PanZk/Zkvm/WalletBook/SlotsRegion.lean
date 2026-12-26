-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Slots
import PanZk.Zkvm.WalletBook.Rules
import PanZk.Zkvm.SolanaSquaredBook.RegionsClimb

/-!
# Region 18 checks the old and new slot digests

Each invocation checks one header in each list and, for a live request, the
corresponding keyset digest. Its recursive call carries both updated hashes,
the distance to the selected slot, and the running lane number.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp dgAt dwAt
  hashD_bwp muxD_bwp sameD_bwp step_down)

set_option autoImplicit false
set_option maxRecDepth 4096

variable {book : SemBook} {H : Comp} {Q : Asked} {sponge : SpongeRel}

private def inputSlots : CW :=
  ⟨⟨18⟩, ⟨19⟩, ⟨20⟩, ⟨21⟩, ⟨22⟩, ⟨23⟩, dwAt 24, ⟨28⟩, ⟨29⟩⟩

private theorem slots_input {V : Nat → Word} {cs : List Word}
    (h : ∀ i < 28, V (2 + i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧
    (dwAt 10).v V = dgAt cs 8 ∧ (dwAt 14).v V = dgAt cs 12 ∧
    inputSlots.v V = slotArgsAt cs := by
  refine ⟨Dg.ext (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)),
    Dg.ext (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)),
    Dg.ext (h 8 (by decide)) (h 9 (by decide)) (h 10 (by decide)) (h 11 (by decide)),
    Dg.ext (h 12 (by decide)) (h 13 (by decide)) (h 14 (by decide)) (h 15 (by decide)), ?_⟩
  simp only [inputSlots, CW.v, slotArgsAt, dgAt, DW.v, dwAt]
  simp only [← h 16 (by decide), ← h 17 (by decide), ← h 18 (by decide), ← h 19 (by decide),
    ← h 20 (by decide), ← h 21 (by decide), ← h 22 (by decide), ← h 23 (by decide),
    ← h 24 (by decide), ← h 25 (by decide), ← h 26 (by decide), ← h 27 (by decide),
    Nat.reduceAdd]

private theorem slots_tail {n : Word} {a b x y : Dg} {c : SlotArgs}
    (last : n = 0#64 → a = x ∧ b = y)
    (more : n ≠ 0#64 → SlotsRel H Q n.toNat a b x y c) :
    SlotsRel H Q n.toNat a b x y c := by
  by_cases h : n = 0#64
  · obtain ⟨ha, hb⟩ := last h
    rw [h]
    exact .nil ha hb
  · exact more h

private theorem slot_zero {n : Word} (h : n.toNat = 0) : n = 0#64 :=
  BitVec.eq_of_toNat_eq h

set_option maxHeartbeats 6000000 in
theorem slots_region (hs : IsComp H Q sponge) (K : BookContracts book)
    (h18 : K 18 = slotsC H Q) : RegionSatisfiesContract book sponge K slotsSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h18]
  obtain ⟨ha, hn, hg, hg', hc⟩ := slots_input hvc
  unfold slotsC
  rw [← ha, ← hn, ← hg, ← hg', ← hc]
  clear ha hn hg hg' hc hvc hcs
  unfold slotsProg
  mstep p hp
  mstep n en
  mstep zero hzero
  mstep one hone
  refine (digestAt_bwp (by widx)).step ?_
  intro b _ _ _ ⟨_, bb, _⟩
  have ⟨_, _, _, _⟩ := bb
  refine (digestAt_bwp (by widx)).step ?_
  intro k _ _ _ ⟨_, bk, _⟩
  mstep has hhas
  mstep hasNo hhasNo
  mstep kind hkind
  mstep u hreq
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro acc₁ _ _ _ ⟨_, _, hacc₁⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro acc₂ _ _ _ ⟨_, _, hacc₂⟩
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with acc' hacc'
  mstep here hhere
  mstep fin hfin
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep u hh
  mstep u hlane
  mstep u hat
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hkeys⟩
  mstep put hput
  mstep next hnext
  mstep sum' hsum
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep ok hok
  mstep u hnz
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hcount⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hle⟩
  mstep keep hkeep
  mstep old hold
  mstep now hnow
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).step ?_
  intro tag _ _ _ ⟨_, _, _, htag⟩
  mstep u hu
  mstep v₁ hv₁
  mstep v hv
  mstep w₁ hw₁
  mstep w hw
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with k' hk'
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro new₁ _ _ _ ⟨_, _, hnew₁⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro new₂ _ _ _ ⟨_, _, hnew₂⟩
  bfrag muxD_bwp (by widx) (by dlt) (by dlt) with new' hnew'
  mstep n' hn'
  mstep more hmore
  mstep last hlast
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hend⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hend'⟩
  refine bwp_withGuard_tail (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hsumlast⟩
  mstep p' hp'
  mstep far' hfar
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx)
    (slots_carry_lt (by dlt) (by dlt) (by dlt) (by dlt)
      ⟨by widx, by widx, by widx, by widx, by widx, by widx, by dlt, by widx, by widx⟩)
    rfl).weaken ?_
  intro ret _ _ _ ⟨_, hcall⟩ nonzero
  let c := inputSlots.v V
  obtain ⟨m, hm, hm'⟩ := step_down nonzero
  have hnn : (V n'.id).toNat = m := by rw [hn', en, e1, hone, hm']
  have hstop : V n'.id = 0#64 → (true && (V last.id).getLsbD 0) = true := by
    intro h
    rw [hlast, hmore, maskOf_not_eq, maskOf_getLsbD_zero]
    simp [h]
  have ea := hacc₁ rfl
  have ehas : (V has.id).getLsbD 0 = decide ((b.v V).a = 1#64) := by
    rw [hhas, hone, maskOf_getLsbD_zero]; rfl
  have eput : (V put.id).getLsbD 0 = c.put := by
    rw [hput, BitVec.getLsbD_and, hhere, hzero, maskOf_getLsbD_zero]; rfl
  have eold : (V old.id).getLsbD 0 = c.old (b.v V) := by
    rw [hold, BitVec.getLsbD_and, ehas, hkeep, BitVec.getLsbD_not]
    simp only [show 0 < 64 by decide, decide_true, Bool.true_and]
    rfl
  have enow : (V now.id).getLsbD 0 = c.now (b.v V) := by
    rw [hnow, BitVec.getLsbD_or, eput, eold]; rfl
  have ehdr : DW.v V ⟨tag, u, v, w⟩ = c.header (b.v V) := by
    simp only [DW.v, htag, enow, hu, eput, hnext, hv, hv₁, hw, hw₁, eold, hzero, hone]
    rfl
  have ek : k'.v V = c.key (k.v V) := by rw [hk', eput]; rfl
  have eb := hnew₁ rfl
  rw [ehdr] at eb
  have eacc : (b.v V).a = 1#64 →
      acc₂.v V = H (H ((dwAt 2).v V) (b.v V)) (k.v V) ∧
      Q (H ((dwAt 2).v V) (b.v V)) (k.v V) := by
    intro h
    rw [← ea.1]
    exact hacc₂ (by rw [ehas, decide_eq_true h]; rfl)
  have enew : c.now (b.v V) = true →
      new₂.v V = H (H ((dwAt 6).v V) (c.header (b.v V))) (c.key (k.v V)) ∧
      Q (H ((dwAt 6).v V) (c.header (b.v V))) (c.key (k.v V)) := by
    intro h
    rw [← eb.1, ← ek]
    exact hnew₂ (by rw [enow, h]; rfl)
  rw [hm]
  change SlotsRel H Q (m+1) _ _ _ _ c
  refine SlotsRel.cons (b.v V) (k.v V) ?_ ea.2 (fun h => (eacc h).2) ?_ ?_ ?_ eb.2
    (fun h => (enew h).2) ?_ ?_
  · rw [hkind, hhas, hhasNo, hone, hzero, BitVec.getLsbD_or,
      maskOf_getLsbD_zero, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hreq
    exact hreq
  · intro far want
    have f : (true && (V fin.id).getLsbD 0) = true := by
      rw [hfin, BitVec.getLsbD_and, hhere, hzero, maskOf_getLsbD_zero]
      change (true && (decide (c.far = 0#64) && c.want)) = true
      simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨far, want⟩
    have h := hh f
    rw [ehas, decide_eq_true_eq] at h
    exact ⟨h, hlane f, hat f, hkeys f⟩
  · intro posting
    have p : (true && (V put.id).getLsbD 0) = true := by rw [eput, posting]; rfl
    have h := hnz p
    rw [hok, hnext, hone, maskOf_getLsbD_zero, decide_eq_true_eq] at h
    exact ⟨h, hcount p⟩
  · intro post
    have h := hle (by change (true && c.post) = true; rw [post]; rfl)
    rw [hsum] at h
    exact h
  · intro stop post
    have h := hsumlast (by rw [hstop (slot_zero (hnn.trans stop))]; exact post)
    rw [hsum] at h
    exact h
  · have tail : SlotsRel H Q (V n'.id).toNat (acc'.v V) (new'.v V)
        ((dwAt 10).v V) ((dwAt 14).v V) c.advance := by
      refine slots_tail (fun h => ⟨hend (hstop h), hend' (hstop h)⟩) ?_
      intro more
      obtain ⟨_, _, call⟩ := hcall (by rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact more)
      have ih := call rfl
      dsimp only at ih
      rw [show cSlots.toNat = 18 from rfl] at ih
      have recurs := slots_call h18 ih more
      simp only [CW.v, hsum, hfar, hone] at recurs
      exact recurs
    simp only [hnn, hacc', hnew', ehas, decide_eq_true_eq, enow, ea.1, eb.1] at tail
    have same {p : Prop} [Decidable p] {x y z : Dg} (h : p → x = y) :
        (if p then x else z) = (if p then y else z) := by
      by_cases hp : p
      · rw [h hp]
      · simp only [hp, ite_false]
    rw [same (fun h => (eacc h).1), same (fun h => (enew h).1)] at tail
    exact tail

#assert_std_axioms slots_region

end PanZk.Zkvm.WalletBook
