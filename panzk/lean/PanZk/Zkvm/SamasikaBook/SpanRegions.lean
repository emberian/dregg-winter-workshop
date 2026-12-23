-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.SpanProgram
import PanZk.Zkvm.SamasikaBook.Regions

/-! # The regions of the span's book meet their contracts -/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem Run.zero {pre tape post tape' : Dg} : Run H Q 0 pre tape post tape' ↔ pre = post ∧ tape = tape' := Iff.rfl

theorem Run.succ {k : Nat} {pre tape post tape' : Dg} : Run H Q (k + 1) pre tape post tape' ↔
    ∃ (mid : Dg) (h h' : Head) (taken : Dg), Link H Q pre mid h h' taken ∧
      ChainIn H Q tape (tapeOf h h' taken) ∧ Run H Q k mid (chainFrom H tape (tapeOf h h' taken)) post tape' := Iff.rfl

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem cellAtM_bwp {p : W .u64} {c : Nat} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (cellAtM p c) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ True) := by
  unfold cellAtM
  bstep q h1
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, _⟩
  exact ⟨by omega, ho, trivial⟩

theorem headAtM_bwp {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (headAtM p) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ True) := by
  unfold headAtM
  bfrag cellAtM_bwp (by wlt) with a h
  bfrag cellAtM_bwp (by wlt) with b h
  bfrag cellAtM_bwp (by wlt) with c h
  bfrag cellAtM_bwp (by wlt) with d h
  bfrag cellAtM_bwp (by wlt) with e h
  bfrag cellAtM_bwp (by wlt) with f h
  bfrag cellAtM_bwp (by wlt) with i h
  bfrag cellAtM_bwp (by wlt) with j h
  bfrag cellAtM_bwp (by wlt) with k h
  bfrag cellAtM_bwp (by wlt) with l h
  bfrag cellAtM_bwp (by wlt) with m h
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩, trivial⟩

/-- **The lead**: what comes back is the winning output of a slot's leaf in a key of the table, and that leaf's one-time key. -/
theorem leadM_bwp (hs : IsComp H Q sponge) {p : W .u64} {seed stakes : DW} {slot e r zero one : W .u64} (hp : p.id < n) (h₁ : seed.Lt n)
    (h₂ : stakes.Lt n) (h₃ : slot.id < n) (h₄ : e.id < n) (h₅ : r.id < n) (hz : zero.id < n) (ho : one.id < n) (z : V zero.id = 0#64)
    (o : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk (spanContracts H Q) mem) V g true n es (leadM p seed stakes slot e r zero one) (fun x n' _ => n ≤ n' ∧
      (x.1.Lt n' ∧ x.2.Lt n') ∧ ∃ i, Draw H Q (seed.v V) (stakes.v V) (V slot.id) (V e.id) (V r.id) (x.1.v V) (x.2.v V) i) := by
  unfold leadM
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro a _ _ _ ⟨_, ha, _⟩
  have ⟨_, _, _, _⟩ := ha
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro table _ _ _ ⟨_, ht, _⟩
  have ⟨_, _, _, _⟩ := ht
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro rho _ _ _ ⟨_, hrho, _⟩
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro root _ _ _ ⟨_, hroot, _⟩
  have ⟨_, _, _, _⟩ := hroot
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro w _ _ _ ⟨_, hw, _⟩
  bstep ssq c1
  bstep keyw c2
  bstep ev c3
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro kleaf _ _ _ ⟨_, hkl, e1⟩
  have ⟨_, _, _, _⟩ := hkl
  have e1 := e1 rfl
  bstep mask c4
  bstep lowE c5
  bstep i₁ c6
  bstep idx c9
  bstep per c10
  bstep ksibs c11
  bstep kd c12
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro u _ _ _ ⟨_, _, e2, _⟩
  have e2 := e2 rfl rfl
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro pk _ _ _ ⟨_, hpk, e3⟩
  have e3 := e3 rfl
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro leaf _ _ _ ⟨_, hl, e4⟩
  have ⟨_, _, _, _⟩ := hl
  have e4 := e4 rfl
  bstep sibs c13
  bstep levels c14
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro u' _ _ _ ⟨_, _, e5, _⟩
  have e5 := e5 rfl rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with held e6
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e7⟩
  have e7 := e7 rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with x e8
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro out _ _ _ ⟨_, hout, e9⟩
  have ⟨_, _, _, _⟩ := hout
  have e9 := e9 rfl
  refine SemBWP.step (winM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) z o) ?_
  intro _ _ _ _ ⟨_, e10⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, ?_⟩
  dsimp only at e2 e5
  rw [o, c12] at e2
  rw [o, c14] at e5
  change Climb H Q keyDepth (V idx.id).toNat (kleaf.v V) (root.v V) at e2
  change Climb H Q stakeDepth (V a.d.id).toNat (leaf.v V) (table.v V) at e5
  have ei : V idx.id = keyPlace (V e.id) (V r.id) := by rw [c9, c6, c5, c4]; rfl
  have ek : pk.v V = vrfKey H (root.v V) (V e.id) := by
    rw [e3.1]; simp only [dwv, c1, c2, c10, z]; rfl
  have qk : Q (root.v V) (keyTag (keyPeriod (V e.id))) := by
    have q := e3.2; simp only [dwv, c1, c2, c10, z] at q; exact q
  simp only [dwv, z, c1, c3] at e4 e6 e8
  rw [ei, e1.1] at e2
  rw [ek] at e4
  rw [e4.1] at e5
  rw [e8.1] at e9
  exact ⟨(V a.d.id).toNat, rho.v V, root.v V, table.v V, V a.a.id, V a.b.id, ⟨e1.2, e2, qk⟩, ⟨e4.2, e5, e6.2, e6.1.symm.trans e7⟩,
    ⟨e8.2, e9.2, e9.1⟩, decide_eq_true e10⟩

end

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- **A lane of the step region is a block**, and what the lanes after it return is the rest of the run. -/
theorem step_region (hs : IsComp H Q sponge) : RegionSatisfiesContract samasikaSpanBook sponge (spanContracts H Q) stepSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ e1 hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have htape : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ stepProg (fun r _ _ => ∃ tape,
    Run H Q ((a1 - 1#64).toNat + 1) (dgAt cs 0) (dgAt cs 4) (recAt mem (mem (V r.id)).1) tape ∧ outsAt mem (V r.id) = tape.words)
  rw [← hp, ← htape]
  unfold stepProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  bstep zero k0
  bstep one k1
  bstep two k2
  bstep three k3
  refine SemBWP.step (headAtM_bwp (by wlt)) ?_
  intro h _ _ _ ⟨_, hh, _⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := hh
  have hc := hh.clock
  have ⟨_, _, _, _⟩ := hc
  have hled := hh.ledger
  have ⟨_, _, _, _⟩ := hled
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro ledger _ _ _ ⟨_, hl', _⟩
  have ⟨_, _, _, _⟩ := hl'
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro taken _ _ _ ⟨_, htk, _⟩
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro t _ _ _ ⟨_, ht, _⟩
  have ⟨_, _, _, _⟩ := ht
  bfrag chainM_bwp hs _ (by dlt) (fun x m => (hh.blocks x m).mono (by omega)) with r₀ e1'
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (clockM_bwp (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) k0 k1) ?_
  intro cw' _ _ _ ⟨_, ⟨_, _⟩, ⟨e17, e18⟩, tick⟩
  bstep same e3
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with seed e4
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with stakes e5
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with nextStakes e6
  bstep cut e8
  refine SemBWP.step (locksM_bwp (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) e3 e8 k1) ?_
  intro lk _ _ _ ⟨_, ⟨_, _⟩, e7, e12⟩
  refine SemBWP.step (leadM_bwp hs (by wlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) k0 k1) ?_
  intro vw _ _ _ ⟨_, ⟨hv₁, hv₂⟩, drew⟩
  have ⟨_, _, _, _⟩ := hv₁
  have ⟨_, _, _, _⟩ := hv₂
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro early _ _ _ ⟨_, _, _, e9⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with mixed e10
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with nextSeed e11
  refine SemBWP.step (boundaryM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) k0) ?_
  intro bdy _ _ _ ⟨_, hbd, eb, qb⟩
  refine SemBWP.step (chainM_bwp hs _ (by dlt)
    (HW.Lt.blocks ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩)) ?_
  intro r₁ _ _ _ ⟨_, hr₁, e13⟩
  have ⟨_, _, _, _⟩ := hr₁
  have e13 := e13 rfl
  refine SemBWP.step (cellAtM_bwp (by wlt)) ?_
  intro nonce _ _ _ ⟨_, hnonce, _⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with base e19
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro m _ _ _ ⟨_, hm, e20⟩
  have ⟨_, _, _, _⟩ := hm
  have e20 := e20 rfl
  bstep sigs c6
  bstep chains c7
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro u _ _ _ ⟨_, _, e21, _⟩
  have e21 := e21 rfl rfl
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ho, e16⟩
  have ⟨_, _, _, _⟩ := ho
  bstep o₀ e15
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro tape' _ _ _ ⟨_, htp, e22⟩
  have ⟨_, _, _, _⟩ := htp
  have e22 := e22 rfl
  bstep p' c8
  bstep n' c9
  bstep more c10
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, e23, _⟩
  bstep last c11
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bfrag allocD_bwp (by dlt) with root e24
  bstep s3 q3
  bstep s2 q2
  bstep s1 q1
  bstep s0 q0
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, e25, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, e26⟩
  -- The block.
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  rw [HW.blocks_v, dw0 k0] at e1' e13
  rw [e3, maskOf_getLsbD_zero] at e4 e5 e6 e15 e16
  rw [e9, maskOf_getLsbD_zero, e8] at e11
  have sl : (HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vw.1, ledger, bdy⟩).clock.b = V t.a.id := tick.slot_
  have sm : (HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vw.1, ledger, bdy⟩).summary =
      step ssqParams H (h.v V).summary ⟨(V t.a.id).toNat, vw.1.v V, DW.v V (dwAt 2), taken.v V⟩ := by
    have ts := tick.stepDensity (h := h.v V) (h' := HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vw.1, ledger, bdy⟩)
    have ep : (V t.b.id).toNat = ssqParams.epochOf (V t.a.id).toNat := by rw [← e17]; exact tick.epoch
    have pl : (V t.c.id).toNat = (V t.a.id).toNat % ssqParams.slotsPerEpoch := by rw [← e18]; exact tick.place
    have cross : (ssqParams.epochOf (V t.a.id).toNat ≠ (h.v V).summary.epoch) ↔ ¬ V t.b.id = V h.clock.c.id := by
      rw [← ep, ← BitVec.toNat_inj]; exact Iff.rfl
    have range : ssqParams.inSeedRange (V t.a.id).toNat = decide ((V t.c.id).toNat < 688128) := by
      unfold Params.inSeedRange; rw [← pl]; rfl
    have nxt : (ssqParams.epochOf (V t.a.id).toNat = (h.v V).summary.epoch + 1) ↔ (V t.b.id).toNat = (V h.clock.c.id).toNat + 1 := by
      rw [← ep]; exact Iff.rfl
    have sc : ssqParams.seedCutoff = 688128 := rfl
    unfold step Params.parentEarly
    simp only [ts, range, cross, nxt]
    unfold Head.summary HW.v
    dsimp only
    rw [e4, e5, e6, e7, e11, e12, e10.1, eb]
    have bl : ∀ x : Dg, boundaryLeaf H x (V h.clock.a.id).toNat (V h.clock.b.id).toNat = H x ⟨V h.clock.a.id, V h.clock.b.id, 0#64, 0#64⟩ :=
      fun x => by simp [boundaryLeaf]
    by_cases c : V t.b.id = V h.clock.c.id <;> by_cases k : (V t.c.id).toNat < 688128 <;>
      by_cases w : ssqParams.subWindow (V h.clock.b.id).toNat < ssqParams.subWindow (V t.a.id).toNat <;>
      by_cases pk : (V h.clock.d.id).toNat < 688128 <;>
      by_cases nx : (V t.b.id).toNat = (V h.clock.c.id).toNat + 1 <;>
      simp [c, k, w, pk, nx, sc, Params.passes, bl, DW.v]
  have link : Link H Q (DW.v V (dwAt 2)) (r₁.v V) (h.v V)
      (HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vw.1, ledger, bdy⟩) (taken.v V) := by
    obtain ⟨i, drew⟩ := drew
    refine ⟨⟨e1'.2, e1'.1.symm.trans e2⟩, ⟨e13.2, e13.1.symm⟩, ?_, ?_, ?_, nonce.v V, e19.2, ?_, vw.2.v V, i, ?_, ?_⟩
    · rw [sl]; exact tick.later
    · rw [sl]; exact sm
    · rw [sl]; exact qb
    · rw [← e19.1]; exact e20.2
    · show Draw H Q (seed.v V) (stakes.v V) (cw'.1.v V).b (cw'.1.v V).c (cw'.1.v V).d (vw.1.v V) (vw.2.v V) i
      rw [tick.slot_, e17, e18]
      exact drew
    · dsimp only at e21
      rw [k2] at e21
      change WotsLeft H (V chains.id) (m.v V) (DW.v V ⟨zero, zero, zero, zero⟩) (vw.2.v V) (V zero.id) at e21
      rw [c7, dw0 k0, k0, e20.1, e19.1] at e21
      exact e21
  have tp : [h.ledger, ledger, o, (⟨o₀, zero, zero, zero⟩ : DW)].map (DW.v V) =
      tapeOf (h.v V) (HW.v V ⟨cw'.1, cw'.2, seed, nextSeed, stakes, nextStakes, lk.1, lk.2, vw.1, ledger, bdy⟩) (taken.v V) := by
    show [h.ledger.v V, ledger.v V, o.v V, (⟨V o₀.id, V zero.id, V zero.id, V zero.id⟩ : Dg)] =
      [h.ledger.v V, ledger.v V] ++ (if (cw'.1.v V).c = V h.clock.c.id then [Dg.zero, Dg.zero]
        else [taken.v V, ⟨(cw'.1.v V).c, 0#64, 0#64, 0#64⟩])
    rw [e16, e15, e17, k0, dw0 k0]
    by_cases c : V t.b.id = V h.clock.c.id
    · simp only [c, decide_true, ite_true]; rfl
    · simp only [c, decide_false, Bool.false_eq_true, ite_false]; rfl
  rw [tp] at e22
  rw [h2, k1] at c9
  rw [c10, maskOf_getLsbD_zero] at e26
  rw [e26]
  by_cases z : a1 - 1#64 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [c11, c10, c9, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    rw [c9]
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨tape'.v V, ?_, ?_⟩
    · show Run H Q ((0#64 : Word).toNat + 1) _ _ _ _
      refine Run.succ.2 ⟨r₁.v V, _, _, _, link, e22.2, ?_, e22.1.symm⟩
      rw [e25 tt]
      exact (e24 tt).symm
    · simp only [outsAt, List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e25 tt, q0 tt, q1 tt, q2 tt, q3 tt]
      rfl
  · have on : (V more.id).getLsbD 0 = true := by rw [c10, c9, maskOf_getLsbD_zero]; simp [z]
    have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    rw [c9]
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := e23 tt rfl
    dsimp only at c
    rw [k3] at c
    change ∃ tape, Run H Q ((V n'.id - 1#64).toNat + 1) (r₁.v V) (tape'.v V) (recAt mem (mem (V next.id)).1) tape ∧
      outsAt mem (V next.id) = tape.words at c
    obtain ⟨tapeEnd, run, outs⟩ := c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [c9, hj'] at run
    rw [e22.1] at run
    refine ⟨tapeEnd, ?_, outs⟩
    rw [hj]
    exact Run.succ.2 ⟨r₁.v V, _, _, _, link, e22.2, run⟩

/-- **The entry** hands the first block's lane the root before and an empty tape. -/
theorem span_region : RegionSatisfiesContract samasikaSpanBook sponge (spanContracts H Q) spanSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ spanProg (fun r _ _ => Spanned H Q (dgAt cs 0) (recAt mem (mem (V r.id)).1) (outsAt mem (V r.id)))
  rw [← hp]
  unfold spanProg
  dsimp only [W.toConsPtr]
  bstep zero k0
  bstep three k3
  bstep c h1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)
  intro ret _ _ _ ⟨_, _, e, _⟩
  have e := e rfl rfl
  dsimp only at e
  rw [k3] at e
  change ∃ tape, Run H Q ((V c.1.id - 1#64).toNat + 1) (DW.v V (dwAt 2)) (DW.v V ⟨zero, zero, zero, zero⟩)
    (recAt mem (mem (V ret.id)).1) tape ∧ outsAt mem (V ret.id) = tape.words at e
  obtain ⟨tape, run, outs⟩ := e
  rw [dw0 k0] at run
  exact ⟨(V c.1.id - 1#64).toNat, tape, run, outs⟩

#assert_std_axioms leadM_bwp step_region span_region

end PanZk.Zkvm.Samasika.Book
