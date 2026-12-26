-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Rules
import PanZk.Zkvm.WalletBook.Tell

/-!
# Executing a recovery formula

The formula region returns the bit for a node. A threshold recursively calls
the children region, which threads the preorder digest and accumulates bits.
Each call consumes the result written to the heap by the preceding call.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {book : SemBook} {sponge : SpongeRel} {H : Comp} {Q : Asked}

set_option maxHeartbeats 1000000 in
theorem kids_region (K : BookContracts book) (h22 : K 22 = formC H Q) (h23 : K 23 = kidsC H Q) :
    RegionSatisfiesContract book sponge K kidsSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ _ e1 hvc
  rw [h23]
  unfold kidsProg
  mstep p hp
  mstep n hn
  mstep el hel
  mstep r hr
  mstep g hg
  mstep c hc
  mstep one h1
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega)).step ?_
  intro e _ _ _ ⟨_, be, hcall, _⟩
  refine (tellM_bwp be).step ?_
  intro t _ _ _ ⟨_, bt, bn, ba, ht, _⟩
  mstep c' hc'
  mstep n' hn'
  mstep more hmore
  mstep last hlast
  mstep ks hks
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  obtain ⟨_, _, _, _⟩ := ba
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).weaken ?_
  intro u _ _ _ ⟨_, bu, htail, _⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (toldM_bwp (by widx) (by widx) ⟨by widx, by widx, by widx, by widx⟩).weaken ?_
  intro v _ _ _ ⟨_, bv, hv⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  intro acc el₀ r₀ g₀ c₀ hcarry hpos
  subst cs
  have hacc : (dwAt 2).v V = acc :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have eel : V el.id = el₀ := hel.trans (hvc 4 (by decide))
  have er : V r.id = r₀ := hr.trans (hvc 5 (by decide))
  have eg : V g.id = g₀ := hg.trans (hvc 6 (by decide))
  have ec : V c.id = c₀ := hc.trans (hvc 7 (by decide))
  have ec' : V c'.id = c₀ + V t.1.id := by rw [hc', ec]
  have en' : V n'.id = a1 - 1#64 := by rw [hn', hn, e1, h1]
  have call := hcall rfl rfl
  rw [hk, show cForm.toNat = 22 from rfl, h22, eel] at call
  obtain ⟨_, _, _, read, child⟩ := call ((dwAt 2).v V) (V r.id) (V g.id) rfl
  obtain ⟨rfl, rfl, rfl⟩ := read.unique (ht rfl)
  rw [hacc, er, eg] at child
  by_cases z : V n'.id = 0#64
  · have off : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero]; simp [z]
    have on : (true && (V last.id).getLsbD 0) = true := by rw [hlast, BitVec.getLsbD_not, off]; rfl
    have ha : a1 = 1#64 := by rw [← BitVec.sub_add_cancel a1 1#64, ← en', z, BitVec.zero_add]
    simp only [hout, off, Bool.false_eq_true, ite_false, ha]
    refine ⟨_, _, _, hv on, ?_⟩
    rw [ec']
    exact .last child
  · have on : (V more.id).getLsbD 0 = true := by rw [hmore, maskOf_getLsbD_zero]; simp [z]
    have call' := htail (by rw [on]; rfl) rfl
    rw [hks, show cKids.toNat = 23 from rfl, h23] at call'
    obtain ⟨_, _, _, read', tail⟩ :=
      call' (t.2.2.v V) (V el.id) (V r.id) (V g.id) (V c'.id) rfl z
    rw [eel, er, eg, ec', en'] at tail
    simp only [hout, on, ite_true]
    exact ⟨_, _, _, read', .more hpos child tail⟩

set_option maxHeartbeats 1800000 in
theorem form_region (hs : IsComp H Q sponge) (K : BookContracts book)
    (h22 : K 22 = formC H Q) (h23 : K 23 = kidsC H Q) :
    RegionSatisfiesContract book sponge K formSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ _ e1 hvc
  rw [h22]
  unfold formProg oneIf
  mstep p hp
  mstep el hel
  mstep r hr
  mstep g hg
  mstep zero h0
  mstep one h1
  mstep two h2
  refine (digestAt_bwp (by widx)).step ?_
  intro b _ _ _ ⟨_, bb, _⟩
  mstep next hnext
  refine (hashD_bwp hs ⟨by dsimp only [dwAt]; omega, by dsimp only [dwAt]; omega,
    by dsimp only [dwAt]; omega, by dsimp only [dwAt]; omega⟩ (bb.mono (by omega))).step ?_
  intro mid _ _ _ ⟨_, bm, hhash⟩
  obtain ⟨_, _, _, _⟩ := bb
  mstep is0 hi0
  mstep is1 hi1
  mstep is2 hi2
  mstep k₁ hk₁
  mstep kind hkind
  mstep uReq hreq
  mstep there hthere
  mstep reads hreads
  mstep addr haddr
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_consReadW (by widx)).weaken ?_
  intro said _ _ _ ⟨_, bs, _, hsaid, hnone⟩
  mstep late hlate
  mstep v₁ hv₁
  mstep some_ hsome
  mstep calls hcalls
  mstep kk hkk
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  obtain ⟨_, _, _, _⟩ := bm
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro e _ _ _ ⟨_, be, hcall, _⟩
  refine (tellM_bwp be).weaken ?_
  intro t _ _ _ ⟨_, bt, bn, ba, ht, hzero⟩
  mstep enough henough
  mstep v₂ hv₂
  mstep u hu
  mstep v hv
  mstep ptr hptr
  refine (muxD_bwp (by widx) (ba.mono (by omega)) ⟨by widx, by widx, by widx, by widx⟩).step ?_
  intro acc' _ _ _ ⟨_, ba', hacc'⟩
  refine (toldM_bwp (by widx) (by widx) ba').weaken ?_
  intro ret _ _ _ ⟨_, _, hret⟩
  intro acc r₀ g₀ hcarry
  subst cs
  have hacc : (dwAt 2).v V = acc :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have er : V r.id = r₀ := hr.trans (hvc 4 (by decide))
  have eg : V g.id = g₀ := hg.trans (hvc 5 (by decide))
  have eel : V el.id = a1 := hel.trans e1
  obtain ⟨em, hq⟩ := hhash rfl
  rw [hacc] at em hq
  refine ⟨_, _, _, hret rfl, ?_⟩
  simp only [hkind, hk₁, hi0, hi1, hi2, h0, h1, h2, BitVec.getLsbD_or, maskOf_getLsbD_zero,
    Bool.or_eq_true, decide_eq_true_eq] at hreq
  have hwhen : (V calls.id).getLsbD 0 =
      (decide (V b.a.id = 2#64) && decide (V b.c.id ≠ 0#64)) := by
    rw [hcalls, hi2, h2, hsome, BitVec.getLsbD_and, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
  have ev : V v.id = if V b.a.id = 0#64 then V said.1.id else if V b.a.id = 1#64 then
      (if (V b.b.id).toNat ≤ a1.toNat then 1#64 else 0#64) else
      (if (V b.b.id).toNat ≤ (V t.1.id).toNat then 1#64 else 0#64) := by
    simp only [hv, hu, hv₁, hv₂, hi0, hi1, hlate, henough, h0, h1, eel,
      maskOf_getLsbD_zero, decide_eq_true_eq]
  rw [hacc', hwhen, ev]
  rcases hreq with (ha | ha) | ha
  · have esaid : V said.1.id =
        if (V b.b.id).toNat < g₀.toNat then (mem (r₀ + V b.b.id)).1 else 0#64 := by
      have readsIf : (true && (V reads.id).getLsbD 0) = decide ((V b.b.id).toNat < g₀.toNat) := by
        simp only [hreads, hi0, h0, ha, hthere, eg, BitVec.getLsbD_and,
          maskOf_getLsbD_zero, decide_true, Bool.true_and]
      split
      · next lt =>
          have hs' := (hsaid (readsIf.trans (decide_eq_true lt))).1
          dsimp only [W.toConsPtr] at hs'
          rw [hs', haddr, er]
      · next ge => exact (hnone (readsIf.trans (decide_eq_false ge))).1
    simp [ha, em, esaid]
    simpa only [DW.v, BitVec.lt_def] using
      (FormRun.guardian (mem := mem) (H := H) (el := a1) (r := r₀) (g := g₀) hq ha)
  · simp [ha, em]
    simpa only [DW.v, BitVec.le_def] using
      (FormRun.after (mem := mem) (H := H) (el := a1) (r := r₀) (g := g₀) hq ha)
  · by_cases z : V b.c.id = 0#64
    · have ez := hzero (by rw [hwhen]; simp [z])
      simp [ha, z, em, ez]
      simpa [DW.v, BitVec.le_def] using
        (FormRun.empty (mem := mem) (H := H) (el := a1) (r := r₀) (g := g₀) hq ha z)
    · have on : (V calls.id).getLsbD 0 = true := by rw [hwhen]; simp [ha, z]
      have enabled : (true && (V calls.id).getLsbD 0) = true := by rw [on]; rfl
      have call := hcall enabled rfl
      rw [hkk, show cKids.toNat = 23 from rfl, h23] at call
      obtain ⟨_, _, _, read, kids⟩ := call (mid.v V) (V el.id) (V r.id) (V g.id) (V zero.id) rfl z
      obtain ⟨rfl, rfl, rfl⟩ := read.unique (ht enabled)
      rw [em, eel, er, eg, h0] at kids
      simp [z, ha]
      simpa only [DW.v, BitVec.le_def] using (FormRun.thr hq ha kids)

#assert_std_axioms form_region kids_region

end PanZk.Zkvm.WalletBook
