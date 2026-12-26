-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Step
import PanZk.Zkvm.WalletBook.FormMeaning
import PanZk.Zkvm.WalletBook.SlotMeaning
import PanZk.Zkvm.WalletBook.Policy
import PanZk.Zkvm.WalletBook.Slots
import PanZk.Zkvm.WalletBook.GuardContract
import PanZk.Zkvm.WalletBook.Tell

/-!
# Finishing a recovery request (region 26)

The slot scan identifies the request, including its lane, time and new keys.
The release scan checks the bits that the formula reads for that lane.
The two unsigned checks on the due time exclude wraparound before the
subtraction used by the formula. Finishing clears every request.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Request Approval standing clearSlots)
open PanZk.Bushel.GuardedWallet (Policy State Move makes makes_some next RequestFits)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

private theorem request_in {H : Comp} {Q : Asked} {P : Policy} {s : State} {c : Dg}
    (st : Stands H Q P s c) {i : Nat} {r : Request} (hr : standing s.slots i = some r) :
    RequestFits r 32 ∧ KeysetIn H Q r.newKeyset := by
  unfold standing at hr
  cases h : s.slots[i]? with
  | none => simp [h] at hr
  | some x =>
    rw [h] at hr
    have hm := List.mem_of_getElem? h
    have hx : r ∈ x.request := hr
    exact ⟨(st.state.2.2.2.2 x hm).2 r hx, st.asked.requests x hm r hx⟩

private theorem due_time {posted delay : Nat} {slot : Word}
    (hp : posted < 256 ^ 8) (hd : delay < 256 ^ 8)
    (h₁ : (w64 posted).toNat ≤ (w64 posted + w64 delay).toNat)
    (h₂ : (w64 posted + w64 delay).toNat ≤ slot.toNat) :
    posted + delay ≤ slot.toNat ∧ (slot - w64 posted).toNat = slot.toNat - posted := by
  have h₃ := Nat.le_trans h₁ h₂
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h₃), w64_toNat hp]
  rw [BitVec.toNat_add, w64_toNat hp, w64_toNat hd] at h₁ h₂
  exact ⟨by omega, rfl⟩

private theorem epoch_fits {i : Nat} (hi : i < 256 ^ 8)
    (hne : w64 i + 1#64 ≠ 0#64) : i + 1 < 256 ^ 8 := by
  have h := (w64 i + 1#64).isLt
  rw [succ_word hne, w64_toNat hi] at h
  exact h

private theorem guardians_finish {H : Comp} {Q : Asked} {P : Policy} {s : State}
    {d keys' slots' rest' : Dg} {slot i lane posted r : Word} {mem : Heap}
    (nb : ¬ Broken H Q) (st : Stands H Q P s (commit H P s))
    (outer : ChainIn H Q Dg.zero [chain H (policyBlocks H P), keys', slots', rest', walletTag])
    (inc : w64 s.keysetEpoch + 1#64 ≠ 0#64)
    (er : rest' = ⟨w64 s.keysetEpoch + 1#64, (restOf s).b, (restOf s).c, (restOf s).d⟩)
    (lt : i.toNat < (w64 s.slots.length).toNat)
    (slots : SlotsRel H Q (w64 s.slots.length).toNat Dg.zero Dg.zero
      (chain H (s.slots.flatMap (slotBlocks H))) slots'
      ⟨true, false, true, i, lane, posted, keys', 0#64, 0#64⟩)
    (h₁ : posted.toNat ≤ (posted + w64 P.delay).toNat)
    (h₂ : (posted + w64 P.delay).toNat ≤ slot.toNat)
    (hz : w64 P.guardians.length = 0#64 → chain H (P.guardians.flatMap guardianBlocks) = Dg.zero)
    (hcall : w64 P.guardians.length ≠ 0#64 → ∃ p ret, guardC H Q mem p (w64 P.guardians.length)
      (Dg.zero.words ++ ((chain H (P.guardians.flatMap guardianBlocks)).words ++ [lane, r])) ret)
    (run : FormRun mem H Q (slot - posted) r (w64 P.guardians.length) Dg.zero
      (chain H (formulaBlocks P.recovery)) 1#64) :
    ∃ (t : State) (m : Move) (ap : Approval),
      makes pq P slot.toNat (signedBytes d) false s m ap = some t ∧
      Stands H Q P t (chain H [chain H (policyBlocks H P), keys', slots', rest', walletTag]) := by
  rw [w64_toNat st.state.2.2.2.1] at lt slots
  obtain ⟨qsl, esl, req, there, rlane, rat, ekeys⟩ := SlotsRel.finish nb st.asked.slots lt slots
  obtain ⟨fit, qk⟩ := request_in st there
  subst lane posted
  obtain ⟨late, elapsed⟩ := due_time fit.2.1 st.policy.2.2.2 h₁ h₂
  obtain ⟨rels, bits⟩ := guard_sound nb st.policy st.asked.guardians rfl hz hcall
  rw [w64_toNat fit.1] at bits
  have ok := form_sound nb st.policy st.asked.recovery bits run
  rw [elapsed] at ok
  refine ⟨finished s req, .finish i.toNat rels, [], makes_some.2 ⟨.inr rfl, rfl, ?_⟩, ?_⟩
  · simp only [next, there, late, ok, and_self, ite_true, finished]
  · have len : (clearSlots s.slots).length = s.slots.length := List.length_map _
    refine stands_after st outer ?_ len qk (clearSlots_asked H Q s.slots) qsl ekeys.symm esl ?_
    · exact ⟨fit.2.2, epoch_fits st.state.2.1 inc, st.state.2.2.1,
        by rw [show (finished s req).slots = clearSlots s.slots from rfl, len]; exact st.state.2.2.2.1,
        clearSlots_fits st.state.2.2.2.2⟩
    · rw [er]
      simp only [restOf, finished, len, w64_add]
      rfl

private theorem succW_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {one x : W .u64}
    (b₁ : one.id < n) (bx : x.id < n) :
    SemBWP mem sponge CallOk V g true n es (succW one x) (fun y n' _ =>
      n ≤ n' ∧ y.id < n' ∧ V y.id = V x.id + V one.id ∧ V y.id ≠ 0#64) := by
  unfold succW
  mstep y hy
  mstep ok hok
  mstep req hr
  rw [hok, maskOf_getLsbD_zero] at hr
  exact .pure fun _ _ _ => ⟨by omega, by omega, hy, of_decide_eq_true hr⟩

set_option maxHeartbeats 1200000 in
theorem byGuardians_region {book : SemBook} {sponge : SpongeRel} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (K : BookContracts book)
    (h18 : K 18 = slotsC H Q) (h19 : K 19 = guardC H Q) (h22 : K 22 = formC H Q)
    (h26 : K 26 = stepC H Q) :
    RegionSatisfiesContract book sponge K byGuardiansSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es _ _ hvc
  rw [h26]
  obtain ⟨_, bf, bs, bp, _, bl, ⟨ba, bb, bc, bd⟩, bk', bl', br'⟩ := step_bounds
  unfold byGuardiansProg
  mstep p hp
  mstep zero h0
  mstep one h1
  mstep yes hy
  mstep no hn
  mstep still hstill
  mstep req hreq
  mstep a ha
  mstep p₁ hp₁
  mstep b hb
  mstep p₂ hp₂
  mstep c hc
  mstep p₃ hp₃
  mstep r hr
  refine (succW_bwp (by widx) (by widx)).step ?_
  intro ke _ _ _ ⟨_, _, hke, hkne⟩
  refine (sameD_bwp (br'.mono (by omega)) (by constructor <;> dsimp only <;> omega)).step ?_
  intro _ _ _ _ ⟨_, hrest⟩
  mstep lt hlt
  refine (slotsM_bwp K h18 (by widx) (by widx) (bl.mono (by omega)) (bl'.mono (by omega))
    (by constructor <;> dsimp only <;> first | exact bk'.mono (by omega) | omega)).step ?_
  intro _ _ _ _ ⟨_, hslots⟩
  refine (policyM_bwp hs nb (by widx) (bp.mono (by omega))).step ?_
  intro pol _ _ _ ⟨_, bg, _, bform, bn, hpol⟩
  have bcount := bn.a
  have bdelay := bn.c
  mstep due hdue
  mstep le₁ h₁
  mstep le₂ h₂
  mstep el hel
  mstep some_ hsome
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx) (by
    simp only [DW.wires, zeroD, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    have ⟨_, _, _, _⟩ := bg
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩)).weaken ?_
  intro ret _ _ _ ⟨_, _, hcall, _⟩
  mstep none_ hnone
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (bg.mono (by omega)) (by constructor <;> dsimp only [zeroD] <;> omega)).weaken ?_
  intro _ _ _ _ ⟨_, hempty⟩
  mstep kf hkf
  refine (bwp_callW (by widx) (by widx) (by widx) (by
    simp only [DW.wires, zeroD, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)).step ?_
  intro e _ _ _ ⟨_, be, hform, _⟩
  refine (tellM_bwp be).step ?_
  intro t _ _ _ ⟨_, _, _, bt, ht, _⟩
  refine (sameD_bwp bt (bform.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hf⟩
  mstep eq heq
  refine .pure fun _ _ _ => ?_
  intro _ d funds slot P s keys' slots' rest' st hcs outer
  obtain ⟨_, ef, eslot, ep, _, esl, er, ek', esl', er'⟩ := step_fields hvc hcs
  obtain ⟨eg, _, eform, en, _, ed⟩ := hpol rfl P s st ep
  rw [hstill, ef, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true'] at hreq
  rw [hreq]
  have ea : V sw.rest.a.id = w64 s.keysetEpoch := congrArg Dg.a er
  have eb : V sw.rest.b.id = (restOf s).b := congrArg Dg.b er
  have ec : V sw.rest.c.id = (restOf s).c := congrArg Dg.c er
  have esz : V sw.rest.d.id = w64 s.slots.length := congrArg Dg.d er
  have ez : (zeroD zero).v V = Dg.zero := Dg.ext h0 h0 h0 h0
  rw [ea, h1] at hke
  rw [hke] at hkne
  rw [esz] at hlt
  rw [hdue, ed] at h₁ h₂
  rw [eslot] at h₂
  have slots := hslots rfl
  simp only [CW.v, hy, hn, maskOf_getLsbD_zero, ek', esz, esl, esl', h0] at slots
  refine guardians_finish (mem := mem) (r := V c.2.id) nb st outer hkne
    (er'.symm.trans ((hrest rfl).trans (Dg.ext hke eb ec esz))) hlt slots h₁ h₂ ?_ ?_ ?_
  · intro hnil
    have off : (true && (V none_.id).getLsbD 0) = true := by
      rw [hnone, hsome, en, hnil]; rfl
    exact eg.symm.trans ((hempty off).trans ez)
  · intro hne
    have on : (true && (V some_.id).getLsbD 0) = true := by
      rw [hsome, en, maskOf_getLsbD_zero]; simp [hne]
    have h := hcall on rfl
    dsimp only at h
    rw [hk, show cGuard.toNat = 19 from rfl, h19, en] at h
    refine ⟨V b.2.id, V ret.id, ?_⟩
    rw [← eg, ← ez]
    exact h
  · have h := hform rfl rfl
    dsimp only at h
    rw [hkf, show cForm.toNat = 22 from rfl, h22, hel, eslot] at h
    obtain ⟨v, _, acc, told, run⟩ := h ((zeroD zero).v V) (V c.2.id) (V pol.2.2.2.a.id) rfl
    obtain ⟨ev, _, eacc⟩ := told.unique (ht rfl)
    rw [en, ez, ev, heq, h1, eacc, hf rfl, eform] at run
    exact run

#assert_std_axioms byGuardians_region

end PanZk.Zkvm.WalletBook
