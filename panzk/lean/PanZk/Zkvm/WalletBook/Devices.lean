-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.DeviceStep
import PanZk.Zkvm.WalletBook.Quorum
import PanZk.Zkvm.WalletBook.Keys
import PanZk.Zkvm.WalletBook.Slots

/-! # Region 24 checks the devices in force for every device-authorized step -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 3000000 in
theorem byDevices_region {book : SemBook} {sponge : SpongeRel} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (K : BookContracts book)
    (h17 : K 17 = quorumC H Q) (h18 : K 18 = slotsC H Q) (h24 : K 24 = stepC H Q) :
    RegionSatisfiesContract book sponge K byDevicesSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es _ _ hvc
  obtain ⟨bd, bfunds, _, _, bk, bs, br, bk', bs', br'⟩ := step_bounds
  obtain ⟨bra, brb, brc, brd⟩ := br
  unfold byDevicesProg oneIf
  mstep p hp
  mstep zero h0
  mstep one h1
  mstep a ha
  mstep p₁ hp₁
  mstep b hb
  mstep two h2
  mstep three h3
  mstep four h4
  mstep pays hpays
  mstep freezes hfreezes
  mstep thaws hthaws
  mstep rotates hrotates
  mstep cancels hcancels
  mstep known hknown
  mstep u htag
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hfunds⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hlive⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hfrozen⟩
  mstep e₁ he₁
  mstep ke hke
  mstep e₂ he₂
  mstep fe hfe
  mstep uk hkeOk
  mstep uf hfeOk
  mstep f₁ hf₁
  mstep f hf
  refine (sameD_bwp (br'.mono (by omega))
    (y := ⟨ke, fe, f, sw.rest.d⟩) (by constructor <;> dsimp only <;> omega)).step ?_
  intro _ _ _ _ ⟨_, hrest⟩
  mstep stays hstays
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (bk'.mono (by omega)) (bk.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, hkeys⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (newKeysM_bwp hs K h17 (by widx) (bk'.mono (by omega)) (bd.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, hnew⟩
  mstep clears hclears
  mstep same hsame
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (bs'.mono (by omega)) (bs.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, hslots⟩
  mstep no hno
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (slotsM_bwp K h18 (by widx) (by widx) (bs.mono (by omega)) (bs'.mono (by omega))
    (c := ⟨clears, no, no, zero, zero, zero, zeroD zero, zero, zero⟩)
    (by constructor <;> first | (dsimp only; omega) | (constructor <;> dsimp only [zeroD] <;> omega))).weaken ?_
  intro _ _ _ _ ⟨_, hclear⟩
  refine (digestAt_bwp (by widx)).step ?_
  intro q _ _ _ ⟨_, bq, _⟩
  obtain ⟨bqa, bqb, bqc, _⟩ := bq
  mstep need hneed
  refine (hashD_bwp hs (x := zeroD zero) (y := ⟨q.a, q.b, q.c, zero⟩)
    (by constructor <;> dsimp only [zeroD] <;> omega)
    (by constructor <;> dsimp only <;> omega)).step ?_
  intro head _ _ _ ⟨_, bhead, hhead⟩
  mstep l hl
  refine (listM_bwp K h17 (by widx) (by widx) (bhead.mono (by omega))
    (bk.mono (by omega)) (by widx) (bd.mono (by omega)) (by widx) (by widx)).step ?_
  intro _ _ _ _ ⟨_, hlist⟩
  refine .pure fun _ _ _ => ?_
  rw [h24]
  intro roots d funds slot P s keys' slots' rest' st hc asked
  obtain ⟨ed, efunds, _, _, ek, eslots, er, ek', eslots', er'⟩ := step_fields hvc hc
  have era : V sw.rest.a.id = (restOf s).a := congrArg Dg.a er
  have erb : V sw.rest.b.id = (restOf s).b := congrArg Dg.b er
  have erc : V sw.rest.c.id = (restOf s).c := congrArg Dg.c er
  have erd : V sw.rest.d.id = (restOf s).d := congrArg Dg.d er
  have ez : (zeroD zero).v V = Dg.zero := by simp only [zeroD, DW.v, h0]; rfl
  obtain ⟨eh, qh⟩ := hhead rfl
  rw [ez] at eh qh
  have guardEq : (⟨q.a, q.b, q.c, zero⟩ : DW).v V =
      ⟨V q.a.id, V q.b.id, V q.c.id, 0#64⟩ := by simp only [DW.v, h0]
  rw [guardEq] at eh qh
  have signed := (hlist rfl roots).2
  rw [eh, ek, ed, hno, maskOf_getLsbD_zero] at signed
  obtain ⟨hk, hfk, ap, hsig⟩ := signed.devices nb qh st.state.1 st.asked.keyset rfl
  rw [hknown, h4, maskOf_getLsbD_zero, decide_eq_true_eq] at htag
  rw [h0] at hpays
  rw [h1] at hfreezes
  rw [h2] at hthaws
  rw [h3] at hrotates
  rw [h4] at hcancels
  simp only [efunds, hpays, hthaws, maskOf_getLsbD_zero, Bool.true_and, decide_eq_true_eq,
    erc, h0, h1] at hfunds hlive hfrozen
  simp only [hrotates, hfreezes, hthaws, maskOf_getLsbD_zero, decide_eq_true_eq,
    h0, h1] at he₁ he₂ hf₁ hneed
  rw [era, he₁] at hke
  rw [erb, he₂] at hfe
  rw [hke, era] at hkeOk
  rw [hfe, erb] at hfeOk
  have hr := hrest rfl
  rw [er'] at hr
  simp only [DW.v, hke, hfe, hf, hf₁, hfreezes, maskOf_getLsbD_zero,
    decide_eq_true_eq, h1, erc, erd] at hr
  refine devices_step (kind := V a.1.id) (ap := ap) st asked htag hfunds hlive hfrozen
    hkeOk hfeOk hr ?_ ?_ ?_ ?_ ?_
  · intro hn
    rw [← ek', ← ek]
    apply hkeys
    simp [hstays, hrotates, maskOf_not_eq, hn]
  · intro he
    have hn := hnew (by simp [hrotates, he]) roots
    rw [ek'] at hn
    exact hn.sound
  · intro hn
    rw [← eslots', ← eslots]
    apply hslots
    simpa [hsame, hclears, hrotates, hcancels, BitVec.getLsbD_not, BitVec.getLsbD_or] using hn
  · intro hc
    have hyes : (V clears.id).getLsbD 0 = true := by
      simpa [hclears, hrotates, hcancels, BitVec.getLsbD_or] using hc
    have run := hclear (by simp only [hyes, Bool.true_and])
    have hlen : (V sw.rest.d.id).toNat = s.slots.length := by
      rw [erd]; exact w64_toNat st.state.2.2.2.1
    simp only [hlen, eslots, eslots', CW.v, hyes, hno, maskOf_getLsbD_zero, h0, ez] at run
    exact SlotsRel.clear nb st.asked.slots run
  · rw [hneed] at hsig
    split at hsig
    · rename_i eq; simpa [eq, hfk] using hsig
    · rename_i ne; simpa [ne, hk] using hsig

#assert_std_axioms byDevices_region

end PanZk.Zkvm.WalletBook
