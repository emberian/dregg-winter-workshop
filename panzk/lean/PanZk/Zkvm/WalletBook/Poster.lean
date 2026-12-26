-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Step
import PanZk.Zkvm.WalletBook.Policy
import PanZk.Zkvm.WalletBook.Quorum
import PanZk.Zkvm.WalletBook.Keys
import PanZk.Zkvm.WalletBook.Slots
import PanZk.Zkvm.WalletBook.SlotMeaning

/-!
# A poster can put a request only in its own slot

Region 25 uses one index three times, as the sole allowed signer in the policy's
poster list, the slot being replaced and the initial summand in the request's lane.
The new devices are committed in the request. The devices in force do not change.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Approval postSlot)
open PanZk.Bushel.GuardedWallet (Policy State Move makes makes_some signedOk next)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

private theorem poster_step {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    {P : Policy} {s : State} (st : Stands H Q P s (commit H P s))
    {d keys' slots' rest' newKeys : Dg} {funds : Bool} {slot i lane count n : Word}
    (still : funds = false) (keep : keys' = chain H (keysetBlocks s.keyset))
    (rest : rest' = restOf s) (fresh : NewKeys H Q newKeys d)
    (signed : SignedList H Q n Dg.zero (chain H (P.posters.flatMap fun p => [dgB p]))
      0#64 1#64 d i true)
    (lt : i.toNat < s.slots.length)
    (run : SlotsRel H Q s.slots.length Dg.zero Dg.zero (chain H (s.slots.flatMap (slotBlocks H)))
      slots' ⟨false, true, false, i, lane, slot, newKeys, count, i⟩)
    (asked : ChainIn H Q Dg.zero [chain H (policyBlocks H P), keys', slots', rest', walletTag]) :
    ∃ (t : State) (m : Move) (ap : Approval),
      makes pq P slot.toNat (signedBytes d) funds s m ap = some t ∧
      Stands H Q P t (chain H [chain H (policyBlocks H P), keys', slots', rest', walletTag]) := by
  obtain ⟨ks, good, fits, keysIn, rfl⟩ := fresh.sound
  obtain ⟨pk, ap, here, ok⟩ := signed.poster nb st.policy st.asked.posters rfl
  obtain ⟨slotsIn, eq, len, fits', req⟩ :=
    SlotsRel.post nb st.asked.slots st.state.2.2.2.2 st.asked.requests fits keysIn lt st.state.2.2.2.1 run
  let t := { s with slots := postSlot s.slots i.toNat ks slot.toNat }
  refine ⟨t, .post i.toNat ks, ap, makes_some.mpr ⟨.inr still, ?_, ?_⟩, ?_⟩
  · simpa only [signedOk, here] using ok
  · simp [next, good, t]
  · have ft : t.Fits 32 := ⟨st.state.1, st.state.2.1, st.state.2.2.1,
      by rw [show t.slots.length = s.slots.length from len]; exact st.state.2.2.2.1, fits'⟩
    exact stands_after st asked ft len st.asked.keyset req slotsIn keep eq
      (by simp only [rest, restOf, t, len])

set_option maxHeartbeats 1200000 in
theorem byPoster_region {book : SemBook} {sponge : SpongeRel} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (K : BookContracts book)
    (h17 : K 17 = quorumC H Q) (h18 : K 18 = slotsC H Q) (h25 : K 25 = stepC H Q) :
    RegionSatisfiesContract book sponge K byPosterSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es _ _ hvc
  rw [h25]
  obtain ⟨bd, bf, bs, bp, bk, bl, br, bk', bl', br'⟩ := step_bounds
  have bn := br.d
  unfold byPosterProg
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
  mstep e he
  refine (digestAt_bwp (by widx)).step ?_
  intro keys _ _ _ ⟨_, bkeys, _⟩
  refine (sameD_bwp (br'.mono (by omega)) (br.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hrest⟩
  refine (sameD_bwp (bk'.mono (by omega)) (bk.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hkeys⟩
  refine (newKeysM_bwp hs K h17 (by widx) (bkeys.mono (by omega)) (bd.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hnew⟩
  refine (policyM_bwp hs nb (by widx) (bp.mono (by omega))).step ?_
  intro pol _ _ _ ⟨_, _, bposters, _, bnum, hpol⟩
  refine (listM_bwp K h17 (by widx) bnum.b
    (by constructor <;> dsimp only [zeroD] <;> omega) bposters (by widx)
    (bd.mono (by omega)) (by widx) (by widx)).step ?_
  intro _ _ _ _ ⟨_, hlist⟩
  mstep lt hlt
  refine (slotsM_bwp K h18 (by widx) (by widx) (bl.mono (by omega)) (bl'.mono (by omega))
    (by constructor <;> dsimp only <;> first | exact bkeys.mono (by omega) | omega)).step ?_
  intro _ _ _ _ ⟨_, hslots⟩
  refine .pure fun _ _ _ => ?_
  intro roots d funds slot P s keys' slots' rest' st hcs asked
  obtain ⟨ed, ef, eslot, ep, ek, el, er, ek', el', er'⟩ := step_fields hvc hcs
  have en : (V sw.rest.d.id).toNat = s.slots.length :=
    (congrArg (fun x : Dg => x.d.toNat) er).trans (w64_toNat st.state.2.2.2.1)
  rw [hstill, ef, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true'] at hreq
  have fresh := hnew rfl roots
  rw [ed] at fresh
  have posters := (hpol rfl P s st ep).2.1
  have signed := (hlist rfl roots).2
  have ez : (zeroD zero).v V = Dg.zero := Dg.ext h0 h0 h0 h0
  rw [ez, posters, h1, ed, hy, maskOf_getLsbD_zero] at signed
  rw [en] at hlt
  have run := hslots rfl
  simp only [CW.v, hn, hy, maskOf_getLsbD_zero, eslot, en, el, el'] at run
  exact poster_step nb st hreq (ek'.symm.trans ((hkeys rfl).trans ek))
    (er'.symm.trans ((hrest rfl).trans er)) fresh signed hlt run asked

#assert_std_axioms byPoster_region

end PanZk.Zkvm.WalletBook
