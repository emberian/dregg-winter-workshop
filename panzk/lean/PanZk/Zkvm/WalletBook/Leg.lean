-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Rules
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-!
# Opening the leg and checking the caller of a wallet step

Entry region 0 authenticates the leg, both outer commitments, and the table of
roots used by every device signature. A dynamic call to any region from 24 on
has the same step contract. The returned pointer names the input digest again.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.GuardedWallet (moving)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false
set_option maxRecDepth 4096

def legC (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs ret =>
  ∀ d : Dg, cs = d.words → Says H Q pq d ∧ hashRec mem (mem ret).1 = d.words ∧ (mem ret).2 = 0#64

private theorem leg_says {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    {mem : Heap} (ht : RootsOk mem cRoots)
    {d tx key com before vk inst policy keys slots rest keys' slots' rest' : Dg}
    {d0 a d1 nonce slot arg ret : Word}
    (q : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot))
    (e : d = chain H (legOf tx key com d0 a d1 before vk inst nonce slot))
    (qb : ChainIn H Q Dg.zero [policy, keys, slots, rest, walletTag])
    (eb : before = chain H [policy, keys, slots, rest, walletTag])
    (qa : ChainIn H Q Dg.zero [policy, keys', slots', rest', walletTag])
    (ea : com = chain H [policy, keys', slots', rest', walletTag])
    (step : stepC H Q mem arg 0#64
      (stepWords d (moving (deltasOf d0 a d1)) slot policy keys slots rest keys' slots' rest') ret) :
    Says H Q pq d := by
  refine ⟨tx, key, com, d0, a, d1, before, vk, inst, nonce, slot, q, e, ?_⟩
  intro P s st
  have opening := chain_eq nb qb st.asked.all (eb.symm.trans st.is)
  change [policy, keys, slots, rest, walletTag] = [chain H (policyBlocks H P),
    chain H (keysetBlocks s.keyset), chain H (s.slots.flatMap (slotBlocks H)), restOf s, walletTag] at opening
  simp only [List.cons.injEq, and_true] at opening
  obtain ⟨rfl, rfl, rfl, rfl⟩ := opening
  rw [ea]
  exact step ht d _ slot P s keys' slots' rest' (st.is ▸ st) rfl qa

private theorem moves_iff (d0 a d1 : Word) :
    (decide (d0 ≠ 0#64) || (decide (a ≠ 0#64) && decide (d1 ≠ 0#64))) = moving (deltasOf d0 a d1) := by
  apply Bool.eq_iff_iff.mpr
  by_cases ha : a = 0#64 <;> simp [deltasOf, moving, ha]

private theorem sw_bound {n : Nat} {s : SW}
    (hd : s.d.Lt n) (hf : s.funds.id < n) (ht : s.slot.id < n)
    (hp : s.policy.Lt n) (hk : s.keys.Lt n) (hs : s.slots.Lt n) (hr : s.rest.Lt n)
    (hk' : s.keys'.Lt n) (hs' : s.slots'.Lt n) (hr' : s.rest'.Lt n) :
    ∀ w ∈ s.wires, w.id < n := by
  have wires {x : DW} (h : x.Lt n) : ∀ w ∈ x.wires, w.id < n := by
    simp only [DW.wires, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨h.a, h.b, h.c, h.d⟩
  simp only [SW.wires, List.forall_mem_append]
  exact ⟨wires hd, by simp [hf, ht], wires hp, wires hk, wires hs, wires hr, wires hk', wires hs', wires hr'⟩

private theorem sw_map (V : Nat → Word) (s : SW) (funds : Bool) (hf : V s.funds.id = maskOf funds) :
    s.wires.map (fun w => V w.id) = stepWords (s.d.v V) funds (V s.slot.id)
      (s.policy.v V) (s.keys.v V) (s.slots.v V) (s.rest.v V) (s.keys'.v V) (s.slots'.v V) (s.rest'.v V) := by
  rw [stepWords, ← hf]
  rfl

set_option maxHeartbeats 2400000 in
theorem leg_region {book : SemBook} {sponge : SpongeRel} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (K : BookContracts book)
    (h0 : K 0 = legC H Q) (h2 : K 2 = zetaC) (hstep : ∀ i, 24 ≤ i → K i = stepC H Q) :
    RegionSatisfiesContract book sponge K legSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h0]
  unfold legProg
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro zero n₀ _ _ ⟨_, iz, _, hz⟩
  have zlt : (zeroD zero).Lt n₀ := ⟨iz, iz, iz, iz⟩
  mstep one ho
  bfrag (digestAt_bwp (by wlt)) with tx htx
  bfrag (digestAt_bwp (by wlt)) with key hkey
  bfrag (digestAt_bwp (by wlt)) with com hcom
  refine (digestAt_bwp (by wlt)).step ?_
  intro mv _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  bfrag (digestAt_bwp (by wlt)) with before hb
  bfrag (digestAt_bwp (by wlt)) with vk hvk
  bfrag (digestAt_bwp (by wlt)) with inst hins
  refine (digestAt_bwp (by wlt)).step ?_
  intro tail _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  bfrag (chainM_bwp hs _ (by dlt) (by dall)) with r hleg
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpre⟩
  mstep lam hlam
  mstep asset hasset
  mstep amt hamt
  mstep other hother
  mstep funds hfunds
  bfrag (digestAt_bwp (by wlt)) with policy hpolicy
  bfrag (digestAt_bwp (by wlt)) with keys hkeys
  bfrag (digestAt_bwp (by wlt)) with slots hslots
  bfrag (digestAt_bwp (by wlt)) with rest hrest
  bfrag (digestAt_bwp (by wlt)) with keys' hkeys'
  bfrag (digestAt_bwp (by wlt)) with slots' hslots'
  bfrag (digestAt_bwp (by wlt)) with rest' hrest'
  mstep tag htag
  bfrag (chainM_bwp hs _ (by dlt) (by dall)) with b hbefore
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hbeq⟩
  bfrag (chainM_bwp hs _ (by dlt) (by dall)) with a hafter
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, haeq⟩
  mstep t ht
  mstep first hfirst
  mstep req hreq
  mstep kz hkz
  mstep top htop
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    obtain rfl := List.mem_singleton.mp hw; widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallZ, _⟩
  mstep what hwhat
  mstep s hread
  mstep k hk
  mstep least hleast
  mstep req' hreq'
  refine (bwp_callW (by widx) (by widx) (by widx) (sw_bound
    (by dlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt))).step ?_
  intro out _ _ _ ⟨_, _, hcall, _⟩
  bfrag (allocD_bwp (by dlt)) with x hx
  bstep ret hret
  refine .pure fun _ _ _ => ?_
  intro d hcarry
  subst cs
  have hd : (dwAt 2).v V = d := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide))
    (hvc 2 (by decide)) (hvc 3 (by decide))
  change mem (V ret.id) = (V x.id, V zero.id) at hret
  rw [hz] at hret
  refine ⟨?_, ?_, congrArg Prod.snd hret⟩
  · have roots : RootsOk mem cRoots := by
      have hroot0 : (mem cRoots).1 = 1#64 := by
        dsimp only [W.toConsPtr] at hfirst
        rw [← ht, ← hfirst.1, hreq, ho]
      have hc := hcallZ rfl rfl
      rw [hkz, show cZeta.toNat = 2 by rfl, h2, ht, hz] at hc
      simp only [List.map_cons, List.map_nil, htop] at hc
      exact rootsOk_of_zetaC hroot0 hc
    rw [hleast, hk, maskOf_getLsbD_zero, decide_eq_true_eq] at hreq'
    have hc := hcall rfl rfl
    have f : V funds.id = maskOf (moving (deltasOf (V mv.a.id) (V mv.b.id) (V mv.c.id))) := by
      rw [hfunds, hlam, hother, hasset, hamt, maskOf_and, maskOf_or_maskOf, moves_iff]
    rw [hstep _ hreq', hz, sw_map V _ _ f] at hc
    dsimp only at hc
    rw [hd] at hc
    have ez : (zeroD zero).v V = Dg.zero := Dg.ext hz hz hz hz
    have etag : DW.v V ⟨tag,zero,zero,zero⟩ = walletTag := Dg.ext htag hz hz hz
    have emv : DW.v V ⟨mv.a,mv.b,mv.c,zero⟩ = ⟨V mv.a.id,V mv.b.id,V mv.c.id,0#64⟩ := Dg.ext rfl rfl rfl hz
    have etail : DW.v V ⟨one,tail.b,tail.c,zero⟩ = ⟨1#64,V tail.b.id,V tail.c.id,0#64⟩ := Dg.ext ho rfl rfl hz
    simp only [List.map_cons, List.map_nil, ez, etag, emv, etail] at hleg hbefore hafter
    exact leg_says (tx := tx.v V) (key := key.v V) (com := com.v V)
      (before := before.v V) (vk := vk.v V) (inst := inst.v V)
      (d0 := V mv.a.id) (a := V mv.b.id) (d1 := V mv.c.id) (nonce := V tail.b.id)
      nb roots hleg.2 ((hd.symm.trans (hpre rfl).symm).trans hleg.1)
      hbefore.2 ((hbeq rfl).symm.trans hbefore.1)
      hafter.2 ((haeq rfl).symm.trans hafter.1) hc
  · change hashRec mem (mem (V ret.id)).1 = d.words
    rw [hret]
    exact congrArg Dg.words (hx.trans hd)

#assert_std_axioms leg_region

end PanZk.Zkvm.WalletBook
