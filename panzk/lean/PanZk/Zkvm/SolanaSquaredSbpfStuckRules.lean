-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedRecord
import PanZk.Zkvm.SolanaSquaredSbpfStuck
import PanZk.Zkvm.SolanaSquaredSbpfStuckBatch
import PanZk.Zkvm.SolanaSquaredBook.Refine

/-! The failure opening in runOne. The sparse machine supplies the exit and
the account region checks the invocation buffer. Here we connect its payer's
lamports to the ledger at the failure step, including credit and fee. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

def FailedAt (H : Comp) (Q : Asked) (mem : Heap) (payer salt detail : Dg)
    (slot keys exit : Word) (claim : Dg) : Prop :=
  ∃ t : Top, t.slot = slot ∧
    ChainIn H Q Dg.zero t.low ∧ ChainIn H Q Dg.zero (t.high H) ∧
    ChainIn H Q Dg.zero (solRec payer emptyData ⟨1#64, detail.c, 0#64, 0#64⟩) ∧
    FoundIn H Q (slotOf payer) (chain H (solRec payer emptyData ⟨1#64, detail.c, 0#64, 0#64⟩)) t.accounts ∧
    0 < exit.toNat ∧ (mem (keys + 1#64)).2 = 0#64 ∧
    (mem ((mem keys).1 + 9#64)).1 + feeW = detail.c + detail.d ∧
    detail.c.toNat < 2^62 ∧ detail.d.toNat < 2^62 ∧ (detail.c + detail.d).toNat < 2^62 ∧
    t.vault.toNat < 2^62 ∧ (t.vault + detail.d).toNat < 2^62 ∧
    ChainIn H Q Dg.zero (stuckOf (chain H (t.high H)) payer salt detail.d kCall) ∧
    claim = chain H (stuckOf (chain H (t.high H)) payer salt detail.d kCall)

/-- An opening of a wallet, at the very root in the claim. -/
theorem failed_wallet (nb : ¬ Book.Broken H Q) {s : L2State} (good : Good s) (w : StateIn H Q s)
    (ri : RootIn H Q s) {t : Top} (low : ChainIn H Q Dg.zero t.low) (high : ChainIn H Q Dg.zero (t.high H))
    (e : rootOf H s = chain H (t.high H)) {payer : Dg} {old : Word}
    (rec_ : ChainIn H Q Dg.zero (solRec payer emptyData ⟨1#64, old, 0#64, 0#64⟩))
    (found : FoundIn H Q (slotOf payer) (chain H (solRec payer emptyData ⟨1#64, old, 0#64, 0#64⟩)) t.accounts) :
    t.slot = w64 s.slot ∧ t.inbox = w64 s.inbox ∧
    ∃ m : Nat, get (wide payer) s.accounts = some (.svm m none (wide emptyData)) ∧ m < lim ∧ w64 m = old := by
  obtain ⟨a, _, _, c, v⟩ := root_is nb ri low high e
  have leaf := found_opens nb (val_of rfl (by simp [solRec]) rec_) found w.ledger.tree a
  obtain ⟨account, g, enc_⟩ := get_of_leaf nb rec_ rfl good.ledger.keys w.ledger.records leaf
  obtain ⟨m, rfl, bound, eq⟩ := wallet_of_enc (good_get good.ledger g) (by rw [nar_wide]; exact enc_)
  exact ⟨congrArg Dg.b v, congrArg Dg.b c, m, g, bound, eq⟩

set_option maxHeartbeats 3500000 in
theorem bwp_stuckClaim {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat}
    {es : ESt} {C : SRec → Prop} {payer salt detail : DW} {slot keys exit : Wire}
    (hs : IsComp H Q sponge) (under : Provides C 42 8 (Rooted H Q mem))
    (hp : payer.Lt n) (hsa : salt.Lt n) (hd : detail.Lt n)
    (hslot : slot.id < n) (hk : keys.id < n) (he : exit.id < n) :
    SemBWP mem sponge C V g gVal n es (stuckClaim payer salt detail slot keys exit)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
        FailedAt H Q mem (payer.v V) (salt.v V) (detail.v V) (V slot.id) (V keys.id) (V exit.id) (o.v V))) := by
  obtain ⟨oa, ob, oc, od⟩ := hd
  unfold stuckClaim
  dsimp only
  bstep z hz
  bstep one h1
  bstep u hx
  bstep limit hl
  bstep u ho
  bstep u ha
  bstep total ht
  bstep u htot
  bstep cells hc
  bstep ptr1 hptr1
  bstep came hcame
  bstep u empty
  bstep ptr9 hptr9
  bstep lam hlam
  bstep fee hf
  bstep gross hgr
  bstep u payment
  bstep da hda
  bstep db hdb
  bstep dc hdc
  bstep dd hdd
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro place _ _ _ ⟨_, lp, place_ok⟩
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro leaf _ _ _ ⟨_, ll, leaf_ok⟩
  bstep siblings h6
  bstep rid h42
  bstep last hlast
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · obtain ⟨_, _, _, _⟩ := lp
    obtain ⟨_, _, _, _⟩ := ll
    intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro ptr _ _ _ ⟨_, _, ok, _⟩
  bfrag (readD_bwp (by wlt)) with accounts hacc
  bfrag (readD_bwp (by wlt)) with done hdone
  bstep ptr2 hptr2
  bfrag (readD_bwp (by wlt)) with reg hreg
  bstep ptr4 hptr4
  bstep counts hcounts
  bstep ptr5 hptr5
  bstep sums hsums
  bstep u hv
  bstep added hadd
  bstep u hva
  bfrag (chainM_bwp hs _ (by dlt) (by dall)) with low low_ok
  bfrag (chainM_bwp hs _ (by dlt) (by dall)) with root root_ok
  bstep tag htag
  bstep kind hkind
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o n' _ _ ⟨_, lo, out⟩
  refine ⟨by omega, lo, fun hg => ?_⟩
  obtain ⟨vp, qp⟩ := place_ok hg
  obtain ⟨vl, ql⟩ := leaf_ok hg
  have zv : DW.v V ⟨z,z,z,z⟩ = Dg.zero := Dg.ext hz hz hz hz
  have data : DW.v V ⟨da,db,dc,dd⟩ = emptyData := Dg.ext hda hdb hdc hdd
  have walletWord : DW.v V ⟨one,detail.c,z,z⟩ = ⟨1#64,V detail.c.id,0#64,0#64⟩ := Dg.ext h1 rfl hz hz
  rw [zv] at vp qp
  simp only [List.map_cons, List.map_nil, zv, data, walletWord, vp] at vl ql
  have c := under _ (ok hg) rfl h42 rfl
  have found := c (slotOf (payer.v V)) (leaf.v V)
    (by change (place.v V).nat = _; rw [vp]; unfold placeOf; rw [dgOf_slotOf])
    (by change Found H Q _ (leaf.v V) _ (leaf.v V); exact .here _)
  rw [← hacc hg, vl] at found
  let t : Top := ⟨accounts.v V, done.v V, reg.v V, V counts.1.id, V counts.2.id,
    V sums.1.id, V slot.id, V sums.2.id⟩
  have l : low.v V = chain H t.low ∧ ChainIn H Q Dg.zero t.low := by
    have a := low_ok hg
    rw [zv] at a
    simp only [List.map_cons, List.map_nil, DW.v, hz] at a
    exact a
  have r : root.v V = chain H (t.high H) ∧ ChainIn H Q Dg.zero (t.high H) := by
    have a := root_ok hg
    simp only [List.map_cons, List.map_nil, zv, l.1] at a
    simp only [DW.v, hz] at a
    exact a
  have result := out hg
  simp only [List.map_cons, List.map_nil, zv, r.1] at result
  simp only [DW.v, htag, hkind, hz] at result
  refine ⟨t, rfl, l.2, r.2, ⟨qp, ql⟩, found, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, result.2, result.1⟩
  · have a := hx hg; rw [hz] at a; exact a
  · have a := empty hg
    rw [(hcame hg).2, hz] at a
    change (mem (V ptr1.id)).2 = 0#64 at a
    rw [hptr1] at a
    exact a
  · have a := payment hg
    rw [hgr, hf, (hlam hg).1, ht] at a
    change (mem (V ptr9.id)).1 + feeW = _ at a
    rw [hptr9, (hc hg).1] at a
    exact a
  · have a := ho hg; rw [hl] at a; exact a
  · have a := ha hg; rw [hl] at a; exact a
  · have a := htot hg; rw [hl, ht] at a; exact a
  · have a := hv hg; rw [hl] at a; exact a
  · have a := hva hg; rw [hl, hadd] at a; exact a

#assert_std_axioms failed_wallet bwp_stuckClaim

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
