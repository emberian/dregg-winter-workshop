-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextDigest
import PanZk.Zkvm.SolanaSquaredSbpfStuckRefusal
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedSound

/-! The account-call suffix of a completed message. The exact inputs
and outputs connect the advice and the machine change count to region 31. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def txSeed (H : Comp) (salt : Dg) := chain H [H salt Dg.zero]
def claimSeed (H : Comp) (tx : Dg) := chain H [tx, ⟨10#64,0#64,0#64,0#64⟩]

structure AccountCall (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (p msg bytes n order slot later changes : Word) (key tx claim : Dg) where
  distinct : ∃ ret, Called mem sponge 33 0#64 order ([msg,n] ++ Dg.zero.words) ret
  salt : Dg
  digest : ∃ b, DigestOk mem sponge (maskOf true) msg (bytes + 8#64) salt b
  saltAsked : Q salt Dg.zero
  txAsked : ChainIn H Q Dg.zero [H salt Dg.zero]
  claimAsked : ChainIn H Q Dg.zero [tx, ⟨10#64,0#64,0#64,0#64⟩]
  invoked : Word
  keyEq : recAt mem invoked = key
  ret : Word
  accounts : Called mem sponge 31 0#64 p
    ((txSeed H salt).words ++ (claimSeed H tx).words ++ [0#64, 0#64, invoked, later]) ret
  txEq : recAt mem (mem (mem ret).1).1 = tx
  balanced : mem (mem ret).2 = (0#64, changes)
  endAsked : Q (recAt mem (mem (mem ret).1).2) (evEnd feeW slot)
  claimEq : claim = H (recAt mem (mem (mem ret).1).2) (evEnd feeW slot)

/-- The account verdict and both hash seeds are retained even when
the program exits with a nonzero code. There is no successful tx equality. -/
structure FailedCall (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (p msg bytes n order slot later changes ro programAt nacc at_ cells keys exit : Word)
    (key detail claim : Dg) where
  distinct : ∃ ret, Called mem sponge 33 0#64 order ([msg,n] ++ Dg.zero.words) ret
  salt : Dg
  digest : ∃ b, DigestOk mem sponge (maskOf true) msg (bytes + 8#64) salt b
  saltAsked : Q salt Dg.zero
  txAsked : ChainIn H Q Dg.zero [H salt Dg.zero]
  claimAsked : ChainIn H Q Dg.zero [detail, ⟨10#64,0#64,0#64,0#64⟩]
  invoked : Word
  keyEq : recAt mem invoked = key
  ret : Word
  accounts : Called mem sponge 31 0#64 p
    ((txSeed H salt).words ++ (claimSeed H detail).words ++ [0#64, 0#64, invoked, later]) ret
  balanced : mem (mem ret).2 = (0#64, changes)
  refusal : Refusal H Q mem msg n ro programAt nacc at_ later cells changes slot keys exit salt detail claim

namespace Run

private theorem successful_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {live : Bool} {j : Nat} {es : ESt}
    {tx : DW} {result claim slot : Wire} (hs : IsComp H Q sponge) (bt : tx.Lt j)
    (br : result.id < j) (bc : claim.id < j) (bs : slot.id < j) :
    SemBWP mem sponge C V g live j es (successfulClaim tx result claim slot)
      (fun o j' _ => j ≤ j' ∧ o.Lt j' ∧ (live = true →
        recAt mem (V result.id) = tx.v V ∧ Q (recAt mem (V claim.id)) (evEnd feeW (V slot.id)) ∧
        o.v V = H (recAt mem (V claim.id)) (evEnd feeW (V slot.id)))) := by
  unfold successfulClaim k
  refine (readD_bwp br).step ?_
  intro got _ _ _ ⟨_, bgot, vgot⟩
  refine (sameD_bwp bgot (bt.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, same⟩
  refine (readD_bwp (by wlt)).step ?_
  intro before _ _ _ ⟨_, bbefore, beforeEq⟩
  bstep nine vnine
  bstep fee vfee
  bstep zero vz
  refine (hashD_bwp hs (bbefore.mono (by omega))
    (dwLt (by wlt) (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, bfinal, final⟩
  refine ⟨by omega, bfinal, fun yes => ?_⟩
  obtain ⟨v, q⟩ := final yes
  have last : DW.v V ⟨nine,fee,slot,zero⟩ = evEnd feeW (V slot.id) := by
    simp only [DW.v, vnine, vfee, vz, evEnd]
  rw [beforeEq yes, last] at v q
  exact ⟨(vgot yes).symm.trans (same yes), q, v⟩

def effectsM (p msg bytes n order slot later changes ro programAt nacc at_ cells keys exit z one : Wire) (key tx : DW) : SemM DW := do
  let zero := zeroD z
  let _ ← callW (← k 33) z order ([msg, n] ++ zero.wires)
  let (salt, _) ← digestOf (← isZeroW z) msg (← atCell bytes 8)
  let tx0 ← chainM zero [← hashD salt zero]
  let claim0 ← chainM zero [tx, ⟨← k 10,z,z,z⟩]
  let (did, sums) ← consReadW (← callW (← k 31) z p
    (tx0.wires ++ claim0.wires ++ [z, z, (← allocD key).fromHashPtr, later])).toConsPtr
  let (tx', claim') ← consReadW did.toConsPtr
  let (lost, differ) ← consReadW sums.toConsPtr
  requireEqW lost z
  requireEqW differ changes
  let failed ← neZeroW exit
  let ok ← withGuard (← notW failed) (successfulClaim tx tx' claim' slot)
  let refused ← withGuard failed
    (refusalM msg n ro programAt nacc at_ later cells changes slot keys exit z one salt tx)
  let claim ← muxD failed refused ok
  pure claim

set_option maxHeartbeats 1600000 in
theorem effects_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {j : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (sub : ∀ r, C r → BoundedCall mem sponge r) (texts : Provides C 30 28 (TextOk mem sponge))
    {p msg bytes n order slot later changes ro programAt nacc at_ cells keys exit z one : Wire} {key tx : DW}
    (bp : p.id < j) (bm : msg.id < j) (bb : bytes.id < j) (bn : n.id < j) (bo : order.id < j)
    (bs : slot.id < j) (bl : later.id < j) (bc : changes.id < j)
    (br : ro.id < j) (bpr : programAt.id < j) (bnacc : nacc.id < j) (bat : at_.id < j)
    (bcells : cells.id < j) (bkeys : keys.id < j) (bexit : exit.id < j)
    (bz : z.id < j) (bone : one.id < j) (vo : V one.id = 1#64)
    (bk : key.Lt j) (bt : tx.Lt j) (vz : V z.id = 0#64) :
    SemBWP mem sponge C V g true j es (effectsM p msg bytes n order slot later changes
      ro programAt nacc at_ cells keys exit z one key tx)
      (fun o j' _ => j ≤ j' ∧ o.Lt j' ∧ ((V exit.id = 0#64 ∧ Nonempty (AccountCall H Q mem sponge (V p.id) (V msg.id)
        (V bytes.id) (V n.id) (V order.id) (V slot.id) (V later.id) (V changes.id)
        (key.v V) (tx.v V) (o.v V))) ∨
        Nonempty (FailedCall H Q mem sponge (V p.id) (V msg.id) (V bytes.id) (V n.id) (V order.id)
          (V slot.id) (V later.id) (V changes.id) (V ro.id) (V programAt.id) (V nacc.id) (V at_.id)
          (V cells.id) (V keys.id) (V exit.id) (key.v V) (tx.v V) (o.v V)))) := by
  unfold effectsM k atCell
  dsimp only
  have zero : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  have zlt : (zeroD z).Lt j := ⟨bz,bz,bz,bz⟩
  bstep k33 v33
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    simp only [List.cons_append, List.nil_append, zeroD, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro distinctRet _ _ _ ⟨_, _, checked, _⟩
  have d := called_of_sub sub 33 6 _ (checked rfl) rfl v33 rfl
  simp only [List.map_append, List.map_cons, List.map_nil, zeroD, DW.wires, vz] at d
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro inbox _ _ _ ⟨_, _, _, vin⟩
  bstep total vtotal
  refine (bwp_digestOf hp texts rfl (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨salt, aux⟩ _ _ _ ⟨_, saltLt, _, digest⟩
  dsimp only at saltLt digest ⊢
  rw [vin, vz, vtotal] at digest
  refine (hashD_bwp hs saltLt (zlt.mono (by omega))).step ?_
  intro h _ _ _ ⟨_, bh, hh⟩
  obtain ⟨vh, qh⟩ := hh rfl
  rw [zero] at vh qh
  refine (chainM_bwp hs [h] (zlt.mono (by omega))
    (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact bh)).step ?_
  intro tx0 _ _ _ ⟨_, btx, txInit⟩
  obtain ⟨vtx, qtx⟩ := txInit rfl
  simp only [zero, List.map_cons, List.map_nil, vh] at vtx qtx
  bstep ten vten
  refine (chainM_bwp hs [tx, ⟨ten,z,z,z⟩] (zlt.mono (by omega)) (by dall)).step ?_
  intro claim0 _ _ _ ⟨_, bclaim, clInit⟩
  obtain ⟨vcl, qcl⟩ := clInit rfl
  have tag : DW.v V ⟨ten,z,z,z⟩ = ⟨10#64,0#64,0#64,0#64⟩ := by simp only [DW.v, vten, vz]
  simp only [zero, List.map_cons, List.map_nil, tag] at vcl qcl
  bstep k31 v31
  refine (allocD_bwp (bk.mono (by omega))).step ?_
  intro inv _ _ _ ⟨_, bi, vi⟩
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact Nat.lt_of_lt_of_le (wires_lt btx _ hw) (by omega)
      · exact Nat.lt_of_lt_of_le (wires_lt bclaim _ hw) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> wlt)).step ?_
  intro r _ _ _ ⟨_, br, run, _⟩
  have accounts := called_of_sub sub 31 12 _ (run rfl) rfl v31 rfl
  have vals (x : DW) : x.wires.map (fun w => V w.id) = (x.v V).words := rfl
  simp only [List.map_append, vals, List.map_cons, List.map_nil, vtx, vcl, vz] at accounts
  refine (bwp_consReadW (p := r.toConsPtr) br).step ?_
  intro ⟨did, sums⟩ _ _ _ ⟨_, bd, bsum, results, _⟩
  dsimp only [W.toConsPtr] at bd bsum results ⊢
  obtain ⟨vdid, vsums⟩ := results rfl
  refine (bwp_consReadW (p := did.toConsPtr) bd).step ?_
  intro ⟨txPtr, claimPtr⟩ _ _ _ ⟨_, btxp, bcp, ptrs, _⟩
  dsimp only [W.toConsPtr] at btxp bcp ptrs ⊢
  obtain ⟨vtxp, vcp⟩ := ptrs rfl
  refine (bwp_consReadW (p := sums.toConsPtr) (by wlt)).step ?_
  intro ⟨lost, differ⟩ _ _ _ ⟨_, bloss, bdiff, sum, _⟩
  dsimp only [W.toConsPtr] at bloss bdiff sum ⊢
  obtain ⟨vloss, vdiff⟩ := sum rfl
  bstep lostTest loss
  bstep diffTest diff
  rw [vloss, vsums, vz] at loss
  rw [vdiff, vsums] at diff
  bstep failed vf
  have bit : (V failed.id).getLsbD 0 = decide (V exit.id ≠ 0#64) := by
    rw [vf, maskOf_getLsbD_zero]
  bstep active va
  have neg : (V active.id).getLsbD 0 = !((V failed.id).getLsbD 0) := by
    rw [va, BitVec.getLsbD_not]; simp
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (successful_bwp hs (bt.mono (by omega)) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro ok _ _ _ ⟨_, bok, ordinary⟩
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  have under : Provides C 42 8 (Rooted H Q mem) :=
    Provides.restrict (provides_under hs hp) (fun c hc => (sub c hc).1)
  refine (bwp_refusalM hs under (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (saltLt.mono (by omega)) (bt.mono (by omega)) vz vo).weaken ?_
  intro refused _ _ _ ⟨_, bref, rejected⟩
  refine (muxD_bwp (c := failed) (by omega) bref (bok.mono (by omega))).weaken ?_
  intro claim _ _ _ ⟨_, bclaim, select⟩
  refine ⟨by omega, bclaim, ?_⟩
  by_cases success : V exit.id = 0#64
  · have off : (V failed.id).getLsbD 0 = false :=
      bit.trans (decide_eq_false (fun h => h success))
    obtain ⟨same, q, v⟩ := ordinary (by simp [neg, off])
    rw [vtxp, vdid] at same
    rw [vcp, vdid] at v q
    rw [select, off]
    exact .inl ⟨success, ⟨⟨⟨V distinctRet.id, d⟩, salt.v V, ⟨aux.v V, digest⟩, qh, qtx, qcl,
      V inv.id, vi rfl, V r.id, accounts, same, Prod.ext loss diff, q, v⟩⟩⟩
  · have on_ : (V failed.id).getLsbD 0 = true := bit.trans (decide_eq_true success)
    rw [select, on_]
    exact .inr ⟨⟨⟨V distinctRet.id, d⟩, salt.v V, ⟨aux.v V, digest⟩, qh, qtx, qcl,
      V inv.id, vi rfl, V r.id, accounts, Prod.ext loss diff, rejected (by rw [Bool.true_and, on_])⟩⟩

end Run

#assert_std_axioms Run.effects_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
