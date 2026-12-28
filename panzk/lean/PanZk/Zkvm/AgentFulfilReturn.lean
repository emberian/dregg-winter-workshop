-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilPrefix

/-! # The result of the agent fulfilment entry

The entry returns the chain of the ten new blocks and the seventeen
ledger words. This checks what it publishes independently of the meaning
of the response bytes. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option Elab.async false

variable {H : Comp} {Q : Asked} {sp : SpongeRel}


def returnedC (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ _ ret =>
  ChainIn H Q Dg.zero (newCells mem) ∧ recAt mem (mem ret).1 = chain H (newCells mem) ∧
    (List.range 17).map (spineWord mem (mem ret).2) = legWords mem

/-- Retain the monotone wire bound through an operation whose result
does not occur in the return value. The caller still needs a successful run. -/
local macro "passOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

/-- Keep the four bounds together when opening all the blocks of the agent. -/
local macro "openBlock" o:ident b:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, $b, $h⟩
  replace $h := $h rfl))

local macro "openChain" t:term " with " o:ident h:ident : tactic => `(tactic| (
  refine (chainM_bwp $t _ (by dlt) (by dall)).step ?_
  intro $o _ _ _ ⟨_, _, $h⟩
  replace $h := $h rfl
  simp only [List.map_cons, List.map_nil] at $h:ident))

/-- The result pointer contains both the new digest and the output spine. -/
private theorem return_bwp {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {a0 a1 : Word} {cs : List Word}
    {zero : U} {nd at_ tx me inst : DW} (bz : zero.id < n) (bn : nd.Lt n)
    (b_at_ : at_.Lt n) (b_tx : tx.Lt n) (b_me : me.Lt n) (b_inst : inst.Lt n)
    (h0 : V zero.id = 0#64)
    (hnd : nd.v V = chain H (newCells mem) ∧ ChainIn H Q Dg.zero (newCells mem))
    (hat : at_.v V = cellD mem cAt) (htx : tx.v V = cellD mem cTx)
    (hme : me.v V = cellD mem cMe) (hinst : inst.v V = cellD mem cInst) :
    SemBWP mem sp CallOk V g true n es (do
        let post ← allocD nd
        let l16 ← consAllocW inst.d zero
        let l15 ← consAllocW inst.c l16.fromConsPtr
        let l14 ← consAllocW inst.b l15.fromConsPtr
        let l13 ← consAllocW inst.a l14.fromConsPtr
        let l12 ← consAllocW me.d l13.fromConsPtr
        let l11 ← consAllocW me.c l12.fromConsPtr
        let l10 ← consAllocW me.b l11.fromConsPtr
        let l9 ← consAllocW me.a l10.fromConsPtr
        let l8 ← consAllocW at_.b l9.fromConsPtr
        let l7 ← consAllocW at_.a l8.fromConsPtr
        let l6 ← consAllocW tx.d l7.fromConsPtr
        let l5 ← consAllocW tx.c l6.fromConsPtr
        let l4 ← consAllocW tx.b l5.fromConsPtr
        let l3 ← consAllocW tx.a l4.fromConsPtr
        let l2 ← consAllocW zero l3.fromConsPtr
        let l1 ← consAllocW at_.d l2.fromConsPtr
        let l0 ← consAllocW at_.c l1.fromConsPtr
        let ret ← consAllocW post.fromHashPtr l0.fromConsPtr
        pure ret.fromConsPtr)
      (fun x _ _ => returnedC H Q mem a0 a1 cs (V x.id)) := by
  obtain ⟨_, _, _, _⟩ := b_tx
  obtain ⟨_, _, _, _⟩ := b_me
  obtain ⟨_, _, _, _⟩ := b_inst
  obtain ⟨_, _, _, _⟩ := b_at_
  bfrag allocD_bwp (by dlt) with post hpost
  bstep l16 c16
  bstep l15 c15
  bstep l14 c14
  bstep l13 c13
  bstep l12 c12
  bstep l11 c11
  bstep l10 c10
  bstep l9 c9
  bstep l8 c8
  bstep l7 c7
  bstep l6 c6
  bstep l5 c5
  bstep l4 c4
  bstep l3 c3
  bstep l2 c2
  bstep l1 c1
  bstep l0 c0
  bstep ret cr
  refine .pure fun _ _ _ => ?_
  unfold returnedC
  simp only [W.fromConsPtr, W.fromHashPtr] at cr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ⊢
  refine ⟨hnd.2, ?_, ?_⟩
  · rw [cr]; exact hpost.trans hnd.1
  · rw [cr]
    change (List.range 17).map (spineWord mem (V l0.id)) = (cellD mem cAt).c :: (cellD mem cAt).d ::
      0#64 :: ((cellD mem cTx).words ++ ((cellD mem cAt).a :: (cellD mem cAt).b ::
        ((cellD mem cMe).words ++ (cellD mem cInst).words)))
    rw [← hat, ← htx, ← hme, ← hinst]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, h0]
    rfl

theorem returned_region (hs : IsComp H Q sp) (K : BookContracts book)
    (h : K ridEntry = returnedC H Q) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, show tagM = Sovereign.Book.tagM from rfl,
    show zD = Sovereign.Book.zD from rfl, lit]
  mstep zero h0
  iterate 12 passOp -- terms
  bfrag tagM_bwp _ (by widx) (by widx) with ta hta
  iterate 12 passOp -- old agent
  openBlock n0 b_n0 hn0
  openBlock n1 b_n1 hn1
  openBlock n2 b_n2 hn2
  openBlock n3 b_n3 hn3
  openBlock n4 b_n4 hn4
  openBlock n5 b_n5 hn5
  openBlock n6 b_n6 hn6
  openBlock n7 b_n7 hn7
  openBlock n8 b_n8 hn8
  openBlock n9 b_n9 hn9
  openChain hs with nd hnd
  openBlock at_ b_at_ hat
  iterate 3 passOp -- slot and move checks
  openBlock tx b_tx htx
  openBlock me b_me hme
  openBlock inst b_inst hinst
  iterate 15 passOp -- keeper and deletion
  iterate 29 passOp -- room, fee and transaction
  iterate 18 passOp -- request and path
  iterate 24 passOp -- quorum and signed fields
  iterate 27 passOp -- record and tree
  iterate 12 passOp -- HTTP, JSON and inbox
  have zz : (Sovereign.Book.zD zero).v V = Dg.zero := by simp only [DW.v, Sovereign.Book.zD, h0]; rfl
  rw [zz] at hnd
  have eN : newCells mem = [ta.v V, n0.v V, n1.v V, n2.v V, n3.v V, n4.v V, n5.v V, n6.v V, n7.v V, n8.v V, n9.v V] := by
    rw [hta, h0, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]; rfl
  rw [← eN] at hnd
  exact return_bwp (by widx) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
    h0 hnd hat htx hme hinst

theorem returned_of_run {mem : Heap} {r : SRec} (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    returnedC H Q mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i =>
    if i = 0 then returnedC H Q else fun _ _ _ _ _ => True
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sp K src := by
    intro src hm
    by_cases h : src.regionId = 0
    · have he : entrySrc ∈ book.srcs :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
      have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm entrySrc he
        (by rw [h, entrySrc, PublicHttps.regionC_id]; rfl)
      rw [eq]
      exact returned_region hs K rfl
    · intro m a b fuel cs rs hc status env
      simp only [K, ite_eq_right h]
  have result := prove_sembook_all_records book (uniqueRegionIds_lt agentFulfil_unique)
    sp K all mem r run ok
  rw [hr] at result
  exact result

/-- Keep the executing heap fixed, so the deletion and payment can be
combined with facts about other calls made by the same entry. -/
theorem closing_of_run {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s)
    {mem : Heap} {r : SRec} {post tx key inst : Dg} {gain amount nonce slot : Word}
    (hs : IsComp H Q sp) (hd : BookSem book mem sp r)
    (he : r.region = 0#64) (ok : r.status = 0#64)
    (g : Closing.Gains (statement mem r) (s.dg H) post (T.dg H) gain amount)
    (where_ : Closing.Where (statement mem r) tx key inst nonce slot) :
    ∃ d ask, RequestOpening H Q mem ∧
      s.dues[(cellD mem cArg).c.toNat]? = some d ∧ d.way = .call ask ∧
      nar d.to = chain H (requestCells mem) ∧ hi d.to = Dg.zero ∧
      gain = BitVec.ofInt 64 (-((d.lamports - T.reply d.lamports : Nat) : Int)) ∧
      amount = 0#64 ∧ tx = cellD mem cTx ∧ key = cellD mem cMe ∧
      key ≠ cellD mem cKeeper ∧ inst = cellD mem cInst ∧
      nonce = (cellD mem cAt).a ∧ slot = (cellD mem cAt).b ∧
      ChainIn H Q Dg.zero (newCells mem) ∧ post = chain H (newCells mem) ∧
      newD mem 7 = duesD H (s.dues.eraseIdx (cellD mem cArg).c.toNat) := by
  obtain ⟨before, after, terms, hg, ha, ht, hn, hslt, hk, hi⟩ := statement_fields g where_
  obtain ⟨d, ask, atDue, way, opened, request, narrow, pay, root, _, _⟩ :=
    fulfil_of_entry nb kt ft terms.symm ks fit good before.symm hs hd he ok
  obtain ⟨known, postEq, outputs⟩ := returned_of_run hs hd he ok
  let out := spineWord mem (mem r.ret).2
  have words : [out 0, out 1, out 2, out 3, out 4, out 5, out 6, out 7, out 8,
      out 9, out 10, out 11, out 12, out 13, out 14, out 15, out 16] =
      [(cellD mem cAt).c, (cellD mem cAt).d, 0#64,
       (cellD mem cTx).a, (cellD mem cTx).b, (cellD mem cTx).c, (cellD mem cTx).d,
       (cellD mem cAt).a, (cellD mem cAt).b,
       (cellD mem cMe).a, (cellD mem cMe).b, (cellD mem cMe).c, (cellD mem cMe).d,
       (cellD mem cInst).a, (cellD mem cInst).b, (cellD mem cInst).c, (cellD mem cInst).d] :=
    outputs
  simp only [List.cons.injEq, out] at words
  obtain ⟨_, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, _⟩ := words
  have me : key = cellD mem cMe := hk.symm.trans (by rw [o9, o10, o11, o12])
  refine ⟨d, ask, opened, atDue, way, request, narrow, hg.symm.trans (o1.trans pay),
    ha.symm.trans o2, ht.symm.trans ?_, me, ?_, hi.symm.trans ?_,
    hn.symm.trans o7, hslt.symm.trans o8, known, after.symm.trans postEq, root⟩
  · rw [o3, o4, o5, o6]
  · rw [me]; exact opened.different
  · rw [o13, o14, o15, o16]

/-- What the ledger learns for the fulfilment descriptor. The post digest
commits to the opened blocks. Relating the inbox block to authenticated
HTTP response bytes requires the reader proofs. -/
theorem closing_of_fulfil {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s)
    {S : Nat → Word} {post tx key inst : Dg} {gain amount nonce slot : Word}
    (run : SaysFulfil H Q S)
    (g : Closing.Gains S (s.dg H) post (T.dg H) gain amount)
    (where_ : Closing.Where S tx key inst nonce slot) :
    ∃ mem d ask, RequestOpening H Q mem ∧
      s.dues[(cellD mem cArg).c.toNat]? = some d ∧ d.way = .call ask ∧
      nar d.to = chain H (requestCells mem) ∧ hi d.to = Dg.zero ∧
      gain = BitVec.ofInt 64 (-((d.lamports - T.reply d.lamports : Nat) : Int)) ∧
      amount = 0#64 ∧ tx = cellD mem cTx ∧ key = cellD mem cMe ∧
      key ≠ cellD mem cKeeper ∧ inst = cellD mem cInst ∧
      nonce = (cellD mem cAt).a ∧ slot = (cellD mem cAt).b ∧
      ChainIn H Q Dg.zero (newCells mem) ∧ post = chain H (newCells mem) ∧
      newD mem 7 = duesD H (s.dues.eraseIdx (cellD mem cArg).c.toNat) := by
  obtain ⟨mem, sp, r, _, hs, hd, he, ok, rfl⟩ := run
  exact ⟨mem, closing_of_run nb kt ft ks fit good hs hd he ok g where_⟩

#assert_std_axioms returned_region returned_of_run closing_of_run closing_of_fulfil
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
