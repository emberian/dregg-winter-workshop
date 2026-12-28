-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilMove

/-! # What the actual entry checks before parsing the response

This postcondition ignores the result pointer. The caller must still supply
an interpretation of the receipt. No reader correctness assumption is needed
for the entry's openings, the authenticated deletion, the inbox bound or the payout word.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {H : Comp} {Q : Asked} {sp : SpongeRel}

/-- The six blocks committed by a public request. The fifth block carries
the group, public flag, path length and a reserved zero word. -/
def requestCells (mem : Heap) : List Dg :=
  [cellD mem (cCall 0), cellD mem (cCall 1), cellD mem (cCall 2),
    cellD mem (cCall 3), cellD mem (cCall 4), cellD mem (cCall 5)]

/-- The entry checks the public flag on the committed request. Inspecting
the template bytes for private ranges is a separate host operation. -/
structure RequestOpening (H : Comp) (Q : Asked) (mem : Heap) : Prop where
  kept : Keep mem [0, 2, 3, 4, 6, 8, 9]
  transaction : cellD mem cTx = chain H [H (cellD mem cSalt) Dg.zero, cellD mem cMe, cellD mem cKeeper]
  different : cellD mem cMe ≠ cellD mem cKeeper
  domain : (cellD mem (cCall 0)).a = 0x2f5447412f515353#64
  kind : (cellD mem (cCall 0)).b = 9#64
  publicOnly : (cellD mem (cCall 4)).b = 1#64
  nonempty : 1 ≤ (cellD mem (cCall 4)).c.toNat
  short : (cellD mem (cCall 4)).c.toNat ≤ 8
  reserved : (cellD mem (cCall 4)).d = 0#64
  asked : ChainIn H Q Dg.zero (requestCells mem)
  digest : chain H (requestCells mem) = cellD mem (cX 1)
  narrow : cellD mem (cX 2) = Dg.zero

def prefixC (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs _ =>
  let args := cellD mem cArg
  ChainIn H Q Dg.zero (termCells mem) ∧ chain H (termCells mem) = dgAt cs 4 ∧
  ChainIn H Q Dg.zero (oldCells mem) ∧ chain H (oldCells mem) = dgAt cs 0 ∧
  RequestOpening H Q mem ∧ (cellD mem cAt).c = 9#64 ∧
  (cellD mem cAt).d = 0#64 - ((cellD mem (cX 0)).b -
    (if (termD mem 0).a.toNat < (cellD mem (cX 0)).b.toNat then (termD mem 0).a else (cellD mem (cX 0)).b)) ∧
  (cellD mem (cX 0)).a = 3#64 ∧ (oldD mem 1).a.toNat < (termD mem 1).b.toNat ∧
  args.c.toNat < args.b.toNat ∧ ChainIn H Q Dg.zero (dueCells mem) ∧
  withoutC H Q mem args.a args.b
    ([args.c] ++ Dg.zero.words ++ Dg.zero.words ++ (chain H (dueCells mem)).words) 0#64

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

theorem prefix_region (hs : IsComp H Q sp) (K : BookContracts book)
    (h : K ridEntry = prefixC H Q) (hw : K ridWithout = withoutC H Q) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  have c_p := carried4 hvc 0 (by decide)
  have c_t := carried4 hvc 4 (by decide)
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, show tagM = Sovereign.Book.tagM from rfl,
    show zD = Sovereign.Book.zD from rfl, lit]
  mstep zero h0
  mstep one h1
  mstep three h3
  openBlock t0 b_t0 ht0
  openBlock t1 b_t1 ht1
  openBlock t2 b_t2 ht2
  openBlock t3 b_t3 ht3
  openBlock t4 b_t4 ht4
  openBlock t5 b_t5 ht5
  openBlock t6 b_t6 ht6
  bfrag tagM_bwp _ (by widx) (by widx) with tt htt
  openChain hs with td htd
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, st⟩
  replace st := st rfl
  bfrag tagM_bwp _ (by widx) (by widx) with ta hta
  openBlock o0 b_o0 ho0
  openBlock o1 b_o1 ho1
  openBlock o2 b_o2 ho2
  openBlock o3 b_o3 ho3
  openBlock o4 b_o4 ho4
  openBlock o5 b_o5 ho5
  openBlock o6 b_o6 ho6
  openBlock o7 b_o7 ho7
  openBlock o8 b_o8 ho8
  openBlock o9 b_o9 ho9
  openChain hs with od hod
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, so⟩
  replace so := so rfl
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
  have hab := b_at_.b
  have hac := b_at_.c
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, hslot⟩
  mstep moveTag htag
  mstep u hmove
  openBlock tx b_tx htx
  openBlock me b_me hme
  openBlock inst b_inst hinst
  openBlock keeper b_keeper hkeeper
  openBlock x0 b_x0 hx0
  openBlock reqNar b_reqNar hreq
  openBlock reqHi b_reqHi hhi
  openBlock x3 b_x3 hx3
  have hxa := b_x0.a
  have hxc := b_x3.c
  have hxd := b_x3.d
  mstep u hcallTag
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, reqZero⟩
  replace reqZero := reqZero rfl
  mstep u hc
  mstep u hd
  openChain hs with due hdue
  openBlock arg b_arg harg
  have hoa := b_o1.a
  have hoc := b_o1.c
  have htb := b_t1.b
  have ⟨aa, ab, ac, _⟩ := b_arg
  mstep u hcount
  mstep u lt
  mstep kw hkw
  refine (bwp_callW (by widx) (by widx) (by widx) (by cwires)).step ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  mstep u room
  have hta0 := b_t0.a
  have hxb := b_x0.b
  have had := b_at_.d
  mstep leastLt hleast
  mstep fee hfee
  mstep payout hpayout
  mstep gain hgain
  mstep u hchecked
  have hob := b_o1.b
  have hod' := b_o1.d
  mstep inboxCount hInboxCount
  mstep inboxFees hInboxFees
  mstep duesCount hDuesCount
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, feeBound⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, feesBound⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, newCounts⟩
  refine (keepM_bwp [0, 2, 3, 4, 6, 8, 9]).step ?_
  intro _ _ _ _ ⟨_, kept⟩
  openBlock salt b_salt hsalt
  bfrag hashD_bwp hs (by dlt) (by dlt) with first hfirst
  openChain hs with txExpected etx
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, txOk⟩
  have ⟨ma, mb, mc, md⟩ := b_me
  have ⟨ka, kb, kc, kd⟩ := b_keeper
  mstep xa exa
  mstep diffA da
  mstep xb exb
  mstep diffB db
  mstep xc exc
  mstep diffC dc
  mstep xd exd
  mstep diffD dd
  mstep lo hlo
  mstep highPart hhigh
  mstep anyDiff hdiff
  mstep u distinct
  openBlock cc0 b_cc0 hcc0
  openBlock pins b_pins hpins
  openBlock server b_server hserver
  openBlock template b_template htemplate
  openBlock metaD b_meta hmeta
  openBlock path b_path hpath
  have nc := b_cc0.c
  have nt := b_cc0.d
  bfrag tagM_bwp _ (by widx) (by widx) with requestTag hrequest
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, domainOk⟩
  have ⟨_, pub, plen, unused⟩ := b_meta
  mstep u hp
  mstep u hmin
  mstep eight h8
  mstep u hmax
  mstep u reserved
  openChain hs with request hrequestD
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, requestOk⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have zz : (Sovereign.Book.zD zero).v V = Dg.zero := by simp only [DW.v, Sovereign.Book.zD, h0]; rfl
  rw [zz] at htd hod hdue
  have eT : termCells mem = [tt.v V, t0.v V, t1.v V, t2.v V, t3.v V, t4.v V, t5.v V, t6.v V] := by
    rw [htt, h0, ht0, ht1, ht2, ht3, ht4, ht5, ht6]; rfl
  have eO : oldCells mem = [ta.v V, o0.v V, o1.v V, o2.v V, o3.v V, o4.v V, o5.v V, o6.v V, o7.v V, o8.v V, o9.v V] := by
    rw [hta, h0, ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9]; rfl
  have ed : dueCells mem = [x0.v V, reqNar.v V, reqHi.v V, x3.v V] := by
    rw [hx0, hreq, hhi, hx3]; rfl
  have del := called hw hkw (by decide) (hcall rfl rfl)
  change withoutC H Q mem (V arg.a.id) (V arg.b.id)
    ([V arg.c.id] ++ ((Sovereign.Book.zD zero).v V).words ++ ((Sovereign.Book.zD zero).v V).words ++
      (due.v V).words) 0#64 at del
  rw [zz, hdue.1] at del
  have opened : RequestOpening H Q mem := by
    rw [zz, hcc0, hpins, hserver, htemplate, hmeta, hpath] at hrequestD
    have tagOk := (domainOk rfl).trans hrequest
    refine ⟨kept rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrequestD.2, ?_, ?_⟩
    · rw [zz, hfirst.1, hsalt, zz, hme, hkeeper] at etx
      exact htx.symm.trans ((txOk rfl).trans etx.1)
    · intro eq
      obtain ⟨ea, eb, ec, ed'⟩ := Dg.mk.inj (hme.trans (eq.trans hkeeper.symm))
      rw [hdiff, BitVec.getLsbD_or, hlo, BitVec.getLsbD_or, hhigh, BitVec.getLsbD_or,
        da, db, dc, dd, exa, exb, exc, exd, ea, eb, ec, ed'] at distinct
      simp at distinct
    · exact congrArg Dg.a (hcc0.symm.trans tagOk)
    · exact congrArg Dg.b (hcc0.symm.trans tagOk)
    · rw [← hmeta, ← h1]; exact hp
    · rw [← hmeta]
      rw [h1] at hmin
      exact hmin
    · rw [← hmeta]
      rw [h8] at hmax
      exact hmax
    · rw [← hmeta, ← h0]; exact reserved
    · exact hrequestD.1.symm.trans ((requestOk rfl).trans hreq)
    · exact hhi.symm.trans (reqZero.trans zz)
  unfold prefixC
  rw [← c_p, ← c_t, eT, eO, ed]
  refine ⟨htd.2, htd.1.symm.trans st, hod.2, hod.1.symm.trans so, opened, ?_, ?_, ?_, ?_, ?_, hdue.2, ?_⟩
  · rw [← hat, ← htag]; exact hmove
  · have term : (t0.v V) = termD mem 0 := ht0
    rw [← hat, ← hx0, ← term]
    simp only [hgain, h0, hpayout, hfee, hleast, maskOf_getLsbD_zero, decide_eq_true_eq] at hchecked
    exact hchecked
  · rw [← hx0, ← h3]; exact hcallTag
  · change (cellD mem (cOld 1)).a.toNat < (cellD mem (cT 1)).b.toNat
    rw [← ho1, ← ht1]
    exact room
  · rw [← harg]; exact lt
  · rw [← harg]; exact del

theorem prefix_of_run {mem : Heap} {r : SRec} (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    prefixC H Q mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i =>
    if i = 0 then prefixC H Q else if i = 29 then withoutC H Q else fun _ _ _ _ _ => True
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sp K src := by
    intro src hm
    by_cases h : src.regionId = 0
    · have he : entrySrc ∈ book.srcs :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
      have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm entrySrc he
        (by rw [h, entrySrc, PublicHttps.regionC_id]; rfl)
      rw [eq]
      exact prefix_region hs K rfl rfl
    by_cases hw : src.regionId = 29
    · have hd : withoutSrc ∈ book.srcs := List.mem_append_right _ (List.mem_cons_self ..)
      have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm withoutSrc hd
        (by rw [hw, withoutSrc, PublicHttps.regionC_id]; rfl)
      rw [eq]
      exact Sovereign.Book.without_region_at ridWithout "agent_fulfil_without" (by decide) hs K rfl
    · intro m a b fuel cs rs hc status env
      simp only [K, ite_eq_right h, ite_eq_right hw]
  have result := prove_sembook_all_records book (uniqueRegionIds_lt agentFulfil_unique)
    sp K all mem r run ok
  rw [hr] at result
  exact result

/-- The entry itself discharges the deletion, index, call tag and room checks.
The host still has to recognize a receipt for this request and ask. -/
theorem fulfil_of_entry {mem : Heap} {r : SRec} {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T) (eqT : T.dg H = dgAt r.carry 4)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s) (eqS : s.dg H = dgAt r.carry 0)
    (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let i := (cellD mem cArg).c.toNat
    ∃ d ask, s.dues[i]? = some d ∧ d.way = .call ask ∧
      RequestOpening H Q mem ∧ nar d.to = chain H (requestCells mem) ∧ hi d.to = Dg.zero ∧
      (cellD mem cAt).d = BitVec.ofInt 64 (-((d.lamports - T.reply d.lamports : Nat) : Int)) ∧
      newD mem 7 = duesD H (s.dues.eraseIdx i) ∧ DuesIn H Q (s.dues.eraseIdx i) ∧
      ∀ (host : Host Reflex) (receipt : List UInt8) (keeper : Key) (words : List Nat) (slot : Nat),
        host.answers receipt = some ⟨d.to, ask, keeper, words⟩ →
        step host T slot s (.fulfil keeper receipt) = some
          { s with dues := s.dues.eraseIdx i, inbox := s.inbox ++ [⟨d.to, words.take T.words, T.reply d.lamports⟩] } ∧
        (Move.fulfil keeper receipt).gain host T s = -((d.lamports - T.reply d.lamports : Nat) : Int) := by
  obtain ⟨qT, eT, qO, eO, opened, _, gain, tag, space, lt, q, deletion⟩ := prefix_of_run hs run hr ok
  have hT := chain_eq nb kt.whole qT (eqT.trans eT.symm)
  have hS := chain_eq nb ks.whole qO (eqS.trans eO.symm)
  have b : Before H Q mem T s :=
    ⟨nb, isTerms_of (List.cons.inj hT).2.symm, isAgent_of (List.cons.inj hS).2.symm,
      kt, ks.toPartsIn, ft, fit, good⟩
  have room := b.ft.room
  have inbox := b.good.inbox
  rw [b.old.b1, b.terms.b1, numD_a (by omega), numD_b (by omega)] at space
  obtain ⟨d, ask, here, cells, call, root, known, accepted⟩ := fulfil_of_deleted_call b lt q deletion tag space
  have request : cellD mem (cX 1) = nar d.to :=
    congrArg (fun xs : List Dg => xs.getD 1 Dg.zero) cells
  have narrow : cellD mem (cX 2) = hi d.to :=
    congrArg (fun xs : List Dg => xs.getD 2 Dg.zero) cells
  refine ⟨d, ask, here, call, opened, request.symm.trans opened.digest.symm,
    narrow.symm.trans opened.narrow, ?_, root, known, accepted⟩
  have paid : (cellD mem (cX 0)).b = w64 d.lamports :=
    congrArg (fun xs : List Dg => (xs.getD 0 Dg.zero).b) cells
  have small := lt_word (fit.dues d (List.mem_of_getElem? here)).lamports
  have least : (termD mem 0).a = w64 T.least := by rw [b.terms.b0]; rfl
  rw [gain, paid, least, w64_toNat small, w64_toNat (lt_word ft.least), ofInt_neg]
  have fee : (if T.least < d.lamports then w64 T.least else w64 d.lamports) = w64 (T.reply d.lamports) := by
    by_cases h : T.least < d.lamports
    · rw [ite_eq_left h, Terms.reply, Nat.min_eq_left (Nat.le_of_lt h)]
    · rw [ite_eq_right h, Terms.reply, Nat.min_eq_right (Nat.le_of_not_lt h)]
  rw [fee]
  rw [w64_sub (show T.reply d.lamports ≤ d.lamports from Nat.min_le_right _ _) small]

#assert_std_axioms prefix_region prefix_of_run fulfil_of_entry
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
