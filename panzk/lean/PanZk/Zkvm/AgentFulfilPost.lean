-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilReturn

/-! # The post-state of the fulfilment entry

The entry increments the inbox counters, appends the reply letter and
removes a due. Identifying its words with an answer to the request is
a separate obligation. -/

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


def feeWord (mem : Heap) : Word :=
  let x := (cellD mem (cX 0)).b
  if (termD mem 0).a.toNat < x.toNat then (termD mem 0).a else x

def answerCells (mem : Heap) : List Dg :=
  [cellD mem (cX 1), ⟨0#64, 0#64, 0#64, feeWord mem⟩, cellD mem cWordsDg]

def inboxC (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ _ _ =>
  let old := oldD mem 1
  newD mem 1 = ⟨old.a + 1#64, old.b + feeWord mem, old.c - 1#64, old.d⟩ ∧
    ChainIn H Q Dg.zero (answerCells mem) ∧
    Q (oldD mem 5) (chain H (answerCells mem)) ∧
    newD mem 5 = H (oldD mem 5) (chain H (answerCells mem))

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

theorem inbox_region (hs : IsComp H Q sp) (K : BookContracts book)
    (h : K ridEntry = inboxC H Q) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl,
    show zD = Sovereign.Book.zD from rfl, lit]
  mstep zero h0
  mstep one h1
  passOp
  openBlock t0 bt ht
  iterate 11 passOp
  openBlock o1 b1 ho1
  iterate 3 passOp
  openBlock o5 b5 ho5
  iterate 7 passOp
  openBlock n1 bn1 hn1
  iterate 3 passOp
  openBlock n5 bn5 hn5
  iterate 13 passOp
  openBlock x0 bx hx
  openBlock req br hr
  iterate 13 passOp -- deletion and room
  have ta := bt.a
  have xb := bx.b
  mstep less hless
  mstep fee hfee
  iterate 3 passOp -- payout
  have ⟨_, _, _, _⟩ := b1
  mstep count hcount
  mstep fees' hfees
  mstep dues hdues
  iterate 2 passOp
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, counts⟩
  iterate 17 passOp -- kept blocks and transaction
  iterate 18 passOp -- request and path
  iterate 24 passOp -- quorum and signed fields
  iterate 27 passOp -- record and tree
  iterate 8 passOp -- HTTP and JSON readers
  openBlock words bw hw
  openChain hs with letter hl
  bfrag hashD_bwp hs (by dlt) (by dlt) with inbox hi
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, same⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have ef : V fee.id = feeWord mem := by
    have et : t0.v V = termD mem 0 := ht
    unfold feeWord
    rw [← et, ← hx]
    simp only [hfee, hless, maskOf_getLsbD_zero, decide_eq_true_eq]
    rfl
  have zz : (Sovereign.Book.zD zero).v V = Dg.zero := by simp only [DW.v, Sovereign.Book.zD, h0]; rfl
  have cells : answerCells mem = [req.v V, (⟨zero, zero, zero, fee⟩ : DW).v V, words.v V] := by
    rw [hr, hw]
    simp only [answerCells, DW.v, h0, ef]
  rw [zz] at hl
  have old : o1.v V = oldD mem 1 := ho1
  have old5 : o5.v V = oldD mem 5 := ho5
  rw [old5, hl.1] at hi
  unfold inboxC
  rw [cells]
  refine ⟨?_, hl.2, hi.2, hn5.symm.trans ((same rfl).trans hi.1)⟩
  refine hn1.symm.trans ((counts rfl).trans ?_)
  rw [← old]
  simp only [DW.v, hcount, hfees, hdues, h1, ef]

theorem inbox_of_run {mem : Heap} {r : SRec} (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    inboxC H Q mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i =>
    if i = 0 then inboxC H Q else fun _ _ _ _ _ => True
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sp K src := by
    intro src hm
    by_cases h : src.regionId = 0
    · have he : entrySrc ∈ book.srcs :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
      have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm entrySrc he
        (by rw [h, entrySrc, PublicHttps.regionC_id]; rfl)
      rw [eq]
      exact inbox_region hs K rfl
    · intro m a b fuel cs rs hc status env
      simp only [K, ite_eq_right h]
  have result := prove_sembook_all_records book (uniqueRegionIds_lt agentFulfil_unique)
    sp K all mem r run ok
  rw [hr] at result
  exact result

/-- The exact updated agent follows from an opening of the word digest.
Only the interpretation of a receipt by `step` needs a host. -/
theorem updated_of_entry {mem : Heap} {r : SRec} {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T) (eqT : T.dg H = dgAt r.carry 4)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s) (eqS : s.dg H = dgAt r.carry 0)
    (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let i := (cellD mem cArg).c.toNat
    ∃ d ask, s.dues[i]? = some d ∧ d.way = .call ask ∧
      nar d.to = chain H (requestCells mem) ∧ hi d.to = Dg.zero ∧
      (cellD mem (cX 3) = numD ask.episode ask.place 1 0) ∧
      feeWord mem = w64 (T.reply d.lamports) ∧
      ∀ words : List Nat, wordsD H (words.take T.words) = cellD mem cWordsDg →
        let letter : Letter := ⟨d.to, words.take T.words, T.reply d.lamports⟩
        let t := { s with dues := s.dues.eraseIdx i, inbox := s.inbox ++ [letter] }
        recAt mem (mem r.ret).1 = t.dg H ∧
        (WordsIn H Q (words.take T.words) → AgentIn H Q t) ∧
        ∀ (host : Host Reflex) (receipt : List UInt8) (keeper : Key),
          host.answers receipt = some ⟨d.to, ask, keeper, words⟩ →
          step host T (cellD mem cAt).b.toNat s (.fulfil keeper receipt) = some t ∧
          (Move.fulfil keeper receipt).gain host T s = -((d.lamports - T.reply d.lamports : Nat) : Int) := by
  obtain ⟨qT, eT, qO, eO, opened, _, _, tag, space, lt, q, deletion⟩ := prefix_of_run hs run hr ok
  have hT := chain_eq nb kt.whole qT (eqT.trans eT.symm)
  have hS := chain_eq nb ks.whole qO (eqS.trans eO.symm)
  have b : Before H Q mem T s :=
    ⟨nb, isTerms_of (List.cons.inj hT).2.symm, isAgent_of (List.cons.inj hS).2.symm,
      kt, ks.toPartsIn, ft, fit, good⟩
  have room := ft.room
  have inbox := good.inbox
  rw [b.old.b1, b.terms.b1, numD_a (by omega), numD_b (by omega)] at space
  obtain ⟨d, ask, here, cells, call, root, known, accepted⟩ :=
    fulfil_of_deleted_call b lt q deletion tag space
  have request : cellD mem (cX 1) = nar d.to :=
    congrArg (fun xs : List Dg => xs.getD 1 Dg.zero) cells
  have narrow : cellD mem (cX 2) = hi d.to :=
    congrArg (fun xs : List Dg => xs.getD 2 Dg.zero) cells
  have high := narrow.symm.trans opened.narrow
  have paid : (cellD mem (cX 0)).b = w64 d.lamports :=
    congrArg (fun xs : List Dg => (xs.getD 0 Dg.zero).b) cells
  have small := lt_word (fit.dues d (List.mem_of_getElem? here)).lamports
  have least : (termD mem 0).a = w64 T.least := by rw [b.terms.b0]; rfl
  have fee : feeWord mem = w64 (T.reply d.lamports) := by
    unfold feeWord
    dsimp only
    rw [paid, least, w64_toNat small, w64_toNat (lt_word ft.least)]
    by_cases h : T.least < d.lamports
    · rw [ite_eq_left h, Terms.reply, Nat.min_eq_left (Nat.le_of_lt h)]
    · rw [ite_eq_right h, Terms.reply, Nat.min_eq_right (Nat.le_of_not_lt h)]
  have which : cellD mem (cX 3) = d.way.more H :=
    congrArg (fun xs : List Dg => xs.getD 3 Dg.zero) cells
  rw [call] at which
  refine ⟨d, ask, here, call, request.symm.trans opened.digest.symm, high, which, fee, ?_⟩
  intro words wordEq
  let letter : Letter := ⟨d.to, words.take T.words, T.reply d.lamports⟩
  let t := { s with dues := s.dues.eraseIdx (cellD mem cArg).c.toNat, inbox := s.inbox ++ [letter] }

  obtain ⟨counts, ql, qi, n5⟩ := inbox_of_run hs run hr ok
  obtain ⟨whole, post, _⟩ := returned_of_run hs run hr ok
  have blocks : answerCells mem = letter.blocks H := by
    unfold answerCells
    rw [request, fee, ← wordEq]
    simp only [letter, Letter.blocks, hiN, high]
    rfl
  rw [blocks] at ql
  rw [blocks, b.old.b5] at qi n5
  have k := opened.kept
  have o := b.old
  have after : IsAgent H (newD mem) t := by
    refine ⟨(k 0 (by decide)).trans o.b0, counts.trans ?_,
      (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4,
      n5.trans (letters_append _ _).symm, (k 6 (by decide)).trans o.b6, root,
      (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
    rw [o.b1, fee]
    change (⟨w64 s.inbox.length + 1#64, w64 (fees s.inbox) + w64 letter.fee,
      w64 s.dues.length - 1#64, w64 0⟩ : Dg) =
      numD (s.inbox ++ [letter]).length (fees (s.inbox ++ [letter]))
        (s.dues.eraseIdx (cellD mem cArg).c.toNat).length 0
    have idx := (List.getElem?_eq_some_iff.1 here).1
    have dueBound := good.dues
    rw [show (1#64 : Word) = w64 1 from rfl, Sovereign.Book.w64_add, Sovereign.Book.w64_add,
      w64_sub (by omega) (by omega), fees_one, List.length_append, List.length_eraseIdx_of_lt idx]
    rfl
  unfold newCells at post whole
  rw [after.blocks] at post whole
  refine ⟨post, fun win => ⟨?_, whole⟩, fun host receipt keeper answer =>
    accepted host receipt keeper words _ answer⟩
  have lin : LetterIn H Q letter := ⟨win, ql⟩
  exact ⟨ks.mind, ks.memory, ks.inbox.append lin qi, ks.cut, known, ks.next, ks.assets⟩

/-- The ledger post digest is that of the semantic step whenever the host
recognizes the call and the returned words open the answer commitment.
The existence of such a receipt is not part of this theorem. -/
theorem post_of_entry {mem : Heap} {r : SRec} {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T) (eqT : T.dg H = dgAt r.carry 4)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s) (eqS : s.dg H = dgAt r.carry 0)
    (hs : IsComp H Q sp)
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let i := (cellD mem cArg).c.toNat
    ∃ d ask, s.dues[i]? = some d ∧ d.way = .call ask ∧
      nar d.to = chain H (requestCells mem) ∧ hi d.to = Dg.zero ∧
      ∀ (host : Host Reflex) (receipt : List UInt8) (keeper : Key) (words : List Nat),
        host.answers receipt = some ⟨d.to, ask, keeper, words⟩ →
        wordsD H (words.take T.words) = cellD mem cWordsDg →
        ∃ t, step host T (cellD mem cAt).b.toNat s (.fulfil keeper receipt) = some t ∧
          recAt mem (mem r.ret).1 = t.dg H ∧
          (WordsIn H Q (words.take T.words) → AgentIn H Q t) := by
  obtain ⟨d, ask, here, way, req, hi, _, _, updated⟩ :=
    updated_of_entry nb kt ft eqT ks fit good eqS hs run hr ok
  refine ⟨d, ask, here, way, req, hi, ?_⟩
  intro host receipt keeper words answer wordEq
  obtain ⟨post, known, accepted⟩ := updated words wordEq
  exact ⟨_, (accepted host receipt keeper answer).1, post, known⟩

#assert_std_axioms inbox_region inbox_of_run updated_of_entry post_of_entry
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
