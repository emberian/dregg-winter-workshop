-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenBlockCircuit

/-!
# What an accepted batch of a token's transfers says of two Ethereum states

`batch_sound` and `batchKey_sound` (`TokenBlockCircuit` has the circuit and says what they mean),
`batch_state`: the same of the tries Ethereum builds.
-/

namespace Dreggference.Evm.TokenBlockCircuit
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.BlockLeaf Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor
open Dreggference.Evm.BlockLog Dreggference.Evm.BlockState Dreggference.Evm.NodeTmpl Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256
open Dreggference.Evm.Weth9 (Xfer)
open Dreggference.Evm.Weth9BlockCircuit (chunkLen digestOf batchLen chunksOf holder xfer xfers Posted wordAt postedOf
  finalW_sound digestW_sound look_nodup getSteps)
open Dreggference.Evm.TokenRun (mapSlot)
open Dreggference.Evm.TokenRule
set_option autoImplicit false

/-- What a batch's statement hashes: the codes the rule pins, and what the block's statements hash. -/
def batchSeen (R : Rule) (L : List AcctLog) (P T0 : Node) (st st' : State) : List Raw :=
  R.code.data.toList :: (R.others.map (·.code.data.toList) ++ blockSeen L P T0 st st')

/-- **What an accepted batch of the rule `R` and the plan `P` says** of its witness `w` and public
words. As `Weth9BlockCircuit.BatchOk`, but for what runs: the transfers run in order where the rule takes
each of them. -/
def BatchOk (R : Rule) (P : Plan) (L : List Entry) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) : Prop :=
  ∃ (f : Nat → BitVec 64) (m n : Nat) (Lg : List AcctLog) (Pb Pa : Node),
    f = postedOf w L ∧ m = P.m R ∧ n = P.n ∧ Lg = P.B.openLog w ∧ Pb = P.B.openB w ∧ Pa = P.B.openA w ∧
    Posted f m n ∧ digestOf (chunksOf m n) f = pubBytes pubIo 3 ∧ pubIo.getD 16 0 = BitVec.ofNat 64 n ∧
    Opened (pubBytes pubIo 0) Pb Lg ∧ Closed Pb Pa Lg ∧ rootOf Pa = pubBytes pubIo 1 ∧ P.B.Spells Lg Pb Pa ∧
    let tok := (Sym.pubNat pubIo 2).toAddress
    ∀ (T0 : Node) (st : State), Holds T0 st → rootOf T0 = pubBytes pubIo 0 →
      Clash (batchSeen R Lg Pb T0 st (R.afters tok (xfers f m n) st)) ∨ ((st.get tok).code = R.code ∧
        (∀ o ∈ R.others, o.addr ≠ tok ∧ (st.get o.addr).code = o.code) ∧
        ((∀ t ∈ xfers f m n, R.takes t = true) → Batch R tok st (xfers f m n) (R.afters tok (xfers f m n) st)) ∧
        (∃ T', Holds T' (R.afters tok (xfers f m n) st)) ∧
        ∀ U, Holds U (R.afters tok (xfers f m n) st) → rootOf U = pubBytes pubIo 1)

theorem afters_acct (R : Rule) (tok a : Address) : ∀ (ts : List Xfer) (st : State),
    BlockLog.acctW ((R.afters tok ts st).get a) = BlockLog.acctW (st.get a)
  | [], _ => rfl
  | t :: ts, st => (afters_acct R tok a ts (R.after tok st t)).trans (by
      obtain ⟨h1, h2, h3⟩ := after_code R tok st t a
      simp only [BlockLog.acctW, h1, h2, h3])

theorem afters_other (R : Rule) (tok : Address) {a : Address} (ha : a ≠ tok) : ∀ (ts : List Xfer) (st : State),
    (R.afters tok ts st).get a = st.get a
  | [], _ => rfl
  | t :: ts, st => (afters_other R tok ha ts (R.after tok st t)).trans (after_other R tok st t ha)

theorem keys_after (es : List Ent) : (es.flatMap entAfter).map (·.1) = (es.flatMap entBefore).map (·.1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, ih]
    congr 1
    simp [entAfter, entBefore, List.map_map, Function.comp_def]

/-- An entry of the log. -/
def entOf (B : BlockS) (w : Nat → BitVec 64) (i : Nat) : Ent :=
  (addrOf w ((B.acct i).a (insOf B.nIns)),
   ⟨(B.acct i).nB w (insOf B.nIns), (B.acct i).bB w (insOf B.nIns), (B.acct i).cB w (insOf B.nIns)⟩,
   (B.acct i).slotsOf w (insOf B.nIns),
   ⟨(B.acct i).nA w (insOf B.nIns), (B.acct i).bA w (insOf B.nIns), (B.acct i).cA w (insOf B.nIns)⟩)

theorem slotsOf_storOf (w : Nat → BitVec 64) (A : AcctS) (ins : List WWord) : A.slotsOf w ins = slotsLog w (storOf A) ins := by
  unfold AcctS.slotsOf storOf
  cases A.sto <;> rfl

theorem not_extra {T : StorS} {s : Nat} (h : s ∈ T.touched) : (T.slot s).extra = false := (touched_lt h).2

theorem vA_eq (w : Nat → BitVec 64) (ins : List WWord) {T : StorS} {s : Nat} (h : s ∈ T.touched) :
    (T.slot s).vA w ins = valOf w (in4 ins ((T.slot s).o + 8)) := by
  unfold SlotS.vA; rw [not_extra h]; rfl

theorem split_get {α : Type} (l : List α) (m i : Nat) (x : α) (h : l[i]? = some x) :
    (i < m ∧ (l.take m)[i]? = some x) ∨ (m ≤ i ∧ (l.drop m)[i - m]? = some x) := by
  by_cases hi : i < m
  · exact .inl ⟨hi, by rw [List.getElem?_take, ite_eq_left hi]; exact h⟩
  · exact .inr ⟨by omega, by rw [List.getElem?_drop, show m + (i - m) = i by omega]; exact h⟩

/-- An other account's slots are as they were. -/
theorem other_kept {w : Nat → BitVec 64} {L : List Entry} {ins : List WWord} {o : Other} {A : AcctS} {m : Nat}
    (h : OtherSays w L ins o A) (hok : otherOk m o A = true) : ∀ i s : Nat, (storOf A).touched[i]? = some s →
      ((storOf A).slot s).vA w ins = ((storOf A).slot s).vB w ins := by
  intro i s hs
  have hmem := List.mem_of_getElem? hs
  rw [vA_eq w ins hmem]
  unfold SlotS.vB
  obtain ⟨_, _, hf, hc⟩ := h
  simp only [otherOk, beq_iff_eq] at hok
  rcases split_get _ o.fixed.length i s hs with ⟨hi, h1⟩ | ⟨hi, h1⟩
  · obtain ⟨_, h2, h3⟩ := hf i s _ h1 (List.getElem?_eq_getElem hi)
    rw [h2, h3]
  · cases hcl : o.clear with
    | none =>
      have := (List.getElem?_eq_some_iff.1 hs).1
      rw [hok, hcl] at this
      simp at this
      omega
    | some b =>
      obtain ⟨_, h2, h3⟩ := hc b hcl _ s h1
      rw [h2, h3]

/-- **The state's facts and the batch's rows give the batch.** -/
theorem batch_of_facts (w : Nat → BitVec 64) {R : Rule} (law : R.Law) (P : Plan) (hP : P.okRest R = true) (L : List Entry)
    {r0 r1 : Raw} {Lg : List AcctLog} {Pb Pa : Node} (ho : Opened r0 Pb Lg) (hcl : Closed Pb Pa Lg) (hr1 : rootOf Pa = r1)
    (hbe : before Lg = (P.B.log w).flatMap entBefore) (haf : after Lg = (P.B.log w).flatMap entAfter)
    (hcode : KeepsCode w (insOf P.B.nIns) P.A (kec R.code.data.toList))
    (hhold : ∀ k s, (P.held R)[k]? = some s →
      slotOf w (in4 (insOf P.B.nIns) (P.T.slot s).o) = R.slot (holder (postedOf w L) k))
    (hown : ∀ (q s : Nat) (e : U256 × U256), (P.own R)[q]? = some s → R.fixed[q]? = some e →
      slotOf w (in4 (insOf P.B.nIns) (P.T.slot s).o) = e.1 ∧ valOf w (in4 (insOf P.B.nIns) ((P.T.slot s).o + 4)) = e.2.toNat ∧
        valOf w (in4 (insOf P.B.nIns) ((P.T.slot s).o + 8)) = e.2.toNat)
    (hoth : ∀ (i : Nat) (o : Other), R.others[i]? = some o → OtherSays w L (insOf P.B.nIns) o (P.B.acct (i + 1)))
    (cv fin : Nat → Nat) (hcv : ∀ k s, (P.held R)[k]? = some s → cv k = (P.T.slot s).vB w (insOf P.B.nIns))
    (hbelow : R.frozen = true → ∀ k < P.m R, cv k < 2 ^ 255)
    (hfin : ∀ k s, (P.held R)[k]? = some s → fin k = (P.T.slot s).vA w (insOf P.B.nIns))
    (hmv : Moves R.frozen (postedOf w L) (P.m R) (1 + 3 * P.m R) P.steps cv fin) (T0 : Node) (st : State) (hT0 : Holds T0 st)
    (hr0 : rootOf T0 = r0) (tok : Address) (htok : addrOf w (P.A.a (insOf P.B.nIns)) = tok) :
    Clash (batchSeen R Lg Pb T0 st (R.afters tok (xfers (postedOf w L) (P.m R) P.n) st)) ∨
    ((st.get tok).code = R.code ∧ (∀ o ∈ R.others, o.addr ≠ tok ∧ (st.get o.addr).code = o.code) ∧
      ((∀ t ∈ xfers (postedOf w L) (P.m R) P.n, R.takes t = true) →
        Batch R tok st (xfers (postedOf w L) (P.m R) P.n) (R.afters tok (xfers (postedOf w L) (P.m R) P.n) st)) ∧
      (∃ T', Holds T' (R.afters tok (xfers (postedOf w L) (P.m R) P.n) st)) ∧
      ∀ U, Holds U (R.afters tok (xfers (postedOf w L) (P.m R) P.n) st) → rootOf U = r1) := by
  generalize hf : postedOf w L = f at *
  by_cases nb : Clash (batchSeen R Lg Pb T0 st (R.afters tok (xfers f (P.m R) P.n) st))
  · exact .inl nb
  right
  have hqs : ∀ x ∈ blockSeen Lg Pb T0 st (R.afters tok (xfers f (P.m R) P.n) st),
      x ∈ batchSeen R Lg Pb T0 st (R.afters tok (xfers f (P.m R) P.n) st) :=
    fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hq := (covers_blockSeen ..).mono hqs
  have hq' := (coversAfter_blockSeen ..).mono hqs
  simp only [Plan.okRest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP
  obtain ⟨⟨⟨⟨⟨⟨htouch, _⟩, hfl⟩, hm⟩, hn⟩, hidx⟩, hothok⟩ := hP
  generalize hins : insOf P.B.nIns = ins at *
  have hlen : P.T.touched.length = P.m R + R.fixed.length := by unfold Plan.m; omega
  have hheld : (P.held R).length = P.m R := by unfold Plan.held; rw [List.length_take]; omega
  have hownl : (P.own R).length = R.fixed.length := by unfold Plan.own; rw [List.length_drop]; omega
  have hokj : ∀ (i : Nat) (o : Other), R.others[i]? = some o → otherOk (P.m R) o (P.B.acct (i + 1)) = true := by
    intro i o hi
    have := hothok (o, i) (by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by rw [List.getElem?_zipIdx, hi]; simp⟩)
    simpa using this
  -- the log
  have hlog : P.B.log w = entOf P.B w 0 :: (List.range R.others.length).map fun i => entOf P.B w (i + 1) := by
    unfold BlockS.log
    rw [htouch, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  have he0 : ∀ kv, kv ∈ entBefore (entOf P.B w 0) → kv ∈ before Lg := fun kv h => by
    rw [hbe, hlog, List.flatMap_cons]; exact List.mem_append_left _ h
  have hej : ∀ i < R.others.length, ∀ kv, kv ∈ entBefore (entOf P.B w (i + 1)) → kv ∈ before Lg := fun i hi kv h => by
    rw [hbe, hlog, List.flatMap_cons]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, h⟩)
  have hnd : ((before Lg).map (·.1)).Nodup := before_keys_nodup ho.addrs ho.slots
  have hndA : ((after Lg).map (·.1)).Nodup := by rw [haf, keys_after, ← hbe]; exact hnd
  have hagree : ∀ k v, (k, v) ∈ before Lg → view st k = v := fun k v h =>
    before_agrees nb ho hT0 (opened_refines_in nb ho hT0 hr0 hq.opened hq.honest) hq k v (look_nodup hnd h)
  -- the token's slots
  have hE0 : entOf P.B w 0 = (tok, ⟨P.A.nB w ins, P.A.bB w ins, P.A.cB w ins⟩, slotsLog w P.T ins,
      ⟨P.A.nA w ins, P.A.bA w ins, P.A.cA w ins⟩) := by
    unfold entOf; rw [hins, slotsOf_storOf, ← htok]; rfl
  have hslot0 : ∀ i s : Nat, P.T.touched[i]? = some s →
      (Key.slot tok (slotOf w (in4 ins (P.T.slot s).o)), Val.word ((P.T.slot s).vB w ins)) ∈ before Lg := by
    intro i s hs
    refine he0 _ ?_
    rw [hE0]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, List.mem_of_getElem? hs, rfl⟩, rfl⟩)
  have hkeys : (P.T.touched.map fun s => slotOf w (in4 ins (P.T.slot s).o)).Nodup := by
    rw [hbe, hlog, List.flatMap_cons, List.map_append, List.nodup_append] at hnd
    have h1 := hnd.1
    rw [hE0] at h1
    simp only [entBefore, List.map_cons, List.map_map, List.nodup_cons, slotsLog] at h1
    have h2 := h1.2
    exact List.Pairwise.of_map (S := fun a b => a ≠ b) (fun x => Key.slot tok x) (fun a b h e => h (e ▸ rfl)) (by
      rw [List.map_map]; exact h2)
  have hinjT : ∀ i j s t : Nat, P.T.touched[i]? = some s → P.T.touched[j]? = some t →
      slotOf w (in4 ins (P.T.slot s).o) = slotOf w (in4 ins (P.T.slot t).o) → i = j := by
    intro i j s t hi hj he
    have e1 : (P.T.touched.map fun s => slotOf w (in4 ins (P.T.slot s).o))[i]? = some (slotOf w (in4 ins (P.T.slot s).o)) := by
      rw [List.getElem?_map, hi]; rfl
    have e2 : (P.T.touched.map fun s => slotOf w (in4 ins (P.T.slot s).o))[j]? = some (slotOf w (in4 ins (P.T.slot t).o)) := by
      rw [List.getElem?_map, hj]; rfl
    exact (List.Nodup.getElem?_inj (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hi).1) hkeys).1
      (by rw [e1, e2, he])
  have hgets : ∀ k, k < P.m R → ∃ s, (P.held R)[k]? = some s ∧ P.T.touched[k]? = some s := fun k hk => by
    refine ⟨_, List.getElem?_eq_getElem (by rw [hheld]; exact hk), ?_⟩
    have : (P.held R)[k]? = P.T.touched[k]? := by unfold Plan.held; rw [List.getElem?_take, ite_eq_left hk]
    rw [← this, List.getElem?_eq_getElem (by rw [hheld]; exact hk)]
  have hgetq : ∀ q, q < R.fixed.length → ∃ s, (P.own R)[q]? = some s ∧ P.T.touched[P.m R + q]? = some s := fun q hq => by
    refine ⟨_, List.getElem?_eq_getElem (by rw [hownl]; exact hq), ?_⟩
    have : (P.own R)[q]? = P.T.touched[P.m R + q]? := by unfold Plan.own; rw [List.getElem?_drop]
    rw [← this, List.getElem?_eq_getElem (by rw [hownl]; exact hq)]
  have hinj : ∀ i j, i < P.m R → j < P.m R → R.slot (holder f i) = R.slot (holder f j) → i = j := by
    intro i j hi hj he
    obtain ⟨si, h1, h2⟩ := hgets i hi
    obtain ⟨sj, h3, h4⟩ := hgets j hj
    exact hinjT i j si sj h2 h4 (by rw [hhold i si h1, hhold j sj h3, he])
  have hstart : ∀ j < P.m R, (bal st tok (R.slot (holder f j))).toNat = cv j := by
    intro j hj
    obtain ⟨s, h1, h2⟩ := hgets j hj
    have := hagree _ _ (hslot0 j s h2)
    rw [hhold j s h1, ← hcv j s h1] at this
    simpa [view, bal] using this
  have hcodeT : (st.get tok).code = R.code := by
    have h0 := hagree (.acct tok) (.acct ⟨P.A.nB w ins, P.A.bB w ins, P.A.cB w ins⟩)
      (he0 _ (by rw [hE0]; exact List.mem_cons_self))
    simp only [view, Val.acct.injEq] at h0
    have h1 : kec (st.get tok).code.data.toList = P.A.cB w ins := congrArg AcctW.code h0
    exact code_eq_in nb (hq.codes _ (mem_codeBytes st tok)) List.mem_cons_self (h1.trans hcode.2.2.2)
  have hfixed : ∀ e ∈ R.fixed, bal st tok e.1 = e.2 ∧ ∀ p ∈ (List.range (P.m R)).map (holder f), e.1 ≠ R.slot p := by
    intro e he
    obtain ⟨q, hq1⟩ := List.mem_iff_getElem?.1 he
    have hql := (List.getElem?_eq_some_iff.1 hq1).1
    obtain ⟨s, h1, h2⟩ := hgetq q hql
    obtain ⟨g1, g2, _⟩ := hown q s e h1 hq1
    refine ⟨?_, fun p hp hpe => ?_⟩
    · have := hagree _ _ (hslot0 _ s h2)
      rw [g1] at this
      simp only [view, SlotS.vB, g2, Val.word.injEq] at this
      exact U256.toNat_inj _ _ this
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      have hj' := List.mem_range.1 hj
      obtain ⟨sj, h3, h4⟩ := hgets j hj'
      have := hinjT _ _ s sj h2 h4 (by rw [g1, hhold j sj h3]; exact hpe)
      omega
  -- the other accounts
  have hEj : ∀ (i : Nat) (o : Other), R.others[i]? = some o → (entOf P.B w (i + 1)).1 = o.addr ∧
      (entOf P.B w (i + 1)).2.1 = ⟨(P.B.acct (i + 1)).nB w ins, (P.B.acct (i + 1)).bB w ins, kec o.code.data.toList⟩ ∧
      entAfter (entOf P.B w (i + 1)) = entBefore (entOf P.B w (i + 1)) := by
    intro i o hi
    obtain ⟨g1, ⟨k1, k2, k3, k4⟩, _⟩ := hoth i o hi
    have hkept := other_kept (hoth i o hi) (hokj i o hi)
    refine ⟨by unfold entOf; rw [hins]; exact g1, by unfold entOf; simp only [hins, k4], ?_⟩
    unfold entAfter entBefore entOf
    simp only [hins, k1, k2, k3, slotsOf_storOf]
    congr 1
    unfold slotsLog
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hs
    simp only [Function.comp_apply, hkept q s hq]
  have hslotj : ∀ (i : Nat) (o : Other), R.others[i]? = some o → ∀ s ∈ (storOf (P.B.acct (i + 1))).touched,
      (Key.slot o.addr (slotOf w (in4 ins ((storOf (P.B.acct (i + 1))).slot s).o)),
        Val.word (((storOf (P.B.acct (i + 1))).slot s).vB w ins)) ∈ before Lg := by
    intro i o hi s hs
    refine hej i (List.getElem?_eq_some_iff.1 hi).1 _ ?_
    unfold entBefore
    rw [(hEj i o hi).1]
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(slotOf w (in4 ins ((storOf (P.B.acct (i + 1))).slot s).o),
      ((storOf (P.B.acct (i + 1))).slot s).vB w ins, ((storOf (P.B.acct (i + 1))).slot s).vA w ins), ?_, rfl⟩)
    unfold entOf
    rw [hins, slotsOf_storOf]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  have hacctj : ∀ (i : Nat) (o : Other), R.others[i]? = some o → (Key.acct o.addr,
      Val.acct ⟨(P.B.acct (i + 1)).nB w ins, (P.B.acct (i + 1)).bB w ins, kec o.code.data.toList⟩) ∈ before Lg := by
    intro i o hi
    refine hej i (List.getElem?_eq_some_iff.1 hi).1 _ ?_
    unfold entBefore
    rw [(hEj i o hi).1, (hEj i o hi).2.1]
    exact List.mem_cons_self
  have hne : ∀ (i : Nat) (o : Other), R.others[i]? = some o → o.addr ≠ tok := by
    intro i o hi e
    have hnd' := hnd
    rw [hbe, hlog, List.flatMap_cons, List.map_append, List.nodup_append] at hnd'
    refine hnd'.2.2 (.acct tok) (by rw [hE0]; exact List.mem_cons_self) (.acct o.addr) ?_ (by rw [e])
    refine List.mem_map.2 ⟨(Key.acct o.addr, Val.acct (entOf P.B w (i + 1)).2.1), ?_, rfl⟩
    refine List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1, rfl⟩, ?_⟩
    unfold entBefore; rw [(hEj i o hi).1]; exact List.mem_cons_self
  have hcodej : ∀ (i : Nat) (o : Other), R.others[i]? = some o → (st.get o.addr).code = o.code := by
    intro i o hi
    have h0 := hagree _ _ (hacctj i o hi)
    simp only [view, Val.acct.injEq] at h0
    exact code_eq_in nb (hq.codes _ (mem_codeBytes st o.addr))
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? hi)))) (congrArg AcctW.code h0)
  have hholds : ∀ o ∈ R.others, o.Holds st ((List.range (P.m R)).map (holder f)) := by
    intro o ho'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ho'
    obtain ⟨_, _, hfx, hclr⟩ := hoth i o hi
    have hokl := hokj i o hi
    simp only [otherOk, beq_iff_eq] at hokl
    refine ⟨hcodej i o hi, fun e he => ?_, fun b hb p hp => ?_⟩
    · obtain ⟨q, hq1⟩ := List.mem_iff_getElem?.1 he
      have hql := (List.getElem?_eq_some_iff.1 hq1).1
      have hlt : q < ((storOf (P.B.acct (i + 1))).touched.take o.fixed.length).length := by
        rw [List.length_take]; omega
      obtain ⟨g1, g2, _⟩ := hfx q _ e (List.getElem?_eq_getElem hlt) hq1
      have := hagree _ _ (hslotj i o hi _ (List.mem_of_mem_take (List.getElem_mem hlt)))
      rw [g1] at this
      simp only [view, SlotS.vB, g2, Val.word.injEq] at this
      exact U256.toNat_inj _ _ this
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      have hj' := List.mem_range.1 hj
      rw [hb] at hokl
      simp only [Option.isSome_some, ite_true] at hokl
      have hlt : j < ((storOf (P.B.acct (i + 1))).touched.drop o.fixed.length).length := by
        rw [List.length_drop]; omega
      obtain ⟨g1, g2, _⟩ := hclr b hb j _ (List.getElem?_eq_getElem hlt)
      have := hagree _ _ (hslotj i o hi _ (List.mem_of_mem_drop (List.getElem_mem hlt)))
      rw [g1, hf] at this
      simp only [view, SlotS.vB, g2, Val.word.injEq] at this
      exact U256.toNat_inj _ _ this
  have hready : R.Ready st tok ((List.range (P.m R)).map (holder f)) :=
    ⟨hcodeT, fun e he => (hfixed e he).1, fun e he => (hfixed e he).2, hholds, fun hz p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      rw [hstart j (List.mem_range.1 hj)]; exact hbelow hz j (List.mem_range.1 hj)⟩
  have hneAll : ∀ o ∈ R.others, o.addr ≠ tok := fun o h => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact hne i o hi
  obtain ⟨hB, hends, hout⟩ := runs_of_moves law f (P.m R) tok hm hinj hneAll fin P.steps 0 cv st
    (fun t ht => by simpa using hidx t ht) hready hstart (by simpa using hmv)
  have hts : (List.range' 0 P.steps.length).map (xfer f (P.m R)) = xfers f (P.m R) P.n := rfl
  rw [hts] at hB hends hout
  have hv : view (R.afters tok (xfers f (P.m R) P.n) st) = upd (view st) (after Lg) := by
    funext k
    unfold upd
    cases hk : look (after Lg) k with
    | some v =>
      have hmem := look_mem hk
      rw [haf, hlog, List.flatMap_cons] at hmem
      rcases List.mem_append.1 hmem with hmem | hmem
      · rw [hE0] at hmem
        simp only [entAfter, List.mem_cons, List.mem_map] at hmem
        rcases hmem with h | ⟨e, he, h⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h0 := hagree (.acct tok) (.acct ⟨P.A.nB w ins, P.A.bB w ins, P.A.cB w ins⟩)
            (he0 _ (by rw [hE0]; exact List.mem_cons_self))
          simp only [Option.getD_some, view, afters_acct, hcode.1, hcode.2.1, hcode.2.2.1]
          exact h0
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
          simp only [Option.getD_some, view]
          refine congrArg Val.word ?_
          rcases split_get _ (P.m R) i s hi with ⟨him, h1⟩ | ⟨him, h1⟩
          · rw [hhold i s h1]
            exact (hends i him).trans (hfin i s h1)
          · have hil := (List.getElem?_eq_some_iff.1 hi).1
            obtain ⟨g1, g2, g3⟩ := hown (i - P.m R) s _ h1 (List.getElem?_eq_getElem (show i - P.m R < R.fixed.length by omega))
            have hx := hfixed _ (List.getElem_mem (show i - P.m R < R.fixed.length by omega))
            rw [g1, vA_eq w ins hs, g3]
            have := hout _ fun j hj => Ne.symm (hx.2 _ (List.mem_map_of_mem (List.mem_range.2 hj)))
            exact congrArg U256.toNat (this.trans hx.1)
      · obtain ⟨E, hE, hmem⟩ := List.mem_flatMap.1 hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hE
        have hi' := List.mem_range.1 hi
        have hio := List.getElem?_eq_getElem hi'
        rw [(hEj i _ hio).2.2] at hmem
        have h1 := hagree k v (hej i hi' _ hmem)
        rw [Option.getD_some, ← h1]
        have hnt := hne i _ hio
        have hac := (hEj i _ hio).1
        unfold entBefore at hmem
        rw [hac] at hmem
        simp only [List.mem_cons, List.mem_map] at hmem
        rcases hmem with h | ⟨e, _, h⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [view, afters_acct]
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [view, afters_other R tok hnt]
    | none =>
      rw [Option.getD_none]
      cases k with
      | acct a => simp only [view, afters_acct]
      | slot a x =>
        by_cases ha : a = tok
        · subst ha
          have hx : ∀ j < P.m R, R.slot (holder f j) ≠ x := by
            intro j hj e
            obtain ⟨s, h1, h2⟩ := hgets j hj
            have : look (after Lg) (.slot a x) = some (.word ((P.T.slot s).vA w ins)) := look_nodup hndA (by
              rw [haf, hlog, List.flatMap_cons, hE0]
              refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, List.mem_of_getElem? h2, rfl⟩, ?_⟩))
              simp only [hhold j s h1, e])
            rw [this] at hk; cases hk
          have := hout x hx
          simp only [view]
          exact congrArg (fun z : U256 => Val.word z.toNat) this
        · simp only [view, afters_other R tok ha]
  obtain ⟨T', hH, _, hU⟩ := state_after_in nb ho hcl hT0 hr0 hq hq' hv
  exact ⟨hcodeT, fun o h => by obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact ⟨hne i o hi, hcodej i o hi⟩, hB, ⟨T', hH⟩,
    fun U hU' => (hU U hU').trans hr1⟩

#assert_std_axioms batch_of_facts

theorem batchBody_sound (w : Nat → BitVec 64) {R : Rule} (law : R.Law) (P : Plan) (hP : P.okRest R = true) (L : List Entry)
    (hL : LanesHold w L) (pub : WVec 8) (q : WVec 9) (hst : StateOk P.B w (pub.words.map (·.val w))) :
    SlabSound w (batchBody R P L q) (fun _ => BatchOk R P L w ((pub.words ++ q.words).map (·.val w))) := by
  have hP' := hP
  simp only [Plan.okRest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP'
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hfl⟩, hm⟩, hn⟩, hidx⟩, _⟩ := hP'
  have hheld : (P.held R).length = P.m R := by unfold Plan.held; rw [List.length_take]; unfold Plan.m; omega
  have hql : q.words.length = 9 := q.len_eq
  have hpl : pub.words.length = 8 := pub.len_eq
  have hin4 : ∀ o, (linsOf (in4 (insOf P.B.nIns) o)).length = 4 := fun o => by simp [linsOf, in4_length]
  unfold batchBody
  apply (eqW_sound w _ _ (by rw [AcctS.a, hin4]; simp [linsOf, hql])).step; intro _ htok
  apply Weth9BlockCircuit.stepRows (codeW _ _ _)
  intro _ sc _ rc
  have hcode := keepsCode_of_rows w (insOf P.B.nIns) P.A R.code.data.toList sc rc
  apply (emitRow_sound w _).step; intro _ hhead
  apply (emitRows_sound w _).step; intro _ htail
  apply (partyW_sound w L hL _ P.T R.base 0 (P.held R)).step; intro _ hhold
  apply (fixW_sound w _ P.T _ _).step; intro _ hown
  apply Weth9BlockCircuit.stepRows (othersW L _ P.B 0 R.others)
  intro _ so _ ro
  have hoth := otherSays_of_rows w L hL (insOf P.B.nIns) P.B R.others so ro
  apply (belowsW_sound w R.frozen (startOf R P (insOf P.B.nIns)) (fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact hin4 _)).step; intro _ hbelow
  have hcur : ∀ j < P.m R, (((startOf R P (insOf P.B.nIns)).toArray.getD j zeros4).length = 4 ∧
      linsVal w ((startOf R P (insOf P.B.nIns)).toArray.getD j zeros4) =
        (P.T.slot ((P.held R).getD j 0)).vB w (insOf P.B.nIns)) := by
    intro j hj
    have hj' : j < (P.held R).length := by rw [hheld]; exact hj
    have e : (startOf R P (insOf P.B.nIns)).toArray.getD j zeros4 =
        linsOf (in4 (insOf P.B.nIns) ((P.T.slot ((P.held R).getD j 0)).o + 4)) := by
      simp [startOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hj']
    rw [e]
    exact ⟨hin4 _, rfl⟩
  apply Weth9BlockCircuit.stepRows (stepsW R.frozen L (1 + 3 * P.m R) P.steps (startOf R P (insOf P.B.nIns)).toArray)
  intro fin st₀ returned rows
  obtain ⟨hmoves, hfll⟩ := moves_of_rows w R.frozen L (P.m R) P.steps (1 + 3 * P.m R) (startOf R P (insOf P.B.nIns)).toArray
    (fun j => (P.T.slot ((P.held R).getD j 0)).vB w (insOf P.B.nIns)) (fun t ht => by simpa using hidx t ht)
    (by simp [startOf, hheld]) hcur fin st₀ returned rows
  apply (finalW_sound w _ P.T fin 0 (P.held R) (fun k hk => by rw [Nat.zero_add]; exact hfll k (hheld ▸ hk))).step; intro _ hfin
  apply (digestW_sound w L hL _ _ (by simp [hql])).step; intro _ hdig
  refine (emitRow_sound w _).weaken fun _ hcount => ?_
  obtain ⟨Lg, Pb, Pa, hLg, hPb, hPa, ho, hcl, hr1, hbe, haf, hsp⟩ := hst
  have hget : ∀ k s, (P.held R)[k]? = some s → (P.held R).getD k 0 = s := fun k s h => by
    rw [List.getD_eq_getElem?_getD, h]; rfl
  have htokA : addrOf w (P.A.a (insOf P.B.nIns)) = (Sym.pubNat ((pub.words ++ q.words).map (·.val w)) 2).toAddress := by
    unfold addrOf
    congr 1
    show linsVal w (linsOf _) = _
    rw [← htok, Sym.linsVal_eq_natLE, Sym.pubNat]
    congr 1
    simp only [linsOf, List.map_map, Function.comp_def, WWord.eval_lin, List.map_append]
    rw [List.drop_append_of_le_length (by simp [hpl]), List.drop_of_length_le (by simp [hpl])]
    simp [List.map_take, WWord.val]
  have hpubs : ∀ i < 2, pubBytes ((pub.words ++ q.words).map (·.val w)) i = pubBytes (pub.words.map (·.val w)) i := by
    intro i hi
    unfold pubBytes
    rw [List.map_append, List.drop_append_of_le_length (by simp [hpl]; omega),
      List.take_append_of_le_length (by simp [hpl]; omega)]
  have hdig' : pubBytes ((pub.words ++ q.words).map (·.val w)) 3 = (((q.words.drop 4).take 4).map (·.val w)).flatMap le8 := by
    unfold pubBytes
    rw [List.map_append, List.drop_append, List.drop_of_length_le (by simp [hpl]), List.nil_append]
    simp [hpl, List.map_take, List.map_drop]
  refine ⟨postedOf w L, P.m R, P.n, Lg, Pb, Pa, rfl, rfl, rfl, hLg, hPb, hPa, ?_, ?_, ?_,
    by rw [hpubs 0 (by decide)]; exact ho, hcl,
    by rw [hpubs 1 (by decide)]; exact hr1, hsp, ?_⟩
  · refine ⟨?_, ⟨hm, hn⟩, fun i hi => ?_, fun k h1 h2 => ?_, ?_⟩
    · rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at hhead; exact hhead
    · have := (hhold i _ (List.getElem?_eq_getElem (show i < (P.held R).length by rw [hheld]; exact hi))).1
      rwa [Nat.zero_add] at this
    · have := htail _ (List.mem_map.2 ⟨k - batchLen (P.m R) P.n, List.mem_range.2 (by omega), rfl⟩)
      rw [eqLin_sat_iff, WWord.eval_lin, eval_zero, Nat.add_sub_cancel' h1] at this
      exact this
    · exact Weth9BlockCircuit.Moves.named hm hmoves.weth (fun t ht => by simpa using hidx t ht)
  · rw [hdig', hdig]
  · rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at hcount
    rw [← hcount, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by omega), hpl,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 16 - 8 < q.words.length by omega)]
    rfl
  · intro tok T0 st hT0 hr0
    rw [hpubs 0 (by decide)] at hr0
    rw [hpubs 1 (by decide)]
    refine batch_of_facts w law P hP L ho hcl hr1 hbe haf hcode (fun k s hs => ?_) hown hoth
      (fun j => (P.T.slot ((P.held R).getD j 0)).vB w (insOf P.B.nIns))
      (fun j => linsVal w (fin.getD j zeros4)) (fun k s hs => by simp only [hget k s hs]) (fun hz k hk => ?_) (fun k s hs => ?_)
      hmoves T0 st hT0 hr0 tok htokA
    · have := (hhold k s hs).2
      rwa [Nat.zero_add] at this
    · have hk' : k < (P.held R).length := by rw [hheld]; exact hk
      exact hbelow hz _ (List.mem_map.2 ⟨(P.held R).getD k 0, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; exact List.getElem_mem hk', rfl⟩)
    · have := hfin k s hs
      rw [Nat.zero_add] at this
      rw [this, vA_eq w _ (List.mem_of_mem_take (List.mem_of_getElem? hs))]

theorem batchM_sound (w : Nat → BitVec 64) {R : Rule} (law : R.Law) (P : Plan) (hP : P.ok R = true) (hL : LanesHold w P.B.lanes) :
    SlabSoundPub w (batchM R P P.B.lanes) (fun pub => pub.vals w) (fun pub => BatchOk R P P.B.lanes w (pub.vals w)) := by
  have hP' := hP
  simp only [Plan.ok, Bool.and_eq_true] at hP'
  unfold batchM
  refine SlabSoundPub.step_pub (pub₂ := fun _ r => (r.words.drop 8).map (·.val w)) (stateM_sound w P.B hP'.1 hL)
    (fun a s => ?_) (fun a s => ?_) (fun a ha => ?_)
  · have h1 := (allocPubVec_pubSound w 9).pub_map s
    simp only [SlabM.run_bind, SlabM.run_pure]
    rw [batchBody_noPub, h1]
    simp [WVec.append, WVec.vals, a.len_eq, List.drop_append]
  · simp only [SlabM.run_bind, SlabM.run_pure]
    simp [WVec.append, WVec.vals, a.len_eq, List.drop_append]
  · apply (allocPubVec_sound w 9).step; intro q _
    exact (batchBody_sound w law P hP'.2 P.B.lanes hL a q ha).step fun _ h => SlabSound.pure w _ h

/-- **An accepted batch circuit is a batch.** A witness of `batchCircuit R P` with the seventeen public
words `pubIo` gives posted words with the public digest and count, and for every state held by a trie with
the root before: the token's account and every other account of the rule have the rule's code, the state
after the posted transfers is held by a trie, and only by tries with the root after, and where the rule
takes every posted transfer they run those bytes to success, in order; or two of the byte strings of
`batchSeen` have one Keccak-256 digest. Who discharges the hypotheses: `law` is `TokenLaws`', `hP` the
receiver's own check of the shape, `hsat` the proof's verification. -/
theorem batch_sound {R : Rule} (law : R.Law) (P : Plan) (hP : P.ok R = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (batchCircuit R P).Sat pubIo w) : BatchOk R P P.B.lanes w pubIo := by
  obtain ⟨hio, hblk, hand, hmul, hrd⟩ := (sat_iff_blocks _ pubIo w).1 hsat.1
  have hok : ∀ e ∈ P.B.lanes, e.ok = true := by
    have := hP
    simp only [Plan.ok, BlockS.ok, BlockS.okWith, Bool.and_eq_true, List.all_eq_true] at this
    exact this.1.2
  have hL : LanesHold w P.B.lanes :=
    lanesHold_of_blocks w (8 + P.B.nIns) P.B.lib hok (fun e he => hblk e.block (List.mem_map_of_mem he))
      (fun e he f hf r hr => hsat.2 _ (List.mem_singleton_self _) f (List.mem_flatMap.2 ⟨e, he, hf⟩) r hr)
  have hflat : (SlabM.build (batchM R P P.B.lanes)).Sat pubIo w :=
    (sat_iff_blocks _ pubIo w).2 ⟨hio, fun b hb => by simp [SlabM.build, SlabSt.toCircuit] at hb, hand, hmul, hrd⟩
  obtain ⟨hpub, h⟩ := SlabM.run_sound (batchM_sound w law P hP hL) hflat
  rw [hpub]; exact h

/-! ## The key a receiver computes -/

/-- The templates beside the state's: a slot of the balances' mapping per holder, one of each mapping
that has to be clear, and the posted words' chunks. Mappings at one base share their lanes. -/
def batchLib (R : Rule) (m n : Nat) : List (Tmpl × Nat) :=
  let q := chunksOf m n
  ((R.base :: R.others.filterMap (·.clear)).eraseDups.map fun b => (Tmpl.mapkey b, m)) ++
    if 4 * q = chunkLen then [(.raw chunkLen, q + 1)] else [(.raw chunkLen, q), (.raw (4 * q), 1)]

/-- What a receiver is sent: each transfer's two indices, then the state's bytes. -/
def encodePlan (P : Plan) : ByteArray :=
  (P.steps.foldl (fun b (x, y) => BlockStateKey.putVar (BlockStateKey.putVar b x) y)
    (BlockStateKey.putVar ByteArray.empty P.n)) ++ BlockStateKey.encode P.B

/-- Everything the receiver computes from the bytes: the plan and its template lanes. -/
def receive (R : Rule) (bs : ByteArray) : Except String (Plan × List Entry) := do
  let (steps, c) ← (getSteps.run bs).run {}
  let (B, L) ← BlockStateKey.receiveWith
    (fun B => batchLib R (((B.acct 0).sto.map (·.touched.length)|>.getD 0) - R.fixed.length) steps.length) (bs.extract c.pos bs.size)
  let P : Plan := ⟨B, steps⟩
  if P.okRest R then pure (P, L) else throw "the batch's shape does not check"

/-- The receiver's circuit. -/
def batchKey (R : Rule) (bs : ByteArray) : Except String Dsig.Compiler.SlabCall.Circuit :=
  (fun (P, L) => batchOf R P L) <$> receive R bs

theorem receive_ok {R : Rule} {bs : ByteArray} {P : Plan} {L : List Entry} (h : receive R bs = .ok (P, L)) :
    P.ok R = true ∧ L = P.B.lanes := by
  unfold receive at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hr =>
      split at h
      · next hok =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := BlockStateKey.receiveWith_ok hr
        exact ⟨by simp only [Plan.ok, Bool.and_eq_true]; exact ⟨h1, hok⟩, h2⟩
      · cases h

/-! ## The tries Ethereum builds -/

theorem noEmpty_after {R : Rule} (hR : R.code.size ≠ 0) {tok : Address} {st : State} (h : StateInv.NoEmpty st)
    (hc : (st.get tok).code = R.code) (t : Xfer) :
    StateInv.NoEmpty (R.after tok st t) ∧ ((R.after tok st t).get tok).code = R.code := by
  have hc' := (after_code R tok st t tok).1.trans hc
  refine ⟨fun a acc ha => ?_, hc'⟩
  by_cases hat : a = tok
  · subst hat
    intro he
    have hg : (R.after a st t).get a = acc := Std.TreeMap.getD_eq_getD_getElem?.trans (by rw [ha]; rfl)
    exact hR (by rw [← hc', hg]; exact he.1)
  · unfold Rule.after TokenRun.moved at ha
    rw [State.getElem?_setStorageValue_ne _ (Ne.symm hat), State.getElem?_setStorageValue_ne _ (Ne.symm hat)] at ha
    exact h a acc ha

theorem noEmpty_afters {R : Rule} (hR : R.code.size ≠ 0) (tok : Address) : ∀ (ts : List Xfer) (st : State), StateInv.NoEmpty st →
    (st.get tok).code = R.code → StateInv.NoEmpty (R.afters tok ts st)
  | [], _, h, _ => h
  | t :: ts, _, h, hc => noEmpty_afters hR tok ts _ (noEmpty_after hR h hc t).1 (noEmpty_after hR h hc t).2

/-- **What a receiver that accepts a batch's seventeen public words holds.** Whatever bytes `bs` it is
sent, with the plan and lanes it computes from them, a witness of its circuit with public words `pubIo`
gives posted words with the public digest and count such that for every Ethereum state `st` without empty
accounts whose trie has the public root before: the account at the public address and the rule's others
have the rule's deployed bytes; where the rule takes every posted transfer, they run those bytes to
success, in order (`TokenRule.Batch`); and the trie of the state with the token's balances so moved,
everything else as it was (`Rule.afters`), has the public root after; or two of the byte strings the
statement hashes have one Keccak-256 digest. Who signed the transfers, their nonces and fees are left to
the caller. -/
theorem batch_state {R : Rule} (law : R.Law) (hR : R.code.size ≠ 0) (bs : ByteArray) {P : Plan} {L : List Entry}
    (hr : receive R bs = .ok (P, L)) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (batchOf R P L).Sat pubIo w) :
    ∃ (f : Nat → BitVec 64) (m n : Nat) (Lg : List AcctLog) (Pb : Node),
      f = postedOf w L ∧ m = P.m R ∧ n = P.n ∧ Lg = P.B.openLog w ∧ Pb = P.B.openB w ∧
      Posted f m n ∧ digestOf (chunksOf m n) f = pubBytes pubIo 3 ∧ pubIo.getD 16 0 = BitVec.ofNat 64 n ∧
      ∀ st : State, StateInv.NoEmpty st → rootOf (stateTrie st) = pubBytes pubIo 0 →
        Clash (stateBytes st ++ stateBytes (R.afters (Sym.pubNat pubIo 2).toAddress (xfers f m n) st) ++
          batchSeen R Lg Pb (stateTrie st) st (R.afters (Sym.pubNat pubIo 2).toAddress (xfers f m n) st)) ∨
        ((st.get (Sym.pubNat pubIo 2).toAddress).code = R.code ∧ (∀ o ∈ R.others, (st.get o.addr).code = o.code) ∧
          ((∀ t ∈ xfers f m n, R.takes t = true) → Batch R (Sym.pubNat pubIo 2).toAddress st (xfers f m n)
            (R.afters (Sym.pubNat pubIo 2).toAddress (xfers f m n) st)) ∧
          rootOf (stateTrie (R.afters (Sym.pubNat pubIo 2).toAddress (xfers f m n) st)) = pubBytes pubIo 1) := by
  obtain ⟨hok, rfl⟩ := receive_ok hr
  obtain ⟨f, m, n, Lg, Pb, Pa, hf, hm, hn', hLg, hPb, hPa, hp, hd, hn, ho, hcl, hr1, hsp, hall⟩ := batch_sound law P hok hsat
  refine ⟨f, m, n, Lg, Pb, hf, hm, hn', hLg, hPb, hp, hd, hn, fun st hne hr0 => ?_⟩
  by_cases nb : Clash (stateBytes st ++ stateBytes (R.afters (Sym.pubNat pubIo 2).toAddress (xfers f m n) st) ++
      batchSeen R Lg Pb (stateTrie st) st (R.afters (Sym.pubNat pubIo 2).toAddress (xfers f m n) st))
  · exact .inl nb
  right
  have hH := holds_of st hne fun c => nb (c.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
  rcases hall (stateTrie st) st hH hr0 with c | ⟨hcode, hoc, hB, _, hU⟩
  · exact absurd (c.mono fun x hx => List.mem_append_right _ hx) nb
  have hne' := noEmpty_afters hR _ (xfers f m n) st hne hcode
  exact ⟨hcode, fun o h => (hoc o h).2, hB, hU _ (holds_of _ hne' fun c =>
    nb (c.mono fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)))⟩

#assert_std_axioms batch_sound receive_ok batch_state

end Dreggference.Evm.TokenBlockCircuit
