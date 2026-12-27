-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SettleView

/-! # Opening the membership bit for settlement

`StateHolds.stateWrites` filters empty accounts. Outside `NoEmpty` that
root cannot distinguish a missing recipient from a present empty one.
Here we keep every map entry, using the same keys, leaf encoding and
trie builder. Under `NoEmpty` this is the ordinary state trie. Otherwise
the opening needs a commitment to the unfiltered map.

A successful path lookup distinguishes an absence proof (`some none`)
from a path ending in an unopened stub (`none`). Only an empty account
word needs this extra check. -/
namespace Dreggference.Evm.Sym
open Jaune
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.BlockLog Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds
set_option autoImplicit false

def memberWrites (st : State) : List (List Nat × Raw) :=
  st.toList.map fun e => (addrKey e.1, acctLeaf e.2)

def memberTrie (st : State) : Node := (putAll .empty (memberWrites st)).getD .empty

theorem memberTrie_eq_stateTrie {st : State} (h : StateInv.NoEmpty st) :
    memberTrie st = stateTrie st := by
  have keep : st.toList.filter (fun e => !decide e.2.isEmpty) = st.toList := by
    apply List.filter_eq_self.mpr
    rintro ⟨a, acc⟩ ha
    simpa using h a acc (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp ha)
  rw [stateTrie, stateWrites, keep]
  rfl

/-- A path under the ordinary root determines the entire settlement
read on an EIP-161 state. For inclusion, the checked RLP fields give
the account word. For absence, the word is empty and the presence bit
is false. The separation conditions refer only to nodes and addresses
of this opening and its state. No auxiliary root is required. -/
theorem settlementRead_of_state_root {st : State} {a : Address} {T P : Node}
    {leaf : Option (AcctW × Raw)} (ht : StateHolds.Holds T st) (norm : StateInv.NoEmpty st)
    (wf : Wf true P) (root : rootOf P = rootOf T)
    (opened : P.get (addrKey a) = some (leaf.map fun (w, s) =>
      TrieAcct.acctVal w.nonce w.balance s w.code))
    (sizes : ∀ w s, leaf = some (w, s) →
      w.nonce < 2 ^ 256 ∧ w.balance < 2 ^ 256 ∧ s.length = 32 ∧ w.code.length = 32)
    (nodes : ¬ Clash (P.nodes ++ T.nodes)) (keys : ¬ Clash (a.toBytes :: addrBytes st)) :
    settlementRead st a = (.acct ((leaf.map Prod.fst).getD emptyW), leaf.isSome) := by
  have top : P.isStub = false := by cases P <;> first | rfl | simp [Node.get] at opened
  have ref := (refines_of_root wf (canonRoot_wf ht.1 (by decide) (holds_vals ht)) top root).resolve_right nodes
  have read := TrieCircuit.refines_get ref _ _ opened
  cases leaf with
  | none =>
    have he : (st.get a).isEmpty := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨_, h, _⟩ := ht.2.2.1 a hn
      rw [read] at h
      cases h
    have absent : ¬ AccountExists st a := fun h => (norm.exists_iff a).mp h he
    simp only [settlementRead, view, acctW_of_isEmpty he, decide_eq_false absent]
    rfl
  | some p =>
    obtain ⟨⟨n, b, c⟩, sr⟩ := p
    have ne : ¬ (st.get a).isEmpty := by
      intro he
      have h := (holds_empty ht he).resolve_right keys
      rw [read] at h
      cases h
    obtain ⟨v, hv, held⟩ := ht.2.2.1 a ne
    have val : v = TrieAcct.acctVal n b sr c := Option.some.inj (Option.some.inj (hv.symm.trans read))
    obtain ⟨hn, hb, hs, hc⟩ := sizes _ _ rfl
    rw [val] at held
    obtain ⟨en, eb, _, ec⟩ := acctHeld_fields hn hb hs hc held
    have present := (norm.exists_iff a).mpr ne
    simp only [settlementRead, view, acctW, en, eb, ec, decide_eq_true present]
    rfl

#assert_std_axioms settlementRead_of_state_root

private theorem lookup_mem {ws : List (List Nat × Raw)} {k : List Nat} {v : Raw}
    (h : lookW ws k = some v) : (k, v) ∈ ws := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    rw [lookW] at h
    cases hl : lookW ws k with
    | some y =>
      rw [hl] at h
      cases h
      exact List.mem_cons_of_mem _ (ih hl)
    | none =>
      rw [hl, Option.none_or] at h
      split at h
      · rename_i hk
        cases h
        rw [hk]
        exact List.mem_cons_self ..
      · cases h

private theorem lookup_present {ws : List (List Nat × Raw)} {k : List Nat} {v : Raw}
    (h : (k, v) ∈ ws) : ∃ u, lookW ws k = some u := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    rw [lookW]
    rcases List.mem_cons.mp h with rfl | hk
    · cases lookW ws k <;> simp
    · obtain ⟨u, hu⟩ := ih hk
      rw [hu]; exact ⟨u, rfl⟩

private theorem memberTrie_get (st : State) :
    Wf false (memberTrie st) ∧ ∀ k, k.length = 64 →
      (memberTrie st).get k = some (lookW (memberWrites st) k) := by
  have sh : ∀ w ∈ memberWrites st, w.1.length = 64 ∧ Nibs w.1 := fun w hw => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
    exact addrKey_shape _
  obtain ⟨t, ht, hs, hg⟩ := putAll_get (memberWrites st) (Shaped.empty 64) sh
  rw [memberTrie, ht, Option.getD_some]
  have eq : ∀ k, k.length = 64 → t.get k = some (lookW (memberWrites st) k) := by
    intro k hk
    rw [hg k hk, readP]
    cases lookW (memberWrites st) k <;> rfl
  refine ⟨canonRoot_wf (putAll_canonRoot _ (.inl rfl) sh ht) (by decide) ?_, eq⟩
  intro k v hv
  rw [eq k (shaped_get_length hs k v hv)] at hv
  obtain ⟨⟨a, acc⟩, _, he⟩ := List.mem_map.mp (lookup_mem (Option.some.inj hv))
  have val : acctLeaf acc = v := (Prod.mk.inj he).2
  rw [← val]
  exact TrieAcct.acctVal_small _ _ _ _ (Nat.lt_trans acc.nonce.toNat_lt_size (by decide))
    (U256.toNat_lt _) (kec_length _) (kec_length _)

/-- Read presence from the path checked against the committed map. The only
address comparison is with keys actually in this map. -/
theorem accountExists_of_open {st : State} {a : Address} {P : Node} {leaf : Option Raw}
    (wf : Wf true P) (opened : P.get (addrKey a) = some leaf)
    (root : rootOf P = rootOf (memberTrie st))
    (nodes : ¬ Clash (P.nodes ++ (memberTrie st).nodes))
    (keys : ¬ Clash (a.toBytes :: addrBytes st)) :
    decide (AccountExists st a) = leaf.isSome := by
  obtain ⟨full, read⟩ := memberTrie_get st
  have top : P.isStub = false := by cases P <;> first | rfl | simp [Node.get] at opened
  have ref := (refines_of_root wf full top root).resolve_right nodes
  have h := Option.some.inj ((read _ (addrKey_shape a).1).symm.trans
    (TrieCircuit.refines_get ref _ _ opened))
  rw [← h]
  by_cases ha : AccountExists st a
  · rw [decide_eq_true ha, eq_comm, Option.isSome_iff_exists]
    obtain ⟨acc, he⟩ := Option.isSome_iff_exists.mp ha
    have mem : (a, acc) ∈ st.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr he
    exact lookup_present (v := acctLeaf acc) (List.mem_map.mpr ⟨(a, acc), mem, rfl⟩)
  · rw [decide_eq_false ha, lookW_none]
    · rfl
    intro w hw eq
    obtain ⟨⟨b, acc⟩, mem, rfl⟩ := List.mem_map.mp hw
    have hb : b.toBytes ∈ addrBytes st := by
      unfold addrBytes
      rw [← Std.TreeMap.map_fst_toList_eq_keys]
      exact List.mem_map.mpr ⟨b, List.mem_map.mpr ⟨(b, acc), mem, rfl⟩, rfl⟩
    have same : b = a := addr_eq_of_key keys (List.mem_cons_of_mem _ hb) (List.mem_cons_self ..) eq
    subst b
    exact ha (Option.isSome_iff_exists.mpr ⟨acc, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem⟩)

/-- The paths can have different roots and leaf contents. For the empty
word, compare the presence bits of two authenticated lookups. For any
other word the ordinary replay reads suffice. -/
theorem settleAgree_of_open {child : Frame} {Sc S : State} {x : Frame.Exit} {w : AcctW}
    (hl : view (settleStates child Sc S x).1 (.acct child.message.context.recipient) = .acct w)
    (hr : view (settleStates child Sc S x).2 (.acct child.message.context.recipient) = .acct w)
    (paths : w = emptyW →
      CodesApart (settleStates child Sc S x).1 (settleStates child Sc S x).2
        child.message.context.recipient ∧
      ∃ bit, ∀ st ∈ [(settleStates child Sc S x).1, (settleStates child Sc S x).2],
        ∃ P : Node, Wf true P ∧ rootOf P = rootOf (memberTrie st) ∧
          (P.get (addrKey child.message.context.recipient)).map Option.isSome = some bit ∧
          ¬ Clash (P.nodes ++ (memberTrie st).nodes) ∧
          ¬ Clash (child.message.context.recipient.toBytes :: addrBytes st)) :
    SettleAgree child Sc S x := by
  by_cases he : w = emptyW
  · obtain ⟨hc, bit, opened⟩ := paths he
    have read : ∀ st ∈ [(settleStates child Sc S x).1, (settleStates child Sc S x).2],
        decide (AccountExists st child.message.context.recipient) = bit := by
      intro st h
      obtain ⟨P, wf, root, lookup, nodes, keys⟩ := opened st h
      obtain ⟨leaf, hleaf, hb⟩ := Option.map_eq_some_iff.mp lookup
      exact (accountExists_of_open wf hleaf root nodes keys).trans hb
    exact settleAgree_of_read hc (Prod.ext (hl.trans hr.symm)
      ((read _ (List.mem_cons_self ..)).trans
        (read _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm))
  · exact settleAgree_of_word he hl hr

/-- One shared opening (inclusion or absence) suffices when both worlds
are checked against the same commitment. Use the exit on success and
the checkpoint on failure, exactly as Jaune's settlement does. -/
theorem settle_of_trie_replay {child : Frame} {Sc S : State} {x : Frame.Exit}
    (hk : child.message.kind = .call) (O : State) {w : AcctW}
    {l l' : List Acc} {g g' : Key → Val}
    (hl : Acc.steps (view (settleStates child Sc S x).1)
      (.rd (.acct child.message.context.recipient) (.acct w) :: l) = some g)
    (hr : Acc.steps (view (settleStates child Sc S x).2)
      (.rd (.acct child.message.context.recipient) (.acct w) :: l') = some g')
    (path : w = emptyW →
      CodesApart (settleStates child Sc S x).1 (settleStates child Sc S x).2
        child.message.context.recipient ∧
      ∃ (P : Node) (leaf : Option Raw), Wf true P ∧
        P.get (addrKey child.message.context.recipient) = some leaf ∧
        ∀ st ∈ [(settleStates child Sc S x).1, (settleStates child Sc S x).2],
          rootOf P = rootOf (memberTrie st) ∧ ¬ Clash (P.nodes ++ (memberTrie st).nodes) ∧
          ¬ Clash (child.message.context.recipient.toBytes :: addrBytes st)) :
    Jaune.settle ⟨reMsg O child.message, reState Sc child.checkpoint⟩ (reExit S x) =
      (Jaune.settle child x).map (reRes S) := by
  refine settle_re hk O Sc S x (settleAgree_of_open (steps_rd hl).1 (steps_rd hr).1 ?_)
  intro he
  obtain ⟨hc, P, leaf, wf, opened, roots⟩ := path he
  refine ⟨hc, leaf.isSome, fun st h => ?_⟩
  obtain ⟨root, nodes, keys⟩ := roots st h
  exact ⟨P, wf, root, by rw [opened]; rfl, nodes, keys⟩

/-- A present empty recipient and a missing one agree on the ordinary
view and the entire filtered trie. Checking just those would accept
the wrong touch on both the success and rollback paths. -/
#tooth empty_word_requires_membership :
    ∀ child : Frame,
    let a := child.message.context.recipient
    let missing := reState ∅ child.checkpoint
    let present := (∅ : State).setPresent a .nil
    view present (.acct a) = view ∅ (.acct a) ∧ stateTrie present = stateTrie ∅ ∧
    (memberTrie present).get (addrKey a) = some (some (acctLeaf .nil)) ∧
    (memberTrie ∅).get (addrKey a) = some none ∧
    ¬ SettleAgree child ∅ present (.finished [] missing) ∧
    ¬ SettleAgree { child with checkpoint := missing } present ∅ (.reverted [] missing) := by
  intro child a missing present
  have single : present.toList = [(a, Account.nil)] := rfl
  have here : present[a]? = some Account.nil := by
    simp [present, State.setPresent, State.writeAccount]
  have notThere : ¬ accountExistsAndIsEmpty ∅ a := by
    intro h
    have h' : AccountExists ∅ a := h.1
    simp [AccountExists] at h'
  have empty : accountExistsAndIsEmpty present a :=
    ⟨Option.isSome_iff_exists.mpr ⟨_, here⟩, by rw [StateInv.get_of_some here]; exact StateInv.nil_isEmpty⟩
  refine ⟨?_, ?_, ?_, ?_, fun h => notThere (Iff.mp h empty), fun h => notThere (Iff.mp h empty)⟩
  · simp only [view, StateInv.get_of_some here, StateInv.get_of_none (show (∅ : State)[a]? = none by rfl)]
  · rw [stateTrie, stateWrites, single]
    rfl
  · simp only [memberTrie, memberWrites, single, List.map_cons, List.map_nil, putAll,
      Node.put, Option.bind_some, Option.getD_some, get_leaf, ↓reduceIte]
  · exact get_empty _

#assert_std_axioms empty_word_requires_membership
#assert_std_axioms memberTrie_eq_stateTrie accountExists_of_open settleAgree_of_open settle_of_trie_replay
end Dreggference.Evm.Sym
