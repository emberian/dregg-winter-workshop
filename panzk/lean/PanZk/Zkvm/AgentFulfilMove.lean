-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Moves
import PanZk.Zkvm.AgentFulfilBookBound
import PanZk.Zkvm.AgentFulfilBookFacts

/-! # Deleting a call by index and paying its keeper

Region 29 authenticates a deletion at an index. The agent instead searches by
request and ask, then erases the first matching payment. Distinct outstanding
ask numbers make these operations agree, even when the request recurs.
The host's interpretation of the receipt and the entry's room and call-tag
checks are explicit premises. This result covers the dues root, the semantic
move and its gain. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem find_erase_at {d : Due} {a : Answer} (matchesDue : d.isFor a = true)
    {xs : List Due} {i : Nat} (unique : (xs.filterMap Due.ask).Nodup)
    (atIndex : xs[i]? = some d) :
    xs.find? (·.isFor a) = some d ∧ xs.erase d = xs.eraseIdx i := by
  have ask_of_match : ∀ x : Due, x.isFor a = true → x.ask = some a.ask := by
    intro x hx
    have hx' : x.to = a.request ∧ x.way = .call a.ask := by simpa [Due.isFor] using hx
    simp [Due.ask, hx'.2]
  induction xs generalizing i with
  | nil => simp at atIndex
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst x
      simp [List.find?, matchesDue]
    | succ i =>
      rw [List.getElem?_cons_succ] at atIndex
      have tail : (xs.filterMap Due.ask).Nodup := by
        cases e : x.ask with
        | none => simpa [List.filterMap_cons, e] using unique
        | some a =>
          simp [List.filterMap_cons, e] at unique
          exact unique.2
      have skip : x.isFor a = false := by
        cases e : x.isFor a with
        | false => rfl
        | true =>
          simp only [List.filterMap_cons, ask_of_match x e, List.nodup_cons] at unique
          exact False.elim (unique.1 (List.mem_filterMap.mpr
            ⟨d, List.mem_of_getElem? atIndex, ask_of_match d matchesDue⟩))
      have ne : x ≠ d := by
        intro eq
        rw [eq, matchesDue] at skip
        contradiction
      obtain ⟨hf, he⟩ := ih tail atIndex
      exact ⟨by simp [List.find?, skip, hf], by simp [List.erase_cons, ne, he]⟩

theorem fulfil_of_deleted_call {H : Comp} {Q : Asked} {mem : Heap} {T : Terms}
    {s : Agent Reflex} (b : Before H Q mem T s)
    {p n i ret : Word} (lt : i.toNat < n.toNat)
    (q : ChainIn H Q Dg.zero (dueCells mem))
    (del : withoutC H Q mem p n
      ([i] ++ Dg.zero.words ++ Dg.zero.words ++ (chain H (dueCells mem)).words) ret)
    (tag : (cellD mem (cX 0)).a = 3#64) (room : s.inbox.length < T.room) :
    ∃ d ask, s.dues[i.toNat]? = some d ∧ dueCells mem = d.blocks H ∧ d.way = .call ask ∧
      newD mem 7 = duesD H (s.dues.eraseIdx i.toNat) ∧ DuesIn H Q (s.dues.eraseIdx i.toNat) ∧
      ∀ (host : Host Reflex) (receipt : List UInt8) (keeper : Key) (words : List Nat) (slot : Nat),
        host.answers receipt = some ⟨d.to, ask, keeper, words⟩ →
        step host T slot s (.fulfil keeper receipt) = some
          { s with dues := s.dues.eraseIdx i.toNat, inbox := s.inbox ++ [⟨d.to, words.take T.words, T.reply d.lamports⟩] } ∧
        (Move.fulfil keeper receipt).gain host T s = -((d.lamports - T.reply d.lamports : Nat) : Int) := by
  obtain ⟨xs, _, oq, oe, nq, ne, atIndex⟩ := del
  change chain H xs = oldD mem 7 at oe
  change ChainIn H Q Dg.zero xs at oq
  change ChainIn H Q Dg.zero (xs.eraseIdx i.toNat) at nq
  change chain H (xs.eraseIdx i.toNat) = newD mem 7 at ne
  have picked : xs[i.toNat]? = some (chain H (dueCells mem)) := atIndex lt
  rw [b.old.b7] at oe
  have same := chain_eq b.nb oq b.parts.dues.whole oe
  rw [same, List.getElem?_map] at picked
  obtain ⟨d, hd, eq⟩ := Option.map_eq_some_iff.mp picked
  have din := b.parts.dues.each d (List.mem_of_getElem? hd)
  have cells := chain_eq b.nb q din.whole eq.symm
  rw [same, erase_map] at nq ne
  have htag : w64 d.way.tag = 3#64 := by
    have h := congrArg (fun l : List Dg => (l.getD 0 Dg.zero).a) cells
    exact h.symm.trans tag
  have call : ∃ a, d.way = .call a := by
    cases e : d.way <;> rw [e] at htag
    · contradiction
    · contradiction
    · exact False.elim ((by decide : (2#64 : Word) ≠ 3#64) htag)
    · exact ⟨_, rfl⟩
  obtain ⟨ask, way⟩ := call
  refine ⟨d, ask, hd, cells, way, ne.symm,
    ⟨fun x hx => b.parts.dues.each x (List.mem_of_mem_eraseIdx hx), nq⟩, ?_⟩
  intro host receipt keeper words slot answer
  have matchD : d.isFor ⟨d.to, ask, keeper, words⟩ = true := by simp [Due.isFor, way]
  obtain ⟨owes, erased⟩ := find_erase_at matchD b.good.apart hd
  simp [step, Move.gain, answer, Agent.owes, owes, erased, room]

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine

/-- A successful deletion call authenticates its index and remainder without
assuming contracts for any HTTPS reader or for the enclosing entry. -/
theorem deletion_run {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel} {r : SRec}
    (hs : IsComp H Q sp) (hd : BookSem book mem sp r)
    (hr : r.region = 29#64) (ok : r.status = 0#64) :
    withoutC H Q mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i =>
    if i = 29 then withoutC H Q else fun _ _ _ _ _ => True
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sp K src := by
    intro src hm
    by_cases h : src.regionId = 29
    · have hw : withoutSrc ∈ book.srcs := List.mem_append_right _ (List.mem_cons_self ..)
      have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm withoutSrc hw
        (by rw [h, withoutSrc, PublicHttps.regionC_id]; rfl)
      rw [eq]
      exact Sovereign.Book.without_region_at ridWithout "agent_fulfil_without" (by decide) hs K rfl
    · intro m a b fuel cs rs hc status env
      simp only [K, if_neg h]
  have result := prove_sembook_all_records book (uniqueRegionIds_lt agentFulfil_unique)
    sp K all mem r hd ok
  rw [hr] at result
  exact result

/-- On the call made at the zero accumulator with the opened due, the actual
region-29 execution gives the dues commitment of the semantic fulfil move. -/
theorem fulfil_of_deletion_run {H : Comp} {Q : Asked} {mem : Heap} {T : Terms}
    {s : Agent Reflex} (b : Before H Q mem T s) {r : SRec} {sp : SpongeRel}
    (hs : IsComp H Q sp) (hd : BookSem book mem sp r)
    (hr : r.region = 29#64) (ok : r.status = 0#64)
    {i : Word} (lt : i.toNat < r.arg1.toNat)
    (q : ChainIn H Q Dg.zero (dueCells mem))
    (carry : r.carry = [i] ++ Dg.zero.words ++ Dg.zero.words ++ (chain H (dueCells mem)).words)
    (tag : (cellD mem (cX 0)).a = 3#64) (room : s.inbox.length < T.room) :
    ∃ d ask, s.dues[i.toNat]? = some d ∧ d.way = .call ask ∧
      ∀ (host : Host Reflex) (receipt : List UInt8) (keeper : Key) (words : List Nat) (slot : Nat),
        host.answers receipt = some ⟨d.to, ask, keeper, words⟩ →
        ∃ t, step host T slot s (.fulfil keeper receipt) = some t ∧
          newD mem 7 = duesD H t.dues ∧ DuesIn H Q t.dues ∧
          (Move.fulfil keeper receipt).gain host T s = -((d.lamports - T.reply d.lamports : Nat) : Int) := by
  have deletion := deletion_run hs hd hr ok
  rw [carry] at deletion
  obtain ⟨d, ask, atIndex, _, call, root, known, stepOf⟩ :=
    fulfil_of_deleted_call b lt q deletion tag room
  refine ⟨d, ask, atIndex, call, ?_⟩
  intro host receipt keeper words slot accepted
  obtain ⟨eq, gain⟩ := stepOf host receipt keeper words slot accepted
  exact ⟨_, eq, root, known, gain⟩

#assert_std_axioms fulfil_of_deleted_call deletion_run fulfil_of_deletion_run
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
