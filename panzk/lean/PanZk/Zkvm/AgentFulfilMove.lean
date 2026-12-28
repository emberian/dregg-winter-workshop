-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Moves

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

#assert_std_axioms fulfil_of_deleted_call
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
