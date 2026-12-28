-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyHeaderHistory
import SolanaLift.Vault.CleanOutbox
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaSpan

/-!
# Account pages and exit paths for the same checked custody history

The history supplies the terminal state. The records field must be proved
against the same statement and opening that the header comparison uses.
The outbox premise describes the proposed body extension. These are
separate obligations of the producer and the writer, respectively.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint

set_option autoImplicit false

/-- The table supplies both the exact account and the header of a page.
Membership is checked against the statement's final root. -/
def Pages (H : Comp) (Q : Asked) (post : Dg) (t : L2State) (table : Table) : Prop :=
  ∀ e ∈ t.accounts, ∃ p : Page, Book.lastAt table.records p.place = some p.record ∧
    p.record = enc e.1 e.2 ∧ p.done = table.done ∧ p.registry = table.registry ∧
    p.counts = table.counts ∧ p.sums = table.sums ∧ p.Shows H Q post

private theorem pages {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    {post : Dg} {t : L2State} {table : Table} (kt : Book.Kept H Q t) (root : rootOf H t = post)
    (h : table.Has H Q t) : Pages H Q post t table := by
  intro e he
  obtain ⟨p, hr, hp, sh⟩ := (state_opens nb kt.good.ledger kt.within.ledger kt.root he).page
  obtain ⟨_, ed, er, ec, em⟩ := root_is nb kt.root sh.asked.2.2.1 sh.asked.2.2.2 sh.root.symm
  refine ⟨p, by rw [hp, hr]; exact h.record nb kt.good kt.within he, hr, ed.trans h.done.symm,
    er.trans h.registry.symm, ec.trans h.counts.symm, em.trans h.sums.symm, ?_⟩
  rwa [← root]

/-- The reader obtains an exit body and siblings at each unclaimed index. -/
def Paths (vault : Dg) (s : Settled) (xs : List ExitV3) (b : List UInt8) : Prop :=
  ∀ (claimed : Nat → Bool) (i : Nat), i < s.count.toNat → claimed i = false →
    ∃ x path, xs[i]? = some x ∧
      Clean.Outbox.recover keccakF24 vault s.exits s.count.toNat b claimed i = some (x, path) ∧
      Clean.ExitPath.Verified keccakF24 vault s.exits s.count.toNat i x path

theorem recovery {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap}
    {fixed pre vault : Dg} {ret : Word} {cfg : Config} {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {r : SpanRun H Q P C mem fixed pre vault ret}
    {K : Hash} {c : Context} {bs : List Packet}
    {s : L2State} {ps : List Part} (h : Explains cfg ev Says r s)
    (along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps)
    (ok : checkPackets K c r.s r.inst ps bs = true)
    (ks : Book.Kept H Q s) (start : rootOf H s = pre)
    {es : List Keep.Entry} {d reg counts sums : Dg}
    (proved : Records H Q r.s c.opening es d reg counts sums)
    {before after : Table} (has : before.Has H Q s) (cells : Keep.Cells before.records)
    {staged : List UInt8} {hints : List Nat} {u : Settled} {y : Opening}
    (accepted : receiveRecords (Keep.keccakDg (jointBytes r.s c.opening)) u y before staged hints = some after)
    {b : List UInt8} (outbox : b = (r.es.map exitLeaf).flatMap Clean.Outbox.body)
    (room : Clean.outboxLen + b.length ≤ 10240) :
    Broken H Q ∨ Keep.Clash (jointBytes u y) (jointBytes r.s c.opening) ∨
    Keep.Clash staged (Keep.keptBytes d reg counts sums es) ∨
    (u = r.s ∧ y = c.opening ∧
      y.past.toNat = y.first.toNat + bs.length ∧
      y.trailOut = trailOver K y.trailIn (bs.map (digest K)) ∧
      y.linkOut = linkChain K y.linkIn s.inbox r.ds ∧
      Paths vault u (r.es.map exitLeaf) b ∧ Keep.Cells after.records ∧
      ∃ (as : List (List (Action E))) (t : L2State),
        as.length = bs.length ∧ applyAll cfg (Closing.insideBackend H Q ev Says r.inst) s as.flatten = some t ∧
        rootOf H t = u.post ∧ u.consumedTo.toNat = t.inbox ∧
        as.flatten.flatMap exitsOf = r.es.map (fun x => x.pays H) ∧
        Keep.Net H s t es ∧ Pages H Q u.post t after) := by
  by_cases broken : Broken H Q
  · exact .inl broken
  obtain ⟨_, _, width, _, trail, links, _, as, t, _, len, run, kt, post, consumed, paid⟩ := of_history h along ok
  have initial := start.trans r.spre.symm
  rcases (settled_has proved ks initial kt post has cells accepted).resolve_left broken with jc | kc | good
  · exact .inr (.inl jc)
  · exact .inr (.inr (.inl kc))
  obtain ⟨rfl, rfl, unique, _, retained⟩ := good
  refine .inr (.inr (.inr ⟨rfl, rfl, width, trail, links, ?_, unique, as, t, len, run, post, consumed, paid,
    proved.1.net broken ks.within ks.root initial kt.good kt.within kt.root post, pages broken kt post retained⟩))
  subst b
  have count : r.s.count.toNat = (r.es.map exitLeaf).length := by
    rw [r.scount, List.length_map, w64_toNat (by have := r.exitsFit; omega)]
  unfold Paths
  rw [count, r.sexits]
  intro claimed i hi live
  obtain ⟨path, got, verified⟩ := Clean.Outbox.available keccakF24 vault _ claimed i room hi live
  exact ⟨_, path, List.getElem?_eq_getElem hi, got, verified⟩

#assert_std_axioms recovery

end SolanaLift.Vault.Settle.CustodyHeader
