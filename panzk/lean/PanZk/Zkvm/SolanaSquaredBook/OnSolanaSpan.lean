-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJoint
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaNet

/-!
# A retained table at the end of a custody span

`SpanHistory.from_book` supplies `Explains` for a checked child and queue.
The joint proof must additionally supply `Joint.Records`. For each history
of that child, the terminal ledger and its state and root invariants come
from the kernel traversal. No final ledger is supplied by the reader.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {cfg : Config} {E : Type}
    {P : Permutation} {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}

/-- The same copied table serves every opening of the child, including
openings with different intermediate states. The net writes depend only
on the endpoints, while the traversal fixes the exits and consumed count. -/
theorem Explains.retained {r : SpanRun H Q P C mem fixed pre vault ret} {s : L2State}
    (history : Explains cfg ev Says r s) (old : Kept H Q s) (root : rootOf H s = pre)
    {x y : Joint.Opening} {u : Settled} {es : List Keep.Entry} {d reg c m : Dg}
    (proved : Joint.Records H Q r.s x es d reg c m)
    {table after : Table} (has : table.Has H Q s) (cells : Keep.Cells table.records)
    {staged : List UInt8} {hints : List Nat}
    (accepted : Joint.receiveRecords (Keep.keccakDg (Joint.jointBytes r.s x)) u y table staged hints = some after) :
    Broken H Q ∨ Keep.Clash (Joint.jointBytes u y) (Joint.jointBytes r.s x) ∨
    Keep.Clash staged (Keep.keptBytes d reg c m es) ∨
    (u = r.s ∧ y = x ∧ Keep.Cells after.records ∧
      after.records.length = table.records.length + Keep.additions es ∧
      ∀ ps, Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
        r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps →
      ∃ (as : List (List (Action E))) (t : L2State),
        Passes H cfg (Closing.insideBackend H Q ev Says r.inst) s ps as t ∧ as.length = ps.length ∧
        applyAll cfg (Closing.insideBackend H Q ev Says r.inst) s as.flatten = some t ∧
        rootOf H t = r.s.post ∧ r.s.consumedTo.toNat = t.inbox ∧
        as.flatten.flatMap exitsOf = r.es.map (fun e => e.pays H) ∧
        Keep.Net H s t es ∧ after.Has H Q t) := by
  by_cases broken : Broken H Q
  · exact .inl broken
  by_cases jc : Keep.Clash (Joint.jointBytes u y) (Joint.jointBytes r.s x)
  · exact .inr (.inl jc)
  by_cases kc : Keep.Clash staged (Keep.keptBytes d reg c m es)
  · exact .inr (.inr (.inl kc))
  have start := root.trans r.spre.symm
  have copied {t : L2State} (kt : Kept H Q t) (post : rootOf H t = r.s.post) :=
    (((Joint.settled_has proved old start kt post has cells accepted).resolve_left broken).resolve_left jc).resolve_left kc
  obtain ⟨⟨ps, opened⟩, all⟩ := history
  obtain ⟨_, _, _, _, _, t, _, _, _, kt, post, _⟩ := all ps opened
  obtain ⟨statement, opening, unique, count, _⟩ := copied kt post
  refine .inr (.inr (.inr ⟨statement, opening, unique, count, ?_⟩))
  intro parts valid
  obtain ⟨_, _, _, _, actions, last, pass, len, run, k, endRoot, _, cursor, _, paid, _⟩ := all parts valid
  exact ⟨actions, last, pass, len, run, endRoot, cursor, paid,
    proved.1.net broken old.within old.root start k.good k.within k.root endRoot, (copied k endRoot).2.2.2.2⟩

#assert_std_axioms Explains.retained

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory
