-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayRegistry
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanSound

/-!
# Both registered receipts at the ledger

A successful child proof has the program identity checked at registration
and the exact public frame. Here are the two remaining extraction failures,
located at that child or at the closing it checked. Outside those cases,
both paths give the same statement about inbox progress, exits, public
approval and the successor state. Their backends and the interpretation
of a native forced call remain distinct.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.Relay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP (SpongeRel Heap)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (IsProof)

set_option autoImplicit false

/-- A run of the named state program at these exact public words.
The two private result words may differ between proofs. -/
def Returns (b : SemBook) (sp : SpongeRel) (tag : Word) (s : Settled) : Prop :=
  ∃ mem r, BookSem b mem sp r ∧ r.region = tag ∧ r.status = 0#64 ∧
    dgAt r.carry 0 = s.pre ∧ dgAt r.carry 4 = s.vault ∧
    recAt mem (mem r.ret).1 = s.post ∧ (List.range 20).map (spineWord mem (mem r.ret).2) = s.outs

/-- An accepted proof of this registered book and frame, with no corresponding run. -/
def ChildGap (d : Registered) (b : SemBook) (sp : SpongeRel) (tag : Word) (s : Settled) : Prop :=
  (∃ S : Streams, IsProof d.child S ∧
    (∀ i < 8, S 0 (d.header - 8 + i) = (identityWords b).getD i 0#64) ∧
    S 0 d.header = tag ∧ S 0 (d.header + 1) = 0#64 ∧ S 0 (d.header + 2) = 0#64 ∧
    S 0 (d.header + 3) = 4294967296#64 ∧ S 0 (d.header + 10) = 0#64 ∧
    s.words = LastProofSteps.Shown.custody.order.map (fun i => S 0 (d.header + i))) ∧
  ¬ Returns b sp tag s

/-- The next ledger has the settled root, the exits are paid by the same
actions, and the successor is suitable as the previous state of a later proof. -/
def Continuation {E : Type} (H : Comp) (Q : Asked) (cfg : Config) (st : L2State) (s : Settled)
    (rs : List Record) (es : List Crossing) (deposit : Record → Deposit) (be : Backend E)
    (forced : List (Action E) → Prop) : Prop :=
  (∀ j (hj : j < rs.length), cfg.deposits[st.inbox + j]? = some (deposit rs[j])) →
    ∃ (acts : List (Action E)) (st' : L2State),
      applyAll cfg be st acts = some st' ∧ Good st' ∧ StateIn H Q st' ∧ RootIn H Q st' ∧
      rootOf H st' = s.post ∧ acts.flatMap exitsOf = es.map (fun x => x.pays H) ∧
      es.length ≤ 2048 ∧ st'.inbox = st.inbox + rs.length ∧ (s.committee = Dg.zero → forced acts)

def LedgerStep {E : Type} (H : Comp) (Q : Asked) (P : Permutation) (cfg : Config) (st : L2State)
    (s : Settled) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop) : Prop :=
  ∃ (inst : Dg) (here : Word × Word × Word) (rs : List Record) (ds es : List Crossing) (prev : Dg),
    InstOf P s.vault inst here ∧ rs.length < 2 ^ 64 ∧
    s.inbox = (if rs = [] then Dg.zero else linked keccakF24 prev rs) ∧
    s.consumedTo = w64 st.inbox + w64 rs.length ∧
    s.exits = exitRoot keccakF24 s.vault (es.map exitLeaf) ∧ s.count = w64 es.length ∧
    s.total.toNat = solTotal (es.map exitLeaf) ∧
    (s.committee ≠ Dg.zero → Approved H Q inst s) ∧
    (s.committee = Dg.zero → s.rotation = Dg.zero) ∧
    ((Taken H s.ref (w64 st.inbox) rs ds ∧
      Continuation H Q cfg st s rs es (depositOf H) (closedBackend H Q P inst)
        (fun acts => w64 acts.length = w64 rs.length)) ∨
     (SpanTaken H s.ref (w64 st.inbox) rs ds ∧
      Continuation H Q cfg st s rs es (spanDepositOf H) (Closing.insideBackend H Q ev Says inst)
        (fun acts => acts.length = owes es (w64 st.inbox) ds ∧
          acts.length = rs.length + spanCalls es (w64 st.inbox) ds)))

/-- The span program has a run at these words, and in none of its runs at them does the closing it checked have a witness. One run without
a witness would say less: proofs of false statements exist, so a statement with an honest run has such runs too. -/
def ClosingGap {E : Type} (H : Comp) (Q : Asked) (P : Permutation) (sp : SpongeRel) (fixed : Dg)
    (s : Settled) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop) : Prop :=
  (∃ (mem : Heap) (ret : Word) (run : SpanRun H Q P (BookSem (custodySpanBook fixed) mem sp) mem fixed s.pre s.vault ret),
    run.s = s) ∧
  ∀ (mem : Heap) (ret : Word) (run : SpanRun H Q P (BookSem (custodySpanBook fixed) mem sp) mem fixed s.pre s.vault ret),
    run.s = s → ¬ Closing.Runs H Q ev Says run.inst s.pre s.post (spanChildOuts mem run.base run.key)

private theorem same_frame {x y : Settled} (h : x.words = y.words) : x = y := by
  cases x
  cases y
  simp only [Settled.words, Dg.words, List.cons_append, List.nil_append, List.cons.injEq,
    and_true, Settled.mk.injEq, Dg.ext_iff, and_assoc] at h ⊢
  exact h

/-- Apply the appropriate program theorem after the common 32-word read.
Neither the existence of a child run nor that of the inner closing is
silently assumed. The two gaps are alternatives in the conclusion. -/
theorem receipt_ledger {E : Type} [Nonempty E] {H : Comp} {Q : Asked} {P : Permutation}
    {sp : SpongeRel} {cfg : Config} {st : L2State} {s : Settled}
    (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop)
    (room span : Registered) (fixed : Dg)
    (direct : room.forBook custodyBook = true) (recursive : span.forBook (custodySpanBook fixed) = true)
    (accepted : Accepted room 0#64 s.words ∨ Accepted span 9#64 s.words)
    (hs : IsComp H Q sp) (hp : IsPerm P sp) (hk : MlDsaBook.IsPerm sp) (bc : BookCfg H Q cfg)
    (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st) (pre : rootOf H st = s.pre) :
    ChildGap room custodyBook sp 0#64 s ∨ ChildGap span (custodySpanBook fixed) sp 9#64 s ∨
    ClosingGap H Q P sp fixed s ev Says ∨ Broken H Q ∨ LedgerStep H Q P cfg st s ev Says := by
  rcases accepted with one | many
  · by_cases r : Returns custodyBook sp 0#64 s
    · obtain ⟨mem, rec, sem, reg, ok, before, vault, after, outs⟩ := r
      obtain ⟨x, h, root, shown⟩ := (custodyBook_semantics hs hp hk mem rec sem reg ok).settled
      have equal : x = s := by
        apply same_frame
        rw [settled_words h, before, vault, ← root, after, ← shown, outs, Settled.words_outs]
      subst x
      rw [before, vault] at h
      refine .inr (.inr (.inr ?_))
      rcases custody_settles_with_good bc h g w ri pre with bad |
        ⟨inst, here, rs, ds, es, prev, io, taken, few, inbox, cursor, exits, count, total, approve, rot, next⟩
      · exact .inl bad
      refine .inr ⟨inst, here, rs, ds, es, prev, io, few, inbox, cursor, exits, count, total, approve,
        rot, .inl ⟨taken, fun queue => ?_⟩⟩
      obtain ⟨acts, last, run, post, paid, cap, curs, forced, good, state, inRoot, _⟩ := next queue
      exact ⟨acts, last, run, good, state, inRoot, post, paid, cap, curs, fun z => (forced z).1⟩
    · exact .inl ⟨one.named direct, r⟩
  · refine .inr ?_
    by_cases r : Returns (custodySpanBook fixed) sp 9#64 s
    · obtain ⟨mem, rec, sem, reg, ok, before, vault, after, outs⟩ := r
      obtain ⟨a₀⟩ := custodySpanBook_run hs hp hk fixed mem rec sem reg ok
      rw [before, vault] at a₀
      have equal₀ : a₀.s = s := by
        apply same_frame
        rw [a₀.words, ← a₀.retPost, after, ← a₀.retOuts, outs, Settled.words_outs]
      refine .inr ?_
      by_cases closed : ∃ (mem : Heap) (ret : Word)
          (run : SpanRun H Q P (BookSem (custodySpanBook fixed) mem sp) mem fixed s.pre s.vault ret),
          run.s = s ∧ Closing.Runs H Q ev Says run.inst s.pre s.post (spanChildOuts mem run.base run.key)
      case neg =>
        exact .inl ⟨⟨mem, rec.ret, a₀, equal₀⟩, fun m x run e c => closed ⟨m, x, run, e, c⟩⟩
      obtain ⟨mem, ret, a, equal, child⟩ := closed
      have state : SpanTaken H s.ref (w64 st.inbox) a.rs a.ds →
          s.consumedTo = w64 st.inbox + w64 a.rs.length →
          Continuation H Q cfg st s a.rs a.es (spanDepositOf H) (Closing.insideBackend H Q ev Says a.inst)
            (fun acts => acts.length = owes a.es (w64 st.inbox) a.ds ∧
              acts.length = a.rs.length + spanCalls a.es (w64 st.inbox) a.ds) →
          LedgerStep H Q P cfg st s ev Says := by
        intro taken cursor next
        refine ⟨a.inst, a.here, a.rs, a.ds, a.es, a.prev, a.instOf, a.sfew, ?_, cursor, ?_, ?_, ?_, ?_, ?_,
          .inr ⟨taken, next⟩⟩
        · exact (congrArg Settled.inbox equal.symm).trans a.sinbox
        · exact (congrArg Settled.exits equal.symm).trans a.sexits
        · exact (congrArg Settled.count equal.symm).trans a.scount
        · exact (congrArg (fun x : Settled => x.total.toNat) equal.symm).trans a.stotal
        · have ha := a.approved
          rw [equal] at ha
          exact ha
        · intro z
          have hx := a.forced
          rw [equal] at hx
          exact (hx z).1
      have child' : Closing.Runs H Q ev Says a.inst s.pre a.s.post (spanChildOuts mem a.base a.key) := by
        rw [equal]; exact child
      refine .inr ?_
      rcases custodySpan_settles bc a child' g w ri pre with bad | ⟨taken, cursor, next⟩
      · exact .inl bad
      rw [equal] at taken cursor next
      refine .inr (state taken cursor (fun queue => ?_))
      obtain ⟨acts, last, run, good, state', inRoot, post, paid, cap, curs, forced, _⟩ := next queue
      exact ⟨acts, last, run, good, state', inRoot, post, paid, cap, curs, fun z => ⟨(forced z).1, (forced z).2.1⟩⟩
    · exact .inl ⟨many.named recursive, r⟩

#assert_std_axioms receipt_ledger
end PanZk.Zkvm.SolanaSquared.Book.Relay
