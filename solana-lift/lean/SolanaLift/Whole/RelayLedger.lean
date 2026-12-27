-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RelayReceipt
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayLedger

/-!
# A clean settlement by either registered book, with extraction failures named

The two registered identities are checked against the concrete custody
and span state books. The last proof and relay keep the same 32 words as
the settlement. A child or closing with missing execution evidence is
reported at that particular proof. No global extraction axiom is used.
-/
namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (Settlement wordsAt v3StateRoot)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP (SpongeRel)
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Book (Dg custodyAbi)
open PanZk.Zkvm.SolanaSquared.Book.Relay (Registered shown Collision)
open PanZk.Zkvm.SolanaSquared.Fold (entryWord varying)
open Dsig.LastProof (memWord)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false


open PanZk.Zkvm.SolanaSquared (Backend L2State Config)

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Book.Relay (receipt_ledger LedgerStep ChildGap ClosingGap)

/-- Keep the successful state transition and each intermediate failure
on the path to the ledger under the same pair of descriptor names. -/
theorem MultiEvidence.relay_ledger {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan}
    {I state : Bytes} {base : UInt64} {program vault receipt : Dg} {r : Past_}
    (e : MultiEvidence R c p I state base) (same : ReceiptAt (r.before receipt) state base)
    (s : Settlement program r vault receipt)
    (room span : Registered) (showing : shown.prog R.circuit.header ∈ R.progs)
    (order : R.circuit.stmt = shown.order.map (R.circuit.header + ·))
    (after : 8 ≤ R.circuit.header)
    (named : ∀ i, i < 8 → pinned R.progs (R.circuit.header - 8 + i)
      ((relayWords ⟨room.name, span.name⟩).getD i 0) = true)
    (T : Trace) (abi : T.stateAbi = some custodyAbi) (plain : T.obl = false)
    (entrySat : (stateEntryCircuit custodyAbi false).Sat T.entry)
    (en : T.entry entryWEn = BitVec.allOnes 64) (copy : T.RootCopy (stateEntryRecord custodyAbi false))
    (sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (PanZk.Zkvm.SolanaSquared.Book.Relay.book ⟨room.name, span.name⟩).srcs ∧
      (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2)
    (links : T.LinksOk (PanZk.Zkvm.SolanaSquared.Book.Relay.book ⟨room.name, span.name⟩))
    (hash : ∀ io, T.spongeRel io → realSponge 12 0x1f io)
    (fixed : ∀ i, i < 39 → i ∉ varying 39 →
      T.entry (entryWord 4 i) = R.circuit.streams (memWord c.table) 0 (R.circuit.header + i))
    (varies : ∀ i ∈ varying 39, ∃ w, (i,w) ∈ R.circuit.wiring ∧
      T.entry (entryWord 4 i) = R.circuit.streams (memWord c.table) 0 w)
    {E : Type} [Nonempty E] {H : Comp} {Q : Asked} {π : Permutation}
    {sp : SpongeRel} {cfg : Config} {st : L2State}
    (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop) (registry : Dg)
    (direct : room.forBook custodyBook = true) (recursive : span.forBook (custodySpanBook registry) = true)
    (hs : IsComp H Q sp) (hp : IsPerm π sp) (hk : PanZk.Zkvm.MlDsaBook.IsPerm sp) (bc : BookCfg H Q cfg)
    (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot)) :
    let frame := frameOf c.stmt
    rootOf H st = frame.pre ∧ rootIs frame.post (wordsAt (r.after vault) v3StateRoot) ∧
    (∀ j, j < 32 → (r.before receipt).w (saidAt + 8*j) = some ⟨frame.words.getD j 0⟩) ∧
    (e.view.Broke ∨ c.Unlucky R ∨ Collision (heapOf T.arena) room ∨ Collision (heapOf T.arena) span ∨
     ChildGap room custodyBook sp 0#64 frame ∨
     ChildGap span (custodySpanBook registry) sp 9#64 frame ∨
     ClosingGap H Q π sp registry frame ev Says ∨ Broken H Q ∨ LedgerStep H Q π cfg st frame ev Says) := by
  obtain ⟨pre, post, frame, outcome⟩ := e.settled_relay same s room span showing order after named
    T abi plain entrySat en copy sat links hash fixed varies
  have root : rootOf H st = (frameOf c.stmt).pre := by
    have eq : (rootOf H st).words.map UInt64.ofBitVec =
        (frameOf c.stmt).pre.words.map UInt64.ofBitVec := under.trans pre
    simp only [Dg.words, List.map_cons, List.map_nil, List.cons.injEq, and_true, UInt64.ofBitVec.injEq] at eq
    exact Dg.ext eq.1 eq.2.1 eq.2.2.1 eq.2.2.2
  refine ⟨root, post.symm, frame, ?_⟩
  rcases outcome with bad | bad | ⟨_, child⟩
  · exact .inl bad
  · exact .inr (.inl bad)
  refine .inr (.inr ?_)
  have step := receipt_ledger (H := H) (Q := Q) (P := π) (cfg := cfg) (st := st) ev Says room span registry direct recursive (sp := sp) (s := frameOf c.stmt)
  rcases child with (bad | one) | (bad | many)
  · exact .inl bad
  · exact .inr (.inr (step (.inl one) hs hp hk bc g w ri root))
  · exact .inr (.inl bad)
  · exact .inr (.inr (step (.inr many) hs hp hk bc g w ri root))

#assert_std_axioms MultiEvidence.relay_ledger
end SolanaLift.SolanaSquared.Whole
