-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BankedSpendReceiver
import PanZk.Zkvm.SolanaSquaredPool5FlowClearReceiver
import PanZk.Zkvm.SolanaSquaredPool5FlowClearEvidence

/-!
# Charged private clearing with registered depth-12 spend children

Recover each spend from the actual child records. The caller supplies the
opening evidence, but no spend circuit witnesses. Retain the individual
descriptor, transcript and aggregate failure alternatives.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SemBookWP (Heap SpongeRel)

open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentMachine (Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingSound (HidingVerified)
open PanZk.Zkvm.BankedSpendReceiver (Registered plan flat_or_failure)
open PanZk.Zkvm.ShieldedFlowOpening (orders)
open PanZk.Zkvm.ShieldedFlowCompact (fromWire)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.GlobalNullifiers.Located (Edit)
open PanZk.Pool.SwapClear (Each)

set_option autoImplicit false

variable {mem : Heap} {P : Permutation} {H : Comp} {Q : Book.Asked} {f : Frame}
  {D : List Word} {dom : UInt8} {c : TransparentHiding.Circuit} {child : Child}

/-- Failure concerns an actual record. For the transcript alternative
there is a verified proof, and every verified proof at these public words
either lacks an opening or exhibits the receiver failure on each opening. -/
def OrderFailure (mem : Heap) (P : Permutation) (f : Frame) (D : List Word)
    (c : TransparentHiding.Circuit) (child : Child) (r : SRec) : Prop :=
  let pub := receiptPub mem P f r
  let actual := fun S => IsProof child S ∧ HidingVerified c plan
    ((pub ++ receiptCtx P f r).map BitVec.toNat) S
  DescriptorClash mem D r ∨ ((∃ S, actual S) ∧ ∀ S, actual S →
    (¬ ∃ t, BankedSpendReceiver.Opens c S t) ∨
      ((∃ t, BankedSpendReceiver.Opens c S t) ∧ BankedSpendReceiver.Failure c S pub))

theorem recovered (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (reg : Registered D c child) :
    ∀ rs : List SRec, (∀ rec ∈ rs, BookSem spendBook mem (realSponge 12 dom) rec) →
    (∀ rec ∈ rs, SameOrder mem P f rec) → (∀ rec ∈ rs, receiptPins P f D rec = true) →
    Each (Spent 12 (f.scope P).words f.terms.venue.words f.slot.toNat) (rs.map (readSpend mem))
      (rs.map fun rec => (dgAt rec.carry 14).words) ∨
    ∃ rec ∈ rs, OrderFailure mem P f D c child rec
  | [], _, _, _ => .inl .nil
  | r :: rs, runs, same, pins => by
    have hr := same r List.mem_cons_self
    rcases receipt_verified hs hp (runs r List.mem_cons_self) hr (pins r List.mem_cons_self)
        reg.desc reg.hc reg.wf reg.sh reg.len with coll | proof
    · exact .inr ⟨r, List.mem_cons_self, .inl coll⟩
    by_cases h : ∃ w, (Pool5Spend.pool5SpendCircuit 12).Sat (receiptPub mem P f r) w
    · rcases recovered hs hp reg rs (fun x hx => runs x (List.mem_cons_of_mem _ hx))
          (fun x hx => same x (List.mem_cons_of_mem _ hx))
          (fun x hx => pins x (List.mem_cons_of_mem _ hx)) with rest | ⟨x, hx, bad⟩
      · exact .inl (.cons (receipt_spent hr h) rest)
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, bad⟩
    · refine .inr ⟨r, List.mem_cons_self, .inr ⟨proof, ?_⟩⟩
      intro S actual
      have size := receipt_size mem P f r
      by_cases ht : ∃ t, BankedSpendReceiver.Opens c S t
      · exact .inr ⟨ht, (flat_or_failure reg actual.2 size.1 size.2).resolve_left h⟩
      · exact .inl ht

def bankedReplay (H : Comp) (P : Permutation) (mem : Heap) (f : Frame) (b : Before) (D : List Word)
    (args pre : Dg) (rs : List SRec) (edits : List (Edit D50)) (l : Ladder)
    (idx : Nat) (paid : Option Nat) (epoch : ShieldedFlowAggregate.Epoch) (seq : Nat)
    (s pk : FlowCoeffs) (e : ShieldedFlowAggregate.Evidence) : Option (Dg × Dg × Result) :=
  let ev := {e with epoch}
  let m := f.market
  if (rs.all fun rec => receiptPins P f D rec && decide (dgAt rec.carry 18 = f.terms.pool5Desc)) = true ∧
      (rs.map (readSpend mem)).map orderWords = (ev.selected.map ShieldedFlowAggregate.Entry.spend).map orderWords ∧
      (rs.map fun rec => (dgAt rec.carry 14).words) = ev.selected.map (ShieldedFlowAggregate.Entry.digest m.venue) ∧
      ShieldedFlowAggregate.check m l s pk (f.scope P).words seq ev = true then
    replayState H P mem f b args pre rs edits l (fromWire (ev.submitted m l) ev.mask) idx paid
  else none

set_option maxRecDepth 2000 in
theorem banked_backed {b : Before} {args pre digest post : Dg} {rs : List SRec} {edits : List (Edit D50)}
    {l : Ladder} {idx : Nat} {paid : Option Nat} {r : Result} {epoch : ShieldedFlowAggregate.Epoch} {seq : Nat}
    {s pk : FlowCoeffs} {e : ShieldedFlowAggregate.Evidence} {old : List Waits}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (reg : Registered D c child) (runs : ∀ rec ∈ rs, BookSem spendBook mem (realSponge 12 dom) rec)
    (prior : b.pending = table f.market old)
    (ok : bankedReplay H P mem f b D args pre rs edits l idx paid epoch seq s pk e = some (digest, post, r)) :
    let ys := ({e with epoch} : ShieldedFlowAggregate.Evidence).submitted f.market l
    f.terms.commit H = args ∧ beforeView mem P f b = pre ∧ digest = Book.chain H (rs.flatMap (fields mem)) ∧
    ((∃ rec ∈ rs, OrderFailure mem P f D c child rec) ∨
      ShieldedFlowAggregate.Failure f.market l epoch.matrix s pk ys {e with epoch} ∨
      Clearance f.market l epoch.matrix s pk ys e.mask (rs.map (readSpend mem))
        12 (f.scope P).words f.slot.toNat old (b.reserve.1.toNat, b.reserve.2.toNat) r) := by
  dsimp only [bankedReplay] at ok
  obtain ⟨⟨pins, eq, cts, pass⟩, ok⟩ := guards_passed ok
  have same := orderWords_injective eq
  obtain ⟨terms, before, hash, _, statements, cleared, _⟩ := replayState_sound hs hp runs ok
  refine ⟨terms, before, hash, ?_⟩
  rcases recovered hs hp reg rs runs statements (fun rec h => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pins rec h)).1) with spends | bad
  · rw [same, cts] at spends
    rw [same, prior] at cleared
    rw [same]
    exact .inr (clear_from_proofs (d := 12) (scope := (f.scope P).words) (by decide) rfl (ShieldedFlowAggregate.checked_of_check pass) spends cleared)
  · exact .inl bad

#assert_std_axioms recovered banked_backed

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
