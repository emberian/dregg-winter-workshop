-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearState
import PanZk.Zkvm.SolanaSquaredPool5FlowClearReceiver

/-!
# The clearing replay on the same ordered evidence as the admission proof

For one account and tree depth, join the VM spend statements to the
selected ciphertexts in order. Recompute the market from the account.
The caller must authenticate the epoch, log sequence, frame, ladder,
opening of the old account and the venue payment. This is an extracted
trace checker. Its input includes private witnesses. It is not a public
certificate or a custody verifier.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SemBookWP (Heap SpongeRel)

open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg (initialDepth pool5Depth)
open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.FlowKeeperSettle (Order Market)
open PanZk.Pool.GlobalNullifiers.Located (Edit)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub SpendOpen)
open PanZk.Zkvm.ShieldedFlowCompact (Resolved fromWire)
open PanZk.Zkvm.ShieldedFlowOpening (orders)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Pool.NoteLedger (Good Notes Break)

set_option autoImplicit false

def Frame.market (f : Frame) : Market :=
  ⟨f.terms.venue.words, Dg.zero.words, [f.terms.asset, 0, 0, 0]⟩

/-- All public fields, including expiry (which is inside the binding). -/
def orderWords (x : SpendPub) : List (List Word) × Nat :=
  ([x.anchor, x.nf₀, x.nf₁, x.intent, x.keep₀, x.keep₁], x.untilSlot)

theorem orderWords_injective {xs ys : List SpendPub} (h : xs.map orderWords = ys.map orderWords) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨e, rest⟩ := List.cons.inj h
      have same : x = y := by
        cases x
        cases y
        simp only [orderWords, Prod.mk.injEq, List.cons.injEq, and_true] at e
        obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := e
        rfl
      rw [same, ih rest]

def checkEvidence (H : Comp) (P : Permutation) (mem : Heap) (f : Frame) (b : Before)
    (args pre : Dg) (rs : List SRec) (edits : List (Edit D50)) (l : Ladder)
    (idx : Nat) (paid : Option Nat) (epoch : ShieldedFlowAggregate.Epoch) (seq d : Nat) (s pk : FlowCoeffs)
    (ws : List (Nat → Word)) (e : ShieldedFlowAggregate.Evidence) : Option (Dg × Dg × Result) :=
  let scope := (f.scope P).words
  let m := f.market
  let ev := {e with epoch}
  let xs := ev.selected.map ShieldedFlowAggregate.Entry.spend
  let ds := ev.selected.map (ShieldedFlowAggregate.Entry.digest m.venue)
  if (d = initialDepth ∨ d = pool5Depth) ∧
      (rs.all fun rec => decide (dgAt rec.carry 18 = if d = initialDepth then f.terms.pool5Desc else f.terms.wideDesc)) = true ∧
      (rs.map (readSpend mem)).map orderWords = xs.map orderWords ∧
      (rs.map fun rec => (dgAt rec.carry 14).words) = ds ∧
      ShieldedFlowAggregate.check m l s pk scope seq ev = true ∧
      checkSpends d scope m.venue f.slot.toNat xs ds ws = true then
    replayState H P mem f b args pre rs edits l (fromWire (ev.submitted m l) ev.mask) idx paid
  else none

theorem guards_passed {α : Type} {p : Prop} [Decidable p] {run : Option α} {r : α}
    (h : (if p then run else none) = some r) : p ∧ run = some r := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

set_option maxRecDepth 2000 in
theorem checkEvidence_backed {H : Comp} {P : Permutation} {Q : Book.Asked} {mem : Heap} {sponge : SpongeRel}
    {f : Frame} {b : Before} {args pre digest post : Dg} {rs : List SRec} {edits : List (Edit D50)}
    {l : Ladder} {idx : Nat} {paid : Option Nat} {r : Result} {epoch : ShieldedFlowAggregate.Epoch} {seq d : Nat}
    {s pk : FlowCoeffs} {ws : List (Nat → Word)} {e : ShieldedFlowAggregate.Evidence} {old : List Waits}
    (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (runs : ∀ rec ∈ rs, BookSem spendBook mem sponge rec)
    (prior : b.pending = table f.market old)
    (ok : checkEvidence H P mem f b args pre rs edits l idx paid epoch seq d s pk ws e =
      some (digest, post, r)) :
    let ys := ({e with epoch} : ShieldedFlowAggregate.Evidence).submitted f.market l
    let scope := (f.scope P).words
    f.terms.commit H = args ∧ beforeView mem P f b = pre ∧
    digest = Book.chain H (rs.flatMap (fields mem)) ∧
    (∀ rec ∈ rs, SameOrder mem P f rec) ∧
    (rs.map fun rec => (dgAt rec.carry 14).words) = e.selected.map (ShieldedFlowAggregate.Entry.digest f.market.venue) ∧
    (ShieldedFlowAggregate.Failure f.market l epoch.matrix s pk ys {e with epoch} ∨
      Clearance f.market l epoch.matrix s pk ys e.mask (rs.map (readSpend mem))
        d scope f.slot.toNat old (b.reserve.1.toNat, b.reserve.2.toNat) r) := by
  dsimp only [checkEvidence] at ok
  obtain ⟨⟨depth, _, same, digests, admission, spends⟩, ok⟩ := guards_passed ok
  have hd : 2 * d < 64 := by rcases depth with rfl | rfl <;> decide
  have names := orderWords_injective same
  obtain ⟨terms, before, hashed, _, statements, settleOk, _⟩ := replayState_sound hs hp runs ok
  refine ⟨terms, before, hashed, statements, digests, ?_⟩
  rw [names, prior] at settleOk
  rw [names]
  exact clear_checked (e := e) (old := old) epoch hd admission spends settleOk

section Receipt

variable {H : Comp} {P : Permutation} {Q : Book.Asked} {mem : Heap} {sponge : SpongeRel}
  {f : Frame} {b : Before} {args pre digest post : Dg} {rs : List SRec} {edits : List (Edit D50)}
  {l : Ladder} {idx : Nat} {paid : Option Nat} {r : Result} {s : FlowStepSchedule} {rec : SRec}

/-- Obtain the order relation for any one record of the actual successful
replay, including the scope, expiry, anchor and the full 41-word statement. -/
theorem replayed_order (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (runs : ∀ row ∈ rs, BookSem spendBook mem sponge row)
    (ok : replayState H P mem f b args pre rs edits l s idx paid = some (digest, post, r))
    (member : rec ∈ rs) : SameOrder mem P f rec :=
  (replayState_sound hs hp runs ok).2.2.2.2.1 rec member

open PanZk.Zkvm.TransparentMachine (Child describes IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified)

/-- Specialize the hiding verifier to the order in this replay. -/
theorem replayed_receipt {dom : UInt8} {D : List Word} {child : Child}
    {c : TransparentHiding.Circuit} {p : Dsig.Spine.BinPcsShape}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (runs : ∀ row ∈ rs, BookSem spendBook mem (realSponge 12 dom) row)
    (ok : replayState H P mem f b args pre rs edits l s idx paid = some (digest, post, r))
    (member : rec ∈ rs) (pins : receiptPins P f D rec = true)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c)
    (hsh : OpeningShapeOk c.sh p) (len : child.stated.length = 41) :
    DescriptorClash mem D rec ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p
        (((receiptPub mem P f rec) ++ receiptCtx P f rec).map BitVec.toNat) S :=
  receipt_verified hs hp (runs rec member) (replayed_order hs hp runs ok member)
    pins hD hc hwf hsh len

end Receipt

#assert_std_axioms checkEvidence_backed replayed_order replayed_receipt

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
