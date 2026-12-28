-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearBanked
import PanZk.Zkvm.SolanaSquaredPool5FlowClearOutput

/-!
# A staged D12 clearing receipt

The closing reads through output 16. The next four words name the public
epoch used by the opening checker, including its share verification roots.
The reference here is local to this leg. A span must still prove the
reference is installed before rotation, bind the logical sequence and
ladder and check the venue side of the crossing. No vault accepts this
as a settlement path.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.ShieldedFlowCompact (fromWire)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.GlobalNullifiers.Located (Edit)
open Dsig.Compiler.SlabKeccak (le8)

set_option autoImplicit false

private def le64 (n : Nat) := le8 (BitVec.ofNat 64 n)
private def le32 (n : Nat) := (le64 n).take 4

/-- The public bytes of FlowEpochKey, in seat order. -/
def epochKeyBytes (k : ShieldedFlowAggregate.Epoch) : List UInt8 :=
  let polys := (List.finRange flowRank).flatMap fun j =>
    (List.finRange 256).flatMap fun i => le64 (k.publicKey j i).1 ++ le64 (k.publicKey j i).2
  let seats := (k.weights.zip k.pubkeys).flatMap fun p => le64 p.1 ++ p.2.flatMap le8
  "FLOWKEY1".toUTF8.data.toList ++ k.seed.flatMap le8 ++ polys ++
    le64 k.threshold ++ le32 k.weights.length ++ seats

/-- The public bytes of FlowShareKeys. -/
def shareKeyBytes (k : ShieldedFlowAggregate.Epoch) : List UInt8 :=
  "FLOWSHK1".toUTF8.data.toList ++ le64 k.first ++ le32 k.slots ++ le32 k.roots.length ++
    k.roots.flatMap (fun root => root.flatMap le8)

/-- One reference per epoch, independent of the subset of responding seats. -/
def epochRef (k : ShieldedFlowAggregate.Epoch) : Dg :=
  dgAt (ShieldedFlowAggregate.hash32 "solana-squared.flow-epoch/v1"
    [le64 k.number, epochKeyBytes k, shareKeyBytes k]) 0

def current (k : ShieldedFlowAggregate.Epoch) (installed : Dg) (number seq : Nat) : Bool :=
  k.shaped && decide (k.number = number ∧ k.first ≤ seq ∧ seq < k.first + k.slots ∧
    0 < k.threshold ∧ k.threshold ≤ k.weights.length ∧ installed ≠ Dg.zero ∧ installed = epochRef k)

/-- The caller supplies the prior header's number and installed reference,
never the approval root or the successor commitment. Check the real
registration, exposed receipt, ordered replays and aggregate together. -/
def stage (H : Comp) (P : Permutation) (mem : Heap) (f : Frame) (b : Before) (D : List Word)
    (c : TransparentHiding.Circuit) (args pre : Dg) (rs : List SRec) (edits : List (Edit D50))
    (l : Ladder) (idx : Nat) (paid : Option Nat) (k : ShieldedFlowAggregate.Epoch)
    (installed : Dg) (number seq : Nat) (s pk : FlowCoeffs) (e : ShieldedFlowAggregate.Evidence)
    (S : Nat → Word) (tx : Dg) (nonce asset : Word) :
    Option (TransparentMachine.Child × Dg × Dg × Result) :=
  if current k installed number seq then
    (BankedSpendReceiver.register D c).bind fun child =>
      (bankedReplay H P mem f b D args pre rs edits l idx paid k seq s pk e).bind fun out =>
        if outputCheck S f tx installed nonce asset args pre out.2.1 out.2.2.movement then
          some (child, out)
        else none
  else none

set_option maxRecDepth 2500 in
theorem stage_sound {H : Comp} {P : Permutation} {Q : Book.Asked} {mem : Heap} {dom : UInt8}
    {f : Frame} {b : Before} {D : List Word} {c : TransparentHiding.Circuit} {child : TransparentMachine.Child}
    {args pre digest post tx installed : Dg} {rs : List SRec} {edits : List (Edit D50)}
    {l : Ladder} {idx : Nat} {paid : Option Nat} {r : Result} {k : ShieldedFlowAggregate.Epoch}
    {number seq : Nat} {s pk : FlowCoeffs} {e : ShieldedFlowAggregate.Evidence}
    {S : Nat → Word} {nonce asset : Word} {old : List Waits}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (runs : ∀ rec ∈ rs, BookSem spendBook mem (realSponge 12 dom) rec)
    (prior : b.pending = table f.market old)
    (ok : stage H P mem f b D c args pre rs edits l idx paid k installed number seq s pk e S tx nonce asset =
      some (child, digest, post, r)) :
    let ys := ({e with epoch := k} : ShieldedFlowAggregate.Evidence).submitted f.market l
    k.number = number ∧ k.first ≤ seq ∧ seq < k.first + k.slots ∧
    dgS S (nameWords + (outsAt + 17)) = epochRef k ∧ installed = epochRef k ∧ installed ≠ Dg.zero ∧
    asset = f.terms.asset ∧ beforeView mem P f b = pre ∧ digest = Book.chain H (rs.flatMap (fields mem)) ∧
    Closing.Gains S pre post (f.terms.commit H) (BitVec.ofInt 64 r.movement.d0) (BitVec.ofInt 64 r.movement.d1) ∧
    Closing.Where S tx f.account f.inst nonce f.slot ∧
    (S (nameWords + (outsAt + 1))).toInt = r.movement.d0 ∧
    (S (nameWords + (outsAt + 2))).toInt = r.movement.d1 ∧
    ((∃ rec ∈ rs, OrderFailure mem P f D c child rec) ∨
      ShieldedFlowAggregate.Failure f.market l k.matrix s pk ys {e with epoch := k} ∨
      Clearance f.market l k.matrix s pk ys e.mask (rs.map (readSpend mem))
        12 (f.scope P).words f.slot.toNat old (b.reserve.1.toNat, b.reserve.2.toNat) r) := by
  unfold stage at ok
  obtain ⟨now, ok⟩ := guards_passed ok
  obtain ⟨n, lo, hi, _, _, nz, ref⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp now).2
  obtain ⟨cand, registered, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out, replay, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨stated, ok⟩ := guards_passed ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  have reg := BankedSpendReceiver.registered_of_register registered
  obtain ⟨_, before, digestEq, cover⟩ := banked_backed hs hp reg runs prior replay
  dsimp only [bankedReplay] at replay
  obtain ⟨_, state⟩ := guards_passed replay
  obtain ⟨a, gains, location, key, _, money, goods, _⟩ := closing_words hs hp runs state stated
  exact ⟨n, lo, hi, key.trans ref, ref, nz, a, before, digestEq, gains, location, money, goods, cover⟩

#assert_std_axioms epochRef stage_sound

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
