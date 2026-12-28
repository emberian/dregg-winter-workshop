-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearBatch
import PanZk.Zkvm.SolanaSquaredPool5FlowClearAdmission

/-!
# Which 37 public words and 4 context words the order child verified

Use the batch frame for scope and venue and read both ciphertext digest and
expiry from the record. The byte hash at the admission boundary is compared
with the VM's word hash. The only descriptor alternative concerns the bytes
read at the exact child address and the descriptor that was pinned.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SemBookWP (Heap SpongeRel)

open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified)
open PanZk.Zkvm.ShieldedFlowAggregate (orderBinding orderBinding_length)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false

def receiptCtx (P : Permutation) (f : Frame) (r : SRec) :=
  orderBinding (f.scope P).words f.terms.venue.words (r.carry.getD 1 0#64).toNat (dgAt r.carry 14).words

def receiptPub (mem : Heap) (P : Permutation) (f : Frame) (r : SRec) :=
  (readSpend mem r).words (f.scope P).words (receiptCtx P f r)

def receiptPins (P : Permutation) (f : Frame) (D : List Word) (r : SRec) : Bool :=
  decide (r.region = BitVec.ofNat 64 spendId ∧ r.status = 0#64 ∧
    dgAt r.carry 18 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0 ∧
    (binding P (f.scope P) f.terms.venue (r.carry.getD 1 0#64) (dgAt r.carry 14)).words = receiptCtx P f r)

def DescriptorClash (mem : Heap) (D : List Word) (r : SRec) :=
  let base := (r.carry.getD 0 0#64).toNat
  readBy mem base ≠ D ∧ nameOf 12 (readBy mem base) = nameOf 12 D

theorem receipt_size (mem : Heap) (P : Permutation) (f : Frame) (r : SRec) :
    (receiptPub mem P f r).length = 37 ∧ receiptCtx P f r = (receiptPub mem P f r).drop 33 := by
  constructor
  · simp [receiptPub, SpendPub.words, readSpend, Dg.words, PanZk.Pool.SwapClear.none4,
      receiptCtx, orderBinding_length]
  · rfl

variable {mem : Heap} {P : Permutation} {H : Comp} {Q : Book.Asked} {f : Frame}
  {r : SRec} {D : List Word} {dom : UInt8}

theorem receipt_verified {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (run : BookSem spendBook mem (realSponge 12 dom) r)
    (same : SameOrder mem P f r) (pins : receiptPins P f D r = true)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c)
    (hsh : OpeningShapeOk c.sh p) (len : child.stated.length = 41) :
    DescriptorClash mem D r ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p
        (((receiptPub mem P f r) ++ receiptCtx P f r).map BitVec.toNat) S := by
  obtain ⟨id, ok, pin, ctx⟩ := of_decide_eq_true pins
  rcases spend_verified hs hp run id ok pin hD hc hwf hsh with clash | ⟨S, proof, verified⟩
  · exact .inl clash
  obtain ⟨_, _, _, _, _, _, words⟩ := same
  have he : (List.range child.stated.length).map (fun j => (publicAt mem r (nameWords + j)).toNat) =
      ((receiptPub mem P f r) ++ receiptCtx P f r).map BitVec.toNat := by
    rw [len, receiptPub, ← ctx, ← words, List.map_map]
    rfl
  exact .inr ⟨S, proof, he ▸ verified⟩

theorem receipt_spent (same : SameOrder mem P f r) {d : Nat}
    (sat : ∃ w, (PanZk.Pool.Pool5Spend.pool5SpendCircuit d).Sat (receiptPub mem P f r) w) :
    Spent d (f.scope P).words f.terms.venue.words f.slot.toNat (readSpend mem r) (dgAt r.carry 14).words :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, same.1, same.2.1, sat⟩

#assert_std_axioms receipt_size receipt_verified receipt_spent

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
