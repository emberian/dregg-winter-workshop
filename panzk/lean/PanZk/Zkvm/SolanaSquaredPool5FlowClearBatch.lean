-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearRegion
import PanZk.Zkvm.SolanaSquaredPool5FlowClear

/-!
# Read a batch of order records as the public spends of a clearing

The six account terms, instance, account, slot and one pre-state anchor
window are fixed across the records. Read each spend from the verifier's
output, including the commitment of the change note. Connect consecutive
digest pointers in order. No separately supplied escrow list is used.

The caller must authenticate the frame and provide actual accepted records.
The resulting digest is over the three public fields per spend in the same
order as the admission and opening evidence.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SemBookWP (Heap SpongeRel)

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg (PoolTerms scopeSpec initialDepth pool5Cap)
open PanZk.Zkvm.TransparentMachine (has_of)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)

set_option autoImplicit false

structure Frame where
  terms : PoolTerms
  inst : Dg
  account : Dg
  slot : Word
  anchors : Word
  count : Word
  next : Word

def Frame.scope (f : Frame) (P : Permutation) := scopeSpec P f.inst f.account

def publicAt (mem : Heap) (r : SRec) := window mem (r.carry.getD 0 0#64)

def readSpend (mem : Heap) (r : SRec) : SpendPub :=
  let four := fun j => (dgS (publicAt mem r) (nameWords + j)).words
  ⟨four 0, four 8, four 12, four 16, four 20, four 24, (r.carry.getD 1 0#64).toNat⟩

def fields (mem : Heap) (r : SRec) : List Dg :=
  [dgS (publicAt mem r) (nameWords + 16), dgAt r.carry 14, dgS (publicAt mem r) (nameWords + 24)]

def Frame.accepts (f : Frame) (P : Permutation) (r : SRec) (prev : Dg) : Bool :=
  decide (r.region = BitVec.ofNat 64 spendId ∧ r.status = 0#64 ∧
    r.carry.getD 2 0#64 = f.slot ∧ r.carry.getD 4 0#64 = f.count ∧ r.carry.getD 5 0#64 = f.anchors ∧
    dgAt r.carry 6 = f.scope P ∧ dgAt r.carry 10 = f.terms.venue ∧
    (dgAt r.carry 18 = f.terms.pool5Desc ∨
      (dgAt r.carry 18 = f.terms.wideDesc ∧ 4^initialDepth ≤ f.next.toNat)) ∧
    dgAt r.carry 22 = prev)

def readBatch (mem : Heap) (P : Permutation) (f : Frame) : Dg → List SRec → Option Dg
  | prev, [] => some prev
  | prev, r :: rs =>
    if f.accepts P r prev then readBatch mem P f (recAt mem r.ret) rs else none

/-- The complete public child statement, including the extra context. -/
def SameOrder (mem : Heap) (P : Permutation) (f : Frame) (r : SRec) : Prop :=
  let x := readSpend mem r
  let ctx := (binding P (f.scope P) f.terms.venue (r.carry.getD 1 0#64) (dgAt r.carry 14)).words
  f.slot.toNat ≤ x.untilSlot ∧ x.untilSlot < 2^64 ∧
  (r.carry.getD 3 0#64).toNat < f.count.toNat ∧ f.count.toNat ≤ 256 ∧
  x.anchor = (recAt mem (f.anchors + (r.carry.getD 3 0#64 <<< 1))).words ∧
  (dgS (publicAt mem r) 0 = f.terms.pool5Desc ∨
    (dgS (publicAt mem r) 0 = f.terms.wideDesc ∧ 4^initialDepth ≤ f.next.toNat)) ∧
  (List.range 41).map (fun i => publicAt mem r (nameWords + i)) = x.words (f.scope P).words ctx ++ ctx

variable {mem : Heap} {P : Permutation} {H : Comp} {Q : Asked} {f : Frame} {sponge : SpongeRel}

private theorem one {r : SRec} {prev : Dg} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (run : BookSem spendBook mem sponge r) (ok : f.accepts P r prev = true) :
    SameOrder mem P f r ∧ recAt mem r.ret = chainFrom H prev (fields mem r) ∧
      ChainIn H Q prev (fields mem r) := by
  obtain ⟨id, status, slot, count, anchors, sc, venue, desc, before⟩ := of_decide_eq_true ok
  have v := spend_region (has_of spendBook 12 (by decide) spend_ids spendId spendRegion rfl) hs hp run id status
  refine ⟨?_, before ▸ v.digest, before ▸ v.queried⟩
  refine ⟨slot ▸ v.valid, (r.carry.getD 1 0#64).isLt, count ▸ v.inRange.1,
    count ▸ v.inRange.2, ?_, ?_, ?_⟩
  · rw [← anchors]
    exact congrArg Dg.words v.anchored
  · change dgS (window mem (r.carry.getD 0 0#64)) 0 = _ ∨ _
    unfold publicAt
    rw [v.descriptor.1]
    exact desc
  · let w := publicAt mem r
    let g (i : Nat) := (dgS w (nameWords + i)).words
    have scope : (f.scope P).words = g 4 := congrArg Dg.words (v.scope.trans sc).symm
    let ctx := (binding P (f.scope P) f.terms.venue (r.carry.getD 1 0#64) (dgAt r.carry 14)).words
    have b : ctx = g 33 := by unfold ctx; rw [← sc, ← venue]; exact congrArg Dg.words v.bound.symm
    have c : ctx = g 37 := by unfold ctx; rw [← sc, ← venue]; exact congrArg Dg.words v.context.symm
    have z : PanZk.Pool.SwapClear.none4 = g 28 := congrArg Dg.words v.asset.symm
    have a : 0#64 = w (nameWords + 32) := v.withdrawal.symm
    change _ = (g 0 ++ (f.scope P).words ++ g 8 ++ g 12 ++ g 16 ++ g 20 ++ g 24 ++
      PanZk.Pool.SwapClear.none4 ++ [0#64] ++ ctx) ++ ctx
    rw [scope, z, a]
    exact congrArg₂Append (xs := g 0 ++ g 4 ++ g 8 ++ g 12 ++ g 16 ++ g 20 ++ g 24 ++ g 28 ++ [w (nameWords + 32)]) b c
where
  congrArg₂Append {x y z : List Word} (hx : x = y) (hy : x = z) {xs : List Word} :
      xs ++ y ++ z = xs ++ x ++ x := by rw [← hx, ← hy]

theorem batch_sound (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    ∀ {rs : List SRec} {prev out : Dg}, (∀ r ∈ rs, BookSem spendBook mem sponge r) →
    readBatch mem P f prev rs = some out →
    (∀ r ∈ rs, SameOrder mem P f r) ∧ out = chainFrom H prev (rs.flatMap (fields mem)) ∧
      ChainIn H Q prev (rs.flatMap (fields mem))
  | [], _, _, _, h => ⟨by simp, (Option.some.inj h).symm, trivial⟩
  | r :: rs, prev, out, runs, h => by
    rw [readBatch] at h
    split at h
    · rename_i ok
      obtain ⟨row, linked, asked⟩ := one hs hp (runs r List.mem_cons_self) ok
      obtain ⟨rows, digest, queried⟩ := batch_sound hs hp (fun y hy => runs y (List.mem_cons_of_mem _ hy)) h
      rw [List.flatMap_cons, chainFrom_append, ChainIn.append, ← linked]
      exact ⟨List.forall_mem_cons.mpr ⟨row, rows⟩, digest, asked, queried⟩
    · cases h

#assert_std_axioms batch_sound

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
