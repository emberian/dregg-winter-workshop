-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockKeys
import Dsig.Tooth

/-!
# Reading a forest's frame proofs from one block batch

Check the code and the exact public slice of a member, including the extent and
memory shape of a segment. The same public claim may be used more than once.
The checks cover every stage and descend through the whole forest. They say
nothing about whether two frames are linked or about the execution's gas.

The batch supplies `Proved` once (`proved_of_verified` outside the backend's
exceptional event). No frame or subtree needs another extraction hypothesis.
-/

namespace Dreggference.Evm.BlockKeys
open Sym
set_option autoImplicit false

deriving instance DecidableEq for PathCode, SegCode

/-- Reference search for a lane. Use the template to determine the width,
and the member to bound the lane number even when that width is zero. -/
def hasLane (cls : Members) (t : Tmpl) (pub : List (BitVec 64)) : Bool :=
  cls.any fun cl => decide (cl.1.1 = t) &&
    (List.range cl.1.2).any fun r => decide (lanePub (tmplKeyOf t) r cl.2 = pub)

theorem hasLane_iff (cls : Members) (t : Tmpl) (pub : List (BitVec 64)) :
    hasLane cls t pub = true ↔ Lane cls t pub := by
  simp only [hasLane, Lane, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]

def checkFrame (cls : Members) (k : KeyFrame) : Bool :=
  match k.key with
  | .path sh pub => hasLane cls (.inl ⟨k.feats, k.code, sh⟩) pub
  | .segs stages => stages.all fun s =>
      hasLane cls (.inr ⟨k.feats, k.code, s.start, s.ext, s.shape⟩) s.pubIo

theorem checkFrame_iff (cls : Members) (k : KeyFrame) :
    checkFrame cls k = true ↔ FrameIn cls k := by
  unfold checkFrame FrameIn
  cases k.key <;> simp only [hasLane_iff, List.all_eq_true]

mutual
def checkTree (cls : Members) : KeyTree → Bool
  | .node k kids => checkFrame cls k && checkTrees cls kids
def checkTrees (cls : Members) : List KeyTree → Bool
  | [] => true
  | t :: ts => checkTree cls t && checkTrees cls ts
end

mutual
theorem checkTree_iff (cls : Members) : ∀ t, checkTree cls t = true ↔ TreeIn cls t
  | .node k kids => by
    rw [checkTree, Bool.and_eq_true, checkFrame_iff, checkTrees_iff, TreeIn]
theorem checkTrees_iff (cls : Members) : ∀ ts, checkTrees cls ts = true ↔ TreesIn cls ts
  | [] => by simp [checkTrees, TreesIn]
  | t :: ts => by
    rw [checkTrees, Bool.and_eq_true, checkTree_iff, checkTrees_iff, TreesIn]
end

/-- One batch and a positive membership check suffice for every statement
in the forest, including every nested frame. -/
theorem checked_forest_sound {cls : Members} (batch : Proved cls) {ts : List KeyTree}
    (ok : checkTrees cls ts = true) : CallTree.AllSound (KeyTree.toCalls ts) :=
  KeyTree.allSound ts (trees_accepted batch ts ((checkTrees_iff cls ts).mp ok))

/-- Alternative for a receiver with the traces. This route checks both
membership and all the witnesses without the succinct verifier. -/
theorem replay_forest_sound {cls : Members} {w : Replay} {ts : List KeyTree}
    (rows : checkMembers cls w = true) (ok : checkTrees cls ts = true) :
    CallTree.AllSound (KeyTree.toCalls ts) :=
  checked_forest_sound (proved_of_checkMembers rows) ok

/-- Each stage's path witness comes from its own slice of the batch. -/
theorem checked_segments {cls : Members} (batch : Proved cls) {k : KeyFrame}
    (covered : checkFrame cls k = true) {ss : List Seg.Stage} (key : k.key = .segs ss) :
    Seg.Accepted k.feats k.code ss := by
  have accepted := frame_accepted batch ((checkFrame_iff cls k).mp covered)
  rw [KeyFrame.Accepted, key] at accepted
  exact accepted

/-- Forgetting the count would let a zero-width lane be found in an empty member. -/
#tooth no_lane_at_zero_count : ∀ (t : Tmpl) (words : List (BitVec 64)),
    hasLane [((t, 0), words)] t [] = false := by
  intro t words
  simp [hasLane]

#assert_std_axioms hasLane_iff checkFrame_iff checkTree_iff checkTrees_iff checked_forest_sound
  checked_segments replay_forest_sound no_lane_at_zero_count
end Dreggference.Evm.BlockKeys

namespace Dreggference.Evm.Seg
open Sym Dsig.Compiler.SlabCircuit
set_option autoImplicit false

/-! The alternative emitter uses trimmed stacks instead of the block's
path and segment keys. Check the stacks as emitted, then let the existing
stage-map proof recover each original path. -/

abbrev StackTrace := StackMember × (Nat → BitVec 64)

def checkStack (x : StackTrace) : Bool :=
  let c := SegStack.stack (SegStack.trimTemplate x.1.template) x.1.count
  SlabSolve.checkB { c with blocks := [], andRows := c.allAndRows, shoutReads := c.allShoutReads }
    x.1.pubIo x.2

theorem checked_stacks {xs : List StackTrace} (ok : xs.all checkStack = true) :
    ∀ (id : Nat) (m : StackMember), xs[id]?.map Prod.fst = some m →
      ∃ w, (SegStack.stack (SegStack.trimTemplate m.template) m.count).Sat m.pubIo w := by
  intro id m h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := List.all_eq_true.mp ok x (List.mem_of_getElem? hx)
  unfold checkStack at hc
  have sat := SlabSolve.checkB_sat _ _ _ hc
  exact ⟨x.2, sat⟩

theorem replay_mapped {xs : List StackTrace} {feats : List Feature} {code : ByteArray}
    {ss : List Stage} {rows : List (Option (Nat × Nat))}
    (ok : xs.all checkStack = true)
    (mapOk : checkStageMap (fun id => xs[id]?.map Prod.fst) feats code ss rows = true) :
    Accepted feats code ss :=
  mapped_accepted (checked_stacks ok) mapOk

#assert_std_axioms checked_stacks replay_mapped
end Dreggference.Evm.Seg
