-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearBatch
import PanZk.Zkvm.SolanaSquaredPool5FlowCollectSound
import PanZk.Pool.GlobalNullifiersLocated

/-!
# Replaying a waiting batch on the account

Read the child outputs in order. Push only change, insert both nullifiers
per order, and append one anchor at the end. The sorted waiting table is
hashed with the owner collection leg's exact encoding. Compute the packed
root by a frontier walk, including the empty case, without traversing the
unused part of the table.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SemBookWP (Heap SpongeRel)

open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Zkvm.SolanaSquared.Pool5FlowCollect (leafSpec clearWords pendingDepth)
open PanZk.Pool
open PanZk.Pool.FlowSelfSettle (Pending)
open PanZk.Pool.GlobalNullifiers
open PanZk.Pool.GlobalNullifiers.Located
open PanZk.Zkvm.SortedGapNft

set_option autoImplicit false

-- Equality of all seven words, including any high bits of the final word.
-- Avoid importing the closed ledger's proof just for the table instance.
local instance : DecidableEq D50 := fun x y =>
  if h : x.words = y.words then .isTrue (by
    cases x
    cases y
    simp only [D50.words, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl)
  else .isFalse fun e => h (congrArg D50.words e)

def pendingDigests (P : Permutation) (ps : Pending) : List D50 :=
  ps.map fun (cm, c) => leafSpec P (dgAt cm 0) (clearWords c.tick c.price c.size c.kBuy c.kSell)

def pendingRoot (P : Permutation) (ps : Pending) : D50 :=
  PackedTable.ran (pair P 27) zeroD50 pendingDepth 0
    (List.replicate pendingDepth zeroD50) (pendingDigests P ps)

theorem pendingRoot_eq {ps : Pending} (P : Permutation) (cap : ps.length < 2^pendingDepth) :
    pendingRoot P ps = PackedTable.commit (pair P 27) zeroD50 pendingDepth (pendingDigests P ps) := by
  have initial (d : Nat) (g : Nat → D50) :
      PackedTable.spine (pair P 27) zeroD50 d (List.replicate d zeroD50) 0 g =
        PackedTable.root (pair P 27) d g := by
    induction d generalizing g with
    | zero => rfl
    | succ d ih =>
      rw [PackedTable.spine, List.replicate_succ, List.tail_cons, show 0 / 2 = 0 from rfl, ih, PackedTable.root]
      exact PackedTable.root_congr fun i _ => by simp [PackedTable.aboveFrom, PackedTable.left, PackedTable.above]
  rw [pendingRoot, PackedTable.ran_spine (by simp) (by simpa [pendingDigests] using cap), initial]
  exact PackedTable.root_congr fun i _ => by simp [PackedTable.from_, PackedTable.leaves]

/-- Check a concrete gap edit against the running root and count. The
appended leaf's path starts from the result of the cut. -/
def insertAll (P : Permutation) : VState D50 → List (Edit D50) → Option (VState D50)
  | st, [] => some st
  | st, e :: es =>
    let t := readyV (gapLeaf P) (pair P 27) st
    if (st.next = 2^st.depth → st.depth < maxDepth) ∧
        e.slot < t.next ∧ t.next < 2^t.depth ∧ e.gap.hi ≤ MAX_400 ∧
        (e.gap.lo < e.nf ∧ e.nf < e.gap.hi) ∧ e.cut.length = t.depth ∧ e.app.length = t.depth ∧
        merkleEvalPath (pair P 27) t.depth e.slot (gapLeaf P e.gap) e.cut = t.root ∧
        merkleEvalPath (pair P 27) t.depth t.next (gapLeaf P GapLeaf.empty) e.app =
          merkleEvalPath (pair P 27) t.depth e.slot (gapLeaf P e.low) e.cut then
      insertAll P ⟨t.depth, merkleEvalPath (pair P 27) t.depth t.next (gapLeaf P e.high) e.app, st.next + 1⟩ es
    else none

theorem insertAll_sound (P : Permutation) :
    ∀ {st : VState D50} {es : List (Edit D50)} {u}, insertAll P st es = some u →
      Accepted (gapLeaf P) (pair P 27) MAX_400 maxDepth st es u
  | _, [], _, h => (Option.some.inj h).symm
  | st, e :: es, u, h => by
    rw [insertAll] at h
    dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨grow, live, room, upper, strict, cut, app, head, middle⟩ := ok
      exact ⟨grow, _, ⟨live, room, upper, strict, cut, app, head, middle, rfl⟩, insertAll_sound P h⟩
    · cases h

def nfKeys (mem : Heap) (P : Permutation) (rs : List SRec) : List Nat :=
  rs.flatMap fun r => [8,12].map fun j => d50Val (keySpec P (dgS (publicAt mem r) (nameWords + j)))

def changeFrontier (mem : Heap) (P : Permutation) (f : Frame) (front : Word) (rs : List SRec) :=
  rs.foldl (fun pos r => frontierPushSpec P pos.1 pos.2 (dgS (publicAt mem r) (nameWords + 20)))
    (f.next, (frontierSpec P mem front f.next).1)

structure Before where
  front : Word
  afterFront : Word
  nfs : VState D50
  reserve : Word × Word
  pending : Pending

def view (mem : Heap) (P : Permutation) (front next base n : Word) (t : VState D50)
    (reserve : Word × Word) (ps : Pending) : Dg :=
  viewSpec P mem (frontierSpec P mem front next).2 (BitVec.ofNat 64 t.depth) t.root (BitVec.ofNat 64 t.next)
    base n reserve.1 reserve.2 (if ps.isEmpty then 0 else 1) (pendingRoot P ps)

def beforeView (mem : Heap) (P : Permutation) (f : Frame) (b : Before) :=
  view mem P b.front f.next f.anchors f.count b.nfs b.reserve b.pending

def afterView (mem : Heap) (P : Permutation) (f : Frame) (b : Before) (rs : List SRec)
    (u : VState D50) (r : Result) :=
  view mem P b.afterFront (changeFrontier mem P f b.front rs).1
    (if f.count = 256 then f.anchors + 2 else f.anchors)
    (if f.count = 256 then f.count else f.count + 1) u
    (BitVec.ofNat 64 r.movement.reserve.1, BitVec.ofNat 64 r.movement.reserve.2) r.pending

/-- Recompute the state from the public records. The caller pins pre-state,
terms and the opening. The resulting delta is entirely computed. -/
def replayState (H : Comp) (P : Permutation) (mem : Heap) (f : Frame) (b : Before)
    (args pre : Dg) (rs : List SRec) (edits : List (Edit D50)) (l : FlowOrderAdmission.Ladder)
    (s : FlowCurve.FlowStepSchedule) (idx : Nat) (paid : Option Nat) :
    Option (Dg × Dg × Result) :=
  if f.terms.commit H = args ∧ f.terms.asset ≠ 0 ∧ f.terms.selfDesc ≠ Dg.zero ∧
      f.next.toNat + rs.length ≤ pool5Cap ∧
      (f.terms.wideDesc = Dg.zero → f.next.toNat + rs.length < 4^initialDepth) ∧
      b.nfs.depth ≤ maxDepth ∧ b.nfs.next ≤ 2^b.nfs.depth ∧
      b.pending.length < 2^pendingDepth ∧ zeroD50 ∉ pendingDigests P b.pending ∧
      beforeView mem P f b = pre ∧ edits.map Edit.nf = nfKeys mem P rs then
    (readBatch mem P f Dg.zero rs).bind fun digest =>
      (insertAll P b.nfs edits).bind fun u =>
        (settle l s (rs.map (readSpend mem)) b.pending (b.reserve.1.toNat, b.reserve.2.toNat) idx paid).bind fun r =>
          let pos := changeFrontier mem P f b.front rs
          if zeroD50 ∉ pendingDigests P r.pending ∧
              pos.2 = (frontierSpec P mem b.afterFront pos.1).1 ∧
              frontierRootSpec P pos.1 pos.2 = recAt mem (f.anchors + (f.count <<< 1)) then
            some (digest, afterView mem P f b rs u r, r)
          else none
  else none

variable {H : Comp} {P : Permutation} {Q : Book.Asked} {mem : Heap} {sponge : SpongeRel}
  {f : Frame} {b : Before} {args pre digest post : Dg} {rs : List SRec} {edits : List (Edit D50)}
  {l : FlowOrderAdmission.Ladder} {s : FlowCurve.FlowStepSchedule} {idx : Nat} {paid : Option Nat} {r : Result}

/-- Derive the edit relation and both views from the concrete checker.
The same accepted records determine the order digest, public statements,
change commitments, nullifiers and pending table. -/
theorem replayState_sound (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (runs : ∀ rec ∈ rs, BookSem spendBook mem sponge rec)
    (ok : replayState H P mem f b args pre rs edits l s idx paid = some (digest, post, r)) :
    f.terms.commit H = args ∧ beforeView mem P f b = pre ∧
    digest = Book.chain H (rs.flatMap (fields mem)) ∧ ChainIn H Q Dg.zero (rs.flatMap (fields mem)) ∧
    (∀ rec ∈ rs, SameOrder mem P f rec) ∧
    settle l s (rs.map (readSpend mem)) b.pending (b.reserve.1.toNat, b.reserve.2.toNat) idx paid = some r ∧
    edits.map Edit.nf = nfKeys mem P rs ∧
    zeroD50 ∉ pendingDigests P r.pending ∧
    pendingRoot P r.pending = PackedTable.commit (pair P 27) zeroD50 pendingDepth (pendingDigests P r.pending) ∧
    (changeFrontier mem P f b.front rs).2 =
      (frontierSpec P mem b.afterFront (changeFrontier mem P f b.front rs).1).1 ∧
    frontierRootSpec P (changeFrontier mem P f b.front rs).1 (changeFrontier mem P f b.front rs).2 =
      recAt mem (f.anchors + (f.count <<< 1)) ∧
    ∃ u, Accepted (gapLeaf P) (pair P 27) MAX_400 maxDepth b.nfs edits u ∧
      afterView mem P f b rs u r = post := by
  unfold replayState at ok
  split at ok
  case isFalse => cases ok
  rename_i good
  obtain ⟨terms, _, _, _, _, _, _, _, _, before, nfs⟩ := good
  obtain ⟨x, hbatch, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u, hedge, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y, hsettle, ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i hw
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (Option.some.inj ok)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  obtain ⟨same, value, qs⟩ := batch_sound hs hp runs hbatch
  exact ⟨terms, before, value, qs, same, hsettle, nfs, hw.1,
    pendingRoot_eq P (checked hsettle).cap, hw.2.1, hw.2.2, u, insertAll_sound P hedge, rfl⟩

/-- A replay or duplicate nullifier identifies an actual conflicting pair
in this tree and these paths. No existential collision over an arbitrary
compression function is used. -/
theorem replayState_fresh (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (runs : ∀ rec ∈ rs, BookSem spendBook mem sponge rec)
    (ok : replayState H P mem f b args pre rs edits l s idx paid = some (digest, post, r))
    {hist : List Nat} {G : GState} (inv : Inv MAX_400 startDepth maxDepth hist G)
    (before : b.nfs = G.toV (gapLeaf P) (pair P 27)) :
    (Inv MAX_400 startDepth maxDepth (hist ++ nfKeys mem P rs) (after G edits) ∧
      afterView mem P f b rs ((after G edits).toV (gapLeaf P) (pair P 27)) r = post) ∨
      CollisionAmong (gapLeaf P) (pair P 27) (gapsOf G edits) (pairsOf (gapLeaf P) (pair P 27) G edits) := by
  obtain ⟨_, _, _, _, _, _, eq, _, _, _, _, u, acc, root⟩ := replayState_sound hs hp runs ok
  rw [before] at acc
  rcases edits_located edits inv acc with ⟨i, e⟩ | bad
  · exact .inl ⟨eq ▸ i, by rw [e]; exact root⟩
  · exact .inr bad

#assert_std_axioms pendingRoot_eq insertAll_sound replayState_sound replayState_fresh

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
