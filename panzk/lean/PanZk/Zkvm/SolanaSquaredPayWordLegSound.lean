-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPayWordLeg
import PanZk.Zkvm.SolanaSquaredPool5LegTable
import PanZk.Pool.GlobalNullifiersLocated

/-! PayWord's global nullifier insertion. Only the path calls are
dispatched to the PayWord book. The verified update code and empty
roots are shared with the Pool5 leg. -/
namespace PanZk.Zkvm.SolanaSquared.PayWordLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SortedGapNft
open PanZk.Pool.GlobalNullifiers
open Pool5Leg (gapLeaf keySpec d50Val returned Edited ShownAt shownEdit)

set_option autoImplicit false

variable {mem : Heap} {dom : UInt8} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Both paths are computed by the actual successful PayWord region,
using the root returned in the heap by that very call. -/
theorem book_edited {r : SRec} (run : BookSem book mem (realSponge 12 dom) r)
    (id : r.region = BitVec.ofNat 64 pathId) (ok : r.status = 0#64) :
    Edited (keccakPerm 12) mem r.arg0 r.arg1 (r.carry.getD 0 0#64)
      (Pool5Leg.carried r.carry 1) (Pool5Leg.carried r.carry 8) (Pool5Leg.carried r.carry 15) (returned mem r.ret) :=
  book_path (isPerm_real 12 dom) run id ok

private theorem payword_paths :
    Pool5Leg.PathCallsChecked (keccakPerm 12) mem (BookSem book mem (realSponge 12 dom)) :=
  fun _ run id ok => book_edited run id ok

/-- The result read by the caller is the second evaluation of the
same canonical path that checked the original leaf. -/
theorem updateM_bwp {p depth idx : Wire} {old fresh want : Node}
    (hp : p.id < n) (hd : depth.id < n) (hi : idx.id < n)
    (ho : old.Lt n) (hf : fresh.Lt n) (hw : want.Lt n) :
    SemBWP mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) V g true n es
      (updateM p depth idx old fresh want) (fun out m _ => n ≤ m ∧ out.Lt m ∧
        Edited (keccakPerm 12) mem (V p.id) (V depth.id) (V idx.id)
          (old.val V) (fresh.val V) (want.val V) (out.val V)) :=
  Pool5Leg.updateM_bwp payword_paths hp hd hi ho hf hw

/-- A path cannot silently discard a high index bit, even when every
sibling and the two proposed leaves are equal. -/
#tooth tooth_high_slot_refused :
    ∀ (r : SRec), r.region = BitVec.ofNat 64 pathId → r.status = 0#64 →
      2 ^ r.arg1.toNat ≤ (r.carry.getD 0 0#64).toNat →
      ¬ BookSem book mem (realSponge 12 dom) r := by
  intro r id ok high run
  obtain ⟨ss,_,len,_,lt,_,_⟩ := book_edited run id ok
  rw [len] at lt
  exact Nat.not_lt_of_le high lt

section Validator

variable {P : Permutation}

/-- An insertion that the heap shows extends the honest history by its key, or two of the inputs hashed for the honest tree
and for the shown paths collide. -/
theorem single_located {base : Nat} {hist : List Nat} {G : GState} {post : VState D50} {x : Nat}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (h : ShownAt P mem base (G.toV (gapLeaf P) (pair P 27)) x post) :
    let es := [shownEdit mem base (Located.ready G).depth x]
    (Inv MAX_400 startDepth maxDepth (hist ++ [x]) (Located.after G es) ∧
        (Located.after G es).toV (gapLeaf P) (pair P 27) = post) ∨
      Located.CollisionAmong (gapLeaf P) (pair P 27) (Located.gapsOf G es) (Located.pairsOf (gapLeaf P) (pair P 27) G es) := by
  unfold ShownAt at h
  rw [← Located.ready_toV] at h
  exact Located.edits_located _ inv h

/-- One nullifier inserted twice, on whichever paths of the account: the collision is among the inputs of the two insertions
shown. -/
theorem duplicate_located {base base' : Nat} {hist : List Nat} {G : GState} {mid post : VState D50} {x : Nat}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (first : ShownAt P mem base (G.toV (gapLeaf P) (pair P 27)) x mid)
    (second : ShownAt P mem base' mid x post) :
    ∃ d d', let es := [shownEdit mem base d x, shownEdit mem base' d' x]
      Located.CollisionAmong (gapLeaf P) (pair P 27) (Located.gapsOf G es) (Located.pairsOf (gapLeaf P) (pair P 27) G es) :=
  ⟨_, _, Located.spent_twice_located inv (Located.Accepted.append first second)
    (by simp [shownEdit, List.nodup_append])⟩

end Validator

/-- The input tree grows only at capacity. Both rewrites use PayWord
calls, with the new root of the first as the old root of the second. -/
theorem insertM_bwp {t : Tree} {nf : DW} (base : Nat) (ht : t.pool.Lt n) (hnf : nf.Lt n) :
    SemBWP mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) V g true n es
      (insertM t nf base) (fun u m _ => n ≤ m ∧ u.pool.Lt m ∧
        ShownAt (keccakPerm 12) mem base
          (t.pool.toV V) (d50Val (keySpec (keccakPerm 12) (nf.v V))) (u.pool.toV V)) := by
  have h := Pool5Leg.insertM_bwp (V := V) (g := g) (es := es) (mem := mem)
    (isPerm_real 12 dom) Pool5Leg.emptyTable_valid (payword_paths (dom := dom)) base ht hnf
  rw [← insert_shared] at h
  constructor
  intro len guard on agree ok log
  exact h.hold len guard on agree ok log

/-- Apply this to the unguarded first insertion at proofAt, or to the
second insertion at proofAt + 330 when the open-tab guard is active. -/
theorem inserted_of_run {t : Tree} {nf : DW} (base : Nat) (ht : t.pool.Lt n) (hnf : nf.Lt n)
    (len : es.vals.length = n) (guard : g.id < n) (on : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem (insertM t nf base) g n).2.2 es))
    (ok : (evalSOps (runSem (insertM t nf base) g n).2.2 es).status = 0#64)
    (log : ∀ q ∈ (evalSOps (runSem (insertM t nf base) g n).2.2 es).log,
      EnvLogOk mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) q) :
    ShownAt (keccakPerm 12) mem base
      (t.pool.toV V) (d50Val (keySpec (keccakPerm 12) (nf.v V)))
      ((runSem (insertM t nf base) g n).1.pool.toV V) :=
  ((insertM_bwp base ht hnf).hold len guard on agree ok log).2.2

/-- The first insertion of entryProg extends the honest history by the
derived key or locates a collision within this tree and the shown edit. -/
theorem settle_insert {t : Tree} {nf : DW} {hist : List Nat} {G : GState}
    (ht : t.pool.Lt n) (hnf : nf.Lt n) (inv : Inv MAX_400 startDepth maxDepth hist G)
    (pre : t.pool.toV V = G.toV (gapLeaf (keccakPerm 12)) (pair (keccakPerm 12) 27)) :
    SemBWP mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) V g true n es
      (insertM t nf proofAt) (fun u _ _ =>
        let leaf := gapLeaf (keccakPerm 12)
        let node := pair (keccakPerm 12) 27
        let x := d50Val (keySpec (keccakPerm 12) (nf.v V))
        let es := [shownEdit mem proofAt (Located.ready G).depth x]
        (Inv MAX_400 startDepth maxDepth (hist ++ [x]) (Located.after G es) ∧
            (Located.after G es).toV leaf node = u.pool.toV V) ∨
          Located.CollisionAmong leaf node (Located.gapsOf G es) (Located.pairsOf leaf node G es)) := by
  refine (insertM_bwp proofAt ht hnf).weaken ?_
  intro u _ _ _ ⟨_,_,inserted⟩
  rw [pre] at inserted
  exact single_located inv inserted

#assert_std_axioms book_edited tooth_high_slot_refused payword_paths updateM_bwp single_located duplicate_located
  insert_shared settle_insert insertM_bwp inserted_of_run

end PanZk.Zkvm.SolanaSquared.PayWordLeg
