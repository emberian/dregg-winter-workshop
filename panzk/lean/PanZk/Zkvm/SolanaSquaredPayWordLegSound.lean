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
open Pool5Leg (gapLeaf keySpec d50Val)

set_option autoImplicit false

variable {mem : Heap} {dom : UInt8} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Both paths are computed by the actual successful PayWord region,
using the root returned in the heap by that very call. -/
theorem book_edited {r : SRec} (run : BookSem book mem (realSponge 12 dom) r)
    (id : r.region = BitVec.ofNat 64 pathId) (ok : r.status = 0#64) :
    Edited (keccakPerm 12) r.arg1 (r.carry.getD 0 0#64)
      (carried r.carry 1) (carried r.carry 8) (carried r.carry 15) (returned mem r.ret) :=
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
        Edited (keccakPerm 12) (V depth.id) (V idx.id)
          (old.val V) (fresh.val V) (want.val V) (out.val V)) :=
  Pool5Leg.updateM_bwp payword_paths hp hd hi ho hf hw

/-- A path cannot silently discard a high index bit, even when every
sibling and the two proposed leaves are equal. -/
#tooth tooth_high_slot_refused :
    ∀ (r : SRec), r.region = BitVec.ofNat 64 pathId → r.status = 0#64 →
      2 ^ r.arg1.toNat ≤ (r.carry.getD 0 0#64).toNat →
      ¬ BookSem book mem (realSponge 12 dom) r := by
  intro r id ok high run
  obtain ⟨ss,len,_,lt,_,_⟩ := book_edited run id ok
  rw [len] at lt
  exact Nat.not_lt_of_le high lt

section Validator

variable {D : Type} {leaf : GapLeaf → D} {node : D → D → D}

/-- Keep the split witnesses so that an exception concerns only inputs
to this insertion or the honest tree. -/
theorem Inserted.accepted {s u : VState D} {x : Nat} (h : Inserted leaf node s x u) :
    ∃ e : Located.Edit D, e.nf = x ∧
      Located.Accepted leaf node MAX_400 maxDepth s [e] u := by
  obtain ⟨t,slot,gap,cut,app,ready,split,hd,hn⟩ := h
  have hr : (s.next = 2 ^ s.depth → s.depth < maxDepth) ∧
      Located.readyV leaf node s = t ∧ s.next = t.next := by
    rcases ready with ⟨lt,rfl⟩ | ⟨eq,lt,rfl⟩
    · exact ⟨fun e => absurd e (Nat.ne_of_lt lt), ite_eq_right (Nat.ne_of_lt lt), rfl⟩
    · exact ⟨fun _ => lt, ite_eq_left eq, rfl⟩
  refine ⟨⟨x,slot,gap,cut,app⟩,rfl,hr.1,u.root,?_,?_⟩
  · rw [hr.2.1]
    exact ⟨split.live,split.room,split.upper,split.strict,split.headLen,split.tailLen,
      split.head,split.middle,split.result⟩
  · rw [Located.Accepted,hr.2.1,hr.2.2,← hd,← hn]

theorem single_located {hist : List Nat} {G : GState} {post : VState D} {x : Nat}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (h : Inserted leaf node (G.toV leaf node) x post) :
    ∃ e : Located.Edit D, e.nf = x ∧
      Located.Accepted leaf node MAX_400 maxDepth (G.toV leaf node) [e] post ∧
      ((Inv MAX_400 startDepth maxDepth (hist ++ [x]) (Located.after G [e]) ∧
        (Located.after G [e]).toV leaf node = post) ∨
        Located.CollisionAmong leaf node (Located.gapsOf G [e]) (Located.pairsOf leaf node G [e])) := by
  obtain ⟨e,hx,ok⟩ := h.accepted
  exact ⟨e,hx,ok,by simpa only [List.map_cons,List.map_nil,hx] using Located.edits_located [e] inv ok⟩

/-- For a duplicate, name the two accepted edits and restrict the
collision to the gaps or nodes used by that sequence. -/
theorem duplicate_located {hist : List Nat} {G : GState} {mid post : VState D} {x : Nat}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (first : Inserted leaf node (G.toV leaf node) x mid)
    (second : Inserted leaf node mid x post) :
    ∃ a b : Located.Edit D, a.nf = x ∧ b.nf = x ∧
      Located.Accepted leaf node MAX_400 maxDepth (G.toV leaf node) [a,b] post ∧
      Located.CollisionAmong leaf node (Located.gapsOf G [a,b]) (Located.pairsOf leaf node G [a,b]) := by
  obtain ⟨a,ha,h₁⟩ := first.accepted
  obtain ⟨b,hb,h₂⟩ := second.accepted
  have h := h₁.append h₂
  exact ⟨a,b,ha,hb,h,Located.spent_twice_located inv h (by simp [ha,hb,List.nodup_append])⟩

end Validator

#assert_std_axioms book_edited tooth_high_slot_refused payword_paths updateM_bwp Inserted.accepted single_located duplicate_located

private theorem from_pool {s u : VState D50} {x : Nat}
    (h : Pool5Leg.Inserted (gapLeaf (keccakPerm 12)) (pair (keccakPerm 12) 27) s x u) :
    Inserted (gapLeaf (keccakPerm 12)) (pair (keccakPerm 12) 27) s x u := by
  obtain ⟨t,slot,gap,cut,app,ready,split,hd,hn⟩ := h
  exact ⟨t,slot,gap,cut,app,ready,⟨split.live,split.room,split.upper,split.strict,
    split.headLen,split.tailLen,split.head,split.middle,split.result⟩,hd,hn⟩

/-- The input tree grows only at capacity. Both rewrites use PayWord
calls, with the new root of the first as the old root of the second. -/
theorem insertM_bwp {t : Tree} {nf : DW} (base : Nat) (ht : t.pool.Lt n) (hnf : nf.Lt n) :
    SemBWP mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) V g true n es
      (insertM t nf base) (fun u m _ => n ≤ m ∧ u.pool.Lt m ∧
        Inserted (gapLeaf (keccakPerm 12)) (pair (keccakPerm 12) 27)
          (t.pool.toV V) (d50Val (keySpec (keccakPerm 12) (nf.v V))) (u.pool.toV V)) := by
  have h := Pool5Leg.insertM_bwp (V := V) (g := g) (es := es) (mem := mem)
    (isPerm_real 12 dom) Pool5Leg.emptyTable_valid (payword_paths (dom := dom)) base ht hnf
  rw [← insert_shared] at h
  constructor
  intro len guard on agree ok log
  obtain ⟨le,hu,ins⟩ := h.hold len guard on agree ok log
  exact ⟨le,hu,from_pool ins⟩

/-- Apply this to the unguarded first insertion at proofAt, or to the
second insertion at proofAt + 330 when the open-tab guard is active. -/
theorem inserted_of_run {t : Tree} {nf : DW} (base : Nat) (ht : t.pool.Lt n) (hnf : nf.Lt n)
    (len : es.vals.length = n) (guard : g.id < n) (on : (V g.id).getLsbD 0 = true)
    (agree : Agree V (evalSOps (runSem (insertM t nf base) g n).2.2 es))
    (ok : (evalSOps (runSem (insertM t nf base) g n).2.2 es).status = 0#64)
    (log : ∀ q ∈ (evalSOps (runSem (insertM t nf base) g n).2.2 es).log,
      EnvLogOk mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) q) :
    Inserted (gapLeaf (keccakPerm 12)) (pair (keccakPerm 12) 27)
      (t.pool.toV V) (d50Val (keySpec (keccakPerm 12) (nf.v V)))
      ((runSem (insertM t nf base) g n).1.pool.toV V) :=
  ((insertM_bwp base ht hnf).hold len guard on agree ok log).2.2

theorem insertM_step {t : Tree} {nf : DW} (base : Nat) (ht : t.pool.Lt n) (hnf : nf.Lt n) :
    SemBWP mem (realSponge 12 dom) (BookSem book mem (realSponge 12 dom)) V g true n es
      (insertM t nf base) (fun u _ _ => ∃ w : InsertWitness D50,
        w.nf = d50Val (keySpec (keccakPerm 12) (nf.v V)) ∧
        stepInsertOne (gapLeaf (keccakPerm 12)) (pair (keccakPerm 12) 27) MAX_400 maxDepth
          (t.pool.toV V) w = some (u.pool.toV V)) :=
  ⟨fun len guard on agree ok log =>
    (inserted_of_run base ht hnf len guard on agree ok log).step⟩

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
        ∃ e : Located.Edit D50, e.nf = x ∧
          Located.Accepted leaf node MAX_400 maxDepth (G.toV leaf node) [e] (u.pool.toV V) ∧
          ((Inv MAX_400 startDepth maxDepth (hist ++ [x]) (Located.after G [e]) ∧
            (Located.after G [e]).toV leaf node = u.pool.toV V) ∨
            Located.CollisionAmong leaf node (Located.gapsOf G [e]) (Located.pairsOf leaf node G [e]))) := by
  refine (insertM_bwp proofAt ht hnf).weaken ?_
  intro u _ _ _ ⟨_,_,inserted⟩
  rw [pre] at inserted
  exact single_located inv inserted

#assert_std_axioms insert_shared settle_insert insertM_bwp inserted_of_run insertM_step

end PanZk.Zkvm.SolanaSquared.PayWordLeg
