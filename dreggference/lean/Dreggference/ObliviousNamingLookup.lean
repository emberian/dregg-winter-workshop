-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.MerkleOpening
import Dreggference.ObliviousNaming

/-!
# A name looked up against the directory's digest

The directory is committed by one digest, `(stateFields H depth scope st forced).digest H`: a hash of the
trees' depth, the scope, the gap tree's root with its number of slots, the record tree's root, the forced queue's digest, the
epoch and the slot. Slot `i` of the record tree holds the entry of the key at which gap leaf `i` starts.

A light client holds only that digest. A mirror sends the fields under it, and either a gap leaf that starts at
the key with the record of its slot (`FoundOk`), or a gap leaf that strictly contains the key (`AbsentOk`).

* `settled_name_lookup`: from an accepted answer the client learns that the fields are the directory's own, and
  that the key is registered with exactly that entry, or is not registered; or two of the blocks hashed, by the
  answer and along the directory's own path to the same slot, are different and have one digest.
* `account_name_lookup`: the same from the state of a ledger account, which hashes the digest with the chain of
  the letters sent to the directory.
* `reachable_name_lookup`: the same with the directory's invariant discharged by how it was reached.
* `name_lookup_complete`: the directory has an accepted answer for every key.

`H` is an arbitrary function of a block. `DirBlock` is the list of what the directory hashes, one constructor for
each kind. In Rust a block is a byte string under a domain byte; `H` stands for the hash after that encoding, and a
collision of `H` is one of TurboSHAKE256 when the encoding is injective, which holds of fixed-width fields with
keys below `2^400` and digests and counters within their widths. That encoding is not modelled here.
-/

namespace Dreggference.ObliviousNaming

open Dreggference.Tactics Dreggference.MerkleOpening
open Dsig (CollisionIn)
open Dsig.Spine.StatelessGapAndClockWheel (GapLeaf inSomeGap_iff_not_spent)

set_option autoImplicit false

/-- What the directory hashes, over digests `D`. -/
inductive DirBlock (D : Type) where
  /-- `GapLeaf::hash` -/
  | gapLeaf (g : GapLeaf)
  /-- the record leaf of a slot without an entry -/
  | noRecord
  /-- `SealedDirectoryEntry::leaf_hash` -/
  | record (slot : Nat) (e : SealedEntry)
  /-- `hash_node`, in both trees -/
  | node (l r : D)
  /-- `nft_state_digest` -/
  | gapState (gapRoot : D) (nextFree : Nat)
  /-- the preimage of `DirectoryRoot::root_digest` -/
  | root (depth scope : Nat) (gapState recordRoot forcedRoot : D) (epoch slot : Nat)
  /-- the state of the ledger account that carries the directory: its root digest, the chain of the letters sent to
  it and their number -/
  | account (root letters : D) (sent : Nat)
  deriving DecidableEq

variable {D : Type} (H : DirBlock D → D)

/-! ## Paths -/

def nodeHash (l r : D) : D := H (.node l r)

/-- `path` leads from the leaf block `b` at slot `i` to `root`. -/
def Opens (depth : Nat) (root : D) (b : DirBlock D) (i : Nat) (path : List D) : Prop :=
  path.length = depth ∧ merkleFold (nodeHash H) (H b) i path = root

/-- The blocks hashed in checking that. -/
def pathBlocks (b : DirBlock D) (i : Nat) (path : List D) : List (DirBlock D) :=
  b :: (merkleFoldNodeInputs (nodeHash H) (H b) i path).map fun p => .node p.1 p.2

/-- The root of the tree over the leaf blocks `f`. -/
def blockRoot (depth : Nat) (f : Nat → DirBlock D) : D := treeRoot (nodeHash H) depth fun i => H (f i)

/-- The path of slot `i` in that tree. -/
def blockPath (depth : Nat) (f : Nat → DirBlock D) (i : Nat) : List D :=
  honestPath (nodeHash H) depth (fun i => H (f i)) i

theorem opens_blockPath {depth : Nat} (f : Nat → DirBlock D) {i : Nat} (hi : i < 2 ^ depth) :
    Opens H depth (blockRoot H depth f) (f i) i (blockPath H depth f i) :=
  ⟨honestPath_length _ _ _ _, merkleFold_honestPath _ _ (fun i => H (f i)) _ hi⟩

/-- A path to the root of a tree starts from the tree's own block, or two of the blocks hashed along it and along
the tree's own path collide. -/
theorem block_of_opens {depth : Nat} {f : Nat → DirBlock D} {i : Nat} (hi : i < 2 ^ depth) {b : DirBlock D}
    {path : List D} (h : Opens H depth (blockRoot H depth f) b i path) :
    b = f i ∨ CollisionIn H (pathBlocks H b i path ++ pathBlocks H (f i) i (blockPath H depth f i)) := by
  rcases opening_of_tree (nodeHash H) (f := fun i => H (f i)) hi h.1 h.2 with e | c
  · exact Dsig.eq_or_collisionIn (List.mem_append_left _ List.mem_cons_self)
      (List.mem_append_right _ List.mem_cons_self) e
  · obtain ⟨x, hx, y, hy, ne, e⟩ := c
    have hm : ∀ p, p ∈ merkleFoldNodeInputs (nodeHash H) (H b) i path ++
        merkleFoldNodeInputs (nodeHash H) (H (f i)) i (blockPath H depth f i) →
        DirBlock.node p.1 p.2 ∈ pathBlocks H b i path ++ pathBlocks H (f i) i (blockPath H depth f i) := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    exact .inr ⟨_, hm x hx, _, hm y hy, fun q => ne (by injection q with a b; exact Prod.ext a b), e⟩

/-! ## The commitment -/

/-- The fields under a directory digest: what `DirectoryRoot` carries beside it. -/
structure RootFields (D : Type) where
  depth      : Nat
  scope      : Nat
  gapRoot    : D
  nextFree   : Nat
  recordRoot : D
  forcedRoot : D
  epoch      : Nat
  slot       : Nat
  deriving DecidableEq

/-- The two blocks hashed from the fields to the digest. -/
def RootFields.blocks (f : RootFields D) : List (DirBlock D) :=
  [.gapState f.gapRoot f.nextFree,
   .root f.depth f.scope (H (.gapState f.gapRoot f.nextFree)) f.recordRoot f.forcedRoot f.epoch f.slot]

/-- `root_digest`. -/
def RootFields.digest (f : RootFields D) : D :=
  H (.root f.depth f.scope (H (.gapState f.gapRoot f.nextFree)) f.recordRoot f.forcedRoot f.epoch f.slot)

/-- One digest has one set of fields, or two of the four blocks collide. -/
theorem RootFields.eq_of_digest {f f' : RootFields D} (h : f.digest H = f'.digest H) :
    f = f' ∨ CollisionIn H (f.blocks H ++ f'.blocks H) := by
  rcases Dsig.eq_or_collisionIn (qs := f.blocks H ++ f'.blocks H) (by simp [blocks]) (by simp [blocks]) h with e | c
  · injection e with e0 e1 e2 e3 e4 e5 e6
    rcases Dsig.eq_or_collisionIn (qs := f.blocks H ++ f'.blocks H) (by simp [blocks]) (by simp [blocks]) e2 with q | c
    · injection q with q1 q2
      obtain ⟨⟩ := f; obtain ⟨⟩ := f'
      simp only at e0 e1 e3 e4 e5 e6 q1 q2
      subst e0 e1 e3 e4 e5 e6 q1 q2
      exact .inl rfl
    · exact .inr c
  · exact .inr c

/-- The gap tree's leaf at slot `i`; `(0, 0)` past the last one. -/
def gapBlock (st : DirectoryState) (i : Nat) : DirBlock D := .gapLeaf (st.gapLeaves.getD i GapLeaf.empty)

/-- The record tree's leaf at slot `i`. Slot 0 is the sentinel's and has no entry. -/
def recordBlock (st : DirectoryState) : Nat → DirBlock D
  | 0 => .noRecord
  | i + 1 => match st.entries[i]? with
    | some e => .record (i + 1) e
    | none => .noRecord

/-- The fields of the directory `st`. `forced` is the digest of its queue: a parameter, because a lookup says
nothing about the queue. -/
def stateFields (depth scope : Nat) (st : DirectoryState) (forced : D) : RootFields D where
  depth := depth
  scope := scope
  gapRoot := blockRoot H depth (gapBlock st)
  nextFree := st.gapLeaves.length
  recordRoot := blockRoot H depth (recordBlock st)
  forcedRoot := forced
  epoch := st.epoch
  slot := st.currentSlot

/-! ## Answers -/

/-- An opening of the gap tree. -/
structure GapOpening (D : Type) where
  slot : Nat
  leaf : GapLeaf
  path : List D

/-- The checks on an answer that `k` is registered with the entry `e` (`verify_and_open_record_row_for_mode` after
a hit in phase 1). -/
structure FoundOk (f : RootFields D) (k : Nat) (g : GapOpening D) (e : SealedEntry) (path : List D) :
    Prop where
  live   : g.slot < f.nextFree
  starts : g.leaf.lo = k
  names  : e.nameKey = k
  gap    : Opens H f.depth f.gapRoot (.gapLeaf g.leaf) g.slot g.path
  record : Opens H f.depth f.recordRoot (.record g.slot e) g.slot path

/-- The checks on an answer that `k` is not registered (`verify_non_existence_proof`). -/
structure AbsentOk (f : RootFields D) (k : Nat) (g : GapOpening D) : Prop where
  live  : g.slot < f.nextFree
  above : g.leaf.lo < k
  below : k < g.leaf.hi
  gap   : Opens H f.depth f.gapRoot (.gapLeaf g.leaf) g.slot g.path

/-- The record blocks hashed by an answer, and by the directory on its own path to that slot. -/
def recordAsked (depth : Nat) (st : DirectoryState) (slot : Nat) (e : SealedEntry) (path : List D) :
    List (DirBlock D) :=
  pathBlocks H (.record slot e) slot path ++
    pathBlocks H (recordBlock st slot) slot (blockPath H depth (recordBlock st) slot)

/-- The gap blocks hashed by an answer, and by the directory on its own path to that slot. -/
def gapAsked (depth : Nat) (st : DirectoryState) (g : GapOpening D) : List (DirBlock D) :=
  pathBlocks H (.gapLeaf g.leaf) g.slot g.path ++
    pathBlocks H (gapBlock st g.slot) g.slot (blockPath H depth (gapBlock st) g.slot)

theorem DirectoryInv.slots_length {st : DirectoryState} (h : DirectoryInv st) :
    st.gapLeaves.length = st.entries.length + 1 := by
  simpa using congrArg List.length h.hSlots

/-- The entry at a place of the list is the one found under its key. -/
theorem DirectoryInv.findEntry?_eq {st : DirectoryState} (h : DirectoryInv st) {e : SealedEntry}
    (he : e ∈ st.entries) : findEntry? st.entries e.nameKey = some e := by
  have hn : (st.entries.map (·.nameKey)).Nodup := h.hKeys ▸ h.hNodup
  revert he hn
  unfold findEntry?
  induction st.entries with
  | nil => intro he; cases he
  | cons x l ih =>
    intro he hn
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have ne : x.nameKey ≠ e.nameKey := fun q => hn.1 (q ▸ List.mem_map.2 ⟨e, he, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih he hn.2

theorem DirectoryInv.findEntry?_none {st : DirectoryState} (h : DirectoryInv st) {k : Nat}
    (hk : k ∉ st.registered) : findEntry? st.entries k = none := by
  unfold findEntry?
  rw [List.find?_eq_none]
  intro e he q
  exact hk ((h.mem_registered k).2 ⟨e, he, by simpa using q⟩)

/-- **An answer opened against the directory's own fields.**
(1) An accepted entry is the directory's entry under the key, or two of the record blocks hashed collide.
(2) After an accepted gap the key is not registered, or two of the gap blocks hashed collide.
(3) Both answers for one key give a collision among those blocks.

`hInv` is `Reachable.inv` for a directory reached by batches and epochs, and `DirectoryInv.register` and
`DirectoryInv.replace` for the other ways Rust writes an entry. `hCap` is the bound that
`SortedGapTree::apply_batch` enforces (`TreeFull`). -/
theorem pir_lookup_gap_verifies_existence_and_nonexistence {depth scope : Nat} {st : DirectoryState} {forced : D}
    (hInv : DirectoryInv st) (hCap : st.gapLeaves.length ≤ 2 ^ depth) (k : Nat) :
    (∀ g e path, FoundOk H (stateFields H depth scope st forced) k g e path →
      (k ∈ st.registered ∧ findEntry? st.entries k = some e) ∨
        CollisionIn H (recordAsked H depth st g.slot e path)) ∧
    (∀ g, AbsentOk H (stateFields H depth scope st forced) k g →
      (k ∉ st.registered ∧ findEntry? st.entries k = none) ∨ CollisionIn H (gapAsked H depth st g)) ∧
    (∀ g e path g', FoundOk H (stateFields H depth scope st forced) k g e path →
      AbsentOk H (stateFields H depth scope st forced) k g' →
      CollisionIn H (recordAsked H depth st g.slot e path ++ gapAsked H depth st g')) := by
  have found : ∀ g e path, FoundOk H (stateFields H depth scope st forced) k g e path →
      (k ∈ st.registered ∧ findEntry? st.entries k = some e) ∨
        CollisionIn H (recordAsked H depth st g.slot e path) := by
    intro g e path ok
    have hs : g.slot < st.gapLeaves.length := ok.live
    rcases block_of_opens H (Nat.lt_of_lt_of_le hs hCap) ok.record with q | c
    · left
      have he : e ∈ st.entries := by
        cases hg : g.slot with
        | zero => rw [hg] at q; nomatch q
        | succ i =>
          rw [hg, recordBlock] at q
          split at q
          · rename_i e0 h0
            injection q with _ q
            exact q ▸ List.mem_of_getElem? h0
          · nomatch q
      have hn := ok.names
      subst hn
      exact ⟨(hInv.mem_registered _).2 ⟨e, he, rfl⟩, hInv.findEntry?_eq he⟩
    · exact .inr c
  have absent : ∀ g, AbsentOk H (stateFields H depth scope st forced) k g →
      (k ∉ st.registered ∧ findEntry? st.entries k = none) ∨ CollisionIn H (gapAsked H depth st g) := by
    intro g ok
    have hs : g.slot < st.gapLeaves.length := ok.live
    rcases block_of_opens H (Nat.lt_of_lt_of_le hs hCap) ok.gap with q | c
    · left
      injection q with q
      have hm : g.leaf ∈ st.gapLeaves := by
        rw [q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; exact List.getElem_mem hs
      have hB := hInv.hPart.validBounds _ hm
      have ha := ok.above
      have hb := ok.below
      have hn : k ∉ st.registered :=
        (inSomeGap_iff_not_spent hInv.hPart (by omega) (by omega)).1 ⟨_, hm, ha, hb⟩
      exact ⟨hn, hInv.findEntry?_none hn⟩
    · exact .inr c
  refine ⟨found, absent, fun g e path g' h h' => ?_⟩
  rcases found g e path h with ⟨a, _⟩ | c
  · rcases absent g' h' with ⟨b, _⟩ | c
    · exact absurd a b
    · exact c.append_right _
  · exact c.append_left _

/-- **A name looked up against a settled digest.** The client holds `dig`. It accepts fields `f` that hash to `dig`
and an answer for `k` under them. Then the fields are those of the directory that `dig` commits, so its epoch and
slot are known too, and `k` is registered there with exactly the entry shown, or is not registered; or two of the
blocks hashed collide: the fields' and the directory's own (`RootFields.blocks`), or those of the opening and of the
directory's own path to the same slot.

* `hInv`, `hCap`: as for `pir_lookup_gap_verifies_existence_and_nonexistence`.
* `hdig`: `dig` is the digest of `st`. The ledger discharges it: `dig` is in the state of a settled account, and the
  program that changes that account is to show that the digest it leaves is that of the directory after the batch.
* `hf` and the premise of each part are the client's own checks. -/
theorem settled_name_lookup {depth scope : Nat} {st : DirectoryState} {forced dig : D}
    (hInv : DirectoryInv st) (hCap : st.gapLeaves.length ≤ 2 ^ depth)
    (hdig : dig = (stateFields H depth scope st forced).digest H)
    {f : RootFields D} (hf : f.digest H = dig) (k : Nat) :
    (∀ g e path, FoundOk H f k g e path →
      (f = stateFields H depth scope st forced ∧ k ∈ st.registered ∧ findEntry? st.entries k = some e) ∨
        CollisionIn H (f.blocks H ++ (stateFields H depth scope st forced).blocks H ++
          recordAsked H depth st g.slot e path)) ∧
    (∀ g, AbsentOk H f k g →
      (f = stateFields H depth scope st forced ∧ k ∉ st.registered ∧ findEntry? st.entries k = none) ∨
        CollisionIn H (f.blocks H ++ (stateFields H depth scope st forced).blocks H ++ gapAsked H depth st g)) := by
  rcases RootFields.eq_of_digest H (hf.trans hdig) with rfl | c
  · obtain ⟨found, absent, _⟩ :=
      pir_lookup_gap_verifies_existence_and_nonexistence H (scope := scope) (forced := forced) hInv hCap k
    exact ⟨fun g e path h => (found g e path h).imp (fun r => ⟨rfl, r⟩) (·.append_right _),
      fun g h => (absent g h).imp (fun r => ⟨rfl, r⟩) (·.append_right _)⟩
  · exact ⟨fun _ _ _ _ => .inr (c.append_left _), fun _ _ => .inr (c.append_left _)⟩

/-- `settled_name_lookup` from the state of the account that carries the directory. The client holds `acct`; it is
shown a root digest, the chain of the letters and their number that hash to `acct`, and learns those too. The two
account blocks join the blocks among which a collision can be. `hacct` is discharged as `hdig` is there. -/
theorem account_name_lookup {depth scope : Nat} {st : DirectoryState} {forced letters acct : D} {sent : Nat}
    (hInv : DirectoryInv st) (hCap : st.gapLeaves.length ≤ 2 ^ depth)
    (hacct : acct = H (.account ((stateFields H depth scope st forced).digest H) letters sent))
    {f : RootFields D} {letters' : D} {sent' : Nat} (hf : H (.account (f.digest H) letters' sent') = acct) (k : Nat) :
    let asked := DirBlock.account (f.digest H) letters' sent' ::
      .account ((stateFields H depth scope st forced).digest H) letters sent ::
      (f.blocks H ++ (stateFields H depth scope st forced).blocks H)
    (∀ g e path, FoundOk H f k g e path →
      (f = stateFields H depth scope st forced ∧ letters' = letters ∧ sent' = sent ∧
          k ∈ st.registered ∧ findEntry? st.entries k = some e) ∨
        CollisionIn H (asked ++ recordAsked H depth st g.slot e path)) ∧
    (∀ g, AbsentOk H f k g →
      (f = stateFields H depth scope st forced ∧ letters' = letters ∧ sent' = sent ∧
          k ∉ st.registered ∧ findEntry? st.entries k = none) ∨
        CollisionIn H (asked ++ gapAsked H depth st g)) := by
  intro asked
  rcases Dsig.eq_or_collisionIn (qs := asked) (by simp [asked]) (by simp [asked]) (hf.trans hacct) with e | c
  · injection e with e1 e2 e3
    obtain ⟨found, absent⟩ := settled_name_lookup H hInv hCap rfl e1 k
    exact ⟨fun g e path h => (found g e path h).imp (fun r => ⟨r.1, e2, e3, r.2⟩) fun c => (c.cons _).cons _,
      fun g h => (absent g h).imp (fun r => ⟨r.1, e2, e3, r.2⟩) fun c => (c.cons _).cons _⟩
  · exact ⟨fun _ _ _ _ => .inr (c.append_left _), fun _ _ => .inr (c.append_left _)⟩

/-- `settled_name_lookup` for a directory that queueing, batches and epochs lead to from genesis: no invariant is
assumed. That the settled account's directory is such a one is what the ledger's steps show. -/
theorem reachable_name_lookup {fw depth scope : Nat} {st : DirectoryState} {forced dig : D}
    (hReach : Reachable fw st) (hCap : st.gapLeaves.length ≤ 2 ^ depth)
    (hdig : dig = (stateFields H depth scope st forced).digest H)
    {f : RootFields D} (hf : f.digest H = dig) (k : Nat) :
    (∀ g e path, FoundOk H f k g e path →
      (f = stateFields H depth scope st forced ∧ k ∈ st.registered ∧ findEntry? st.entries k = some e) ∨
        CollisionIn H (f.blocks H ++ (stateFields H depth scope st forced).blocks H ++
          recordAsked H depth st g.slot e path)) ∧
    (∀ g, AbsentOk H f k g →
      (f = stateFields H depth scope st forced ∧ k ∉ st.registered ∧ findEntry? st.entries k = none) ∨
        CollisionIn H (f.blocks H ++ (stateFields H depth scope st forced).blocks H ++ gapAsked H depth st g)) :=
  settled_name_lookup H hReach.inv hCap hdig hf k

/-- **The directory can answer for every key**: with its own fields and paths, an accepted entry if the key is
registered and an accepted gap if it is not. -/
theorem name_lookup_complete {depth scope : Nat} {st : DirectoryState} {forced : D} (hInv : DirectoryInv st)
    (hCap : st.gapLeaves.length ≤ 2 ^ depth) {k : Nat} (h0 : 0 < k) (hM : k < maxKey400) :
    (k ∈ st.registered → ∃ g e path, FoundOk H (stateFields H depth scope st forced) k g e path) ∧
    (k ∉ st.registered → ∃ g, AbsentOk H (stateFields H depth scope st forced) k g) := by
  have gapAt : ∀ {i : Nat} (hi : i < st.gapLeaves.length),
      Opens H depth (blockRoot H depth (gapBlock st)) (.gapLeaf st.gapLeaves[i]) i (blockPath H depth (gapBlock st) i) := by
    intro i hi
    have h := opens_blockPath H (gapBlock st) (Nat.lt_of_lt_of_le hi hCap)
    rwa [show gapBlock (D := D) st i = .gapLeaf st.gapLeaves[i] by
      rw [gapBlock, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl] at h
  constructor
  · intro hk
    obtain ⟨e, he, rfl⟩ := (hInv.mem_registered k).1 hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hs : i + 1 < st.gapLeaves.length := by rw [hInv.slots_length]; omega
    have hlo : (st.gapLeaves[i + 1]).lo = (st.entries[i]).nameKey := by
      have h := congrArg (·[i + 1]?) hInv.hSlots
      simpa [hs, hi] using h
    have hr := opens_blockPath H (recordBlock st) (Nat.lt_of_lt_of_le hs hCap)
    rw [show recordBlock (D := D) st (i + 1) = .record (i + 1) st.entries[i] by
      rw [recordBlock, List.getElem?_eq_getElem hi]] at hr
    exact ⟨⟨i + 1, st.gapLeaves[i + 1], _⟩, st.entries[i], _, hs, hlo, rfl, gapAt hs, hr⟩
  · intro hk
    obtain ⟨g, hg, hlo, hhi⟩ := (inSomeGap_iff_not_spent hInv.hPart h0 hM).2 hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨⟨i, st.gapLeaves[i], _⟩, hi, hlo, hhi, gapAt hi⟩

#assert_std_axioms block_of_opens RootFields.eq_of_digest pir_lookup_gap_verifies_existence_and_nonexistence
  settled_name_lookup account_name_lookup reachable_name_lookup name_lookup_complete

end Dreggference.ObliviousNaming
