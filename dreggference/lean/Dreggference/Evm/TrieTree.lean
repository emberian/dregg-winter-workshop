-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.TrieCircuit
import Dreggference.Evm.BlockTrie

/-!
# Many keys under one root: a tree-shaped opening, every node hashed once

`TrieCircuit.chainW` hashes one opened path, from a bottom node up to the root. A block touches
many keys under one root, and their paths share their upper nodes: opened path by path, the
root is hashed once per key, every node below it once per key under it. A `Tree` is the opened
part of a trie for a set of keys: extensions, branches with any set of opened children, and
bottom nodes (the touched leaves, numbered) whose digests the caller's leaf pieces compute. Its
other children are stubs, their digests witness words at a branch's own offset (`stubWs sb id
j`), or empty.

* `Tree.build w sb lf`: the node a tree spells over the bottom nodes `lf`, its stubs read from
  the witness.
* `Tree.digW sb bots`: the circuit, from the bottom nodes' digest words `bots`: each node of the
  tree is one Keccak-256 over its encoding, whose child references are the opened children's
  digest words, the stubs' words, or `0x80`. `digW_sound`: its output is the digest of
  `Tree.build`, the node at every level at least 32 bytes long (`Tree.Ok`).
* The same tree over the leaves before a block and over the leaves after it shares every stub
  word: each node is hashed once before and once after all the block's writes.
* `Tree.get_build`: reading a bottom node's key through the tree reads the bottom node.
  `Tree.setAll_build`: writing each touched leaf's value after (in place: same key, same path)
  on the tree before gives the tree after (`Tree.Uniq`: each bottom node appears once).
* `tree_root`: for every witness, every trie with the root the tree's digest words before name
  reads each touched leaf's value before at its key, and writing every value after gives a trie
  whose root is the digest words after; or Keccak-256 has a collision. This is
  `TrieCircuit.update_root`/`TrieAcct.acctBodyK_sound` for a whole set of keys, the `Opened`
  and `Closed` of `BlockTrie.block_root` for writes that keep the trie's shape.

Inserts and deletions change the shape between before and after: an insert under an empty child
of an opened branch adds a kid (`setKey_get` covers the model; the circuit's after tree then has
one more opened child where the before tree has `0x80`), a leaf split adds a branch, a deletion
that leaves a branch one child folds it into its parent (`BlockTrie.setKey` with `none`). Each is
a second tree shape for after, sharing the before tree's stubs; their model lemmas are
`StateTrie.put_get`/`del_get`.
-/

namespace Dreggference.Evm.TrieTree
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.BlockTrie
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Trees -/

mutual
/-- The opened part of a trie for a set of keys. -/
inductive Tree where
  /-- The bottom node `i` (a touched leaf). -/
  | bot (i : Nat)
  | ext (p : List Nat) (c : Tree)
  /-- A branch numbered `id` (its stubs' words), whose children `ks` marks as stubs where not
  opened, and whose opened children are `kids`. -/
  | br (id : Nat) (ks : List Bool) (kids : Kids)
/-- A branch's opened children: index and subtree. -/
inductive Kids where
  | nil
  | cons (j : Nat) (t : Tree) (rest : Kids)
end

/-- A branch's child `j`: the opened one, or a stub, or empty. -/
def kidAt (w : Nat → BitVec 64) (sb id : Nat) (ks : List Bool) (opened : List (Nat × Node)) (j : Nat) : Node :=
  match opened.lookup j with
  | some n => n
  | none => if ks.getD j false then .stub (rlpBytes (stubDig w sb id j)) else .empty

mutual
/-- The node a tree spells over the bottom nodes `lf`. -/
def Tree.build (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) : Tree → Node
  | .bot i => lf i
  | .ext p c => .ext p (c.build w sb lf)
  | .br id ks kids => .branch ((List.range 16).map (kidAt w sb id ks (kids.build w sb lf)))
def Kids.build (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) : Kids → List (Nat × Node)
  | .nil => []
  | .cons j t rest => (j, t.build w sb lf) :: rest.build w sb lf
end

/-! ## The circuit -/

/-- A branch's child `j` as segments: an opened child's digest words, a stub's, or `0x80`. -/
def kidSegsT (sb id : Nat) (ks : List Bool) (ds : List (Nat × List Nat)) (j : Nat) : List Seg :=
  match ds.lookup j with
  | some ws => hashRef ws
  | none => if ks.getD j false then hashRef (stubWs sb id j) else [.c [0x80]]

def brSegs (sb id : Nat) (ks : List Bool) (ds : List (Nat × List Nat)) : List Seg :=
  listSegs (((List.range 16).flatMap (kidSegsT sb id ks ds)) ++ [.c [0x80]])

def extSegs (p : List Nat) (below : List Nat) : List Seg :=
  listSegs ([.c (rlpBytes (hp p false))] ++ hashRef below)

mutual
/-- The digests of a tree's nodes, each one Keccak-256, from the bottom nodes' digests. -/
def Tree.digW (sb : Nat) (bots : Nat → WVec 4) : Tree → SlabM (WVec 4)
  | .bot i => pure (bots i)
  | .ext p c => do
    let d ← c.digW sb bots
    keccakLayW (segsLen (extSegs p d.indices)) (segLay 0 (extSegs p d.indices))
  | .br id ks kids => do
    let ds ← kids.digW sb bots
    let gs := brSegs sb id ks (ds.map fun e => (e.1, e.2.indices))
    keccakLayW (segsLen gs) (segLay 0 gs)
def Kids.digW (sb : Nat) (bots : Nat → WVec 4) : Kids → SlabM (List (Nat × WVec 4))
  | .nil => pure []
  | .cons j t rest => do
    let d ← t.digW sb bots
    let r ← rest.digW sb bots
    pure ((j, d) :: r)
end

/-! ## Lengths: shape data -/

def z4 : List Nat := [0, 0, 0, 0]

mutual
/-- The indices of a branch's opened children. -/
def Kids.idxs : Kids → List Nat
  | .nil => []
  | .cons j _ rest => j :: rest.idxs
end

mutual
/-- Every node of the tree above the bottom is at least 32 bytes long, so its parent holds its
digest; every opened child index is below 16. -/
def Tree.Ok : Tree → Bool
  | .bot _ => true
  | .ext p c => decide (32 ≤ segsLen (extSegs p z4)) && c.Ok
  | .br _ ks kids => decide (32 ≤ segsLen (brSegs 0 0 ks (kids.idxs.map (·, z4)))) && kids.Ok
def Kids.Ok : Kids → Bool
  | .nil => true
  | .cons j t rest => decide (j < 16) && t.Ok && rest.Ok
end

theorem lookup_map_idx {α β : Type} (f : α → β) : ∀ (ds : List (Nat × α)) (j : Nat),
    (ds.map fun e => (e.1, f e.2)).lookup j = (ds.lookup j).map f
  | [], _ => rfl
  | (k, a) :: ds, j => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : j = k
    · subst h; simp
    · have hb : (j == k) = false := by simp [h]
      simp [hb, lookup_map_idx f ds j]

theorem kidSegsT_len (sb id : Nat) (ks : List Bool) (ds : List (Nat × List Nat)) (j : Nat) :
    segsLen (kidSegsT sb id ks ds j) = segsLen (kidSegsT 0 0 ks (ds.map fun e => (e.1, z4)) j) := by
  unfold kidSegsT
  rw [lookup_map_idx (fun _ => z4)]
  cases ds.lookup j <;> simp only [Option.map_none, Option.map_some]
  · split <;> rfl
  · rfl

theorem brSegs_len (sb id : Nat) (ks : List Bool) (ds : List (Nat × List Nat)) :
    segsLen (brSegs sb id ks ds) = segsLen (brSegs 0 0 ks (ds.map fun e => (e.1, z4))) := by
  have h := segsLen_flatMap_range (kidSegsT sb id ks ds) (kidSegsT 0 0 ks (ds.map fun e => (e.1, z4))) 16
    (kidSegsT_len sb id ks ds)
  simp only [brSegs, listSegs, segsLen, segsLen_append, h]

theorem extSegs_len (p : List Nat) (below : List Nat) : segsLen (extSegs p below) = segsLen (extSegs p z4) := by
  simp [extSegs, listSegs, segsLen, hashRef, Seg.len]

/-! ## Soundness -/

theorem mem_of_lookup {α : Type} : ∀ {ds : List (Nat × α)} {j : Nat} {x : α}, ds.lookup j = some x → (j, x) ∈ ds
  | [], _, _, h => by simp at h
  | (k, a) :: ds, j, x, h => by
    simp only [List.lookup_cons] at h
    by_cases hj : j = k
    · subst hj; simp at h; subst h; exact List.mem_cons_self ..
    · have hb : (j == k) = false := by simp [hj]
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem kidSegsT_ok (w : Nat → BitVec 64) (sb id : Nat) (ks : List Bool) (ds : List (Nat × List Nat))
    (hds : ∀ e ∈ ds, e.2.length = 4) (j pos : Nat) : segsOk w pos (kidSegsT sb id ks ds j) := by
  unfold kidSegsT
  cases hl : ds.lookup j with
  | some ws => exact hashRef_ok w _ (hds _ (mem_of_lookup hl)) pos
  | none =>
    simp only
    split
    · exact hashRef_ok w _ (stubWs_length _ _ _) pos
    · exact ⟨trivial, trivial⟩

theorem brSegs_ok (w : Nat → BitVec 64) (sb id : Nat) (ks : List Bool) (ds : List (Nat × List Nat))
    (hds : ∀ e ∈ ds, e.2.length = 4) : segsOk w 0 (brSegs sb id ks ds) := by
  refine listSegs_ok w _ _ ?_
  rw [segsOk_append]
  exact ⟨flatMap_range_ok w _ (kidSegsT_ok w sb id ks ds hds) 16 _, ⟨trivial, trivial⟩⟩

theorem extSegs_ok (w : Nat → BitVec 64) (p : List Nat) (below : List Nat) (hb : below.length = 4) :
    segsOk w 0 (extSegs p below) := by
  refine listSegs_ok w _ _ ?_
  rw [segsOk_append]
  exact ⟨⟨trivial, trivial⟩, hashRef_ok w _ hb _⟩

/-- A node whose parent holds its digest. -/
def Hashed (w : Nat → BitVec 64) (d : WVec 4) (n : Node) : Prop :=
  Digest w d n ∧ n.inner = true ∧ 32 ≤ n.enc.length

/-- Opened children's digests against their nodes, index by index. -/
def KidsRel (w : Nat → BitVec 64) : List (Nat × WVec 4) → List (Nat × Node) → Prop
  | [], [] => True
  | (j, d) :: ds, (j', n) :: ns => j = j' ∧ Hashed w d n ∧ KidsRel w ds ns
  | _, _ => False

theorem kidsRel_lookup (w : Nat → BitVec 64) : ∀ (ds : List (Nat × WVec 4)) (ns : List (Nat × Node)),
    KidsRel w ds ns → ∀ j, (ds.lookup j = none ∧ ns.lookup j = none) ∨
      ∃ d n, ds.lookup j = some d ∧ ns.lookup j = some n ∧ Hashed w d n
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | (k, d) :: ds, (k', n) :: ns, ⟨hk, hh, hr⟩, j => by
    subst hk
    simp only [List.lookup_cons]
    by_cases h : j = k
    · subst h; exact .inr ⟨d, n, by simp, by simp, hh⟩
    · have hb : (j == k) = false := by simp [h]
      simp only [hb]
      exact kidsRel_lookup w ds ns hr j
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id

theorem kidSegsT_eval (w : Nat → BitVec 64) (sb id : Nat) (ks : List Bool) (ds : List (Nat × WVec 4))
    (ns : List (Nat × Node)) (hr : KidsRel w ds ns) (j : Nat) :
    (kidSegsT sb id ks (ds.map fun e => (e.1, e.2.indices)) j).flatMap (Seg.eval w) =
      childRef (kidAt w sb id ks ns j) (kidAt w sb id ks ns j).enc := by
  unfold kidSegsT kidAt
  rw [lookup_map_idx (fun v : WVec 4 => v.indices)]
  rcases kidsRel_lookup w ds ns hr j with ⟨h1, h2⟩ | ⟨d, n, h1, h2, hh⟩
  · rw [h1, h2]
    simp only [Option.map_none]
    split
    · rw [hashRef_eval w _ (stubWs_length _ _ _)]; rfl
    · simp [Seg.eval, childRef]
  · rw [h1, h2]
    simp only [Option.map_some]
    have hdig : wordBytes w d.indices = kec n.enc := hh.1
    rw [hashRef_eval w _ (WVec.indices_length d), hdig, childRef_hashed hh.2.1 hh.2.2]

theorem kidsRel_idxs (w : Nat → BitVec 64) : ∀ (ds : List (Nat × WVec 4)) (ns : List (Nat × Node)),
    KidsRel w ds ns → ds.map (·.1) = ns.map (·.1)
  | [], [], _ => rfl
  | (k, _) :: ds, (k', _) :: ns, ⟨hk, _, hr⟩ => by simp [hk, kidsRel_idxs w ds ns hr]
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

mutual
theorem Kids.build_idxs (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) :
    ∀ ks : Kids, (ks.build w sb lf).map (·.1) = ks.idxs
  | .nil => rfl
  | .cons j _ rest => by simp [Kids.build, Kids.idxs, Kids.build_idxs w sb lf rest]
end

mutual
/-- **The digests of a tree.** If every bottom node is hashed by its parent and its digest words
are `bots i`, every accepted witness of `t.digW sb bots` gives the digest of `t.build w sb lf`, a
node at least 32 bytes long. -/
theorem Tree.digW_sound (w : Nat → BitVec 64) (sb : Nat) (bots : Nat → WVec 4) (lf : Nat → Node)
    (hb : ∀ i, Hashed w (bots i) (lf i)) :
    ∀ t : Tree, t.Ok = true → SlabSound w (t.digW sb bots) (fun out => Hashed w out (t.build w sb lf))
  | .bot i, _ => SlabSound.pure w _ (hb i)
  | .ext p c, hok => by
    simp only [Tree.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold Tree.digW
    apply (Tree.digW_sound w sb bots lf hb c hok.2).step; intro d hd
    have he : (extSegs p d.indices).flatMap (Seg.eval w) = (Node.ext p (c.build w sb lf)).enc := by
      simp only [extSegs, Node.enc]
      refine listSegs_eval w _ 0 ?_ _ ?_
      · rw [segsOk_append]; exact ⟨⟨trivial, trivial⟩, hashRef_ok w _ (WVec.indices_length d) _⟩
      · have hdig : wordBytes w d.indices = kec (c.build w sb lf).enc := hd.1
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil,
          hashRef_eval w _ (WVec.indices_length d), hdig, List.flatten_cons, List.flatten_nil]
        rw [← childRef_hashed hd.2.1 hd.2.2]
    refine (keccakLayW_digest w _ (extSegs_ok w p _ (WVec.indices_length d)) _ he).weaken fun out hout => ?_
    refine ⟨hout, rfl, ?_⟩
    rw [Tree.build, ← he, eval_length w _ 0 (extSegs_ok w p _ (WVec.indices_length d)), extSegs_len]
    exact hok.1
  | .br id ks kids, hok => by
    simp only [Tree.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold Tree.digW
    apply (Kids.digW_sound w sb bots lf hb kids hok.2).step; intro ds hds
    have hdl : ∀ e ∈ ds.map (fun e => (e.1, e.2.indices)), e.2.length = 4 := fun e he => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; exact WVec.indices_length _
    have he : (brSegs sb id ks (ds.map fun e => (e.1, e.2.indices))).flatMap (Seg.eval w) =
        (Tree.build w sb lf (.br id ks kids)).enc := by
      simp only [brSegs, Tree.build, Node.enc]
      refine listSegs_eval w _ 0 ?_ _ ?_
      · rw [segsOk_append]
        exact ⟨flatMap_range_ok w _ (kidSegsT_ok w sb id ks _ hdl) 16 _, ⟨trivial, trivial⟩⟩
      · rw [List.flatMap_append, encKids_map, List.flatten_append, flatMap_range_assoc, List.map_map,
          flatten_map]
        simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
          List.flatten_nil]
        congr 1
        exact flatMap_range_congr _ _ 16 fun j _ => kidSegsT_eval w sb id ks ds _ hds j
    refine (keccakLayW_digest w _ (brSegs_ok w sb id ks _ hdl) _ he).weaken fun out hout => ?_
    refine ⟨hout, rfl, ?_⟩
    rw [← he, eval_length w _ 0 (brSegs_ok w sb id ks _ hdl), brSegs_len]
    have hi : (ds.map fun e => (e.1, e.2.indices)).map (fun e => (e.1, z4)) = kids.idxs.map (·, z4) := by
      rw [List.map_map, ← Kids.build_idxs w sb lf kids, ← kidsRel_idxs w ds _ hds, List.map_map]; rfl
    rw [hi]; exact hok.1
theorem Kids.digW_sound (w : Nat → BitVec 64) (sb : Nat) (bots : Nat → WVec 4) (lf : Nat → Node)
    (hb : ∀ i, Hashed w (bots i) (lf i)) :
    ∀ ks : Kids, ks.Ok = true → SlabSound w (ks.digW sb bots) (fun ds => KidsRel w ds (ks.build w sb lf))
  | .nil, _ => SlabSound.pure w _ trivial
  | .cons j t rest, hok => by
    simp only [Kids.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold Kids.digW
    apply (Tree.digW_sound w sb bots lf hb t hok.1.2).step; intro d hd
    apply (Kids.digW_sound w sb bots lf hb rest hok.2).step; intro r hr
    exact SlabSound.pure w _ ⟨rfl, hd, hr⟩
end

#assert_std_axioms Tree.digW_sound

/-! ## Reading and writing through a tree -/

mutual
/-- The bottom nodes of a tree. -/
def Tree.bots : Tree → List Nat
  | .bot i => [i]
  | .ext _ c => c.bots
  | .br _ _ kids => kids.bots
def Kids.bots : Kids → List Nat
  | .nil => []
  | .cons _ t rest => t.bots ++ rest.bots
end

mutual
/-- Each bottom node with its nibble path from the tree's top. -/
def Tree.paths : Tree → List (Nat × List Nat)
  | .bot i => [(i, [])]
  | .ext p c => c.paths.map fun e => (e.1, p ++ e.2)
  | .br _ _ kids => kids.paths
def Kids.paths : Kids → List (Nat × List Nat)
  | .nil => []
  | .cons j t rest => t.paths.map (fun e => (e.1, j :: e.2)) ++ rest.paths
end

/-- The opened child at index `k`. -/
def Kids.find : Kids → Nat → Option Tree
  | .nil, _ => none
  | .cons j t rest, k => if k = j then some t else rest.find k

mutual
/-- Every branch's opened children have distinct indices. -/
def Tree.Dist : Tree → Prop
  | .bot _ => True
  | .ext _ c => c.Dist
  | .br _ _ kids => kids.idxs.Nodup ∧ kids.Dist
def Kids.Dist : Kids → Prop
  | .nil => True
  | .cons _ t rest => t.Dist ∧ rest.Dist
end

theorem Kids.lookup_build (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) :
    ∀ (kids : Kids) (k : Nat), (kids.build w sb lf).lookup k = (kids.find k).map (·.build w sb lf)
  | .nil, _ => rfl
  | .cons j t rest, k => by
    simp only [Kids.build, List.lookup_cons, Kids.find]
    by_cases h : k = j
    · subst h; simp
    · have hb : (k == j) = false := by simp [h]
      simp [hb, h, Kids.lookup_build w sb lf rest k]

theorem Kids.find_mem_idx : ∀ (kids : Kids) {k : Nat} {t : Tree}, kids.find k = some t → k ∈ kids.idxs
  | .nil, _, _, h => by cases h
  | .cons j _ rest, k, t, h => by
    simp only [Kids.find] at h
    split at h
    · next e => subst e; simp [Kids.idxs]
    · simp [Kids.idxs, Kids.find_mem_idx rest h]

theorem Kids.find_sub : ∀ (kids : Kids) {k : Nat} {t : Tree}, kids.find k = some t → ∀ x ∈ t.bots, x ∈ kids.bots
  | .nil, _, _, h => by cases h
  | .cons j u rest, k, t, h => by
    simp only [Kids.find] at h
    intro x hx
    split at h
    · cases h; simp [Kids.bots, hx]
    · simp [Kids.bots, Kids.find_sub rest h x hx]

theorem Kids.find_dist : ∀ (kids : Kids), kids.Dist → ∀ {k : Nat} {t : Tree}, kids.find k = some t → t.Dist
  | .nil, _, _, _, h => by cases h
  | .cons j u rest, hd, k, t, h => by
    simp only [Kids.find] at h
    split at h
    · cases h; exact hd.1
    · exact Kids.find_dist rest hd.2 h

/-- Distinct opened children of a branch whose bottom nodes appear once share no bottom node. -/
theorem Kids.find_disjoint : ∀ (kids : Kids), kids.bots.Nodup → kids.idxs.Nodup →
    ∀ {j j' : Nat} {t t' : Tree}, kids.find j = some t → kids.find j' = some t' → j ≠ j' →
      ∀ x ∈ t.bots, x ∉ t'.bots
  | .nil, _, _, _, _, _, _, h, _, _ => by cases h
  | .cons k u rest, hb, hi, j, j', t, t', h, h', hne => by
    simp only [Kids.bots, List.nodup_append] at hb
    simp only [Kids.idxs, List.nodup_cons] at hi
    simp only [Kids.find] at h h'
    intro x hx hx'
    split at h <;> split at h'
    · next e e' => exact hne (e.trans e'.symm)
    · cases h
      exact hb.2.2 x hx x (Kids.find_sub rest h' x hx') rfl
    · cases h'
      exact hb.2.2 x hx' x (Kids.find_sub rest h x hx) rfl
    · exact Kids.find_disjoint rest hb.2.1 hi.2 h h' hne x hx hx'

theorem Kids.paths_find : ∀ (kids : Kids) {i : Nat} {q : List Nat}, (i, q) ∈ kids.paths → kids.idxs.Nodup →
    ∃ j q' t, q = j :: q' ∧ kids.find j = some t ∧ (i, q') ∈ t.paths
  | .nil, _, _, h, _ => by simp [Kids.paths] at h
  | .cons k u rest, i, q, h, hi => by
    simp only [Kids.paths, List.mem_append, List.mem_map] at h
    simp only [Kids.idxs, List.nodup_cons] at hi
    rcases h with ⟨e, he, he'⟩ | h
    · obtain ⟨i', q'⟩ := e
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact ⟨k, q', u, rfl, by simp [Kids.find], he⟩
    · obtain ⟨j, q', t, rfl, hf, hp⟩ := Kids.paths_find rest h hi.2
      have hjk : j ≠ k := fun e => hi.1 (e ▸ Kids.find_mem_idx rest hf)
      exact ⟨j, q', t, rfl, by simp [Kids.find, hjk, hf], hp⟩

mutual
theorem Tree.paths_bots : ∀ (t : Tree) {i : Nat} {q : List Nat}, (i, q) ∈ t.paths → i ∈ t.bots
  | .bot j, i, q, h => by simp [Tree.paths] at h; simp [Tree.bots, h.1]
  | .ext _ c, i, q, h => by
    simp only [Tree.paths, List.mem_map] at h
    obtain ⟨e, he, he'⟩ := h
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, _⟩ := he'
    exact Tree.paths_bots c he
  | .br _ _ kids, i, q, h => Kids.paths_bots kids h
theorem Kids.paths_bots : ∀ (kids : Kids) {i : Nat} {q : List Nat}, (i, q) ∈ kids.paths → i ∈ kids.bots
  | .nil, _, _, h => by simp [Kids.paths] at h
  | .cons _ u rest, i, q, h => by
    simp only [Kids.paths, List.mem_append, List.mem_map] at h
    simp only [Kids.bots, List.mem_append]
    rcases h with ⟨e, he, he'⟩ | h
    · simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, _⟩ := he'
      exact .inl (Tree.paths_bots u he)
    · exact .inr (Kids.paths_bots rest h)
end

mutual
/-- A tree spells the same node over bottom nodes that agree on its own. -/
theorem Tree.build_congr (w : Nat → BitVec 64) (sb : Nat) {lf lf' : Nat → Node} :
    ∀ t : Tree, (∀ i ∈ t.bots, lf i = lf' i) → t.build w sb lf = t.build w sb lf'
  | .bot i, h => h i (by simp [Tree.bots])
  | .ext p c, h => by simp only [Tree.build, Tree.build_congr w sb c (fun i hi => h i hi)]
  | .br id ks kids, h => by simp only [Tree.build, Kids.build_congr w sb kids (fun i hi => h i hi)]
theorem Kids.build_congr (w : Nat → BitVec 64) (sb : Nat) {lf lf' : Nat → Node} :
    ∀ kids : Kids, (∀ i ∈ kids.bots, lf i = lf' i) → kids.build w sb lf = kids.build w sb lf'
  | .nil, _ => rfl
  | .cons j t rest, h => by
    simp only [Kids.build, Kids.bots, List.mem_append] at h ⊢
    rw [Tree.build_congr w sb t (fun i hi => h i (.inl hi)), Kids.build_congr w sb rest (fun i hi => h i (.inr hi))]
end

theorem Kids.find_ok : ∀ (kids : Kids), kids.Ok = true → ∀ {k : Nat} {t : Tree}, kids.find k = some t →
    t.Ok = true ∧ k < 16
  | .nil, _, _, _, h => by cases h
  | .cons j u rest, hok, k, t, h => by
    simp only [Kids.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [Kids.find] at h
    split at h
    · next e => cases h; exact ⟨hok.1.2, e ▸ hok.1.1⟩
    · exact Kids.find_ok rest hok.2 h

theorem Kids.find_sizeOf : ∀ (kids : Kids) {k : Nat} {t : Tree}, kids.find k = some t → sizeOf t < sizeOf kids
  | .nil, _, _, h => by cases h
  | .cons j u rest, k, t, h => by
    simp only [Kids.find] at h
    split at h
    · cases h; simp; omega
    · have := Kids.find_sizeOf rest h; simp; omega

theorem getD_range_map (f : Nat → Node) {j : Nat} (hj : j < 16) : ((List.range 16).map f).getD j .empty = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

/-- **Reading a bottom node's key through the tree reads the bottom node.** -/
theorem Tree.get_build (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) :
    ∀ (t : Tree), t.Ok = true → t.Dist → ∀ {i : Nat} {q : List Nat}, (i, q) ∈ t.paths →
      ∀ k, (t.build w sb lf).get (q ++ k) = (lf i).get k
  | .bot j, _, _, i, q, h, k => by
    simp [Tree.paths] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .ext p c, hok, hd, i, q, h, k => by
    simp only [Tree.Ok, Bool.and_eq_true] at hok
    simp only [Tree.paths, List.mem_map] at h
    obtain ⟨⟨i', q'⟩, he, he'⟩ := h
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rw [Tree.build, get_ext, List.append_assoc, isPrefixOf_append, if_pos rfl, List.drop_left]
    exact Tree.get_build w sb lf c hok.2 hd he k
  | .br id ks kids, hok, hd, i, q, h, k => by
    simp only [Tree.Ok, Bool.and_eq_true] at hok
    obtain ⟨j, q', t, rfl, hf, hp⟩ := Kids.paths_find kids h hd.1
    have hj : j < 16 := (Kids.find_ok kids hok.2 hf).2
    rw [Tree.build, List.cons_append, get_branch_cons, getD_range_map _ hj, kidAt,
      Kids.lookup_build, hf]
    exact Tree.get_build w sb lf t (Kids.find_ok kids hok.2 hf).1 (Kids.find_dist kids hd.2 hf) hp k
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  · omega
  · have := Kids.find_sizeOf kids hf; omega

#assert_std_axioms Tree.get_build

theorem Kids.find_nodup : ∀ (kids : Kids), kids.bots.Nodup → ∀ {k : Nat} {t : Tree}, kids.find k = some t →
    t.bots.Nodup
  | .nil, _, _, _, h => by cases h
  | .cons j u rest, hu, k, t, h => by
    simp only [Kids.bots, List.nodup_append] at hu
    simp only [Kids.find] at h
    split at h
    · cases h; exact hu.1
    · exact Kids.find_nodup rest hu.2.1 h

theorem set_range_map (f : Nat → Node) (j : Nat) (x : Node) :
    ((List.range 16).map f).set j x = (List.range 16).map fun m => if m = j then x else f m := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  rw [List.getElem_set]
  simp only [List.getElem_map, List.getElem_range]
  by_cases h : j = m
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Writing one bottom leaf in place.** If bottom node `i`, at path `q`, is the leaf `.leaf r v`,
putting `v'` at `q ++ r` gives the tree over the same bottom nodes with that leaf's value `v'`. -/
theorem Tree.put_build (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) :
    ∀ (t : Tree), t.Ok = true → t.Dist → t.bots.Nodup → ∀ {i : Nat} {q : List Nat}, (i, q) ∈ t.paths →
      ∀ (r : List Nat) (v v' : Raw), lf i = .leaf r v →
      (t.build w sb lf).put (q ++ r) v' =
        some (t.build w sb (fun k => if k = i then .leaf r v' else lf k))
  | .bot j, _, _, _, i, q, h, r, v, v', hl => by
    simp [Tree.paths] at h; obtain ⟨rfl, rfl⟩ := h
    simp [Tree.build, hl, Node.put]
  | .ext p c, hok, hd, hu, i, q, h, r, v, v', hl => by
    simp only [Tree.Ok, Bool.and_eq_true] at hok
    simp only [Tree.paths, List.mem_map] at h
    obtain ⟨⟨i', q'⟩, he, he'⟩ := h
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rw [Tree.build, List.append_assoc]
    simp only [Node.put, split_self]
    rw [Tree.put_build w sb lf c hok.2 hd hu he r v v' hl]
    rfl
  | .br id ks kids, hok, hd, hu, i, q, h, r, v, v', hl => by
    simp only [Tree.Ok, Bool.and_eq_true] at hok
    obtain ⟨j, q', t, rfl, hf, hp⟩ := Kids.paths_find kids h hd.1
    obtain ⟨htok, hj⟩ := Kids.find_ok kids hok.2 hf
    have hit : i ∈ t.bots := Tree.paths_bots t hp
    rw [Tree.build, List.cons_append]
    simp only [Node.put]
    rw [putKids_eq _ _ _ _ (by simpa using hj), getD_range_map _ hj, kidAt, Kids.lookup_build, hf]
    simp only [Option.map_some]
    rw [Tree.put_build w sb lf t htok (Kids.find_dist kids hd.2 hf)
      (Kids.find_nodup kids hu hf)
      hp r v v' hl]
    · simp only [Option.map_some, set_range_map]
      congr 2
      apply List.map_congr_left
      intro m _
      by_cases hm : m = j
      · subst hm; simp [kidAt, Kids.lookup_build, hf]
      · simp only [hm, ite_false, kidAt, Kids.lookup_build]
        cases hfm : kids.find m with
        | none => rfl
        | some t' =>
          simp only [Option.map_some]
          refine Tree.build_congr w sb t' fun x hx => ?_
          have hxi : x ≠ i := fun e => Kids.find_disjoint kids hu hd.1 hf hfm (Ne.symm hm) i hit (e ▸ hx)
          simp [hxi]
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  · omega
  · have := Kids.find_sizeOf kids hf; omega
#assert_std_axioms Tree.put_build

/-- Bottom leaves with paths `lp` (below their place in the tree) and values `val`. -/
def leaves (lp : Nat → List Nat) (val : Nat → Raw) : Nat → Node := fun k => .leaf (lp k) (val k)

mutual
theorem Tree.paths_fst : ∀ t : Tree, t.paths.map (·.1) = t.bots
  | .bot _ => rfl
  | .ext _ c => by
    simp only [Tree.paths, Tree.bots, List.map_map]
    exact Tree.paths_fst c
  | .br _ _ kids => Kids.paths_fst kids
theorem Kids.paths_fst : ∀ kids : Kids, kids.paths.map (·.1) = kids.bots
  | .nil => rfl
  | .cons _ t rest => by
    simp only [Kids.paths, Kids.bots, List.map_append, List.map_map]
    rw [← Tree.paths_fst t, ← Kids.paths_fst rest]
    rfl
end

/-- **Writing touched leaves in place, in order.** Writing each listed bottom leaf's value after
at its key, on the tree over the values before, gives the tree over the values after on the
listed leaves. -/
theorem Tree.setAll_build (w : Nat → BitVec 64) (sb : Nat) (t : Tree) (hok : t.Ok = true) (hd : t.Dist)
    (hu : t.bots.Nodup) (lp : Nat → List Nat) :
    ∀ (ps : List (Nat × List Nat)) (vB vA : Nat → Raw), (∀ e ∈ ps, e ∈ t.paths) → (ps.map (·.1)).Nodup →
      setAll (t.build w sb (leaves lp vB)) (ps.map fun e => (e.2 ++ lp e.1, some (vA e.1))) =
        some (t.build w sb (leaves lp fun k => if k ∈ ps.map (·.1) then vA k else vB k))
  | [], vB, vA, _, _ => by simp [setAll]
  | (i, q) :: ps, vB, vA, hps, hn => by
    have hp := hps (i, q) (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, setAll]
    have h1 : setKey (t.build w sb (leaves lp vB)) (q ++ lp i) (some (vA i)) =
        some (t.build w sb (leaves lp fun k => if k = i then vA i else vB k)) := by
      rw [setKey, Tree.put_build w sb (leaves lp vB) t hok hd hu hp (lp i) (vB i) (vA i) rfl]
      congr 2; funext k; by_cases h : k = i <;> simp [leaves, h]
    rw [h1, Option.bind_some, Tree.setAll_build w sb t hok hd hu lp ps _ vA
      (fun e he => hps e (List.mem_cons_of_mem _ he)) hn.2]
    congr 3; funext k
    by_cases hk : k ∈ ps.map (·.1)
    · simp [hk]
    · by_cases hki : k = i
      · subst hki; simp [hk]
      · simp [hk, hki]

mutual
/-- Extension paths are nibbles, shorter than `2 ^ 32`. -/
def Tree.NibsOk : Tree → Prop
  | .bot _ => True
  | .ext p c => Nibs p ∧ p.length < 2 ^ 32 ∧ c.NibsOk
  | .br _ _ kids => kids.NibsOk
def Kids.NibsOk : Kids → Prop
  | .nil => True
  | .cons _ t rest => t.NibsOk ∧ rest.NibsOk
end

theorem Kids.find_nibs : ∀ (kids : Kids), kids.NibsOk → ∀ {k : Nat} {t : Tree}, kids.find k = some t → t.NibsOk
  | .nil, _, _, _, h => by cases h
  | .cons j u rest, hn, k, t, h => by
    simp only [Kids.find] at h
    split at h
    · cases h; exact hn.1
    · exact Kids.find_nibs rest hn.2 h

/-- The tree over well-formed bottom nodes is an opened trie as `refines_of_root` takes it. -/
theorem Tree.wf_build (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) (hlf : ∀ i, Wf true (lf i)) :
    ∀ t : Tree, t.NibsOk → Wf true (t.build w sb lf)
  | .bot i, _ => hlf i
  | .ext p c, hn => .ext hn.1 hn.2.1 (Tree.wf_build w sb lf hlf c hn.2.2)
  | .br id ks kids, hn => by
    refine .branch (by simp) fun m => ?_
    by_cases hm : m < 16
    · rw [getD_range_map _ hm, kidAt, Kids.lookup_build]
      cases hf : kids.find m with
      | some t => exact Tree.wf_build w sb lf hlf t (Kids.find_nibs kids hn hf)
      | none =>
        simp only [Option.map_none]
        split
        · exact .stub (by rw [stubDig, wordBytes_length, stubWs_length])
        · exact .empty true
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hm)]
      exact .empty true
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  · omega
  · have := Kids.find_sizeOf kids hf; omega

theorem Tree.build_not_stub (w : Nat → BitVec 64) (sb : Nat) (lf : Nat → Node) (hlf : ∀ i, (lf i).isStub = false) :
    ∀ t : Tree, (t.build w sb lf).isStub = false
  | .bot i => hlf i
  | .ext _ _ => rfl
  | .br _ _ _ => rfl

/-- **Many keys under one root, written in place.** Let `t` be a tree over the touched leaves,
bottom leaf `i` at path `q` (`(i, q) ∈ t.paths`) with the rest of its key `lp i`, its value `vB i`
before and `vA i` after, and `bB`, `bA` their digest words (the leaf pieces). Every accepted
witness of the tree's digests over the leaves before and over the leaves after, with the same
stub words, gives words `rB` and `rA` such that, for every trie `T` without stubs (`Wf false`)
whose root is `rB`: either two distinct byte strings have one Keccak-256 digest, or `T` holds
`vB i` at every touched key, and writing `vA i` at every touched key gives a trie whose root
is `rA`.

Who discharges the hypotheses: `hok`, `hd`, `hu`, `hn` are checks on the tree's shape (the
block's touched set); `hB`, `hA` are the leaf pieces' (each leaf's digest and length, as
`TrieCircuit.leaf_digest` and `TrieAcct`'s account leaf give them); `hwf` is each leaf's paths
and values being short; `Wf false T` holds of every trie in Ethereum's shape (`canon_wf`). -/
theorem tree_root (w : Nat → BitVec 64) (sb : Nat) (t : Tree) (hok : t.Ok = true) (hd : t.Dist)
    (hu : t.bots.Nodup) (hn : t.NibsOk) (lp : Nat → List Nat) (vB vA : Nat → Raw) (bB bA : Nat → WVec 4)
    (hB : ∀ i, Hashed w (bB i) (leaves lp vB i)) (hA : ∀ i, Hashed w (bA i) (leaves lp vA i))
    (hwf : ∀ i, Wf true (leaves lp vB i)) :
    SlabSound w (do let rB ← t.digW sb bB; let rA ← t.digW sb bA; pure (rB, rA)) fun r =>
      ∀ T : Node, Wf false T → rootOf T = wordBytes w r.1.indices →
        Collision ∨ ((∀ e ∈ t.paths, T.get (e.2 ++ lp e.1) = some (some (vB e.1))) ∧
          ∃ T', setAll T (t.paths.map fun e => (e.2 ++ lp e.1, some (vA e.1))) = some T' ∧
            rootOf T' = wordBytes w r.2.indices) := by
  apply (Tree.digW_sound w sb bB _ hB t hok).step; intro rB hrB
  apply (Tree.digW_sound w sb bA _ hA t hok).step; intro rA hrA
  refine SlabSound.pure w _ fun T hT hroot => ?_
  have hPs : (t.build w sb (leaves lp vB)).isStub = false := Tree.build_not_stub w sb _ (fun _ => rfl) t
  have hPr : rootOf (t.build w sb (leaves lp vB)) = rootOf T := by
    rw [hroot]; exact hrB.1.symm
  rcases refines_of_root (Tree.wf_build w sb _ hwf t hn) hT hPs hPr with href | hc
  · right
    refine ⟨fun e he => refines_get href _ _ ?_, ?_⟩
    · rw [Tree.get_build w sb _ t hok hd he]
      simp [leaves]
    · have hs := Tree.setAll_build w sb t hok hd hu lp t.paths vB vA (fun e he => he)
        (by rw [Tree.paths_fst]; exact hu)
      obtain ⟨T', hT', hr'⟩ := refines_setAll _ href hs
      refine ⟨T', hT', ?_⟩
      rw [← refines_root hr' (Tree.build_not_stub w sb _ (fun _ => rfl) t)]
      have hc : t.build w sb (leaves lp fun k => if k ∈ t.paths.map (·.1) then vA k else vB k) =
          t.build w sb (leaves lp vA) :=
        Tree.build_congr w sb t fun i hi => by simp [leaves, Tree.paths_fst, hi]
      rw [hc]; exact hrA.1.symm
  · exact .inl hc

#assert_std_axioms Tree.setAll_build Tree.wf_build tree_root

end Dreggference.Evm.TrieTree
