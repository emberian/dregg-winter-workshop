-- SPDX-License-Identifier: AGPL-3.0-or-later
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

end Dreggference.Evm.TrieTree
