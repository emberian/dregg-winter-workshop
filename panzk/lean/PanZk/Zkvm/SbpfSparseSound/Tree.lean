-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Statement

/-!
# `PanZk.Zkvm.SbpfSparseSound.Tree`: a program under a Merkle tree

The statement's program as `PanZk.Zkvm.SbpfSparse` commits to it: `sparseProgDigest`, and the blocks a verifier hashes
for it (`progBlocks`).

`opened_leaves`: a table of nodes in which the first is the root and each other one's digest is what an earlier row,
its parent, holds for it, has only nodes of the tree, or a block of it and one of the verifier's collide.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-! ## Trees -/

abbrev Payload := Dig × Dig

/-- The payload of node `i` of level `l` above the leaves `f`: a leaf's own, or its children's digests. -/
def nodeAt (H : Dig → Dig → Dig) (f : Nat → Payload) : Nat → Nat → Payload
  | 0, i => f i
  | l + 1, i =>
    let a := nodeAt H f l (2 * i)
    let b := nodeAt H f l (2 * i + 1)
    (H a.1 a.2, H b.1 b.2)

/-- The payloads below node `i` of level `l`, its own first. -/
def treeBlocks (H : Dig → Dig → Dig) (f : Nat → Payload) : Nat → Nat → List Payload
  | 0, i => [f i]
  | l + 1, i => nodeAt H f (l + 1) i :: (treeBlocks H f l (2 * i) ++ treeBlocks H f l (2 * i + 1))

theorem treeBlocks_mem (H : Dig → Dig → Dig) (f : Nat → Payload) (l : Nat) : ∀ (k i j : Nat), i < 2 ^ k →
    nodeAt H f l (2 ^ k * j + i) ∈ treeBlocks H f (l + k) j
  | 0, i, j, h => by
    obtain rfl : i = 0 := by simpa using h
    rw [Nat.pow_zero, Nat.one_mul]
    cases l <;> exact List.mem_cons_self
  | k + 1, i, j, h => by
    have e : 2 ^ (k + 1) * j = 2 ^ k * (2 * j) := by rw [Nat.pow_succ, Nat.mul_assoc]
    refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
    by_cases hi : i < 2 ^ k
    · refine .inl ?_
      rw [e]; exact treeBlocks_mem H f l k i (2 * j) hi
    · refine .inr ?_
      have := treeBlocks_mem H f l k (i - 2 ^ k) (2 * j + 1) (by rw [Nat.pow_succ] at h; omega)
      rw [show 2 ^ (k + 1) * j + i = 2 ^ k * (2 * j + 1) + (i - 2 ^ k) by rw [e, Nat.mul_add]; omega]
      exact this

/-- The least depth of a tree with `n` leaves. -/
def depthOf (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem le_depthOf (n : Nat) : n ≤ 2 ^ depthOf n := by
  unfold depthOf
  split
  · simpa using ‹n ≤ 1›
  · have := Nat.lt_log2_self (n := n - 1); omega

theorem depthOf_le {n k : Nat} (h : n ≤ 2 ^ k) : depthOf n ≤ k := by
  unfold depthOf
  split
  · omega
  · have := (Nat.log2_lt (by omega : n - 1 ≠ 0)).2 (show n - 1 < 2 ^ k by omega)
    omega

/-! ## The statement's program -/

section
variable (st : Stmt) (H : Dig → Dig → Dig)

/-- Slots `8 i ..= 8 i + 7`. -/
def codeLeaf (i : Nat) : Payload :=
  let w := fun j => st.code.getD (8 * i + j) 0#64
  ((w 0, w 1, w 2, w 3), (w 4, w 5, w 6, w 7))

/-- Four cells as a payload. -/
def payloadOf (c : Nat → Cell) : Payload := (((c 0).1, (c 0).2, (c 1).1, (c 1).2), ((c 2).1, (c 2).2, (c 3).1, (c 3).2))

/-- Bytes `64 i ..= 64 i + 63` of the read-only data. -/
def roLeaf (i : Nat) : Payload := payloadOf fun k => (packCells 4 (st.ro.drop (64 * i))).getD k (0#64, 0#64)

def codeDepth : Nat := depthOf ((st.code.length + 7) / 8)
def roDepth : Nat := depthOf ((st.ro.length + 63) / 64)

def codeTag : Word := BitVec.ofNat 64 (2 * 2 ^ codeDepth st)
def roTag : Word := BitVec.ofNat 64 (3 * 2 ^ roDepth st)

def sparseSeed : Payload :=
  ((codeTag st, st.ver.toWord, st.numSlots, st.entry), (st.roLen, st.textVaddr, st.roVaddr, roTag st <<< 1 + st.gapsW))

/-- The payload of the tree's root: the digests of the code's tree and of the read-only data's. -/
def treeTop : Payload :=
  let c := nodeAt H (codeLeaf st) (codeDepth st) 0
  let r := nodeAt H (roLeaf st) (roDepth st) 0
  (H c.1 c.2, H r.1 r.2)

/-- **The program's digest.** -/
def sparseProgDigest : Dig :=
  H (H (sparseSeed st).1 (sparseSeed st).2) (H (treeTop st H).1 (treeTop st H).2)

/-- The blocks of `sparseProgDigest`. -/
def progBlocks : List Payload :=
  [sparseSeed st, treeTop st H, (H (sparseSeed st).1 (sparseSeed st).2, H (treeTop st H).1 (treeTop st H).2)] ++
    (treeBlocks H (codeLeaf st) (codeDepth st) 0 ++ treeBlocks H (roLeaf st) (roDepth st) 0)

end

/-! ## Opened nodes -/

/-- Half `side` of a payload: the digest it holds for a child. -/
def half2 (p : Payload) (side : Nat) : Dig := if side = 0 then p.1 else p.2

/-- A table of `n` opened nodes, by heap number (the root is `1`, the children of `h` are `2 h` and `2 h + 1`): `parent j`
is an earlier row, of half the number, and holds the digest of row `j`'s payload, which was hashed in the trace. -/
structure Opened (H : Dig → Dig → Dig) (sponge : SpongeRel) (n : Nat) (head : Nat → Nat) (pay : Nat → Payload)
    (parent : Nat → Nat) : Prop where
  root : head 0 = 1
  before : ∀ j, 1 ≤ j → j < n → parent j < j
  half : ∀ j, 1 ≤ j → j < n → head (parent j) = head j / 2
  digest : ∀ j, 1 ≤ j → j < n → half2 (pay (parent j)) (head j % 2) = H (pay j).1 (pay j).2
  hashed : ∀ j, 1 ≤ j → j < n → Queried H sponge (pay j)

/-- One subtree: `t` is the root's half for the subtree `f` of depth `d` that hangs below heap number `2 + t`. -/
private theorem opened_sub {H : Dig → Dig → Dig} {sponge : SpongeRel} {bs : List Payload} (hno : ¬ Clash H sponge bs) {n : Nat}
    {head : Nat → Nat} {pay : Nat → Payload} {parent : Nat → Nat} (h : Opened H sponge n head pay parent) {f : Nat → Payload}
    {d t : Nat} (ht : t < 2) (hsub : ∀ x ∈ treeBlocks H f d 0, x ∈ bs)
    (htop : half2 (pay 0) t = H (nodeAt H f d 0).1 (nodeAt H f d 0).2) :
    ∀ j, j < n → ∀ l k i, l + k = d → i < 2 ^ k → head j = 2 ^ k * (2 + t) + i → pay j = nodeAt H f l i := by
  -- No row but the first has a number below `2`.
  have big : ∀ j, j < n → 1 ≤ head j ∧ (head j = 1 → j = 0) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases h0 : j = 0
      · subst h0; rw [h.root]; exact ⟨by omega, fun _ => rfl⟩
      · have p1 := h.before j (by omega) hj
        have p2 := h.half j (by omega) hj
        have := (ih _ p1 (by omega)).1
        exact ⟨by omega, fun e => by omega⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj l k i hl hi hh
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hge : 2 ≤ head j := by
      rw [hh]
      have := Nat.mul_le_mul hpos (show 2 ≤ 2 + t by omega)
      omega
    have h0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e, h.root] at hge; omega
      · exact e
    have p1 := h.before j h0 hj
    have p2 := h.half j h0 hj
    have p3 := h.digest j h0 hj
    have hm : nodeAt H f l i ∈ bs := by
      have := treeBlocks_mem H f l k i 0 hi
      rw [Nat.mul_zero, Nat.zero_add, hl] at this
      exact hsub _ this
    have same : ∀ {c : Payload}, half2 (pay (parent j)) (head j % 2) = H c.1 c.2 → c = nodeAt H f l i → pay j = nodeAt H f l i := by
      intro c hc e
      subst e
      obtain ⟨g1, g2⟩ := eq_of_no_clash hno (h.hashed j h0 hj) hm (p3.symm.trans hc)
      exact Prod.ext g1 g2
    cases k with
    | zero =>
      obtain rfl : i = 0 := by simpa using hi
      obtain rfl : l = d := by omega
      have hp0 : parent j = 0 := (big _ (by omega)).2 (by rw [p2, hh]; simp only [Nat.pow_zero, Nat.one_mul]; omega)
      refine same ?_ rfl
      rw [hp0, show head j % 2 = t by rw [hh]; simp only [Nat.pow_zero, Nat.one_mul]; omega]
      exact htop
    | succ k =>
      have e : 2 ^ (k + 1) * (2 + t) = 2 * (2 ^ k * (2 + t)) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have hup := ih (parent j) p1 (by omega) (l + 1) k (i / 2) (by omega) (by rw [Nat.pow_succ] at hi; omega) (by omega)
      have hs : head j % 2 = i % 2 := by omega
      refine same (c := nodeAt H f l i) ?_ rfl
      rw [hup, hs]
      show (if i % 2 = 0 then H (nodeAt H f l (2 * (i / 2))).1 (nodeAt H f l (2 * (i / 2))).2
        else H (nodeAt H f l (2 * (i / 2) + 1)).1 (nodeAt H f l (2 * (i / 2) + 1)).2) = _
      split
      · rw [show 2 * (i / 2) = i by omega]
      · rw [show 2 * (i / 2) + 1 = i by omega]

/-- **Opened nodes are the tree's.** Every row that has the number of a leaf of the code, or of the read-only data, has
that leaf. -/
theorem opened_leaves {H : Dig → Dig → Dig} {sponge : SpongeRel} {st : Stmt} {bs : List Payload} (hno : ¬ Clash H sponge bs)
    (hbs : ∀ x ∈ progBlocks st H, x ∈ bs) {n : Nat} {head : Nat → Nat} {pay : Nat → Payload} {parent : Nat → Nat}
    (h : Opened H sponge n head pay parent) (htop : pay 0 = treeTop st H) :
    (∀ j < n, ∀ i < 2 ^ codeDepth st, head j = 2 * 2 ^ codeDepth st + i → pay j = codeLeaf st i) ∧
      ∀ j < n, ∀ i < 2 ^ roDepth st, head j = 3 * 2 ^ roDepth st + i → pay j = roLeaf st i := by
  have m1 : ∀ x ∈ treeBlocks H (codeLeaf st) (codeDepth st) 0, x ∈ bs := fun x hx =>
    hbs x (List.mem_append_right _ (List.mem_append_left _ hx))
  have m2 : ∀ x ∈ treeBlocks H (roLeaf st) (roDepth st) 0, x ∈ bs := fun x hx =>
    hbs x (List.mem_append_right _ (List.mem_append_right _ hx))
  refine ⟨fun j hj i hi e => ?_, fun j hj i hi e => ?_⟩
  · exact opened_sub hno h (t := 0) (by decide) m1 (by rw [htop]; rfl) j hj 0 (codeDepth st) i (Nat.zero_add _) hi (by rw [e]; omega)
  · exact opened_sub hno h (t := 1) (by decide) m2 (by rw [htop]; rfl) j hj 0 (roDepth st) i (Nat.zero_add _) hi (by rw [e]; omega)

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms
  PanZk.Zkvm.SbpfSparseSound.treeBlocks_mem
  PanZk.Zkvm.SbpfSparseSound.le_depthOf
  PanZk.Zkvm.SbpfSparseSound.opened_leaves
