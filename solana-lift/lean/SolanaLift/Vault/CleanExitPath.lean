-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanInboxChain
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Tree

/-!
# The exit opened by the seven-instruction vault

The claim reads siblings from the leaf upwards, shifting the index right after each
SSQENOD3 hash. The book splits the list from the root downwards. At height d the
corresponding subtree starts at (i / 2^d) * 2^d. A disagreement is located at the
indexed SSQEXIT3 leaf or at a particular pair of children on these two paths.
-/

namespace SolanaLift.Vault.Clean.ExitPath
open PanZk.Zkvm.SolanaSquared.Book

local notation "depth11" => SolanaLift.Vault.Clean.exitDepth

set_option autoImplicit false

def subtree (F : Permutation) (l : List Dg) (d j : Nat) : Dg :=
  treeRoot3 F d (l.drop (j * 2 ^ d))

def children (F : Permutation) (l : List Dg) (d j : Nat) : Dg × Dg :=
  (subtree F l d (j * 2), subtree F l d (j * 2 + 1))

def hashPair (F : Permutation) (p : Dg × Dg) : Dg := kNode F p.1 p.2

theorem parent (F : Permutation) (l : List Dg) (d j : Nat) :
    subtree F l (d + 1) j = hashPair F (children F l d j) := by
  simp only [subtree, hashPair, children, treeRoot3, treeRoot3_take, List.drop_drop,
    Nat.pow_succ', ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]

def ordered (j : Nat) (x sibling : Dg) : Dg × Dg :=
  if j % 2 = 0 then (x, sibling) else (sibling, x)

def climb (F : Permutation) (i : Nat) (leaf : Dg) (siblings : Nat → Dg) : Nat → Dg
  | 0 => leaf
  | d + 1 => hashPair F (ordered (i / 2 ^ d) (climb F i leaf siblings d) (siblings d))

def siblingsOf (F : Permutation) (l : List Dg) (i d : Nat) : Dg :=
  let j := i / 2 ^ d
  subtree F l d (if j % 2 = 0 then j + 1 else j - 1)

theorem ordered_children (F : Permutation) (l : List Dg) (i d : Nat) :
    ordered (i / 2 ^ d) (subtree F l d (i / 2 ^ d)) (siblingsOf F l i d) =
      children F l d (i / 2 ^ (d + 1)) := by
  simp only [ordered, siblingsOf, children, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  split
  · congr 1 <;> congr 1 <;> omega
  · congr 1 <;> congr 1 <;> omega

/-- At this exact level, two different ordered pairs hashed to one digest. -/
def NodeHit (F : Permutation) (l : List Dg) (i : Nat) (leaf : Dg) (siblings : Nat → Dg) (depth : Nat) : Prop :=
  ∃ d < depth,
    let a := ordered (i / 2 ^ d) (climb F i leaf siblings d) (siblings d)
    let b := children F l d (i / 2 ^ (d + 1))
    a ≠ b ∧ hashPair F a = hashPair F b

theorem path_back (F : Permutation) (l : List Dg) (i : Nat) (leaf : Dg) (siblings : Nat → Dg) (d : Nat)
    (same : climb F i leaf siblings d = subtree F l d (i / 2 ^ d))
    (clean : ¬ NodeHit F l i leaf siblings d) : leaf = (l[i]?).getD Dg.zero := by
  induction d with
  | zero =>
    simpa only [climb, subtree, Nat.pow_zero, Nat.div_one, Nat.mul_one, treeRoot3,
      List.headD_eq_head?_getD, List.head?_drop] using same
  | succ d ih =>
    rw [climb, parent] at same
    have pair : ordered (i / 2 ^ d) (climb F i leaf siblings d) (siblings d) =
        children F l d (i / 2 ^ (d + 1)) :=
      Classical.byContradiction fun h => clean ⟨d, Nat.lt_succ_self d, h, same⟩
    rw [← ordered_children] at pair
    apply ih
    · unfold ordered at pair
      split at pair <;> simp only [Prod.mk.injEq] at pair
      · exact pair.1
      · exact pair.2
    · rintro ⟨j, hj, hit⟩
      exact clean ⟨j, Nat.lt_succ_of_lt hj, hit⟩

/-- The branch tested by checks 409, 410 and 411. The index must name a real
exit, even when the tree includes padding. -/
structure Verified (F : Permutation) (vault root : Dg) (count i : Nat) (x : ExitV3) (siblings : Nat → Dg) : Prop where
  inside : i < count
  fits : count ≤ maxExits
  matchesRoot : climb F i (kLeaf F vault (w64 i) x) siblings depth11 = root

def Collision (F : Permutation) (vault : Dg) (xs : List ExitV3) (i : Nat) (x : ExitV3) (siblings : Nat → Dg) : Prop :=
  (∃ y, xs[i]? = some y ∧ x ≠ y ∧ kLeaf F vault (w64 i) x = kLeaf F vault (w64 i) y) ∨
  NodeHit F (leavesFrom F vault 0 xs) i (kLeaf F vault (w64 i) x) siblings depth11

theorem at_root (F : Permutation) (vault : Dg) (xs : List ExitV3) (i : Nat)
    (h : i < xs.length) (small : i < maxExits) :
    exitRoot F vault xs = subtree F (leavesFrom F vault 0 xs) depth11 (i / 2 ^ depth11) := by
  have ne : xs ≠ [] := by intro e; rw [e] at h; cases h
  rw [exitRoot, ite_eq_right ne, Nat.div_eq_of_lt (show i < 2 ^ depth11 from small)]
  simp only [subtree, Nat.zero_mul, List.drop_zero, SolanaLift.Vault.Clean.exitDepth, PanZk.Zkvm.SolanaSquared.Book.exitDepth]

/-- The exit is the one at the index that was paid, or one of the hashes on
that very path collides with the corresponding hash of the settled list. -/
theorem verified_member {F : Permutation} {vault : Dg} {xs : List ExitV3} {i : Nat} {x : ExitV3} {siblings : Nat → Dg}
    {count : Nat} (ok : Verified F vault (exitRoot F vault xs) count i x siblings) (bound : count ≤ xs.length) :
    xs[i]? = some x ∨ Collision F vault xs i x siblings := by
  have hi := Nat.lt_of_lt_of_le ok.inside bound
  have h := ok.matchesRoot.trans (at_root F vault xs i hi (Nat.lt_of_lt_of_le ok.inside ok.fits))
  by_cases bad : NodeHit F (leavesFrom F vault 0 xs) i (kLeaf F vault (w64 i) x) siblings depth11
  · exact .inr (.inr bad)
  have eq := path_back _ _ _ _ _ _ h bad
  rw [sv3b_leavesFrom_get, List.getElem?_eq_getElem hi, Nat.zero_add, Option.map_some, Option.getD_some] at eq
  by_cases same : x = xs[i]
  · exact .inl ((List.getElem?_eq_getElem hi).trans (congrArg some same.symm))
  · exact .inr (.inl ⟨_, List.getElem?_eq_getElem hi, same, eq⟩)

/-- Non-vacuity at every live index, including the odd (right-child) ones.
The canonical proof succeeds and neither collision alternative is available. -/
theorem honest_path (F : Permutation) (vault : Dg) (xs : List ExitV3) (i : Nat) (h : i < xs.length)
    (fit : xs.length ≤ maxExits) :
    let s := siblingsOf F (leavesFrom F vault 0 xs) i
    Verified F vault (exitRoot F vault xs) xs.length i xs[i] s ∧ ¬ Collision F vault xs i xs[i] s := by
  let l := leavesFrom F vault 0 xs
  have up (d : Nat) : climb F i (kLeaf F vault (w64 i) xs[i]) (siblingsOf F l i) d =
      subtree F l d (i / 2 ^ d) := by
    induction d with
    | zero =>
      simp only [climb, subtree, Nat.pow_zero, Nat.div_one, Nat.mul_one, treeRoot3,
        List.headD_eq_head?_getD, List.head?_drop, l, sv3b_leavesFrom_get,
        List.getElem?_eq_getElem h, Nat.zero_add, Option.map_some, Option.getD_some]
    | succ d ih => rw [climb, ih, ordered_children, parent]
  refine ⟨⟨h, fit, (up _).trans (at_root F vault xs i h (Nat.lt_of_lt_of_le h fit)).symm⟩, ?_⟩
  rintro (⟨y, hy, ne, -⟩ | ⟨d, -, ne, -⟩)
  · exact ne (Option.some.inj ((List.getElem?_eq_getElem h).symm.trans hy))
  · apply ne
    change ordered _ (climb F i _ (siblingsOf F l i) d) _ = _
    rw [up, ordered_children]

#assert_std_axioms verified_member honest_path

end SolanaLift.Vault.Clean.ExitPath
