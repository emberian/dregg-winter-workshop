-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
ImageBook.finish replaces only the lamports at the beginning of chunk 0.
Its first path stores right siblings in increasing level order. The last
sibling participates in a ROOT operation, unlike all earlier siblings.
These lemmas apply to the tree produced by a canonical chunk partition.
They assume the cold builder extracts that path and that the manifest
binds the same non-lamport bytes. They do not prove SHA256, BLAKE3 or
a refinement of the EVM compiler.
-/
namespace ImageBook
set_option autoImplicit false

variable {CV Xof Body Digest : Type}

inductive Tree (V : Type)
  | leaf (v : V)
  | node (l r : Tree V)

def eval (compress : CV → CV → CV) : Tree CV → CV
  | .leaf v => v
  | .node l r => compress (eval compress l) (eval compress r)

def replaceFirst (head : CV) : Tree CV → Tree CV
  | .leaf _ => .leaf head
  | .node l r => .node (replaceFirst head l) r

def siblings (compress : CV → CV → CV) : Tree CV → List CV
  | .leaf _ => []
  | .node l r => siblings compress l ++ [eval compress r]

theorem fold_path (compress : CV → CV → CV) (head : CV) (t : Tree CV) :
    (siblings compress t).foldl compress head = eval compress (replaceFirst head t) := by
  induction t with
  | leaf _ => rfl
  | node l r ih _ =>
    simp [siblings, List.foldl_append, ih, replaceFirst, eval]

theorem path_unchanged (compress : CV → CV → CV) (head : CV) (t : Tree CV) :
    siblings compress (replaceFirst head t) = siblings compress t := by
  induction t with
  | leaf _ => rfl
  | node l r ih _ => simp [siblings, replaceFirst, ih]

structure Path (V : Type) where
  lower : List V
  last : V

def coldPath (compress : CV → CV → CV) (pair : Tree CV × Tree CV) : Path CV :=
  ⟨siblings compress pair.1, eval compress pair.2⟩

def warm (compress : CV → CV → CV) (expand : CV → CV → Xof)
    (head : CV) (path : Path CV) : Xof :=
  expand (path.lower.foldl compress head) path.last

/-- The new head is computed from the complete first chunk of the new
account image. The approved Body includes every byte except lamports.
Require binding only on the admitted and requested pair. -/
theorem reobserve (compress : CV → CV → CV) (expand : CV → CV → Xof)
    (layout : Body → Tree CV × Tree CV) (pin : Body → Digest)
    (old now : Body) (head : CV)
    (binding : pin old = pin now → old = now)
    (same : pin old = pin now) :
    warm compress expand head (coldPath compress (layout old)) =
      expand (eval compress (replaceFirst head (layout now).1)) (eval compress (layout now).2) := by
  rw [binding same]
  unfold warm coldPath
  simp [fold_path]

/-- At level k the occupied left child's address begins at zero exactly
when the old prefix spans one full subtree of size 2^k plus a remainder.
The right sibling is then the one needed to rehash chunk zero. -/
theorem first_branch (atChunk k : Nat) :
    atChunk >>> k = 1 ↔ 2^k ≤ atChunk ∧ atChunk < 2^(k + 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ]
  have pos : 0 < 2^k := Nat.two_pow_pos k
  have h₁ : 1 ≤ atChunk / 2^k ↔ 1 * 2^k ≤ atChunk := Nat.le_div_iff_mul_le pos
  have h₂ : atChunk / 2^k < 2 ↔ atChunk < 2 * 2^k := Nat.div_lt_iff_lt_mul pos
  simp only [Nat.one_mul] at h₁
  omega

#print axioms reobserve
#print axioms first_branch
end ImageBook
