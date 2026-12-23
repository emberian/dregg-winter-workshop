-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Signature

/-!
# Which ledger a child is

A child ledger settles through an account of its parent. What its owners sign names the child, so that a signature of theirs is good in one ledger and in no other.

The account's address is of the account's key (`homeOf`), so the key cannot name the account: an address would have to be a digest of itself
(`tooth_a_key_that_names_its_account`). A key names the child's *code* alone: its program and its configuration. Which child of that code it is, the parent says, for it
knows the account whose leg it checks: the child is the account at that address in that parent (`childOf`).

* `child_is_one_account`: two children with one name are one account of one parent.
* `child_is_what_was_made`: that account's address is of the code, the first state and the maker's number, so these are of the name too. Nobody gives a child of theirs a name
  that is of another's, and whoever knows the three knows the name before the account is there: the child's first owners can be told it, and sign for it.
* `leg_is_of_one_child`, `signature_is_for_one_child`: a leg signed in one child is another statement in every other, though the code, the first state, the keys and the numbers of both are
  the same. A second signature by that one-time key is a value that the first did not show (`sig_once`).

Two names are compared by the function `N` that makes a child's name the word its program has for itself (Rust `StepChain::instance`), and by `H`. Where `N` maps two names to one word, the statement
has the two.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- The name of the child whose account is at `k` in the ledger `parent`. -/
def childOf (parent k : Dg) : List Dg := [parent, k, ⟨13#64, 0#64, 0#64, 0#64⟩]

/-- The address of a child's account, by the key of its code, its first state and its maker's number. A child has no floor. -/
def childHome (H : Comp) (vk first : Dg) (number : Word) : Dg := chain H (homeOf false vk Dg.zero first number)

/-- **A name is of one account of one parent.** -/
theorem child_is_one_account (nb : ¬ Broken H Q) {p p' k k' : Dg} (h : ChainIn H Q Dg.zero (childOf p k)) (h' : ChainIn H Q Dg.zero (childOf p' k'))
    (e : chain H (childOf p k) = chain H (childOf p' k')) : p = p' ∧ k = k' := by
  have t := chain_eq nb h h' e
  simp only [childOf, List.cons.injEq, and_true] at t
  exact t

/-- **A name is of what was made**: the parent, the code, the first state and the number. -/
theorem child_is_what_was_made (nb : ¬ Broken H Q) {p p' vk vk' s s' : Dg} {n n' : Word}
    (home : ChainIn H Q Dg.zero (homeOf false vk Dg.zero s n)) (home' : ChainIn H Q Dg.zero (homeOf false vk' Dg.zero s' n'))
    (h : ChainIn H Q Dg.zero (childOf p (childHome H vk s n))) (h' : ChainIn H Q Dg.zero (childOf p' (childHome H vk' s' n')))
    (e : chain H (childOf p (childHome H vk s n)) = chain H (childOf p' (childHome H vk' s' n'))) : p = p' ∧ vk = vk' ∧ s = s' ∧ n = n' := by
  obtain ⟨ep, ek⟩ := child_is_one_account nb h h' e
  have t := chain_eq nb home home' ek
  simp only [homeOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at t
  exact ⟨ep, t.1, t.2.1, t.2.2⟩

/-- What a leg asks to have signed is of one instance. -/
theorem leg_is_of_one_instance (nb : ¬ Broken H Q) {tx tx' k k' cm cm' b b' vk vk' i i' : Dg} {d0 a d1 d0' a' d1' n n' t t' : Word}
    (h : ChainIn H Q Dg.zero (legOf tx k cm d0 a d1 b vk i n t)) (h' : ChainIn H Q Dg.zero (legOf tx' k' cm' d0' a' d1' b' vk' i' n' t'))
    (e : chain H (legOf tx k cm d0 a d1 b vk i n t) = chain H (legOf tx' k' cm' d0' a' d1' b' vk' i' n' t')) : i = i' := by
  have q := chain_eq nb h h' e
  simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq] at q
  exact q.2.2.2.2.2.2.1

/-- Two names of children that the program has one word for. -/
def OneWord (H : Comp) (N : Dg → Dg) (x y : List Dg) : Prop := x ≠ y ∧ N (chain H x) = N (chain H y)

/-- **A leg is of one child.** Two legs with one digest, of the child at `k` in `p` and of the child at `k'` in `p'`, are of one child. -/
theorem leg_is_of_one_child (nb : ¬ Broken H Q) {N : Dg → Dg} {p p' k k' : Dg} (c : ChainIn H Q Dg.zero (childOf p k)) (c' : ChainIn H Q Dg.zero (childOf p' k'))
    {tx tx' u u' cm cm' b b' vk vk' : Dg} {d0 a d1 d0' a' d1' n n' t t' : Word}
    (h : ChainIn H Q Dg.zero (legOf tx u cm d0 a d1 b vk (N (chain H (childOf p k))) n t))
    (h' : ChainIn H Q Dg.zero (legOf tx' u' cm' d0' a' d1' b' vk' (N (chain H (childOf p' k'))) n' t'))
    (e : chain H (legOf tx u cm d0 a d1 b vk (N (chain H (childOf p k))) n t) =
      chain H (legOf tx' u' cm' d0' a' d1' b' vk' (N (chain H (childOf p' k'))) n' t')) :
    (p = p' ∧ k = k') ∨ OneWord H N (childOf p k) (childOf p' k') := by
  have i := leg_is_of_one_instance nb h h' e
  by_cases s : childOf p k = childOf p' k'
  · exact .inl (child_is_one_account nb c c' (congrArg (chain H) s))
  · exact .inr ⟨s, i⟩

/-- **A signature is for one child.** The key number `i` of `key` signed a leg of the child at `k` in `p`, and a leg of another child is taken under the same number. Then that second signature shows
a value `y` of one of the key's chains from which `j + 1` steps reach a value `x` that the first showed: nobody has it from the first. -/
theorem signature_is_for_one_child (nb : ¬ Broken H Q) {N : Dg → Dg} {p p' k k' : Dg} (c : ChainIn H Q Dg.zero (childOf p k)) (c' : ChainIn H Q Dg.zero (childOf p' k'))
    (apart : ¬ (p = p' ∧ k = k')) (words : ¬ OneWord H N (childOf p k) (childOf p' k'))
    {tx tx' u u' cm cm' b b' vk vk' : Dg} {d0 a d1 d0' a' d1' n n' t t' : Word}
    (h : ChainIn H Q Dg.zero (legOf tx u cm d0 a d1 b vk (N (chain H (childOf p k))) n t))
    (h' : ChainIn H Q Dg.zero (legOf tx' u' cm' d0' a' d1' b' vk' (N (chain H (childOf p' k'))) n' t'))
    {key : Dg} {i : Nat} {s s' : Sig} {path path' : List Dg}
    (one : SigOk H Q key i (chain H (legOf tx u cm d0 a d1 b vk (N (chain H (childOf p k))) n t)) s path)
    (two : SigOk H Q key i (chain H (legOf tx' u' cm' d0' a' d1' b' vk' (N (chain H (childOf p' k'))) n' t')) s' path') :
    ∃ (l j : Nat) (x y : Dg), s.shown[l]? = some x ∧ s'.shown[l]? = some y ∧ Q (walk H j y) Dg.zero ∧ H (walk H j y) Dg.zero = x := by
  have ne := fun e => (leg_is_of_one_child nb c c' h h' e).elim apart words
  obtain ⟨l, j, x, y, hx, hy, _, asked, reach⟩ := sig_once nb one two ne
  exact ⟨l, j, x, y, hx, hy, asked, reach⟩

/-! ## Why a key does not name its account -/

/-- Digests of which nothing is known but what they are of. -/
inductive Term where
  | word (n : Nat)
  | hash (l r : Term)

def Term.size : Term → Nat
  | .word _ => 1
  | .hash l r => l.size + r.size

def Term.chain (l : List Term) : Term := l.foldl .hash (.word 0)

theorem Term.size_pos : ∀ t : Term, 0 < t.size
  | .word _ => Nat.one_pos
  | .hash l _ => Nat.lt_of_lt_of_le l.size_pos (Nat.le_add_right _ _)

/-- **A key that names its account has none.** Where a child's key is of its account's address, as it was, and the address of the key, no address is the account's: not one that is hard to find,
none at all, but by a cycle in the hash. Whatever the code, the floor, the first state and the last block are. -/
#tooth tooth_a_key_that_names_its_account : ∀ (code floor first last : Term), ¬ ∃ k, k = Term.chain [.hash code k, floor, first, last] := by
  rintro code floor first last ⟨k, e⟩
  have s := congrArg Term.size e
  simp only [Term.chain, List.foldl_cons, List.foldl_nil, Term.size] at s
  have := last.size_pos
  omega

/-- And with a key that names the code alone there is one, whatever the code and the first state. -/
example (code floor first last : Term) : ∃ k, k = Term.chain [code, floor, first, last] := ⟨_, rfl⟩

#assert_std_axioms child_is_one_account child_is_what_was_made leg_is_of_one_instance leg_is_of_one_child signature_is_for_one_child

end PanZk.Zkvm.SolanaSquared.Book
