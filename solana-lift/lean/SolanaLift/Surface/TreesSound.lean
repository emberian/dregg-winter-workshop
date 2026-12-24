-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Lower

/-!
# A chain of tests and a tree of comparisons choose the same arm
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

/-- The arm for a number, or what is left. -/
def pick (l : List (UInt64 × T)) (d : T) (v : UInt64) : T := (l.lookup v).getD d

theorem pick_cons (c v : UInt64) (a d : T) (l : List (UInt64 × T)) : pick ((c, a) :: l) d v = if v = c then a else pick l d v := by
  unfold pick
  simp only [List.lookup_cons]
  by_cases h : v = c
  · subst h; simp
  · simp only [h, ite_false]
    have : (v == c) = false := by simpa using h
    rw [this]

section
variable (S : Runtime) (N : Nat) (D : List Den) (e : Env) (m : GuestMem)

theorem test_run (x : Var) (c : UInt64) (a b : T) : (T.ite ⟨.eq, .v x, .k c⟩ a b).run S N D e m = if e x = c then a.run S N D e m else b.run S N D e m := by
  simp only [T.run, Cond.val, Opd.val, evalJcc64, beq_iff_eq]

theorem less_run (x : Var) (c : UInt64) (a b : T) : (T.ite ⟨.lt, .v x, .k c⟩ a b).run S N D e m = if e x < c then a.run S N D e m else b.run S N D e m := by
  have v : Cond.val e ⟨.lt, .v x, .k c⟩ = decide (e x < c) := rfl
  show (if Cond.val e ⟨.lt, .v x, .k c⟩ = true then a.run S N D e m else b.run S N D e m) = _
  rw [v]
  by_cases h : e x < c
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]

theorem chain_run (x : Var) : ∀ t : T, t.run S N D e m = (pick (t.chain x).1 (t.chain x).2 (e x)).run S N D e m
  | .ite ⟨.eq, .v y, .k c⟩ a r => by
    unfold T.chain
    split
    · rename_i h; subst h
      simp only
      rw [test_run, pick_cons, chain_run y r]
      split <;> rfl
    · rfl
  | .ite ⟨.eq, .v _, .v _⟩ _ _ => rfl
  | .ite ⟨.eq, .k _, _⟩ _ _ => rfl
  | .ite ⟨.gt, _, _⟩ _ _ => rfl
  | .ite ⟨.ge, _, _⟩ _ _ => rfl
  | .ite ⟨.set, _, _⟩ _ _ => rfl
  | .ite ⟨.ne, _, _⟩ _ _ => rfl
  | .ite ⟨.sgt, _, _⟩ _ _ => rfl
  | .ite ⟨.sge, _, _⟩ _ _ => rfl
  | .ite ⟨.lt, _, _⟩ _ _ => rfl
  | .ite ⟨.le, _, _⟩ _ _ => rfl
  | .ite ⟨.slt, _, _⟩ _ _ => rfl
  | .ite ⟨.sle, _, _⟩ _ _ => rfl
  | .ins _ _ => rfl
  | .jmp _ => rfl
  | .join _ _ => rfl
  | .loop _ => rfl
  | .sure _ _ => rfl
  | .acc _ => rfl
  | .fail _ => rfl
end

/-- The numbers increase. -/
abbrev Up (l : List (UInt64 × T)) : Prop := l.Pairwise fun p q => p.1 < q.1

theorem rising_up : ∀ l : List (UInt64 × T), rising l = true → Up l
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | (a, s) :: (b, t) :: l, h => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := rising_up ((b, t) :: l) h.2
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact UInt64.lt_trans h.1 ((List.pairwise_cons.mp ih).1 q hq)

theorem lookup_mem {l : List (UInt64 × T)} (h : l.Pairwise fun p q => p.1 ≠ q.1) (v : UInt64) (a : T) : l.lookup v = some a ↔ (v, a) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨c, b⟩ := p
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases x : v = c
    · subst x
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (rfl | k)
        · rfl
        · exact absurd rfl (h1 (v, a) k)
    · have : (v == c) = false := by simpa using x
      rw [this]; simp only [x, false_and, false_or]; exact ih h2

theorem lookup_perm {l l' : List (UInt64 × T)} (p : l.Perm l') (h : l'.Pairwise fun p q => p.1 ≠ q.1) (v : UInt64) : l.lookup v = l'.lookup v := by
  have h' : l.Pairwise fun p q => p.1 ≠ q.1 := (p.pairwise_iff (fun h => Ne.symm h)).mpr h
  apply Option.ext
  intro a
  rw [lookup_mem h', lookup_mem h]; exact p.mem_iff

theorem lookup_none {l : List (UInt64 × T)} {v : UInt64} (h : ∀ p ∈ l, p.1 ≠ v) : l.lookup v = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, b⟩ := p
    have : (v == c) = false := by simpa using Ne.symm (h (c, b) (by simp))
    simp only [List.lookup_cons, this]
    exact ih fun q hq => h q (by simp [hq])

theorem lookup_app (l r : List (UInt64 × T)) (v : UInt64) : (l ++ r).lookup v = (l.lookup v).or (r.lookup v) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨c, b⟩ := p
    simp only [List.cons_append, List.lookup_cons]
    split
    · rfl
    · exact ih

section
variable (S : Runtime) (N : Nat) (D : List Den) (e : Env) (m : GuestMem)

theorem tree_run (x : Var) (d : T) : ∀ (f : Nat) (l : List (UInt64 × T)), Up l → (tree x d f l).run S N D e m = (pick l d (e x)).run S N D e m
  | f, [], _ => by cases f <;> (simp only [tree]; rfl)
  | f, [(c, a)], _ => by
    have : tree x d f [(c, a)] = .ite ⟨.eq, .v x, .k c⟩ a d := by cases f <;> simp only [tree]
    rw [this, test_run, pick_cons]; split <;> rfl
  | 0, (c, a) :: q :: l, h => by
    have ih := tree_run x d 0 (q :: l) (List.pairwise_cons.mp h).2
    simp only [tree]
    rw [test_run, pick_cons, ih]; split <;> rfl
  | f + 1, p :: q :: l, h => by
    generalize hall : p :: q :: l = all at h
    have unf : tree x d (f + 1) (p :: q :: l) = match all.drop (all.length / 2) with
        | [] => d
        | (c, a) :: r => .ite ⟨.lt, .v x, .k c⟩ (tree x d f (all.take (all.length / 2))) (tree x d f ((c, a) :: r)) := by subst hall; simp only [tree]; rfl
    rw [← hall] at ⊢; rw [unf]; rw [hall]
    have nz : all.length / 2 < all.length := by subst hall; simp only [List.length_cons]; omega
    cases hd : all.drop (all.length / 2) with
    | nil => have := congrArg List.length hd; simp only [List.length_drop, List.length_nil] at this; omega
    | cons c r =>
      obtain ⟨c, a⟩ := c
      have sp : all = all.take (all.length / 2) ++ (c, a) :: r := by rw [← hd]; exact (List.take_append_drop _ _).symm
      rw [sp] at h
      obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp h
      have i1 := tree_run x d f _ h1
      have i2 := tree_run x d f _ h2
      have look : all.lookup (e x) = ((all.take (all.length / 2)).lookup (e x)).or (((c, a) :: r).lookup (e x)) := by
        conv => lhs; rw [sp]
        exact lookup_app _ _ _
      show (T.ite ⟨.lt, .v x, .k c⟩ (tree x d f (all.take (all.length / 2))) (tree x d f ((c, a) :: r))).run S N D e m = _
      rw [less_run]
      by_cases k : e x < c
      · rw [ite_eq_left k, i1]
        have none_ : ((c, a) :: r).lookup (e x) = none := by
          apply lookup_none
          intro q hq z
          rcases List.mem_cons.mp hq with rfl | hq
          · simp only at z; rw [z] at k; exact UInt64.lt_irrefl _ k
          · have := (List.pairwise_cons.mp h2).1 q hq
            rw [z] at this; exact UInt64.lt_irrefl _ (UInt64.lt_trans k this)
        unfold pick; rw [look, none_, Option.or_none]
      · rw [ite_eq_right k, i2]
        have none_ : (all.take (all.length / 2)).lookup (e x) = none := by
          apply lookup_none
          intro q hq z
          have := h3 q hq (c, a) (by simp)
          rw [z] at this; exact k this
        unfold pick; rw [look, none_, Option.none_or]

theorem branchy_run (t : T) : t.branchy.run S N D e m = t.run S N D e m := by
  unfold T.branchy
  split
  · rename_i x c a b
    simp only
    split
    · rename_i h
      have up := rising_up _ h.2.2
      rw [tree_run S N D e m x _ _ _ up, chain_run S N D e m x (.ite ⟨.eq, .v x, .k c⟩ a b)]
      unfold pick
      rw [lookup_perm (List.mergeSort_perm _ _).symm (up.imp fun h => UInt64.ne_of_lt h)]
    · rfl
  · rfl
end

/-- **Trees for chains.** -/
theorem T.trees_run (S : Runtime) (N : Nat) : ∀ (t : T) (o : Option Var) (D : List Den), (t.trees o).run S N D = t.run S N D
  | .ins i k, o, D => by funext e m; simp only [T.trees, T.run, k.trees_run S N none D]
  | .ite c t f, o, D => by
    have h : ∀ y, (T.ite c (t.trees none) (f.trees y)).run S N D = (T.ite c t f).run S N D := fun y => by
      funext e m; simp only [T.run, t.trees_run S N none D, f.trees_run S N y D]
    simp only [T.trees]
    split
    · exact h _
    · funext e m; rw [branchy_run]; exact congrFun (congrFun (h _) e) m
  | .join b k, o, D => by simp only [T.trees, T.run, b.trees_run S N none D, k.trees_run S N none]
  | .loop b, o, D => by simp only [T.trees, T.run]; congr 1; funext x; exact b.trees_run S N none _
  | .sure c k, o, D => by funext e m; simp only [T.trees, T.run, k.trees_run S N none D]
  | .jmp _, _, _ => rfl
  | .acc _, _, _ => rfl
  | .fail _, _, _ => rfl

end SolanaLift.Surface
