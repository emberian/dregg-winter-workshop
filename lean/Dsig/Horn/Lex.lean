/-! # Lexicographic order on rank tuples

Progress measures (`Dsig.Horn.Parity`) rank positions by tuples of naturals, most significant
component first, compared lexicographically on a prefix. This file has the order facts the
soundness argument needs and nothing else:

* `LexLe.take`: comparing whole tuples bounds every prefix comparison.
* `no_lex_descent`: a sequence of equal-length tuples that is eventually non-increasing cannot
  strictly decrease infinitely often. Components are unbounded naturals; no packing is needed.
* `exists_lex_min`: a nonempty set of tuples of one length has a least element. -/
namespace Dsig.Horn.Lex

set_option autoImplicit false

def LexLt : List Nat → List Nat → Prop
  | a :: as, b :: bs => a < b ∨ (a = b ∧ LexLt as bs)
  | _, _ => False

def LexLe (a b : List Nat) : Prop := LexLt a b ∨ a = b

theorem lexLt_irrefl : ∀ a : List Nat, ¬ LexLt a a
  | [] => fun h => h
  | x :: xs => fun h => by
    rcases h with h | ⟨-, h⟩
    · exact Nat.lt_irrefl x h
    · exact lexLt_irrefl xs h

theorem lexLt_trans : ∀ {a b c : List Nat}, LexLt a b → LexLt b c → LexLt a c
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, lexLt_trans h1 h2⟩
  | [], _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem lexLe_refl (a : List Nat) : LexLe a a := Or.inr rfl

theorem lexLe_trans {a b c : List Nat} (h1 : LexLe a b) (h2 : LexLe b c) : LexLe a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lexLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lexLt_of_lt_of_le {a b c : List Nat} (h1 : LexLt a b) (h2 : LexLe b c) : LexLt a c := by
  rcases h2 with h2 | rfl
  · exact lexLt_trans h1 h2
  · exact h1

theorem lexLt_of_le_of_lt {a b c : List Nat} (h1 : LexLe a b) (h2 : LexLt b c) : LexLt a c := by
  rcases h1 with h1 | rfl
  · exact lexLt_trans h1 h2
  · exact h2

/-- Agreeing before position `i` and smaller at `i` is lexicographically smaller. -/
theorem lexLt_of_prefix (pre : List Nat) {x y : Nat} (h : x < y) (as bs : List Nat) :
    LexLt (pre ++ x :: as) (pre ++ y :: bs) := by
  induction pre with
  | nil => exact Or.inl h
  | cons p ps ih => exact Or.inr ⟨rfl, ih⟩

/-- Comparing whole tuples bounds every prefix comparison. -/
theorem LexLe.take : ∀ {a b : List Nat} (k : Nat), LexLe a b → LexLe (a.take k) (b.take k)
  | _, _, 0, _ => Or.inr rfl
  | [], b, k + 1, h => by
    rcases h with h | rfl
    · exact h.elim
    · exact Or.inr rfl
  | x :: xs, [], k + 1, h => by
    rcases h with h | h
    · exact h.elim
    · exact absurd h (List.cons_ne_nil _ _)
  | x :: xs, y :: ys, k + 1, h => by
    rcases h with (h | ⟨rfl, h⟩) | h
    · exact Or.inl (Or.inl h)
    · rcases LexLe.take k (Or.inl h) with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · simp only [List.take_succ_cons, h']; exact Or.inr rfl
    · cases h; exact Or.inr rfl

theorem LexLt.le {a b : List Nat} (h : LexLt a b) : LexLe a b := Or.inl h

theorem lexLe_head {x y : Nat} {xs ys : List Nat} (h : LexLe (x :: xs) (y :: ys)) : x ≤ y := by
  rcases h with (h | ⟨rfl, -⟩) | h
  · exact Nat.le_of_lt h
  · exact Nat.le_refl _
  · cases h; exact Nat.le_refl _

theorem lexLe_tail {x : Nat} {xs ys : List Nat} (h : LexLe (x :: xs) (x :: ys)) : LexLe xs ys := by
  rcases h with (h | ⟨-, h⟩) | h
  · exact absurd h (Nat.lt_irrefl x)
  · exact Or.inl h
  · cases h; exact Or.inr rfl

theorem lexLt_tail {x : Nat} {xs ys : List Nat} (h : LexLt (x :: xs) (x :: ys)) : LexLt xs ys := by
  rcases h with h | ⟨-, h⟩
  · exact absurd h (Nat.lt_irrefl x)
  · exact h

/-! ## No infinite descent -/

/-- A natural sequence that is non-increasing from `n0` on is eventually constant. -/
theorem eventually_const (f : Nat → Nat) (n0 : Nat) (hmono : ∀ n, n0 ≤ n → f (n + 1) ≤ f n) :
    ∃ n1, n0 ≤ n1 ∧ ∀ n, n1 ≤ n → f n = f n1 := by
  -- strong induction on the value at the start
  suffices ∀ v n0, f n0 = v → (∀ n, n0 ≤ n → f (n + 1) ≤ f n) →
      ∃ n1, n0 ≤ n1 ∧ ∀ n, n1 ≤ n → f n = f n1 from this _ n0 rfl hmono
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro n0 hv hmono
    have hle : ∀ j, f (n0 + j) ≤ f n0 := by
      intro j
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ihj => exact Nat.le_trans (hmono (n0 + j) (Nat.le_add_right _ _)) ihj
    by_cases hdrop : ∃ m, n0 ≤ m ∧ f m < f n0
    · obtain ⟨m, hm, hlt⟩ := hdrop
      obtain ⟨n1, hn1, hc⟩ := ih (f m) (hv ▸ hlt) m rfl fun n hn => hmono n (Nat.le_trans hm hn)
      exact ⟨n1, Nat.le_trans hm hn1, hc⟩
    · refine ⟨n0, Nat.le_refl _, fun n hn => ?_⟩
      have := hle (n - n0)
      rw [Nat.add_sub_cancel' hn] at this
      have : ¬ f n < f n0 := fun h => hdrop ⟨n, hn, h⟩
      omega

/-- A sequence of length-`k` tuples, lexicographically non-increasing from `n0` on, does not
strictly decrease infinitely often. -/
theorem no_lex_descent : ∀ (k : Nat) (s : Nat → List Nat) (n0 : Nat),
    (∀ n, (s n).length = k) → (∀ n, n0 ≤ n → LexLe (s (n + 1)) (s n)) →
    (∀ n, ∃ m, n ≤ m ∧ LexLt (s (m + 1)) (s m)) → False
  | 0, s, _, hlen, _, hinf => by
    obtain ⟨m, -, hm⟩ := hinf 0
    have h0 := List.length_eq_zero_iff.1 (hlen m)
    have h1 := List.length_eq_zero_iff.1 (hlen (m + 1))
    rw [h0, h1] at hm
    exact hm
  | k + 1, s, n0, hlen, hle, hinf => by
    have hcons : ∀ n, ∃ x xs, s n = x :: xs := fun n => by
      cases h : s n with
      | nil => have := hlen n; rw [h] at this; cases this
      | cons x xs => exact ⟨x, xs, rfl⟩
    let hd : Nat → Nat := fun n => (s n).headD 0
    let tl : Nat → List Nat := fun n => (s n).tail
    have hs : ∀ n, s n = hd n :: tl n := fun n => by
      obtain ⟨x, xs, h⟩ := hcons n
      simp [hd, tl, h]
    have hmono : ∀ n, n0 ≤ n → hd (n + 1) ≤ hd n := fun n hn => by
      have := hle n hn
      rw [hs n, hs (n + 1)] at this
      exact lexLe_head this
    obtain ⟨n1, hn1, hconst⟩ := eventually_const hd n0 hmono
    refine no_lex_descent k tl n1 (fun n => ?_) (fun n hn => ?_) (fun n => ?_)
    · have := hlen n; rw [hs n] at this; simpa using this
    · have h := hle n (Nat.le_trans hn1 hn)
      rw [hs n, hs (n + 1), hconst n hn, hconst (n + 1) (Nat.le_succ_of_le hn)] at h
      exact lexLe_tail h
    · obtain ⟨m, hm, hlt⟩ := hinf (max n n1)
      refine ⟨m, Nat.le_trans (Nat.le_max_left _ _) hm, ?_⟩
      have hm1 : n1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      rw [hs m, hs (m + 1), hconst m hm1, hconst (m + 1) (Nat.le_succ_of_le hm1)] at hlt
      exact lexLt_tail hlt

/-! ## Least elements -/

theorem exists_min_nat (p : Nat → Prop) (h : ∃ n, p n) : ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlow : ∃ k, k < n ∧ p k
    · obtain ⟨k, hk, hpk⟩ := hlow
      exact ih k hk hpk
    · exact ⟨n, hn, fun k hk => Nat.le_of_not_lt fun hlt => hlow ⟨k, hlt, hk⟩⟩

/-- A nonempty set of length-`d` tuples has a lexicographically least element. -/
theorem exists_lex_min : ∀ (d : Nat) (P : List Nat → Prop), (∀ x, P x → x.length = d) →
    (∃ x, P x) → ∃ m, P m ∧ ∀ x, P x → LexLe m x
  | 0, P, hlen, ⟨x, hx⟩ => by
    refine ⟨x, hx, fun y hy => ?_⟩
    rw [List.length_eq_zero_iff.1 (hlen x hx), List.length_eq_zero_iff.1 (hlen y hy)]
    exact Or.inr rfl
  | d + 1, P, hlen, ⟨x, hx⟩ => by
    have hcons : ∀ y, P y → ∃ h t, y = h :: t := fun y hy => by
      cases y with
      | nil => have := hlen _ hy; cases this
      | cons h t => exact ⟨h, t, rfl⟩
    obtain ⟨h0, ⟨y0, hy0, hh0⟩, hmin⟩ :=
      exists_min_nat (fun h => ∃ y, P y ∧ y.headD 0 = h) ⟨_, x, hx, rfl⟩
    obtain ⟨t0, hP0, ht0⟩ := exists_lex_min d (fun t => P (h0 :: t))
      (fun t ht => by have := hlen _ ht; simpa using this)
      ⟨y0.tail, by obtain ⟨h, t, rfl⟩ := hcons y0 hy0; simp at hh0; subst hh0; exact hy0⟩
    refine ⟨h0 :: t0, hP0, fun y hy => ?_⟩
    obtain ⟨h, t, rfl⟩ := hcons y hy
    have hle : h0 ≤ h := hmin h ⟨_, hy, rfl⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inl (Or.inl hlt)
    · rcases ht0 t hy with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · rw [h']; exact Or.inr rfl

end Dsig.Horn.Lex
