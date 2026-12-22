-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# Who a batch pays

A transaction's digest is of its salt, its exits and its accounts, and every leg's statement begins with that digest. So the
exits of a run are of two kinds alone: a deposit paid back to the address it was for, and the exits a transaction's digest
names, all of them, in its order (`step_pays`). A digest names one list of exits (`names_one`): who orders the batch cannot pay
another, or another amount, on a signature given for this one.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- The blocks of `owed H l` were asked. -/
def OwedIn (H : Comp) (Q : Asked) : List (Dg × Word) → Prop
  | [] => True
  | (to, n) :: l => Q ⟨8#64, n, 0#64, 0#64⟩ (owed H l) ∧ Q to (H ⟨8#64, n, 0#64, 0#64⟩ (owed H l)) ∧ OwedIn H Q l

theorem owed_inj (nb : ¬ Broken H Q) : ∀ {l m : List (Dg × Word)}, OwedIn H Q l → OwedIn H Q m → owed H l = owed H m → l = m
  | [], [], _, _, _ => rfl
  | [], (_, _) :: _, _, hm, e => absurd e.symm (block_ne_zero nb hm.2.1)
  | (_, _) :: _, [], hl, _, e => absurd e (block_ne_zero nb hl.2.1)
  | (a, n) :: l, (b, k) :: m, hl, hm, e => by
    obtain ⟨rfl, e₁⟩ := block_inj nb hl.2.1 hm.2.1 e
    obtain ⟨e₂, e₃⟩ := block_inj nb hl.1 hm.1 e₁
    obtain rfl : n = k := by simpa using e₂
    rw [owed_inj nb hl.2.2 hm.2.2 e₃]

/-- The transaction with the digest `tx` pays `xs`. -/
def Pays (H : Comp) (Q : Asked) (tx : Dg) (xs : List (Dg × Word)) : Prop :=
  ∃ (s : Dg) (ks : List Dg), tx = chain H (H s (owed H xs) :: ks) ∧ ChainIn H Q Dg.zero (H s (owed H xs) :: ks) ∧ Q s (owed H xs) ∧ OwedIn H Q xs

/-- **A digest names one list of exits.** -/
theorem names_one (nb : ¬ Broken H Q) {tx : Dg} {xs ys : List (Dg × Word)} (h : Pays H Q tx xs) (h' : Pays H Q tx ys) : xs = ys := by
  obtain ⟨s, ks, e, q, qs, qo⟩ := h
  obtain ⟨s', ks', e', q', qs', qo'⟩ := h'
  have t := (List.cons.inj (chain_eq nb q q' (e.symm.trans e'))).1
  exact owed_inj nb qo qo' (block_inj nb qs qs' t).2

/-- What is paid at one stroke: a deposit's return, or all that a transaction names. -/
def PaidBy (H : Comp) (Q : Asked) (ds : List (Dg × Word)) (xs : List (Dg × Word)) : Prop :=
  (∃ e ∈ ds, xs = [e]) ∨ ∃ tx, Pays H Q tx xs

theorem PaidBy.mono {ds ds' xs : List (Dg × Word)} (h : PaidBy H Q ds xs) (sub : ∀ e ∈ ds, e ∈ ds') : PaidBy H Q ds' xs :=
  h.imp (fun ⟨e, m, q⟩ => ⟨e, sub e m, q⟩) id

/-- From between two actions, a run pays by strokes. Inside a transaction, it first pays what is owed, and the accounts still
to come complete the digest. -/
theorem run_pays {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    (c.op = 0#64 → ∃ ps : List (List (Dg × Word)), x.exits = ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q x.deposits xs) ∧
    (c.op ≠ 0#64 → ∃ (left : List (Dg × Word)) (ks : List Dg) (ps : List (List (Dg × Word))), c.pay = owed H left ∧ OwedIn H Q left ∧
      c.tx = chainFrom H c.nm ks ∧ ChainIn H Q c.nm ks ∧ x.exits = left ++ ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q x.deposits xs) := by
  induction run with
  | halt c idle _ _ => exact ⟨fun _ => ⟨[], rfl, fun _ m => by cases m⟩, fun b => absurd idle b⟩
  | @more k k' c c' x y r step rest ih =>
    have up : ∀ {xs}, PaidBy H Q y.deposits xs → PaidBy H Q (x.add y).deposits xs := fun h => h.mono fun _ m => List.mem_append_right _ m
    -- An action that pays nothing.
    have plain : c'.op = 0#64 → x.exits = [] →
        ∃ ps : List (List (Dg × Word)), (x.add y).exits = ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q (x.add y).deposits xs := fun o e => by
      obtain ⟨ps, h, all⟩ := ih.1 o
      exact ⟨ps, by simp only [Left.add, e, List.nil_append, h], fun xs m => up (all xs m)⟩
    -- An item of a transaction that leaves what is owed, after which `ks'` more accounts are touched.
    have inside : ∀ {ks' : List Dg}, c'.op ≠ 0#64 → x.exits = [] → c'.pay = c.pay → c'.tx = c.tx → c'.nm = chainFrom H c.nm ks' → ChainIn H Q c.nm ks' →
        ∃ (left : List (Dg × Word)) (ks : List Dg) (ps : List (List (Dg × Word))), c.pay = owed H left ∧ OwedIn H Q left ∧
          c.tx = chainFrom H c.nm ks ∧ ChainIn H Q c.nm ks ∧ (x.add y).exits = left ++ ps.flatten ∧
          ∀ xs ∈ ps, PaidBy H Q (x.add y).deposits xs := fun {ks'} o e ep et en qn => by
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 o
      rw [en] at h₃ h₄
      exact ⟨left, ks' ++ ks, ps, ep ▸ h₁, h₂, by rw [chainFrom_append, ← et]; exact h₃, ChainIn.append.2 ⟨qn, h₄⟩,
        by simp only [Left.add, e, List.nil_append, h₅], fun xs m => up (all xs m)⟩
    cases step with
    | tick _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | deposit _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | credit _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | create _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | register _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | upgrade _ _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | refund _ k j x' m fl cm pt r' n idle =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨ps, h, all⟩ := ih.1 idle
      refine ⟨[(k, n)] :: ps, by simp only [Left.add, h, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨(k, n), List.mem_append_left _ List.mem_cons_self, rfl⟩
      · exact up (all xs m)
    | begin _ tx s pay idle hs hn he =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 (by simp)
      simp only at h₁ h₃ h₄
      subst h₁
      refine ⟨left :: ps, by simp only [Left.add, List.nil_append, h₅, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr ⟨tx, s, ks, h₃, ChainIn.append (l := [_]).2 ⟨hn, h₄⟩, hs, h₂⟩
      · exact up (all xs m)
    | write _ k _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ _ _ _ _ _ _ _ hn =>
      have b : c.op ≠ 0#64 := by rw [first]; decide
      exact ⟨fun o => absurd o b, fun _ => inside (ks' := [k]) b rfl rfl rfl rfl ⟨hn, trivial⟩⟩
    | leg _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened _ _ _ _ _ _ _ _ _ hn =>
      exact ⟨fun o => absurd o opened, fun _ => inside (ks' := [k]) (by simp) rfl rfl rfl rfl ⟨hn, trivial⟩⟩
    | exit _ to rest n opened _ _ _ hp owes _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 opened
      simp only at h₁
      subst h₁
      exact ⟨(to, n) :: left, ks, ps, owes, ⟨hp.1, hp.2, h₂⟩, h₃, h₄, by simp only [Left.add, h₅, List.cons_append, List.nil_append],
        fun xs m => up (all xs m)⟩
    | finish _ fee done' opened _ _ _ _ _ named paid _ _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨ps, h, all⟩ := ih.1 rfl
      exact ⟨[], [], ps, paid, trivial, named.symm, trivial, by simp only [Left.add, h], fun xs m => up (all xs m)⟩

/-- **Every exit of a batch is one its transactions' digests name, or a deposit's return.** -/
theorem step_pays {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) :
    ∃ ps : List (List (Dg × Word)), x.exits = ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q x.deposits xs := by
  obtain ⟨_, _, op, _, _, _, _, run⟩ := h
  exact (run_pays run).1 op

/-- **An exit turned to another recipient changes the transaction**: under one digest the first exit's recipient is one. -/
#tooth tooth_a_redirected_exit : ¬ Broken H Q → ∀ {tx to thief : Dg} {n : Word} {xs : List (Dg × Word)}, to ≠ thief →
    Pays H Q tx ((to, n) :: xs) → ¬ Pays H Q tx ((thief, n) :: xs) := by
  intro nb tx to thief n xs ne h h'
  have := (List.cons.inj (names_one nb h h')).1
  exact ne (congrArg Prod.fst this)

#assert_std_axioms owed_inj names_one run_pays step_pays tooth_a_redirected_exit

end PanZk.Zkvm.SolanaSquared.Book
