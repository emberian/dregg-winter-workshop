-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# Who a batch pays

A transaction's digest is of its salt, its exits and its accounts, and every leg's statement begins with that digest. So the
exits of a run are of two kinds alone: a deposit paid back to the address it was for, lamports or tokens, and the exits a transaction's digest
names, all of them, in its order (`step_pays`). A digest names one list of exits (`names_one`): who orders the batch cannot pay
another, or another amount, on a signature given for this one.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- The blocks of `owed H l` were asked. -/
def OwedIn (H : Comp) (Q : Asked) : List Crossing → Prop
  | [] => True
  | x :: l => Q ⟨8#64, x.n, x.kind, 0#64⟩ (owed H l) ∧ Q x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ (owed H l)) ∧
      Q x.to (H x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ (owed H l))) ∧ OwedIn H Q l

theorem owed_inj (nb : ¬ Broken H Q) : ∀ {l m : List Crossing}, OwedIn H Q l → OwedIn H Q m → owed H l = owed H m → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hm, e => absurd e.symm (block_ne_zero nb hm.2.2.1)
  | _ :: _, [], hl, _, e => absurd e (block_ne_zero nb hl.2.2.1)
  | ⟨a, n, f, d⟩ :: l, ⟨b, k, g, c⟩ :: m, hl, hm, e => by
    obtain ⟨h₁, e₁⟩ := block_inj nb hl.2.2.1 hm.2.2.1 e
    obtain ⟨h₂, e₂⟩ := block_inj nb hl.2.1 hm.2.1 e₁
    obtain ⟨h₃, e₃⟩ := block_inj nb hl.1 hm.1 e₂
    simp only [Dg.mk.injEq, and_true, true_and] at h₁ h₂ h₃
    obtain ⟨rfl, rfl⟩ := h₃
    subst h₁ h₂
    rw [owed_inj nb hl.2.2.2 hm.2.2.2 e₃]

/-- The transaction with the digest `tx` pays `xs`. -/
def Pays (H : Comp) (Q : Asked) (tx : Dg) (xs : List Crossing) : Prop :=
  ∃ (s : Dg) (ks : List Dg), tx = chain H (H s (owed H xs) :: ks) ∧ ChainIn H Q Dg.zero (H s (owed H xs) :: ks) ∧ Q s (owed H xs) ∧ OwedIn H Q xs

/-- **A digest names one list of exits.** -/
theorem names_one (nb : ¬ Broken H Q) {tx : Dg} {xs ys : List Crossing} (h : Pays H Q tx xs) (h' : Pays H Q tx ys) : xs = ys := by
  obtain ⟨s, ks, e, q, qs, qo⟩ := h
  obtain ⟨s', ks', e', q', qs', qo'⟩ := h'
  have t := (List.cons.inj (chain_eq nb q q' (e.symm.trans e'))).1
  exact owed_inj nb qo qo' (block_inj nb qs qs' t).2

/-- What is paid at one stroke: an entry given back to whom it names, fees for whoever settles the batch, or all that a transaction names. -/
def PaidBy (H : Comp) (Q : Asked) (ds : List Crossing) (xs : List Crossing) : Prop :=
  (∃ e ∈ ds, ∃ back what i, Q back what ∧ e.data = carried H back what ∧ (xs = [givenBack back e.n i] ∨ e.token = true ∧ xs = [⟨back, e.n, e.kind, what⟩])) ∨
    (∃ n, xs = [⟨settlerName, n, kValue, Dg.zero⟩]) ∨ ∃ tx, Pays H Q tx xs

theorem PaidBy.mono {ds ds' xs : List Crossing} (h : PaidBy H Q ds xs) (sub : ∀ e ∈ ds, e ∈ ds') : PaidBy H Q ds' xs :=
  h.imp (fun ⟨e, m, q⟩ => ⟨e, sub e m, q⟩) id

/-- From between two actions, a run pays by strokes. Inside a transaction, it first pays what is owed, and the accounts still
to come complete the digest. -/
theorem run_pays {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    (c.op = 0#64 → ∃ ps : List (List Crossing), x.exits = ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q x.deposits xs) ∧
    (c.op ≠ 0#64 → ∃ (left : List Crossing) (ks : List Dg) (ps : List (List Crossing)), c.pay = owed H left ∧ OwedIn H Q left ∧
      c.tx = chainFrom H c.nm ks ∧ ChainIn H Q c.nm ks ∧ x.exits = left ++ ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q x.deposits xs) := by
  induction run with
  | halt c idle _ _ => exact ⟨fun _ => ⟨[], rfl, fun _ m => by cases m⟩, fun b => absurd idle b⟩
  | @more k k' c c' x y r step rest ih =>
    have up : ∀ {xs}, PaidBy H Q y.deposits xs → PaidBy H Q (x.add y).deposits xs := fun h => h.mono fun _ m => List.mem_append_right _ m
    -- An action that pays nothing.
    have plain : c'.op = 0#64 → x.exits = [] →
        ∃ ps : List (List Crossing), (x.add y).exits = ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q (x.add y).deposits xs := fun o e => by
      obtain ⟨ps, h, all⟩ := ih.1 o
      exact ⟨ps, by simp only [Left.add, e, List.nil_append, h], fun xs m => up (all xs m)⟩
    -- An item of a transaction that leaves what is owed, after which `ks'` more accounts are touched.
    have inside : ∀ {ks' : List Dg}, c'.op ≠ 0#64 → x.exits = [] → c'.pay = c.pay → c'.tx = c.tx → c'.nm = chainFrom H c.nm ks' → ChainIn H Q c.nm ks' →
        ∃ (left : List Crossing) (ks : List Dg) (ps : List (List Crossing)), c.pay = owed H left ∧ OwedIn H Q left ∧
          c.tx = chainFrom H c.nm ks ∧ ChainIn H Q c.nm ks ∧ (x.add y).exits = left ++ ps.flatten ∧
          ∀ xs ∈ ps, PaidBy H Q (x.add y).deposits xs := fun {ks'} o e ep et en qn => by
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 o
      rw [en] at h₃ h₄
      exact ⟨left, ks' ++ ks, ps, ep ▸ h₁, h₂, by rw [chainFrom_append, ← et]; exact h₃, ChainIn.append.2 ⟨qn, h₄⟩,
        by simp only [Left.add, e, List.nil_append, h₅], fun xs m => up (all xs m)⟩
    cases step with
    | tick _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | deposit _ _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | credit _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | arrive _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | create _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | register _ _ _ idle | mint _ _ _ idle | bridge _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | upgrade _ _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | draw _ n idle =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨ps, h, all⟩ := ih.1 idle
      refine ⟨[⟨settlerName, n, kValue, Dg.zero⟩] :: ps, by simp only [Left.add, h, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr (.inl ⟨n, rfl⟩)
      · exact up (all xs m)
    | bounce _ k back what n _ _ idle _ _ hd _ _ _ =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨ps, h, all⟩ := ih.1 idle
      refine ⟨[givenBack back n c.inbox] :: ps, by simp only [Left.add, h, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨_, List.mem_append_left _ List.mem_cons_self, back, what, c.inbox, hd, rfl, .inl rfl⟩
      · exact up (all xs m)
    | tokens _ k back mint n kind token _ idle _ hd =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨ps, h, all⟩ := ih.1 idle
      refine ⟨[⟨back, n, kind, mint⟩] :: ps, by simp only [Left.add, h, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨_, List.mem_append_left _ List.mem_cons_self, back, mint, c.inbox, hd, rfl, .inr ⟨Crossing.token_iff.2 token, rfl⟩⟩
      · exact up (all xs m)
    | bring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idle => exact ⟨fun _ => plain idle rfl, fun b => absurd idle b⟩
    | call _ _ _ _ _ _ s tx pay _ _ idle _ _ _ _ _ _ _ _ _ _ hs hn _ =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 (by simp)
      simp only at h₁ h₃ h₄
      subst h₁
      refine ⟨left :: ps, by simp only [Left.add, List.nil_append, h₅, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr (.inr ⟨tx, s, ks, h₃, ChainIn.append (l := [_]).2 ⟨hn, h₄⟩, hs, h₂⟩)
      · exact up (all xs m)
    | begin _ tx s pay idle hs hn he =>
      refine ⟨fun _ => ?_, fun b => absurd idle b⟩
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 (by simp)
      simp only at h₁ h₃ h₄
      subst h₁
      refine ⟨left :: ps, by simp only [Left.add, List.nil_append, h₅, List.flatten_cons], fun xs m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr (.inr ⟨tx, s, ks, h₃, ChainIn.append (l := [_]).2 ⟨hn, h₄⟩, hs, h₂⟩)
      · exact up (all xs m)
    | write _ k _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ _ _ _ _ _ _ _ hn =>
      have b : c.op ≠ 0#64 := by rw [first]; decide
      exact ⟨fun o => absurd o b, fun _ => inside (ks' := [k]) b rfl rfl rfl rfl ⟨hn, trivial⟩⟩
    | leg _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened _ _ _ _ _ _ _ _ _ _ _ _ _ hn =>
      exact ⟨fun o => absurd o opened, fun _ => inside (ks' := [k]) (by simp) rfl rfl rfl rfl ⟨hn, trivial⟩⟩
    | exit _ e rest opened _ _ _ _ _ _ hp owes _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 opened
      simp only at h₁
      subst h₁
      exact ⟨e :: left, ks, ps, owes, ⟨hp.1, hp.2.1, hp.2.2, h₂⟩, h₃, h₄, by simp only [Left.add, h₅, List.cons_append, List.nil_append],
        fun xs m => up (all xs m)⟩
    | send _ e rest _ _ opened _ _ _ _ _ _ hp owes _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨left, ks, ps, h₁, h₂, h₃, h₄, h₅, all⟩ := ih.2 opened
      simp only at h₁
      subst h₁
      exact ⟨e :: left, ks, ps, owes, ⟨hp.1, hp.2.1, hp.2.2, h₂⟩, h₃, h₄, by simp only [Left.add, h₅, List.cons_append, List.nil_append],
        fun xs m => up (all xs m)⟩
    | finish _ fee done' opened _ _ _ _ _ _ named paid _ _ =>
      refine ⟨fun o => absurd o opened, fun _ => ?_⟩
      obtain ⟨ps, h, all⟩ := ih.1 rfl
      exact ⟨[], [], ps, paid, trivial, named.symm, trivial, by simp only [Left.add, h], fun xs m => up (all xs m)⟩

/-- **Every exit of a batch is one its transactions' digests name, a deposit's return, or fees for whoever settles it.** -/
theorem step_pays {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) :
    ∃ ps : List (List Crossing), x.exits = ps.flatten ∧ ∀ xs ∈ ps, PaidBy H Q x.deposits xs := by
  obtain ⟨_, _, op, _, _, _, _, run⟩ := h
  exact (run_pays run).1 op

/-- **An exit turned to another recipient changes the transaction**: under one digest the first exit's recipient is one. -/
#tooth tooth_a_redirected_exit : ¬ Broken H Q → ∀ {tx to thief data : Dg} {n kind : Word} {xs : List Crossing}, to ≠ thief →
    Pays H Q tx (⟨to, n, kind, data⟩ :: xs) → ¬ Pays H Q tx (⟨thief, n, kind, data⟩ :: xs) := by
  intro nb tx to thief data n kind xs ne h h'
  have := (List.cons.inj (names_one nb h h')).1
  exact ne (congrArg Crossing.to this)

/-- **What becomes of every call a batch takes**: it goes back, or the transaction that its own message is ran, and the batch claims the evidence
of what it did. `tx` is of the salt `s`, which is the message's, and the evidence says that it was ordered. -/
def Answered (H : Comp) (Q : Asked) (x : Left) (e : Crossing) : Prop :=
  ∃ back s, Q back s ∧ e.data = carried H back s ∧ ((∃ i, givenBack back e.n i ∈ x.exits) ∨
    ∃ (tx pay : Dg) (ks l : List Dg) (fee slot : Word), tx = chain H (H s pay :: ks) ∧
      H (chainFrom H (chain H [tx, posted]) l) (evEnd fee slot) ∈ x.claims)

theorem Answered.mono {x y : Left} {e : Crossing} (h : Answered H Q y e) : Answered H Q (x.add y) e := by
  obtain ⟨b, s, q, d, h⟩ := h
  refine ⟨b, s, q, d, h.imp (fun ⟨i, m⟩ => ⟨i, List.mem_append_right _ m⟩) ?_⟩
  rintro ⟨tx, pay, ks, l, fee, slot, t, m⟩
  exact ⟨tx, pay, ks, l, fee, slot, t, List.mem_append_right _ m⟩

theorem run_answers {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    (∀ e ∈ x.deposits, e.kind = kCall → Answered H Q x e) ∧
    (c.op ≠ 0#64 → ∃ (ks l : List Dg) (fee slot : Word), c.tx = chainFrom H c.nm ks ∧
      (c.wr = 1#64 ∨ c.wr = 2#64 → H (chainFrom H c.ev l) (evEnd fee slot) ∈ x.claims)) := by
  induction run with
  | halt c idle _ _ => exact ⟨fun _ m => by (cases m), fun b => absurd idle b⟩
  | @more k k' c c' x y r step rest ih =>
    -- An item that takes no call.
    have none_ : (∀ e ∈ x.deposits, e.kind ≠ kCall) → ∀ e ∈ (x.add y).deposits, e.kind = kCall → Answered H Q (x.add y) e := fun h e m k =>
      (List.mem_append.1 m).elim (fun m => absurd k (h e m)) fun m => (ih.1 e m k).mono
    -- An item of a transaction.
    have inside : ∀ {ks' l' : List Dg}, c'.op ≠ 0#64 → c'.tx = c.tx → c'.nm = chainFrom H c.nm ks' → c'.ev = chainFrom H c.ev l' →
        (c.wr = 1#64 ∨ c.wr = 2#64 → c'.wr = 1#64 ∨ c'.wr = 2#64) → ∃ (ks l : List Dg) (fee slot : Word), c.tx = chainFrom H c.nm ks ∧
          (c.wr = 1#64 ∨ c.wr = 2#64 → H (chainFrom H c.ev l) (evEnd fee slot) ∈ (x.add y).claims) := fun {ks' l'} o et en ee ew => by
      obtain ⟨ks, l, fee, slot, t, m⟩ := ih.2 o
      rw [en] at t; rw [ee] at m
      exact ⟨ks' ++ ks, l' ++ l, fee, slot, by rw [chainFrom_append, ← et]; exact t,
        fun w => List.mem_append_right _ (by rw [chainFrom_append]; exact m (ew w))⟩
    cases step with
    | tick _ idle | create _ _ _ _ _ _ _ _ _ _ idle | register _ _ _ idle | mint _ _ _ idle | bridge _ _ _ _ idle | draw _ _ idle | upgrade _ _ _ _ _ _ _ _ _ _ _ idle =>
      exact ⟨none_ (fun _ m => by cases m), fun b => absurd idle b⟩
    | deposit _ _ _ _ _ _ _ _ _ _ _ idle | credit _ _ _ _ _ _ _ _ idle =>
      exact ⟨none_ (fun _ m => by rw [List.mem_singleton.1 m]; exact show kValue ≠ kCall by decide), fun b => absurd idle b⟩
    | arrive _ _ _ _ _ _ _ _ idle =>
      exact ⟨none_ (fun _ m => by rw [List.mem_singleton.1 m]; exact show kAccount ≠ kCall by decide), fun b => absurd idle b⟩
    | tokens _ _ _ _ _ kind token _ idle | bring _ _ _ _ _ _ _ _ _ _ _ _ kind token _ idle =>
      exact ⟨none_ (fun _ m => by rw [List.mem_singleton.1 m]; exact fun e : kind = kCall => absurd (e ▸ token) (by decide)), fun b => absurd idle b⟩
    | bounce _ k back s n _ _ idle _ _ hd _ _ _ =>
      refine ⟨fun e m kd => ?_, fun b => absurd idle b⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨back, s, hd, rfl, .inl ⟨_, List.mem_append_left _ List.mem_cons_self⟩⟩
      · exact (ih.1 e m kd).mono
    | call _ k _ _ _ back s tx pay _ n idle _ _ _ _ _ _ _ _ _ hd _ _ _ =>
      refine ⟨fun e m kd => ?_, fun b => absurd idle b⟩
      rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨ks, l, fee, slot, t, m⟩ := ih.2 (by simp)
        exact ⟨back, s, hd, rfl, .inr ⟨tx, pay, ks, l, fee, slot, t, List.mem_append_right _ (m (.inr rfl))⟩⟩
      · exact (ih.1 e m kd).mono
    | begin _ _ _ _ idle => exact ⟨none_ (fun _ m => by cases m), fun b => absurd idle b⟩
    | write _ k _ _ _ _ _ _ _ _ _ _ _ first =>
      exact ⟨none_ (fun _ m => by cases m), fun b => inside (ks' := [k]) b rfl rfl rfl fun _ => .inl rfl⟩
    | leg _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened =>
      exact ⟨none_ (fun _ m => by cases m), fun _ => inside (ks' := [k]) (by simp) rfl rfl rfl id⟩
    | send _ _ _ _ _ opened => exact ⟨none_ (fun _ m => by cases m), fun _ => inside (ks' := []) opened rfl rfl rfl id⟩
    | exit _ _ _ opened => exact ⟨none_ (fun _ m => by cases m), fun _ => inside (ks' := []) opened rfl rfl rfl id⟩
    | finish _ fee done' opened _ ran _ _ _ _ named =>
      refine ⟨none_ (fun _ m => by cases m), fun _ => ⟨[], [], fee, c.slot, named.symm, fun w => List.mem_append_left _ ?_⟩⟩
      have w := w.resolve_right ran
      simp only [w, ite_true]; exact List.mem_cons_self

/-- **Every call a batch takes is answered in it.** -/
theorem calls_answered {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) : ∀ e ∈ x.deposits, e.kind = kCall → Answered H Q x e := by
  obtain ⟨_, _, _, _, _, _, _, run⟩ := h
  exact (run_answers run).1

#assert_std_axioms run_answers calls_answered owed_inj names_one run_pays step_pays tooth_a_redirected_exit

end PanZk.Zkvm.SolanaSquared.Book
