-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut

/-!
# An order from another chain, filled by a deposit

Somebody locks ether for lamports. A solver makes the deposit the order asks for in this vault, and the program writes beside it a record
that stays: the order was filled, for this payee, at this time. After the order's time anybody may write that it expired. The other chain
pays the solver on the first and gives the ether back on the second (`vault_order.rs`, `order.rs`).

This is the vault of `WindOut` with those records (`Desk'`). An order's id is the hash of its terms, so the terms are a function of the id here
(`terms`); that two orders do not share an id is the hash's.

* `records_agree`: whatever is read of an order, whenever, is one record: never filled and expired, never two payees.
* `filled_is_delivered`: a filled order's deposit is in the vault's queue, of the amount and with the holder that its terms name, and was in time.
* `fills_are_apart`: one deposit fills one order.
* `expired_is_not_delivered`: no deposit was or will be made for an order that expired.
* `solver_takes_nothing_back`: when the vault is frozen before a batch takes the deposit in, it goes to whom the terms name. Were that the
  depositor's to say, a solver would be paid on one chain and have its lamports back on the other (`tooth_depositor_names_the_holder`).
* `order_vault`: the vault inside is one of `WindOut`'s, so it stays solvent and pays nothing twice.

That the other chain reads these records and nothing else as such is its evidence path's to show, and that it pays once is its escrow's.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- What an order's terms say to this vault: lamports, who has them back from a frozen vault, and the last time to fill it. -/
structure Asks where
  amount : Nat
  back : Dg
  expiry : Nat

/-- A record. A fill's has the number of its deposit here; the program's own does not, and nobody pays by it. -/
inductive Outcome where
  | filled (payee : Dg) (time deposit : Nat)
  | expired (time : Nat)
  deriving DecidableEq

structure Desk' where
  v : Vault
  records : List (Dg × Outcome)

/-- One instruction at `now`. `holder` is who the fill's deposit goes back to, by the terms and the depositor's own word. -/
inductive Orders (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (terms : Dg → Asks) (holder : Asks → Dg → Dg) (now : Nat) : Desk' → Desk' → Prop where
  | fill (d : Desk') (k payee solver : Dg) (live : d.v.frozen = false) (time : now ≤ (terms k).expiry) (fresh : k ∉ d.records.map (·.1)) :
      Orders H Q N vault terms holder now d
        ⟨{ d.v with deposits := d.v.deposits ++ [(holder (terms k) solver, (terms k).amount)], lamports := d.v.lamports + (terms k).amount },
          (k, .filled payee now d.v.deposits.length) :: d.records⟩
  | expire (d : Desk') (k : Dg) (time : (terms k).expiry < now) (fresh : k ∉ d.records.map (·.1)) :
      Orders H Q N vault terms holder now d ⟨d.v, (k, .expired now) :: d.records⟩
  /-- Everything else the vault does, other deposits among it. -/
  | rest (d : Desk') (ps : List (Dg × Nat)) (v' : Vault) (m : Moves H Q N vault now d.v ps v') : Orders H Q N vault terms holder now d ⟨v', d.records⟩

/-- From one desk to another by some instructions. -/
inductive Then (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (terms : Dg → Asks) (holder : Asks → Dg → Dg) : Desk' → Desk' → Prop where
  | same (d : Desk') : Then H Q N vault terms holder d d
  | step {a b c : Desk'} (now : Nat) (h : Then H Q N vault terms holder a b) (m : Orders H Q N vault terms holder now b c) : Then H Q N vault terms holder a c

def Opened (d : Desk') : Prop := d.records = [] ∧ ∃ root now lease wind, d.v = ⟨[], 0, [], root, now, lease, wind, false, [], [], [], 0⟩

/-- The rule of `order.rs`: the terms say. -/
def byTerms : Asks → Dg → Dg := fun a _ => a.back

variable {terms : Dg → Asks} {holder : Asks → Dg → Dg}

/-- **The vault inside is the vault of `WindOut`.** -/
theorem order_vault {a d : Desk'} (o : Opened a) (h : Then H Q N vault terms holder a d) : Reached H Q N vault d.v := by
  induction h with
  | same => obtain ⟨_, root, now, lease, wind, e⟩ := o; rw [e]; exact .opened root now lease wind
  | step now _ m ih =>
    cases m with
    | fill k payee solver live => exact .then_ now ih (.deposit _ _ _ live)
    | expire => exact ih
    | rest ps v' m => exact .then_ now ih m

/-- Deposits are only added. -/
theorem deposits_stay {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q N vault now v ps v') {j : Nat} {x : Dg × Nat}
    (h : v.deposits[j]? = some x) : v'.deposits[j]? = some x := by
  cases m with
  | deposit back n live => exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
  | settle | claim | windOut | reclaim | escape => exact h

/-- **A record is for good.** -/
theorem record_stays {a b : Desk'} (h : Then H Q N vault terms holder a b) {x : Dg × Outcome} (m : x ∈ a.records) : x ∈ b.records := by
  induction h with
  | same => exact m
  | step _ _ s ih =>
    cases s with
    | fill | expire => exact List.mem_cons_of_mem _ ih
    | rest => exact ih

/-- What every instruction keeps. -/
structure Kept'' (terms : Dg → Asks) (holder : Asks → Dg → Dg) (d : Desk') : Prop where
  once : (d.records.map (·.1)).Nodup
  filled : ∀ k p t j, (k, Outcome.filled p t j) ∈ d.records → t ≤ (terms k).expiry ∧ ∃ s, d.v.deposits[j]? = some (holder (terms k) s, (terms k).amount)
  expired : ∀ k t, (k, Outcome.expired t) ∈ d.records → (terms k).expiry < t
  apart : ∀ k k' p p' t t' j, (k, Outcome.filled p t j) ∈ d.records → (k', Outcome.filled p' t' j) ∈ d.records → k = k'

theorem orders_kept {a d : Desk'} (o : Opened a) (h : Then H Q N vault terms holder a d) : Kept'' terms holder d := by
  induction h with
  | same => rw [show a = ⟨a.v, []⟩ by rw [← o.1]]; exact ⟨by simp, by simp, by simp, by simp⟩
  | @step b c now h m ih =>
    cases m with
    | fill k payee solver live time fresh =>
      have low : ∀ {k p t j}, (k, Outcome.filled p t j) ∈ b.records → j < b.v.deposits.length := fun m =>
        let ⟨_, _, e⟩ := ih.filled _ _ _ _ m; (List.getElem?_eq_some_iff.1 e).1
      refine ⟨List.nodup_cons.2 ⟨fresh, ih.once⟩, fun k' p t j m => ?_, fun k' t m => ?_, fun k₁ k₂ p p' t t' j m m' => ?_⟩
      · rcases List.mem_cons.1 m with e | m
        · simp only [Prod.mk.injEq, Outcome.filled.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          exact ⟨time, solver, List.getElem?_concat_length⟩
        · obtain ⟨x, s, y⟩ := ih.filled k' p t j m
          exact ⟨x, s, (List.getElem?_append_left (low m)).trans y⟩
      · rcases List.mem_cons.1 m with e | m
        · simp at e
        · exact ih.expired k' t m
      · rcases List.mem_cons.1 m with e | m <;> rcases List.mem_cons.1 m' with e' | m'
        · exact (Prod.mk.inj e).1.trans (Prod.mk.inj e').1.symm
        · simp only [Prod.mk.injEq, Outcome.filled.injEq] at e
          exact absurd (e.2.2.2 ▸ low m') (Nat.lt_irrefl _)
        · simp only [Prod.mk.injEq, Outcome.filled.injEq] at e'
          exact absurd (e'.2.2.2 ▸ low m) (Nat.lt_irrefl _)
        · exact ih.apart _ _ _ _ _ _ _ m m'
    | expire k time fresh =>
      refine ⟨List.nodup_cons.2 ⟨fresh, ih.once⟩, fun k' p t j m => ?_, fun k' t m => ?_, fun k₁ k₂ p p' t t' j m m' => ?_⟩
      · rcases List.mem_cons.1 m with e | m
        · simp at e
        · exact ih.filled k' p t j m
      · rcases List.mem_cons.1 m with e | m
        · simp only [Prod.mk.injEq, Outcome.expired.injEq] at e
          obtain ⟨rfl, rfl⟩ := e; exact time
        · exact ih.expired k' t m
      · rcases List.mem_cons.1 m with e | m
        · simp at e
        · rcases List.mem_cons.1 m' with e' | m'
          · simp at e'
          · exact ih.apart _ _ _ _ _ _ _ m m'
    | rest ps v' m =>
      exact ⟨ih.once, fun k p t j x => let ⟨y, s, z⟩ := ih.filled k p t j x; ⟨y, s, deposits_stay m z⟩, ih.expired, ih.apart⟩

private theorem one_of {l : List (Dg × Outcome)} (n : (l.map (·.1)).Nodup) {k : Dg} {x y : Outcome} (hx : (k, x) ∈ l) (hy : (k, y) ∈ l) : x = y := by
  induction l with
  | nil => cases hx
  | cons e l ih =>
    obtain ⟨f, n⟩ := List.nodup_cons.1 n
    have off : ∀ {z}, (k, z) ∈ l → e.1 ≠ k := fun h q => f (List.mem_map.2 ⟨_, h, q.symm⟩)
    rcases List.mem_cons.1 hx with ex | hx
    · rcases List.mem_cons.1 hy with ey | hy
      · exact (Prod.mk.inj (ex.trans ey.symm)).2
      · exact absurd (ex ▸ rfl) (off hy)
    · rcases List.mem_cons.1 hy with ey | hy
      · exact absurd (ey ▸ rfl) (off hx)
      · exact ih n hx hy

/-- **One record an order, whenever it is read.** -/
theorem records_agree {a b c : Desk'} (o : Opened a) (h : Then H Q N vault terms holder a b) (h' : Then H Q N vault terms holder b c)
    {k : Dg} {x y : Outcome} (hx : (k, x) ∈ b.records) (hy : (k, y) ∈ c.records) : x = y := by
  have all : ∀ {c}, Then H Q N vault terms holder b c → Then H Q N vault terms holder a c := by
    intro c t; induction t with
    | same => exact h
    | step now _ m ih => exact .step now ih m
  exact one_of (orders_kept o (all h')).once (record_stays h' hx) hy

/-- **A filled order is delivered**: the vault has its deposit, as the terms name it, from a time no later than theirs. -/
theorem filled_is_delivered {a d : Desk'} (o : Opened a) (h : Then H Q N vault terms byTerms a d) {k p : Dg} {t j : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) : t ≤ (terms k).expiry ∧ d.v.deposits[j]? = some ((terms k).back, (terms k).amount) :=
  let ⟨x, _, y⟩ := (orders_kept o h).filled k p t j m; ⟨x, y⟩

/-- **One deposit fills one order.** -/
theorem fills_are_apart {a d : Desk'} (o : Opened a) (h : Then H Q N vault terms holder a d) {k k' p p' : Dg} {t t' j : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) (m' : (k', Outcome.filled p' t' j) ∈ d.records) : k = k' :=
  (orders_kept o h).apart _ _ _ _ _ _ _ m m'

/-- **An expired order is not delivered**, before or after. -/
theorem expired_is_not_delivered {a b c : Desk'} (o : Opened a) (h : Then H Q N vault terms holder a b) (h' : Then H Q N vault terms holder b c)
    {k : Dg} {t : Nat} (m : (k, Outcome.expired t) ∈ b.records) : (terms k).expiry < t ∧ ∀ p t' j, (k, Outcome.filled p t' j) ∉ c.records :=
  ⟨(orders_kept o h).expired k t m, fun _ _ _ q => by cases records_agree o h h' m q⟩

/-- **The solver takes nothing back**: a reclaim of a fill's deposit pays whom the terms name. -/
theorem solver_takes_nothing_back {a d : Desk'} (o : Opened a) (h : Then H Q N vault terms byTerms a d) {k p : Dg} {t j now : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) {ps : List (Dg × Nat)} {v' : Vault} (r : Moves H Q N vault now d.v ps v')
    (new : j ∈ v'.reclaimed) (old : j ∉ d.v.reclaimed) : ps = [((terms k).back, (terms k).amount)] := by
  cases r with
  | deposit | settle | claim | windOut | escape => exact absurd new old
  | reclaim i to n frozen untaken is =>
    rcases List.mem_cons.1 new with rfl | new
    · rw [(filled_is_delivered o h m).2] at is
      simp only [Option.some.injEq, Prod.mk.injEq] at is
      rw [is.1, is.2]
    · exact absurd new old

/-- **Were the depositor to name the holder**, a solver would have the record that pays it and its lamports back. -/
theorem tooth_depositor_names_the_holder (N : Native M) (vault k solver buyer payee : Dg) (n : Nat) :
    ∃ (terms : Dg → Asks) (a d : Desk') (v' : Vault), Opened a ∧ (terms k).back = buyer ∧ Then H Q N vault terms (fun _ s => s) a d ∧
      (k, Outcome.filled payee 0 0) ∈ d.records ∧ Moves H Q N vault 1 d.v [(solver, n)] v' := by
  let terms : Dg → Asks := fun _ => ⟨n, buyer, 0⟩
  let a : Desk' := ⟨⟨[], 0, [], Dg.zero, 0, 0, 0, false, [], [], [], 0⟩, []⟩
  let b : Desk' := ⟨{ a.v with deposits := a.v.deposits ++ [(solver, n)], lamports := a.v.lamports + n }, (k, .filled payee 0 a.v.deposits.length) :: a.records⟩
  let c : Desk' := ⟨{ b.v with frozen := true }, b.records⟩
  have h₁ : Orders H Q N vault terms (fun _ s => s) 0 a b := .fill a k payee solver rfl (Nat.le_refl _) (by simp [a])
  have h₂ : Orders H Q N vault terms (fun _ s => s) 1 b c := .rest b [] _ (.windOut b.v rfl (by simp [a, b]))
  exact ⟨terms, a, c, _, ⟨rfl, _, _, _, _, rfl⟩, rfl, .step 1 (.step 0 (.same a) h₁) h₂, List.mem_cons_self,
    .reclaim c.v 0 solver n rfl (Nat.le_refl _) rfl (by simp [a, b, c]) (by simp [a, b, c])⟩

#assert_std_axioms order_vault record_stays records_agree filled_is_delivered fills_are_apart expired_is_not_delivered solver_takes_nothing_back
  tooth_depositor_names_the_holder

end PanZk.Zkvm.SolanaSquared.Book
