-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import Dsig.Tooth

/-!
# An order from another chain, filled by a deposit

Somebody locks ether for lamports. A solver makes the deposit the order asks for in this vault, and the program writes beside it a record
that stays: the order was filled, for this payee, at this time. After the order's time anybody may write that it expired. The other chain
pays the solver on the first and gives the ether back on the second (`vault_order.rs`, `order.rs`).

This is the vault of `WindOut` with those records (`Desk'`). An order's id is the hash of its terms, so the terms are a function of the id here
(`terms`); that two orders do not share an id is the hash's. The terms name a vault by its scope and the deposit by the hash of an invoice,
which the solver shows. What the program checks of the two is a parameter (`Rule`): `program` has all of it, and each tooth leaves one part out.

* `records_agree`: whatever is read of an order, whenever, is one record: never filled and expired, never two payees.
* `one_vaults_order`: an order with a record in two vaults, of one program or of two clusters', shows a collision.
* `filled_is_delivered`, `filled_as_invoiced`: a filled order's deposit is in the vault's queue, of the amount, for the account and with the
  holder of the invoice that its terms name, and was in time.
* `fills_are_apart`: one deposit fills one order.
* `expired_is_not_delivered`: no deposit was or will be made for an order that expired.
* `solver_takes_nothing_back`: when the vault is frozen before a batch takes the deposit in, it goes to whom the invoice names. Were that the
  depositor's to say, a solver would be paid on one chain and have its lamports back on the other (`tooth_depositor_names_the_holder`).
* `order_vault`: the vault inside is one of `WindOut`'s, so it stays solvent and pays nothing twice.

That the other chain reads these records and nothing else as such is its evidence path's to show, and that it pays once is its escrow's.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- The name of `vault` of `program` on the cluster of `genesis` (`vault_order::scope`). -/
def scopeBlocks (program genesis vault : Dg) : List Dg := [program, genesis, vault]
def vaultScope (H : Comp) (program genesis vault : Dg) : Dg := chain H (scopeBlocks program genesis vault)

/-- What an order's deposit is to be: the vault, lamports, the account of its ledger, and who has them back from a frozen vault. -/
structure Invoice where
  scope : Dg
  amount : Word
  to : Dg
  back : Dg
  deriving DecidableEq

def Invoice.blocks (i : Invoice) : List Dg := [i.scope, ⟨i.amount, 0#64, 0#64, 0#64⟩, i.to, i.back]
/-- What the terms name it by (`Invoice::pin`). -/
def invoicePin (H : Comp) (i : Invoice) : Dg := chain H i.blocks

/-- What an order's terms say to a vault: which one, lamports, the invoice by its hash, twice, and the last time to fill it. -/
structure Asks where
  scope : Dg
  amount : Word
  pin : Dg
  commitment : Dg
  expiry : Nat

/-- The terms are an order at the vault with the name `here` (`Order::parse`). -/
structure Reads (here : Dg) (a : Asks) : Prop where
  scope : a.scope = here
  amount : a.amount ≠ 0#64
  pin : a.pin ≠ Dg.zero
  commitment : a.commitment ≠ Dg.zero

/-- The invoice is the one the terms name (`Order::deposit`). -/
structure Names (H : Comp) (a : Asks) (i : Invoice) : Prop where
  scope : i.scope = a.scope
  amount : i.amount = a.amount
  back : i.back ≠ Dg.zero
  pin : invoicePin H i = a.pin
  commitment : invoicePin H i = a.commitment

/-- What is asked of terms at a vault's name, of an invoice under terms, and who has a fill's deposit back, by the invoice and the depositor's
own word. -/
structure Rule' where
  reads : Dg → Asks → Prop
  names : Asks → Invoice → Prop
  holder : Invoice → Dg → Dg

/-- The rule of `order.rs`. -/
def program (H : Comp) : Rule' := ⟨Reads, Names H, fun i _ => i.back⟩

/-- A record. A fill's has the number of its deposit here; the program's own does not, and nobody pays by it. -/
inductive Outcome where
  | filled (payee : Dg) (time deposit : Nat)
  | expired (time : Nat)
  deriving DecidableEq

/-- The vault, the records, and the invoice each fill was made by. -/
structure Desk' where
  v : Vault
  records : List (Dg × Outcome)
  made : List (Nat × Invoice)

/-- One instruction at `now`, at the vault with the name `here`. The invoice's blocks were hashed: the program does it. -/
inductive Orders (H : Comp) (Q : Asked) (N : Native M) (vault here : Dg) (terms : Dg → Asks) (R : Rule') (now : Nat) : Desk' → Desk' → Prop where
  | fill (d : Desk') (k payee solver : Dg) (i : Invoice) (live : d.v.frozen = false) (order : R.reads here (terms k)) (named : R.names (terms k) i)
      (hashed : ChainIn H Q Dg.zero i.blocks) (paid : payee ≠ Dg.zero) (time : now ≤ (terms k).expiry) (fresh : k ∉ d.records.map (·.1)) :
      Orders H Q N vault here terms R now d
        ⟨{ d.v with deposits := d.v.deposits ++ [(R.holder i solver, i.amount.toNat)], lamports := d.v.lamports + i.amount.toNat },
          (k, .filled payee now d.v.deposits.length) :: d.records, (d.v.deposits.length, i) :: d.made⟩
  | expire (d : Desk') (k : Dg) (order : R.reads here (terms k)) (time : (terms k).expiry < now) (fresh : k ∉ d.records.map (·.1)) :
      Orders H Q N vault here terms R now d ⟨d.v, (k, .expired now) :: d.records, d.made⟩
  /-- Everything else the vault does, other deposits among it. -/
  | rest (d : Desk') (ps : List (Dg × Nat)) (v' : Vault) (m : Moves H Q N vault now d.v ps v') :
      Orders H Q N vault here terms R now d ⟨v', d.records, d.made⟩

/-- From one desk to another by some instructions. -/
inductive Then (H : Comp) (Q : Asked) (N : Native M) (vault here : Dg) (terms : Dg → Asks) (R : Rule') : Desk' → Desk' → Prop where
  | same (d : Desk') : Then H Q N vault here terms R d d
  | step {a b c : Desk'} (now : Nat) (h : Then H Q N vault here terms R a b) (m : Orders H Q N vault here terms R now b c) :
      Then H Q N vault here terms R a c

def Opened (d : Desk') : Prop :=
  d.records = [] ∧ d.made = [] ∧ ∃ root now lease wind, d.v = ⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0, []⟩

variable {terms : Dg → Asks} {R : Rule'} {here : Dg}

/-- **The vault inside is the vault of `WindOut`.** -/
theorem order_vault {a d : Desk'} (o : Opened a) (h : Then H Q N vault here terms R a d) : Reached H Q N vault d.v := by
  induction h with
  | same => obtain ⟨_, _, root, now, lease, wind, e⟩ := o; rw [e]; exact .opened root now lease wind
  | step now _ m ih =>
    cases m with
    | fill k payee solver i live => exact .then_ now ih (.deposit _ _ _ live)
    | expire => exact ih
    | rest ps v' m => exact .then_ now ih m

/-- Deposits are only added. -/
theorem deposits_stay {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q N vault now v ps v') {j : Nat} {x : Dg × Nat}
    (h : v.deposits[j]? = some x) : v'.deposits[j]? = some x := by
  cases m with
  | deposit back n live => exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
  | settle | claim | windOut | reclaim | escape | leave | home | note | below => exact h

/-- **A record is for good.** -/
theorem record_stays {a b : Desk'} (h : Then H Q N vault here terms R a b) {x : Dg × Outcome} (m : x ∈ a.records) : x ∈ b.records := by
  induction h with
  | same => exact m
  | step _ _ s ih =>
    cases s with
    | fill | expire => exact List.mem_cons_of_mem _ ih
    | rest => exact ih

/-- What every instruction keeps. -/
structure Kept'' (H : Comp) (Q : Asked) (here : Dg) (terms : Dg → Asks) (R : Rule') (d : Desk') : Prop where
  once : (d.records.map (·.1)).Nodup
  order : ∀ x ∈ d.records, R.reads here (terms x.1)
  filled : ∀ k p t j, (k, Outcome.filled p t j) ∈ d.records → p ≠ Dg.zero ∧ t ≤ (terms k).expiry ∧ ∃ i s, (j, i) ∈ d.made ∧
    R.names (terms k) i ∧ ChainIn H Q Dg.zero i.blocks ∧ d.v.deposits[j]? = some (R.holder i s, i.amount.toNat)
  expired : ∀ k t, (k, Outcome.expired t) ∈ d.records → (terms k).expiry < t
  apart : ∀ k k' p p' t t' j, (k, Outcome.filled p t j) ∈ d.records → (k', Outcome.filled p' t' j) ∈ d.records → k = k'

theorem orders_kept {a d : Desk'} (o : Opened a) (h : Then H Q N vault here terms R a d) : Kept'' H Q here terms R d := by
  induction h with
  | same => rw [show a = ⟨a.v, [], a.made⟩ by rw [← o.1]]; exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  | @step b c now h m ih =>
    cases m with
    | fill k payee solver i live order named hashed paid time fresh =>
      have low : ∀ {k p t j}, (k, Outcome.filled p t j) ∈ b.records → j < b.v.deposits.length := fun m =>
        let ⟨_, _, _, _, _, _, _, e⟩ := ih.filled _ _ _ _ m; (List.getElem?_eq_some_iff.1 e).1
      refine ⟨List.nodup_cons.2 ⟨fresh, ih.once⟩, fun x m => ?_, fun k' p t j m => ?_, fun k' t m => ?_, fun k₁ k₂ p p' t t' j m m' => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact order
        · exact ih.order x m
      · rcases List.mem_cons.1 m with e | m
        · simp only [Prod.mk.injEq, Outcome.filled.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          exact ⟨paid, time, i, solver, List.mem_cons_self, named, hashed, List.getElem?_concat_length⟩
        · obtain ⟨z, x, i', s, y, n, q, e⟩ := ih.filled k' p t j m
          exact ⟨z, x, i', s, List.mem_cons_of_mem _ y, n, q, (List.getElem?_append_left (low m)).trans e⟩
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
    | expire k order time fresh =>
      refine ⟨List.nodup_cons.2 ⟨fresh, ih.once⟩, fun x m => ?_, fun k' p t j m => ?_, fun k' t m => ?_, fun k₁ k₂ p p' t t' j m m' => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact order
        · exact ih.order x m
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
      exact ⟨ih.once, ih.order, fun k p t j x =>
        let ⟨w, y, i, s, u, n, q, z⟩ := ih.filled k p t j x; ⟨w, y, i, s, u, n, q, deposits_stay m z⟩, ih.expired, ih.apart⟩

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
theorem records_agree {a b c : Desk'} (o : Opened a) (h : Then H Q N vault here terms R a b) (h' : Then H Q N vault here terms R b c)
    {k : Dg} {x y : Outcome} (hx : (k, x) ∈ b.records) (hy : (k, y) ∈ c.records) : x = y := by
  have all : ∀ {c}, Then H Q N vault here terms R b c → Then H Q N vault here terms R a c := by
    intro c t; induction t with
    | same => exact h
    | step now _ m ih => exact .step now ih m
  exact one_of (orders_kept o (all h')).once (record_stays h' hx) hy

/-- The invoices that one order names are one. -/
theorem one_invoice (nb : ¬ Broken H Q) {a : Asks} {i i' : Invoice} (n : Names H a i) (n' : Names H a i') (q : ChainIn H Q Dg.zero i.blocks)
    (q' : ChainIn H Q Dg.zero i'.blocks) : i = i' := by
  have e := chain_eq nb q q' (n.pin.trans n'.pin.symm)
  cases i; cases i'
  simp only [Invoice.blocks, List.cons.injEq, Dg.mk.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rfl

/-- **An order is one vault's.** With a record, a fill's or an expiry's, in the vaults `v` and `v'`, two scopes collide or the vault, its program
and its cluster are the same. -/
theorem one_vaults_order {M' : Type} {N' : Native M'} {p g v p' g' v' : Dg} {a d a' d' : Desk'} (o : Opened a) (o' : Opened a')
    (h : Then H Q N v (vaultScope H p g v) terms (program H) a d) (h' : Then H Q N' v' (vaultScope H p' g' v') terms (program H) a' d')
    (q : ChainIn H Q Dg.zero (scopeBlocks p g v)) (q' : ChainIn H Q Dg.zero (scopeBlocks p' g' v')) {k : Dg} {x x' : Outcome}
    (m : (k, x) ∈ d.records) (m' : (k, x') ∈ d'.records) : Broken H Q ∨ (p, g, v) = (p', g', v') := by
  by_cases nb : Broken H Q
  · exact .inl nb
  · have e := chain_eq nb q q' (((orders_kept o h).order _ m).scope.symm.trans ((orders_kept o' h').order _ m').scope)
    simp only [scopeBlocks, List.cons.injEq, and_true] at e
    exact .inr (by rw [e.1, e.2.1, e.2.2])

/-- **A filled order is delivered**: the vault has a deposit of the lamports the terms ask for, by an invoice for this vault that the terms name
twice, from a time no later than theirs, and somebody is to be paid for it. -/
theorem filled_is_delivered {a d : Desk'} (o : Opened a) (h : Then H Q N vault here terms (program H) a d) {k p : Dg} {t j : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) : p ≠ Dg.zero ∧ t ≤ (terms k).expiry ∧ ∃ i, (j, i) ∈ d.made ∧ Names H (terms k) i ∧
      ChainIn H Q Dg.zero i.blocks ∧ i.scope = here ∧ 0 < i.amount.toNat ∧ d.v.deposits[j]? = some (i.back, (terms k).amount.toNat) := by
  obtain ⟨z, x, i, _, y, n, q, e⟩ := (orders_kept o h).filled k p t j m
  have r := (orders_kept o h).order _ m
  refine ⟨z, x, i, y, n, q, n.scope.trans r.scope, ?_, n.amount ▸ e⟩
  have := n.amount ▸ r.amount
  exact Nat.pos_of_ne_zero fun e => this (BitVec.eq_of_toNat_eq (by simpa using e))

/-- **It is the deposit the maker wrote down**: with the invoice `i` that the maker hashed into the terms, the fill is of `i`'s lamports to `i`'s
account, and `i`'s holder has them back, or a collision is shown. -/
theorem filled_as_invoiced {a d : Desk'} (o : Opened a) (h : Then H Q N vault here terms (program H) a d) {k p : Dg} {t j : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) {i : Invoice} (n : Names H (terms k) i) (q : ChainIn H Q Dg.zero i.blocks) :
    Broken H Q ∨ (j, i) ∈ d.made ∧ d.v.deposits[j]? = some (i.back, i.amount.toNat) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  · obtain ⟨_, _, i', y, n', q', _, _, e⟩ := filled_is_delivered o h m
    obtain rfl := one_invoice nb n n' q q'
    exact .inr ⟨y, n.amount ▸ e⟩

/-- **One deposit fills one order.** -/
theorem fills_are_apart {a d : Desk'} (o : Opened a) (h : Then H Q N vault here terms R a d) {k k' p p' : Dg} {t t' j : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) (m' : (k', Outcome.filled p' t' j) ∈ d.records) : k = k' :=
  (orders_kept o h).apart _ _ _ _ _ _ _ m m'

/-- **An expired order is not delivered**, before or after. -/
theorem expired_is_not_delivered {a b c : Desk'} (o : Opened a) (h : Then H Q N vault here terms R a b) (h' : Then H Q N vault here terms R b c)
    {k : Dg} {t : Nat} (m : (k, Outcome.expired t) ∈ b.records) : (terms k).expiry < t ∧ ∀ p t' j, (k, Outcome.filled p t' j) ∉ c.records :=
  ⟨(orders_kept o h).expired k t m, fun _ _ _ q => by cases records_agree o h h' m q⟩

/-- **The solver takes nothing back**: a reclaim of a fill's deposit pays whom the maker's invoice names. -/
theorem solver_takes_nothing_back {a d : Desk'} (o : Opened a) (h : Then H Q N vault here terms (program H) a d) {k p : Dg} {t j now : Nat}
    (m : (k, Outcome.filled p t j) ∈ d.records) {i : Invoice} (n : Names H (terms k) i) (q : ChainIn H Q Dg.zero i.blocks)
    {ps : List (Dg × Nat)} {v' : Vault} (r : Moves H Q N vault now d.v ps v') (new : j ∈ v'.reclaimed) (old : j ∉ d.v.reclaimed) :
    Broken H Q ∨ ps = [(i.back, i.amount.toNat)] := by
  cases r with
  | deposit | settle | claim | windOut | escape | leave | home | note | below => exact absurd new old
  | reclaim i' to n' frozen untaken is =>
    rcases List.mem_cons.1 new with rfl | new
    · refine (filled_as_invoiced o h m n q).imp_right fun e => ?_
      rw [e.2] at is
      simp only [Option.some.injEq, Prod.mk.injEq] at is
      rw [is.1, is.2]
    · exact absurd new old

/-! ## Teeth

One fill at a vault opened at 0, frozen at 1, under a rule with one check left out. -/

private def new : Desk' := ⟨⟨[], 0, [], Dg.zero, 0, 0, 0, false, [], [], [], [], 0, []⟩, [], []⟩

private theorem fill_and_reclaim {here : Dg} {terms : Dg → Asks} {R : Rule'} (k payee solver : Dg) (i : Invoice) (order : R.reads here (terms k))
    (named : R.names (terms k) i) (hashed : ChainIn H Q Dg.zero i.blocks) (paid : payee ≠ Dg.zero) :
    ∃ d v', Then H Q N vault here terms R new d ∧ (k, Outcome.filled payee 0 0) ∈ d.records ∧
      Moves H Q N vault 1 d.v [(R.holder i solver, i.amount.toNat)] v' := by
  let b : Desk' := ⟨{ new.v with deposits := new.v.deposits ++ [(R.holder i solver, i.amount.toNat)], lamports := new.v.lamports + i.amount.toNat },
    (k, .filled payee 0 new.v.deposits.length) :: new.records, (new.v.deposits.length, i) :: new.made⟩
  let c : Desk' := ⟨{ b.v with frozen := true }, b.records, b.made⟩
  have h₁ : Orders H Q N vault here terms R 0 new b := .fill new k payee solver i rfl order named hashed paid (Nat.zero_le _) (by simp [new])
  have h₂ : Orders H Q N vault here terms R 1 b c := .rest b [] _ (.windOut b.v rfl (by simp [b, new]))
  exact ⟨c, _, .step 1 (.step 0 (.same new) h₁) h₂, List.mem_cons_self,
    .reclaim c.v 0 _ _ rfl (Nat.le_refl _) rfl (by simp [b, c, new]) (by simp [b, c, new])⟩

/-- **Were the depositor to name the holder**, a solver would have the record that pays it and its lamports back. -/
theorem tooth_depositor_names_the_holder (N : Native M) (vault here k solver payee : Dg) (i : Invoice) (at_ : i.scope = here) (some_ : i.amount ≠ 0#64)
    (back : i.back ≠ Dg.zero) (pinned : invoicePin H i ≠ Dg.zero) (hashed : ChainIn H Q Dg.zero i.blocks) (paid : payee ≠ Dg.zero) :
    ∃ (terms : Dg → Asks) (a d : Desk') (v' : Vault), Opened a ∧ Names H (terms k) i ∧
      Then H Q N vault here terms { program H with holder := fun _ s => s } a d ∧ (k, Outcome.filled payee 0 0) ∈ d.records ∧
      Moves H Q N vault 1 d.v [(solver, i.amount.toNat)] v' := by
  have n : Names H ⟨here, i.amount, invoicePin H i, invoicePin H i, 0⟩ i := ⟨at_, rfl, back, rfl, rfl⟩
  obtain ⟨d, v', h, m, r⟩ := fill_and_reclaim (N := N) (vault := vault) (terms := fun _ => ⟨here, i.amount, invoicePin H i, invoicePin H i, 0⟩)
    (R := { program H with holder := fun _ s => s }) k payee solver i ⟨rfl, some_, pinned, pinned⟩ n hashed paid
  exact ⟨_, new, d, v', ⟨rfl, rfl, _, _, _, _, rfl⟩, n, h, m, r⟩

/-- `program` that does not ask whose the order is. -/
def anyScope (H : Comp) : Rule' :=
  { program H with reads := fun _ a => Reads a.scope a }

/-- **Were the scope not checked**, an order and its invoice for the vault `A` would be filled at the vault `B`: its maker pays for lamports that
are in another vault, or on another cluster. The program writes no record of it there. -/
#tooth tooth_without_scope_check_cross_vault_fill_accepted : ∀ {M : Type} {H : Comp} {Q : Asked} (N : Native M) (vaultB A B k payee : Dg) (i : Invoice),
    A ≠ B → i.scope = A → i.amount ≠ 0#64 → i.back ≠ Dg.zero → invoicePin H i ≠ Dg.zero → ChainIn H Q Dg.zero i.blocks → payee ≠ Dg.zero →
    ∃ (terms : Dg → Asks) (a d : Desk'), Opened a ∧ (terms k).scope = A ∧ Names H (terms k) i ∧ Then H Q N vaultB B terms (anyScope H) a d ∧
      (k, Outcome.filled payee 0 0) ∈ d.records ∧ ∀ d', Then H Q N vaultB B terms (program H) a d' → ∀ x, (k, x) ∉ d'.records := by
  intro M H Q N vaultB A B k payee i ne at_ some_ back pinned hashed paid
  have n : Names H ⟨A, i.amount, invoicePin H i, invoicePin H i, 0⟩ i := ⟨at_, rfl, back, rfl, rfl⟩
  obtain ⟨d, _, h, m, _⟩ := fill_and_reclaim (N := N) (vault := vaultB) (here := B) (terms := fun _ => ⟨A, i.amount, invoicePin H i, invoicePin H i, 0⟩)
    (R := anyScope H) k payee Dg.zero i ⟨rfl, some_, pinned, pinned⟩ n hashed paid
  have o : Opened new := ⟨rfl, rfl, _, _, _, _, rfl⟩
  exact ⟨_, new, d, o, rfl, n, h, m, fun d' h' x m' => ne ((orders_kept o h').order _ m').scope⟩

/-- `program` that takes any invoice for the vault and the lamports. -/
def anyInvoice (H : Comp) : Rule' :=
  { program H with names := fun a i => i.scope = a.scope ∧ i.amount = a.amount ∧ i.back ≠ Dg.zero }

/-- **Were the hashes not compared**, the maker names the invoice `i` and the solver shows its own, with itself for the account and the holder: it
has the record that pays it, the lamports are for its account, and it has them back from a frozen vault. That invoice is not the one the terms
name, or a collision is shown. -/
#tooth tooth_without_invoice_pin_mismatched_deposit_accepted : ∀ {M : Type} {H : Comp} {Q : Asked} (N : Native M) (vault here k solver payee : Dg)
    (i : Invoice), i.scope = here → i.amount ≠ 0#64 → i.back ≠ Dg.zero → invoicePin H i ≠ Dg.zero → ChainIn H Q Dg.zero i.blocks →
    payee ≠ Dg.zero → solver ≠ Dg.zero → solver ≠ i.back → ChainIn H Q Dg.zero (Invoice.blocks { i with to := solver, back := solver }) →
    ∃ (terms : Dg → Asks) (a d : Desk') (v' : Vault), Opened a ∧ Names H (terms k) i ∧ Then H Q N vault here terms (anyInvoice H) a d ∧
      (k, Outcome.filled payee 0 0) ∈ d.records ∧ Moves H Q N vault 1 d.v [(solver, i.amount.toNat)] v' ∧
      (Broken H Q ∨ ¬ Names H (terms k) { i with to := solver, back := solver }) := by
  intro M H Q N vault here k solver payee i at_ some_ back pinned hashed paid real other hashed'
  have n : Names H ⟨here, i.amount, invoicePin H i, invoicePin H i, 0⟩ i := ⟨at_, rfl, back, rfl, rfl⟩
  obtain ⟨d, v', h, m, r⟩ := fill_and_reclaim (N := N) (vault := vault) (terms := fun _ => ⟨here, i.amount, invoicePin H i, invoicePin H i, 0⟩)
    (R := anyInvoice H) k payee solver { i with to := solver, back := solver } ⟨rfl, some_, pinned, pinned⟩ ⟨at_, rfl, real⟩ hashed' paid
  refine ⟨_, new, d, v', ⟨rfl, rfl, _, _, _, _, rfl⟩, n, h, m, r, ?_⟩
  by_cases nb : Broken H Q
  · exact .inl nb
  · exact .inr fun n' => other (congrArg Invoice.back (one_invoice nb n n' hashed hashed')).symm

#assert_std_axioms order_vault deposits_stay record_stays orders_kept one_of records_agree one_invoice one_vaults_order filled_is_delivered
  filled_as_invoiced fills_are_apart fill_and_reclaim expired_is_not_delivered solver_takes_nothing_back tooth_depositor_names_the_holder tooth_without_scope_check_cross_vault_fill_accepted
  tooth_without_invoice_pin_mismatched_deposit_accepted

end PanZk.Zkvm.SolanaSquared.Book
