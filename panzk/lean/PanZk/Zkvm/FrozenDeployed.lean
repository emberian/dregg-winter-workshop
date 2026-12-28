-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenVaultItems

/-!
# Withdrawal accounting for accounts created by programs on a frozen ledger

A program can debit one account, credit another and pay a wallet in the same run.
A separate limit on what each account sends out would miss what it received in
earlier runs. Keep the latest record at each address and count only the net payout.

This is the reserve calculation for a sequence at one frozen snapshot. The input
`selected` identifies the program records for that sequence. Identifying their
owners, checking program execution and signers, and enforcing exclusive use of
those records on Solana are separate obligations. This module adds no receipt.
-/
namespace PanZk.Zkvm.FrozenDeployed

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.FrozenVaultItems

set_option autoImplicit false

structure Row where
  key : Key
  data : Digest
  balance : Nat
  revision : Nat
  deriving DecidableEq

structure Change where
  before : Row
  data : Digest
  balance : Nat

def Change.after (c : Change) : Row :=
  ⟨c.before.key, c.data, c.balance, c.before.revision + 1⟩

/-- Match the preimages in ledger order. A changed row is consumed once and
even a row restored to its original contents has a different revision. -/
def replaceRows : List Row → List Change → Option (List Row)
  | rs, [] => some rs
  | [], _ :: _ => none
  | r :: rs, c :: cs =>
    if r.key = c.before.key then
      if r = c.before then (replaceRows rs cs).map (c.after :: ·) else none
    else (replaceRows rs (c :: cs)).map (r :: ·)

def balance (rs : List Row) := (rs.map Row.balance).sum
def spent (cs : List Change) := (cs.map (fun c => c.before.balance)).sum
def kept (cs : List Change) := (cs.map Change.balance).sum

/-- The local check only needs totals for the records the instruction touches. -/
theorem replaceRows_total {rs next : List Row} {cs : List Change} (ok : replaceRows rs cs = some next) :
    balance rs + kept cs = balance next + spent cs := by
  induction rs generalizing cs next with
  | nil =>
    cases cs with
    | nil => simp [replaceRows] at ok; subst next; rfl
    | cons => simp [replaceRows] at ok
  | cons r rs ih =>
    cases cs with
    | nil => simp [replaceRows] at ok; subst next; rfl
    | cons c cs =>
      by_cases key : r.key = c.before.key
      · by_cases eq : r = c.before
        · rw [replaceRows, if_pos key, if_pos eq] at ok
          cases h : replaceRows rs cs with
          | none => simp [h] at ok
          | some tail =>
            have step := ih h
            simp [h] at ok
            subst next
            subst r
            simp only [balance, kept, spent, List.map_cons, List.sum_cons, Change.after] at step ⊢
            omega
        · simp [replaceRows, key, eq] at ok
      · rw [replaceRows, if_neg key] at ok
        cases h : replaceRows rs (c :: cs) with
        | none => simp [h] at ok
        | some tail =>
          have step := ih h
          simp [h] at ok
          subst next
          simp only [balance, List.map_cons, List.sum_cons] at step ⊢
          omega

/-- The caller can neither add an address nor replace one with a different address.
Each edited address starts at the current record, regardless of the other edits. -/
theorem replaceRows_keys {rs next : List Row} {cs : List Change} (ok : replaceRows rs cs = some next) :
    next.map Row.key = rs.map Row.key ∧ (∀ c ∈ cs, c.before ∈ rs) ∧
    ∀ k, (∀ c ∈ cs, c.before.key ≠ k) →
      next.filter (fun r => r.key == k) = rs.filter (fun r => r.key == k) := by
  induction rs generalizing cs next with
  | nil => cases cs <;> simp [replaceRows] at ok <;> subst next <;> simp
  | cons r rs ih =>
    cases cs with
    | nil => simp [replaceRows] at ok; subst next; simp
    | cons c cs =>
      by_cases key : r.key = c.before.key
      · by_cases eq : r = c.before
        · rw [replaceRows, if_pos key, if_pos eq] at ok
          cases h : replaceRows rs cs with
          | none => simp [h] at ok
          | some tail =>
            simp [h] at ok
            subst next
            obtain ⟨same, used, untouched⟩ := ih h
            refine ⟨by simp [same, Change.after, key], ?_, ?_⟩
            · intro d hd
              rcases List.mem_cons.mp hd with rfl | later
              · exact List.mem_cons.mpr (.inl eq.symm)
              · exact List.mem_cons.mpr (.inr (used d later))
            · intro k away
              have hk := away c List.mem_cons_self
              have rest := untouched k (fun d hd => away d (List.mem_cons_of_mem _ hd))
              simp [List.filter_cons, Change.after, key, hk, rest]
        · simp [replaceRows, key, eq] at ok
      · rw [replaceRows, if_neg key] at ok
        cases h : replaceRows rs (c :: cs) with
        | none => simp [h] at ok
        | some tail =>
          simp [h] at ok
          subst next
          obtain ⟨same, used, untouched⟩ := ih h
          refine ⟨by simp [same], fun d hd => List.mem_cons.mpr (.inr (used d hd)), ?_⟩
          intro k away
          rw [List.filter_cons, List.filter_cons, untouched k away]

structure Withdrawal where
  changes : List Change
  payments : List (Key × Nat)

def Withdrawal.amount (w : Withdrawal) := (w.payments.map Prod.snd).sum

/-- Pay only the amount left after all program balances in this run have been credited. -/
def run : List Row → List Withdrawal → Option (List Row)
  | rs, [] => some rs
  | rs, w :: ws =>
    if spent w.changes = kept w.changes + w.amount then
      (replaceRows rs w.changes).bind (fun next => run next ws)
    else none

def paid (ws : List Withdrawal) := (ws.map Withdrawal.amount).sum

theorem run_total {rs next : List Row} {ws : List Withdrawal} (ok : run rs ws = some next) :
    paid ws + balance next = balance rs := by
  induction ws generalizing rs with
  | nil => simp [run] at ok; subst next; simp [paid]
  | cons w ws ih =>
    rw [run] at ok
    split at ok
    · cases h : replaceRows rs w.changes with
      | none => simp [h] at ok
      | some tail =>
        rw [h, Option.bind_some] at ok
        have rest := ih ok
        have here := replaceRows_total h
        simp only [paid, List.map_cons, List.sum_cons] at rest ⊢
        omega
    · contradiction

/-- A wallet, a token account, a program's own deployment record and an account
already paid from are excluded even when the caller selects every address. -/
def startRow (selected : Key → Digest → Bool) (m : List (Nat × Nat)) (e : Key × Account) : Option Row :=
  match e.2 with
  | .svm _ none data =>
    if nar data ≠ emptyData ∧ out m (slot e.1) = 0 ∧ selected e.1 data = true then
      some ⟨e.1, data, lam e.2, 0⟩
    else none
  | _ => none

def start (selected : Key → Digest → Bool) (m : List (Nat × Nat)) (l : Ledger) :=
  l.filterMap (startRow selected m)

def other (selected : Key → Digest → Bool) (m : List (Nat × Nat)) (l : Ledger) :=
  l.filter fun e => (startRow selected m e).isNone

theorem split_reserve (selected : Key → Digest → Bool) (m : List (Nat × Nat)) (l : Ledger) :
    balance (start selected m l) + stays (other selected m l) m = stays l m := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases h : startRow selected m e with
    | none =>
      simp [start, other, h, stays] at ih ⊢
      omega
    | some r =>
      have amount : r.balance = lam e.2 - out m (slot e.1) := by
        unfold startRow at h
        split at h
        · split at h
          · rename_i cond
            obtain ⟨_, hz, _⟩ := cond
            cases h
            simp [hz]
          · contradiction
        · contradiction
      simp [balance, start, other, h, stays] at ih ⊢
      omega

variable {M I : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg}
  {signed : Dg → Prop} {onTime : Word → Prop} {holds : Dg → Prop}
  {Says : Dg → (Nat → Word) → Prop} {Q' : NotesAsked} {d : Nat}
  {pots : List Pot} {ident : Item → I}

/-- The same reserve still covers all outstanding inbox refunds, all unselected
balances, the resulting program balances and the entire sequence of payouts. -/
theorem withdrawals_covered (nb : ¬ Broken H Q) {v : Vault7}
    (h : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v)
    {s : L2State} (u : Under H Q v.book s) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s)
    (keys : (pots.map (·.key)).Nodup) (apart : ∀ x, holds x → Unread H Q N x)
    (selected : Key → Digest → Bool) {ws : List Withdrawal} {next : List Row}
    (ok : run (start selected (places v.paid) s.accounts) ws = some next) :
    still (v.deposits.drop v.inbox) v.inbox v.reclaimed +
      stays (other selected (places v.paid) s.accounts) (places v.paid) +
      balance next + paid ws ≤ v.reserve ∨ ∃ P ∈ pots, P.Broken Q' d := by
  rcases frozen_vault_covers_every_item nb h u hp keys apart with ⟨_, cover⟩ | br
  · left
    have before := split_reserve selected (places v.paid) s.accounts
    have afterRun := run_total ok
    omega
  · exact .inr br

namespace Example

def a : Row := ⟨1#400, 10#400, 7, 0⟩
def b : Row := ⟨2#400, 20#400, 1, 0⟩
def move : Withdrawal := ⟨[⟨a, 11#400, 2⟩, ⟨b, 21#400, 4⟩], [(3#400, 2)]⟩
def withdraw : Withdrawal := ⟨[⟨⟨2#400, 21#400, 4, 1⟩, 22#400, 0⟩], [(4#400, 4)]⟩

/-- The preceding example starts from real account records. The wallet balance
is reserved even if the selector asks for it along with the two program rows. -/
def ledger : Ledger :=
  [(1#400, .svm 7 none 10#400), (2#400, .svm 1 none 20#400), (3#400, .svm 9 none (wide emptyData))]

theorem wallet_stays :
    start (fun _ _ => true) [] ledger = [a, b] ∧
    stays (other (fun _ _ => true) [] ledger) [] = 9 := by decide

theorem previously_paid_excluded :
    start (fun _ _ => true) [(slot (1#400), 1)] ledger = [b] := by decide

theorem received_then_withdrawn :
    run [a, b] [move, withdraw] = some [⟨1#400, 11#400, 2, 1⟩, ⟨2#400, 22#400, 0, 2⟩] ∧
    paid [move, withdraw] = 6 := by decide

theorem replay_refused : run [a, b] [move, move] = none := by decide

theorem extra_lamport_refused :
    run [a, b] [{ move with payments := [(3#400, 3)] }] = none := by decide

end Example

#assert_std_axioms replaceRows_total replaceRows_keys run_total split_reserve withdrawals_covered
  Example.wallet_stays Example.previously_paid_excluded
  Example.received_then_withdrawn Example.replay_refused Example.extra_lamport_refused

end PanZk.Zkvm.FrozenDeployed
