-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# What the vault and a staker's account say of the epochs that began

The vault keeps the table of stakes that each of the last `S` epochs began with, and each staker's account what the staker had in it, both in a ring that is written
when the value next changes (`dsig_solana_wire::samasika::begin_epochs`, `Staker::begin_standing`, `Staker::begin_epochs`; there `S` is 4). So nothing is written when an epoch
begins, and what a reader gets has to be the value of that moment all the same.

* `snapshot_is_table_at_start`: for each of the last `S` epochs, and for every later one, the ring says the value that all changes before that epoch left.
* `accounts_make_the_table`: what the accounts say of an epoch is, place by place, what the vault's table of it has. So a node that never saw that table can make it again, as
  the node's `Chain::observe` does.

The second is of a table whose places keep their stakers. A place that was given up is another's, and a stake that paid for another's conviction says less than it had
(`Staker::shares`); a node compares the root for that reason.
-/

namespace PanZk.Zkvm.Samasika.EpochTables

variable {T : Type}

/-- A value, and what it was when each of the last epochs began: that of epoch `e` at `e % S`, for the epochs before `begun`. -/
structure Kept (T : Type) where
  begun : Nat
  ring : Nat → T
  now : T

/-- Write the value down for the epochs up to `n` that began since it last changed. -/
def Kept.begin (S : Nat) (k : Kept T) (n : Nat) : Kept T :=
  { begun := max k.begun (n + 1)
    ring := fun i => if (List.range (n + 1)).any (fun e => decide (max k.begun (n + 1 - S) ≤ e ∧ e % S = i)) then k.now else k.ring i
    now := k.now }

/-- Change it to `v` in epoch `n`. -/
def Kept.set (S : Nat) (k : Kept T) (n : Nat) (v : T) : Kept T := { k.begin S n with now := v }

/-- What it says of epoch `e`: nothing of one that is too long ago. -/
def Kept.at (S : Nat) (k : Kept T) (e : Nat) : Option T :=
  if k.begun ≤ e then some k.now else if k.begun - e ≤ S then some (k.ring (e % S)) else none

/-- The value when epoch `e` began: that of the last change in an epoch before. The changes are the last first, each with its epoch. -/
def atStart (v₀ : T) : List (Nat × T) → Nat → T
  | [], _ => v₀
  | (n, v) :: h, e => if n < e then v else atStart v₀ h e

/-- `k` after the changes `h`, each in the epoch of the one before or a later one. -/
inductive Reach (S : Nat) (v₀ : T) : List (Nat × T) → Kept T → Prop
  | start (ring : Nat → T) : Reach S v₀ [] ⟨0, ring, v₀⟩
  | step {h k n v} : Reach S v₀ h k → k.begun ≤ n + 1 → Reach S v₀ ((n, v) :: h) (k.set S n v)

theorem set_begun {S n : Nat} {k : Kept T} {v : T} (le : k.begun ≤ n + 1) : (k.set S n v).begun = n + 1 := by
  simp only [Kept.set, Kept.begin]; omega

theorem apart {S a b : Nat} (lt : a < b) (near : b - a < S) : b % S ≠ a % S := by
  intro same
  have ha := Nat.div_add_mod a S
  have hb := Nat.div_add_mod b S
  rw [same] at hb
  have hle : a / S ≤ b / S := Nat.div_le_div_right (Nat.le_of_lt lt)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.mul_add] at hb
  cases d with
  | zero => omega
  | succ d => rw [Nat.mul_succ] at hb; omega

/-- Of each of the last `S` epochs that began, and of those to come if nothing changes, the ring says the value that the epoch began with. -/
theorem snapshot_is_table_at_start {S : Nat} {v₀ : T} {h : List (Nat × T)} {k : Kept T} (r : Reach S v₀ h k) :
    ∀ e, k.begun ≤ e + S → k.at S e = some (atStart v₀ h e) := by
  induction r with
  | start ring => intro e _; simp [Kept.at, atStart]
  | @step h k n v _ le ih =>
    intro e recent
    rw [set_begun le] at recent
    unfold Kept.at
    rw [set_begun le]
    by_cases later : n + 1 ≤ e
    · have : n < e := by omega
      simp [later, atStart, this, Kept.set]
    · have kept : n + 1 - e ≤ S := by omega
      have no : ¬ n < e := by omega
      have old := ih e (by omega)
      simp only [later, kept, ite_true, ite_false, atStart, no, Option.some.injEq]
      show (if _ then k.now else k.ring (e % S)) = _
      unfold Kept.at at old
      by_cases fresh : k.begun ≤ e
      · rw [ite_eq_left fresh] at old
        have written : (List.range (n + 1)).any (fun x => decide (max k.begun (n + 1 - S) ≤ x ∧ x % S = e % S)) = true := by
          rw [List.any_eq_true]
          exact ⟨e, by rw [List.mem_range]; omega, by simp only [decide_eq_true_eq, and_true]; omega⟩
        rw [ite_eq_left written]
        exact Option.some.inj old
      · rw [ite_eq_right fresh, ite_eq_left (by omega)] at old
        have untouched : ¬ (List.range (n + 1)).any (fun x => decide (max k.begun (n + 1 - S) ≤ x ∧ x % S = e % S)) = true := by
          rw [List.any_eq_true]
          rintro ⟨x, mem, is⟩
          rw [List.mem_range] at mem
          rw [decide_eq_true_eq] at is
          exact apart (a := e) (b := x) (S := S) (by omega) (by omega) is.2
        rw [ite_eq_right untouched]
        exact Option.some.inj old

/-! ## The table and the accounts -/

/-- A table: the stake at each place. -/
abbrev Table := Nat → Nat

/-- Stake moves: in epoch `epoch`, what is at `place` becomes `stake`. -/
structure Move where
  epoch : Nat
  place : Nat
  stake : Nat

/-- The table after the moves, the last first. -/
def table : List Move → Table
  | [] => fun _ => 0
  | m :: l => fun p => if p = m.place then m.stake else table l p

/-- The table's changes: one with each move. -/
def changes : List Move → List (Nat × Table)
  | [] => []
  | m :: l => (m.epoch, table (m :: l)) :: changes l

/-- The changes of the account whose place is `p`: those moves that are its own. -/
def own (p : Nat) : List Move → List (Nat × Nat)
  | [] => []
  | m :: l => if m.place = p then (m.epoch, m.stake) :: own p l else own p l

/-- No move is in an earlier epoch than the one before it. -/
def InOrder : List Move → Prop
  | [] => True
  | m :: l => (∀ x ∈ l, x.epoch ≤ m.epoch) ∧ InOrder l

theorem atStart_all {v₀ : T} {n : Nat} {v : T} {h : List (Nat × T)} {e : Nat} (late : n < e) : atStart v₀ ((n, v) :: h) e = v := by
  simp [atStart, late]

theorem own_last (p : Nat) (l : List Move) (e : Nat) (all : ∀ x ∈ l, x.epoch < e) : atStart 0 (own p l) e = table l p := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have rest := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
    by_cases mine : m.place = p
    · simp [own, table, mine, atStart, all m (List.mem_cons_self ..)]
    · have : ¬ p = m.place := fun h => mine h.symm
      simp [own, table, mine, this, rest]

/-- What the table had at a place when an epoch began is what that place's account had. -/
theorem table_at_start (p : Nat) (l : List Move) (order : InOrder l) (e : Nat) : atStart (table []) (changes l) e p = atStart 0 (own p l) e := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    by_cases before : m.epoch < e
    · rw [changes, atStart_all before]
      refine (own_last p (m :: l) e fun x hx => ?_).symm
      rcases List.mem_cons.1 hx with rfl | hx
      · exact before
      · exact Nat.lt_of_le_of_lt (order.1 x hx) before
    · simp only [changes, atStart, before, ite_false, ih order.2]
      by_cases mine : m.place = p <;> simp [own, mine, atStart, before]

theorem begun_after {S : Nat} {v₀ : T} {h : List (Nat × T)} {k : Kept T} (r : Reach S v₀ h k) : k.begun = (h.head?.map fun c => c.1 + 1).getD 0 := by
  cases r with
  | start => rfl
  | step _ le => rw [set_begun le]; rfl

theorem own_head (p : Nat) (l : List Move) {n x : Nat} (all : ∀ m ∈ l, m.epoch ≤ n) (is : (own p l).head?.map Prod.fst = some x) : x ≤ n := by
  induction l with
  | nil => simp [own] at is
  | cons m l ih =>
    by_cases mine : m.place = p
    · simp only [own, mine, ite_true, List.head?_cons, Option.map_some, Option.some.injEq] at is
      exact is ▸ all m (List.mem_cons_self ..)
    · simp only [own, mine, ite_false] at is
      exact ih (fun m hm => all m (List.mem_cons_of_mem _ hm)) is

/-- An account has written down no epoch that the vault has not: it changes only when the table does. -/
theorem account_is_no_newer {S : Nat} {l : List Move} (order : InOrder l) {vault : Kept Table} (v : Reach S (table []) (changes l) vault) {p : Nat} {account : Kept Nat}
    (a : Reach S 0 (own p l) account) : account.begun ≤ vault.begun := by
  rw [begun_after a, begun_after v]
  cases l with
  | nil => exact Nat.le_refl _
  | cons m l =>
    cases is : (own p (m :: l)).head? with
    | none => simp
    | some c =>
      have := own_head p (m :: l) (n := m.epoch) (x := c.1)
        (fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ Nat.le_refl _) (order.1 x)) (by rw [is]; rfl)
      simp only [changes, List.head?_cons, Option.map_some, Option.getD_some]
      omega

/-- The accounts make the vault's table of an epoch again: what the account of each place says of the epoch is what the table has there, for as long as the vault says anything of it. -/
theorem accounts_make_the_table {S : Nat} {l : List Move} (order : InOrder l) {vault : Kept Table} (v : Reach S (table []) (changes l) vault)
    {account : Nat → Kept Nat} (a : ∀ p, Reach S 0 (own p l) (account p)) (e : Nat) (recent : vault.begun ≤ e + S) :
    ∃ t, vault.at S e = some t ∧ ∀ p, (account p).at S e = some (t p) := by
  refine ⟨_, snapshot_is_table_at_start v e recent, fun p => ?_⟩
  rw [snapshot_is_table_at_start (a p) e (Nat.le_trans (account_is_no_newer order v (a p)) recent), table_at_start p l order e]

/-! ## One that this is about

Two stakers. In epoch 1 the first moves its stake, and in epoch 2 again: the table that epoch 2 began with stood for a moment. -/

def moves : List Move := [⟨2, 0, 70⟩, ⟨1, 0, 50⟩, ⟨0, 1, 30⟩, ⟨0, 0, 20⟩]

def replay {T : Type} (S : Nat) (v₀ : T) (h : List (Nat × T)) : Kept T := h.foldr (fun c k => k.set S c.1 c.2) ⟨0, fun _ => v₀, v₀⟩

theorem the_table_that_nobody_saw :
    ((replay 4 (table []) (changes moves)).at 4 2).map (fun t => [t 0, t 1]) = some [50, 30]
      ∧ [0, 1].map (fun p => (replay 4 0 (own p moves)).at 4 2) = [some 50, some 30] := by decide

end PanZk.Zkvm.Samasika.EpochTables
