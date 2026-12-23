-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Finality
import PanZk.Zkvm.Samasika.Slashing

/-!
# Certificates of the stakers in the vault

The rules by which L1 takes the statements of `Finality` (`solana-squared-sbf`, `CERTIFY` and `SETTLE`), over the bonds of `Slashing`.

* **Stake behind a staker.** Each account has the stake that stands behind its staker. An instruction about one stake takes it out where it stood and puts it where it says (`Seats.move`).
  `nobody_is_held`: it does so whatever the other accounts are, one that is convicted or gone too. `weights_within_total`: all weights together are within
  the table's total.
* **At the beginning of an epoch.** The vault and the accounts write down what they had only when they change (`Tables`). `weight_at_start`, `total_at_start`: what is read
  of an epoch is what there was when it began, so a certificate is measured against one table (`tableAt`). `takes_is_certified`: signatures that L1 counts to
  more than two thirds are a `Finality.Table.Quorum` of it.
* **While it can be taken.** L1 takes certificates by the table of epoch `e` until epoch `e + 3` begins. `slashable_while_certifying`: a stake that left that table is there for the vault's window after
  that. `evidence_takes_it`: so two statements of one number, shown in that time, take all that stood behind who signed them in that table, its own and others', whatever they did since. `conflict_costs_a_third`: two
  certificates after one statement by one table have more than a third of all its stake behind those who signed both, so that is what they cost. `tooth_a_kept_table_is_too_old`: the vault has tables for longer than that, and a certificate by one of those can be signed by stake
  that was paid back.
* `settles_as_certified`: the digests certified ahead and those of settled batches share places, and each batch that settled is the one certified for its number.
* `one_statement_a_number_is_no_fault`: a staker on the rules of `Finality.Net.Ruled` is honest to the judge.
-/

namespace PanZk.Zkvm.Samasika.Certify

open Finality (weight weight_cons weight_mono weight_congr weight_disjoint weight_behind weight_le_all)
open FractalSolanaSquared (Signed FinalBlock Fault judge)

set_option autoImplicit false

/-! ## Stake behind a staker -/

/-- The accounts of stakers, by number. One that is made again after its staker left has another number. -/
structure Seats where
  bonded : Nat → Nat
  /-- The account that the stake stands behind. -/
  to : Nat → Nat
  /-- Convicted, or closed. -/
  gone : Nat → Bool
  /-- What the account says stands behind it. -/
  behind : Nat → Nat
  /-- The total of the table. -/
  total : Nat

def Seats.none : Seats := ⟨fun _ => 0, id, fun _ => false, fun _ => 0, 0⟩

/-- What an instruction does to the stake of account `i`: it is `n` from now on, behind `t` (bond, unbond, and naming another); or it is taken, and the account with it. -/
inductive Move where
  | stake (i n t : Nat)
  | leave (i : Nat)

def Move.of : Move → Nat
  | .stake i _ _ | .leave i => i

namespace Seats

/-- Out of where it stood and into `t`, except where nothing is counted any more. -/
def restake (S : Seats) (i n t : Nat) : Seats :=
  let out := if S.gone (S.to i) = true then S.behind else put S.behind (S.to i) (S.behind (S.to i) - S.bonded i)
  { S with
    bonded := put S.bonded i n
    to := put S.to i t
    behind := if S.gone t = true then out else put out t (out t + n)
    total := S.total - S.bonded i + n }

def move (S : Seats) : Move → Seats
  | .stake i n t => S.restake i n t
  | .leave i => let S := S.restake i 0 (S.to i); { S with gone := put S.gone i true }

/-- What a signature of the staker counts for. -/
def weight (S : Seats) (j : Nat) : Nat := if S.gone j = true ∨ S.bonded j = 0 then 0 else S.behind j

/-- What is written down is so, of the accounts `l`. -/
structure Sound (l : List Nat) (S : Seats) : Prop where
  behind_eq : ∀ j, S.gone j = false → S.behind j = Finality.behind S.bonded l S.to j
  total_eq : S.total = Finality.weight S.bonded l fun _ => true

end Seats

/-- One stake of those marked changes, and so perhaps does whether it is marked. -/
theorem weight_put (b : Nat → Nat) (i n : Nat) (p q : Nat → Bool) (same : ∀ j, j ≠ i → q j = p j) : ∀ l : List Nat, l.Nodup → i ∈ l →
    weight (put b i n) l q + (if p i = true then b i else 0) = weight b l p + if q i = true then n else 0
  | [], _, h => by simp at h
  | j :: l, nd, h => by
    rw [List.nodup_cons] at nd
    simp only [weight_cons]
    by_cases e : j = i
    · subst e
      have rest : weight (put b j n) l q = weight b l p := by
        unfold weight
        have fs : l.filter q = l.filter p := List.filter_congr fun x hx => same x fun e => nd.1 (e ▸ hx)
        rw [fs]
        refine congrArg List.sum (List.map_congr_left fun x hx => put_other _ _ fun e => nd.1 (e ▸ (List.mem_filter.mp hx).1))
      rw [rest, put_same]; omega
    · have ih := weight_put b i n p q same l nd.2 ((List.mem_cons.mp h).resolve_left fun q => e q.symm)
      rw [same j e, put_other _ _ e]; omega

namespace Seats

variable {l : List Nat} {S : Seats}

theorem sound_none (l : List Nat) : Sound l none := by
  have z : ∀ s, Finality.weight (fun _ => 0) l s = 0 := Finality.weight_zero l
  exact ⟨fun j _ => (z _).symm, (z _).symm⟩

theorem Sound.restake (h : Sound l S) (nd : l.Nodup) {i : Nat} (hi : i ∈ l) (n t : Nat) : Sound l (S.restake i n t) := by
  refine ⟨fun j g => ?_, ?_⟩
  · have g : S.gone j = false := g
    have w := weight_put S.bonded i n (fun k => decide (S.to k = j)) (fun k => decide (put S.to i t k = j)) (fun k ne => by simp [put, ne]) l nd hi
    have old := h.behind_eq j g
    unfold Finality.behind at old
    simp only [put_same, decide_eq_true_eq] at w
    show (if S.gone t = true then _ else _ : Nat → Nat) j = Finality.weight (put S.bonded i n) l fun k => decide (put S.to i t k = j)
    generalize Finality.weight (put S.bonded i n) l (fun k => decide (put S.to i t k = j)) = new at w ⊢
    -- What is taken out was there.
    have there : S.to i = j → S.bonded i ≤ S.behind j := fun e => by
      rw [old]
      have m := weight_put S.bonded i 0 (fun k => decide (S.to k = j)) (fun k => decide (S.to k = j)) (fun _ _ => rfl) l nd hi
      simp only [e, decide_true, ite_true] at m; omega
    by_cases a : S.to i = j <;> by_cases b : t = j
    · have := there a
      simp only [a, b, g, put_same, Bool.false_eq_true, ite_false, ite_true] at w ⊢; omega
    · have := there a
      have b' : j ≠ t := fun e => b e.symm
      have out : (if S.gone (S.to i) = true then S.behind else put S.behind (S.to i) (S.behind (S.to i) - S.bonded i)) j = S.behind j - S.bonded i := by
        simp [a, g]
      simp only [a, b, ite_true, ite_false] at w
      split
      · rw [out]; omega
      · rw [put_other _ _ b', out]; omega
    · have a' : j ≠ S.to i := fun e => a e.symm
      have out : (if S.gone (S.to i) = true then S.behind else put S.behind (S.to i) (S.behind (S.to i) - S.bonded i)) j = S.behind j := by
        split
        · rfl
        · exact put_other _ _ a'
      subst b
      simp only [a, ite_true, ite_false] at w
      simp only [g, Bool.false_eq_true, ite_false, put_same, out]; omega
    · have a' : j ≠ S.to i := fun e => a e.symm
      have b' : j ≠ t := fun e => b e.symm
      have out : (if S.gone (S.to i) = true then S.behind else put S.behind (S.to i) (S.behind (S.to i) - S.bonded i)) j = S.behind j := by
        split
        · rfl
        · exact put_other _ _ a'
      simp only [a, b, ite_false] at w
      split
      · rw [out]; omega
      · rw [put_other _ _ b', out]; omega
  · have w := weight_put S.bonded i n (fun _ => true) (fun _ => true) (fun _ _ => rfl) l nd hi
    have m := weight_put S.bonded i 0 (fun _ => true) (fun _ => true) (fun _ _ => rfl) l nd hi
    have := h.total_eq
    simp only [ite_true] at w m
    show S.total - S.bonded i + n = Finality.weight (put S.bonded i n) l fun _ => true
    omega

theorem Sound.move (h : Sound l S) (nd : l.Nodup) (m : Move) (hi : m.of ∈ l) : Sound l (S.move m) := by
  cases m with
  | stake i n t => exact h.restake nd hi n t
  | leave i =>
    have r := h.restake nd (i := i) hi 0 (S.to i)
    refine ⟨fun j g => r.behind_eq j ?_, r.total_eq⟩
    by_cases e : j = i
    · subst e; simp [Seats.move] at g
    · simpa [Seats.move, put_other _ _ e] using g

/-- **The weights are within the table's total**, those of any stakers together: `Finality.Table.total_ge`. -/
theorem weights_within_total (h : Sound l S) (holders : List Nat) (nd : holders.Nodup) : Finality.weight S.weight holders (fun _ => true) ≤ S.total := by
  let s : Nat → Bool := fun j => !(S.gone j || decide (S.bonded j = 0))
  have e : ∀ js : List Nat, Finality.weight S.weight js (fun _ => true) = Finality.weight (Finality.behind S.bonded l S.to) js s := by
    intro js
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [weight_cons, ih, ite_true]
      congr 1
      cases g : S.gone j
      · by_cases b : S.bonded j = 0
        · simp [Seats.weight, s, g, b]
        · simp [Seats.weight, s, g, b, h.behind_eq j g]
      · simp [Seats.weight, s, g]
  rw [e, weight_behind S.bonded l S.to s holders nd, h.total_eq]
  exact weight_le_all ..

/-- **Nobody is held by whom it stands behind**, nor by who stands behind it: whatever the accounts are, a stake is what its owner says, behind whom it says, and no other stake changes. -/
theorem nobody_is_held (S : Seats) (i n t : Nat) : (S.move (.stake i n t)).bonded i = n ∧ (S.move (.stake i n t)).to i = t ∧
    (∀ j, j ≠ i → (S.move (.stake i n t)).bonded j = S.bonded j) ∧ (S.move (.stake i n t)).gone = S.gone :=
  ⟨put_same .., put_same .., fun _ ne => put_other _ _ ne, rfl⟩

/-- A staker that was convicted counts for nothing, and neither does what stands behind it. -/
theorem gone_counts_for_nothing (S : Seats) (i : Nat) : (S.move (.leave i)).weight i = 0 := by simp [Seats.weight, Seats.move]

end Seats

/-! ## At the beginning of an epoch -/

section Start

variable {α β : Type}

/-- The state after each of the moves `r`, with the epoch each is made in. -/
def after (S : Seats) : List (Nat × Move) → List (Nat × Seats)
  | [] => []
  | (e, m) :: r => (e, S.move m) :: after (S.move m) r

/-- The state when epoch `e` began. -/
def startOf (r : List (Nat × Move)) (e : Nat) : Seats := Tables.was Seats.none (after .none r) e

/-- Whether a move writes in the account `j`. -/
def touches (S : Seats) (j : Nat) : Move → Bool
  | .stake i _ t => decide (j = i ∨ (j = S.to i ∨ j = t) ∧ S.gone j = false)
  | .leave i => decide (j = i ∨ j = S.to i ∧ S.gone j = false)

/-- What is written in the account `j`: its weight, when a move changes the account. -/
def written (j : Nat) (S : Seats) : List (Nat × Move) → List (Nat × Nat)
  | [] => []
  | (e, m) :: r => (if touches S j m = true then [(e, (S.move m).weight j)] else []) ++ written j (S.move m) r

theorem was_cons (first : α) (c : Nat × α) (r : List (Nat × α)) (e : Nat) :
    Tables.was first (c :: r) e = Tables.was (if c.1 < e then c.2 else first) r e := by
  unfold Tables.was
  by_cases h : c.1 < e
  · simp only [List.filter_cons, h, decide_true, ite_true, List.getLast?_cons]
    cases (r.filter fun c => decide (c.1 < e)).getLast? <;> rfl
  · simp [h]

theorem was_map (f : α → β) (e : Nat) : ∀ (r : List (Nat × α)) (first : α), Tables.was (f first) (r.map fun c => (c.1, f c.2)) e = f (Tables.was first r e)
  | [], _ => rfl
  | c :: r, first => by
    rw [List.map_cons, was_cons, was_cons, ← was_map f e r]
    split <;> rfl

theorem untouched {S : Seats} {j : Nat} {m : Move} (h : touches S j m = false) : (S.move m).weight j = S.weight j := by
  have key : ∀ i n t, j ≠ i → (S.gone j = false → j ≠ S.to i ∧ j ≠ t) → (S.restake i n t).weight j = S.weight j := by
    intro i n t ne far
    have b : (S.restake i n t).bonded j = S.bonded j := put_other _ _ ne
    have g : (S.restake i n t).gone j = S.gone j := rfl
    unfold Seats.weight
    rw [b, g]
    cases hg : S.gone j
    · obtain ⟨f₁, f₂⟩ := far hg
      have : (S.restake i n t).behind j = S.behind j := by
        simp only [Seats.restake]
        split <;> split <;> simp [put_other _ _ f₁, put_other _ _ f₂]
      rw [this]
    · simp
  cases m with
  | stake i n t =>
    simp only [touches, decide_eq_false_iff_not, not_or, not_and] at h
    exact key i n t h.1 fun g => ⟨fun e => h.2 (.inl e) g, fun e => h.2 (.inr e) g⟩
  | leave i =>
    simp only [touches, decide_eq_false_iff_not, not_or, not_and] at h
    have := key i 0 (S.to i) h.1 fun g => ⟨fun e => h.2 e g, fun e => h.2 e g⟩
    rw [← this]
    simp [Seats.weight, Seats.move, put_other _ _ h.1]

theorem was_first (first : α) (r : List (Nat × α)) (e : Nat) (late : ∀ c ∈ r, e ≤ c.1) : Tables.was first r e = first := by
  unfold Tables.was
  rw [List.filter_eq_nil_iff.mpr fun c hc => by simp [late c hc]]
  rfl

theorem after_epochs : ∀ (r : List (Nat × Move)) (S : Seats), (after S r).map Prod.fst = r.map Prod.fst
  | [], _ => rfl
  | (_, m) :: r, S => by simp only [after, List.map_cons, after_epochs r (S.move m)]

theorem written_epochs (j : Nat) : ∀ (r : List (Nat × Move)) (S : Seats), ((written j S r).map Prod.fst).Sublist (r.map Prod.fst)
  | [], _ => List.Sublist.refl _
  | (e, m) :: r, S => by
    have ih := written_epochs j r (S.move m)
    simp only [written]
    split
    · simpa using ih
    · simpa using ih.trans (List.sublist_cons_self ..)

/-- **What an account has written is all**: a change that leaves its weight as it was need not be written. -/
theorem written_is_all (j e : Nat) : ∀ (r : List (Nat × Move)) (S : Seats), (r.map Prod.fst).Pairwise (· ≤ ·) →
    Tables.was (S.weight j) (written j S r) e = (Tables.was S (after S r) e).weight j
  | [], _, _ => rfl
  | (c, m) :: r, S, order => by
    rw [List.map_cons, List.pairwise_cons] at order
    by_cases h : c < e
    · have ih := written_is_all j e r (S.move m) order.2
      simp only [written, after]
      rw [was_cons]
      simp only [h, ite_true]
      cases t : touches S j m
      · simp only [Bool.false_eq_true, ite_false, List.nil_append]; rw [← untouched t]; exact ih
      · simp only [ite_true, List.singleton_append]; rw [was_cons]; simp only [h, ite_true]; exact ih
    · have late : ∀ x ∈ ((c, m) :: r).map Prod.fst, e ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_of_not_lt h
        · exact Nat.le_trans (Nat.le_of_not_lt h) (order.1 x hx)
      rw [was_first _ _ e fun c hc => late _ ((written_epochs j _ S).subset (List.mem_map_of_mem hc)),
        was_first _ _ e fun c hc => late _ (after_epochs _ S ▸ List.mem_map_of_mem hc)]

/-- The tables of the last epochs as they are kept from changes. -/
def ring (first : α) (l : List (Nat × α)) : Tables α := l.foldl (fun T c => T.change c.1 c.2) ⟨first, 0, fun _ => first⟩

/-- **An account has its weight at the beginning of each epoch** (`Staker::weight_at`), of the last four that began before it changed last and of all since. -/
theorem weight_at_start (j : Nat) (r : List (Nat × Move)) (order : (r.map Prod.fst).Pairwise (· ≤ ·)) (e : Nat) :
    (ring 0 (written j .none r)).at_ e = if (ring 0 (written j .none r)).begun ≤ e + 4 then some ((startOf r e).weight j) else none := by
  have t := Tables.table_at_start 0 (written j .none r) (order.sublist (written_epochs j r _)) e
  have w := written_is_all j e r .none order
  rw [show Seats.none.weight j = 0 by simp [Seats.weight, Seats.none]] at w
  rw [w] at t
  exact t

/-- And the vault the table's total (`table_at`), which every change writes. -/
theorem total_at_start (r : List (Nat × Move)) (order : (r.map Prod.fst).Pairwise (· ≤ ·)) (e : Nat) :
    let T := ring 0 ((after .none r).map fun c => (c.1, c.2.total))
    T.at_ e = if T.begun ≤ e + 4 then some (startOf r e).total else none := by
  have o : (((after .none r).map fun c => (c.1, c.2.total)).map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.map_map]
    show ((after .none r).map Prod.fst).Pairwise (· ≤ ·)
    rw [after_epochs]; exact order
  have t := Tables.table_at_start 0 _ o e
  rw [show (0 : Nat) = Seats.none.total from rfl, was_map Seats.total e] at t
  exact t

theorem was_has (P : α → Prop) {first : α} {l : List (Nat × α)} (h : P first) (all : ∀ c ∈ l, P c.2) (e : Nat) : P (Tables.was first l e) := by
  unfold Tables.was
  cases g : (l.filter fun c => decide (c.1 < e)).getLast? with
  | none => exact h
  | some c => exact all c (List.mem_filter.mp (List.mem_of_getLast? g)).1

theorem after_sound {l : List Nat} (nd : l.Nodup) : ∀ (r : List (Nat × Move)) (S : Seats), S.Sound l → (∀ c ∈ r, c.2.of ∈ l) → ∀ c ∈ after S r, c.2.Sound l
  | [], _, _, _, c, hc => by simp [after] at hc
  | (e, m) :: r, S, h, on, c, hc => by
    have h' := h.move nd m (on (e, m) (List.mem_cons_self ..))
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h'
    · exact after_sound nd r _ h' (fun c hc => on c (List.mem_cons_of_mem _ hc)) c hc

/-- **The table of epoch `e`**: the accounts `l`, each with what stood behind it when the epoch began, measured against all that was staked then. -/
def tableAt {l : List Nat} (nd : l.Nodup) (r : List (Nat × Move)) (on : ∀ c ∈ r, c.2.of ∈ l) (e : Nat) : Finality.Table Nat where
  voters := l
  nodup := nd
  stake := (startOf r e).weight
  total := (startOf r e).total
  total_ge := Seats.weights_within_total (was_has _ (Seats.sound_none l) (after_sound nd r _ (Seats.sound_none l) on) e) l nd

end Start

/-! ## What L1 takes -/

/-- **L1's rule** for the signers `by_` of a statement and the table of epoch `e`: their keys ascend, and what stood behind them is more than two thirds of the total. -/
def Takes (key : Nat → Nat) (S : Seats) (by_ : List Nat) : Prop := by_.Pairwise (fun a b => key a < key b) ∧ 2 * S.total < 3 * (by_.map S.weight).sum

/-- Each signer is there once, so what they are counted for is what a set of them has. -/
theorem sum_le_weight (f : Nat → Nat) (l : List Nat) : ∀ s : List Nat, s.Nodup → (∀ i ∈ s, i ∈ l) → (s.map f).sum ≤ weight f l (fun i => decide (i ∈ s))
  | [], _, _ => Nat.zero_le _
  | x :: s, nd, sub => by
    rw [List.nodup_cons] at nd
    have ih := sum_le_weight f l s nd.2 fun i hi => sub i (List.mem_cons_of_mem _ hi)
    have two : weight f l (fun i => decide (i ∈ x :: s)) = weight f l (fun i => decide (i = x)) + weight f l (fun i => decide (i ∈ s)) := by
      rw [← weight_disjoint f l fun i _ h => by have := of_decide_eq_true h; subst this; simp [nd.1]]
      exact weight_congr f fun i _ => by simp
    have one : ∀ l : List Nat, x ∈ l → f x ≤ weight f l (fun i => decide (i = x)) := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        intro h
        rw [weight_cons]
        by_cases e : y = x
        · subst e; simp
        · have := ih ((List.mem_cons.mp h).resolve_left fun q => e q.symm); omega
    have := one l (sub x (List.mem_cons_self ..))
    rw [two, List.map_cons, List.sum_cons]; omega

/-- **What L1 takes is a quorum** of the table at the beginning of the epoch, as `Finality` counts one: `Finality.Table.quorums_share` and `conflict_convicts` hold of it. -/
theorem takes_is_certified {l : List Nat} (nd : l.Nodup) (r : List (Nat × Move)) (on : ∀ c ∈ r, c.2.of ∈ l) (e : Nat) {key : Nat → Nat} {by_ : List Nat}
    (accounts : ∀ i ∈ by_, i ∈ l) (t : Takes key (startOf r e) by_) : (tableAt nd r on e).Quorum fun i => decide (i ∈ by_) := by
  have once : by_.Nodup := t.1.imp fun lt e => by subst e; exact Nat.lt_irrefl _ lt
  exact Nat.lt_of_lt_of_le t.2 (Nat.mul_le_mul_left 3 (sum_le_weight _ l by_ once accounts))

/-- So two statements after one, both of which L1's rule takes by one table, were both signed by stakers with more than a third of it. -/
theorem two_takes_share {l : List Nat} (nd : l.Nodup) (r : List (Nat × Move)) (on : ∀ c ∈ r, c.2.of ∈ l) (e : Nat) {key : Nat → Nat} {a b : List Nat}
    (ha : ∀ i ∈ a, i ∈ l) (hb : ∀ i ∈ b, i ∈ l) (ta : Takes key (startOf r e) a) (tb : Takes key (startOf r e) b) :
    (startOf r e).total < 3 * weight (startOf r e).weight l (fun i => decide (i ∈ a) && decide (i ∈ b)) :=
  Finality.Table.quorums_share (T := tableAt nd r on e) (takes_is_certified nd r on e ha ta) (takes_is_certified nd r on e hb tb)

/-! ## At risk while it certifies -/

/-- The slot of L1 in which epoch `e` begins, and that from which no certificate by its table is taken (`takes_until`). -/
def begins (R : Rules) (e : Nat) : Nat := R.genesis + e * R.epoch
def until_ (R : Rules) (e : Nat) : Nat := begins R (e + 3)

/-- **A stake that was in the table of epoch `e` is at risk for the window after the last certificate by it.** -/
theorem slashable_while_certifying (R : Rules) {now e : Nat} (had : begins R e ≤ now) : until_ R e + R.window ≤ R.releasedAfter now := by
  unfold begins at had
  have begun : R.genesis ≤ now := by omega
  have le : e ≤ R.epochAt now := (Nat.le_div_iff_mul_le R.epoch_pos).mpr (by omega)
  have := Nat.mul_le_mul_right R.epoch (show e + 3 ≤ R.epochAt now + 3 by omega)
  simp only [Rules.releasedAfter, ite_eq_left begun, until_, begins]
  omega

/-- **Two statements of one number take all that stood behind who signed them.** `v` is any vault that an opening leads to, `h` a staker whose signatures are on both, by the table of epoch `e`, and the
evidence comes before the window after the last certificate by that table is over. Whoever sends it, `h` is convicted; it is found liable for that table; and from each staker `k` whose stake stood behind it then,
and who was not convicted itself, all that stood there is taken. `k` can have moved it or be on its way out: it is there. -/
theorem evidence_takes_it {R : Rules} {E : Sight} {t u h k e : Nat} {ops : List Op} {v : Vault} (r : Run R E t .opened ops u v) {f₁ f₂ : FinalBlock}
    (s₁ : E.verify h (.final f₁) = true) (s₂ : E.verify h (.final f₂) = true) (vault : f₁.instanceId = f₂.instanceId) (number : f₁.number = f₂.number) (two : f₁.name ≠ f₂.name)
    (t₁ : E.table f₁ e = true) (t₂ : E.table f₂ e = true) (begun : e < R.begunAt u) (in_time : u ≤ R.deadline e) (convicted : (v.stake h).convicted = true ∨ 0 < (v.stake h).atRisk)
    (stood : (v.standing k e).1 = h) (other : k ≠ h) (free : (v.stake k).convicted = false) (some_ : 0 < (v.standing k e).2) :
    ∃ ops' w, Run R E u v ops' u w ∧ (w.stake h).convicted = true ∧ w.liable h e = true ∧ (w.stake k).atRisk + (v.standing k e).2 = (v.stake k).atRisk ∧
      (w.burnt - v.burnt) + (w.bounties - v.bounties) = (v.standing k e).2 + (if (v.stake h).convicted = true then 0 else (v.stake h).atRisk) := by
  have guilty : ∀ c, judge (E.verify h) E.stripOk c (.twoFinals f₁ f₂) = true := fun c => by simp [judge, s₁, s₂, vault, number, two]
  -- Its own.
  obtain ⟨ops₁, a, ra, ca, ka, sa, ba⟩ : ∃ ops₁ a, Run R E u v ops₁ u a ∧ (a.stake h).convicted = true ∧ a.stake k = v.stake k ∧ a.standing k = v.standing k ∧
      (a.burnt - v.burnt) + (a.bounties - v.bounties) = (if (v.stake h).convicted = true then 0 else (v.stake h).atRisk) ∧ v.burnt ≤ a.burnt ∧ v.bounties ≤ a.bounties := by
    cases c : (v.stake h).convicted
    · obtain ⟨a, ha⟩ := the_guilty_is_convicted (R := R) (E := E) (now := u) (F := .twoFinals f₁ f₂) (convicted.resolve_left (by simp [c])) ((covered r).one h) (guilty _)
      have x := slash_takes_its_own ha
      have ne : (Op.slash h (.twoFinals f₁ f₂)).of ≠ some k := by simpa [Op.of] using fun e => other e.symm
      refine ⟨_, a, .act ha .stay, x.2.1, (others_do_not_matter ha ne).1, (others_leave_standing ha ne).1, by simpa using x.2.2.2.2.1, ?_⟩
      simp only [Vault.apply] at ha
      split at ha <;> cases ha
      exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
    · exact ⟨[], v, .stay, c, rfl, rfl, by simp, Nat.le_refl _, Nat.le_refl _⟩
  -- For which table.
  obtain ⟨ops₂, b, rb, cb, lb, kb, sb, bb⟩ : ∃ ops₂ b, Run R E u a ops₂ u b ∧ (b.stake h).convicted = true ∧ b.liable h e = true ∧ b.stake k = a.stake k ∧ b.standing k = a.standing k ∧
      b.burnt = a.burnt ∧ b.bounties = a.bounties := by
    rcases answers_for_each_table R E (now := u) (v := a) ca (guilty _) t₁ t₂ in_time begun with l | ⟨b, hb, l, same⟩
    · exact ⟨[], a, .stay, ca, l, rfl, rfl, rfl, rfl⟩
    · refine ⟨_, b, .act hb .stay, same ▸ ca, l, by rw [same], (others_leave_standing hb (by simp [Op.of])).1, ?_⟩
      simp only [Vault.apply] at hb
      split at hb <;> cases hb
      exact ⟨rfl, rfl⟩
  have rv := (r.append ra).append rb
  -- And what stood there.
  have at_ : b.standing k e = v.standing k e := by rw [sb, sa]
  have free' : (b.stake k).convicted = false := by rw [kb, ka]; exact free
  obtain ⟨w, hw⟩ := share_is_taken (sound rv) (covered rv) E (k := k) (e := e) begun (by rw [at_, stood]; exact lb) (by rw [at_, stood]; exact other.symm) free' (by rw [at_]; exact some_)
  have x := share_takes_it_all (sound rv) hw
  rw [at_, kb, ka] at x
  have lw := liable_stays hw lb
  have cw : (w.stake h).convicted = true := by rw [x.2.2.1 h other.symm]; exact cb
  refine ⟨_, w, (ra.append rb).append (.act hw .stay), cw, lw, x.1, ?_⟩
  have up : b.burnt ≤ w.burnt ∧ b.bounties ≤ w.bounties := by
    simp only [Vault.apply] at hw
    split at hw <;> cases hw
    exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  have := x.2.2.2.2.1
  omega

/-- **Two certificates that conflict cost more than a third of the stake.** Two statements after one, both of which L1's rule takes by one table: behind stakers who signed both stood more than a third of all the
stake there was when the table's epoch began, by who owns it. `evidence_takes_it` takes that from each of them. -/
theorem conflict_costs_a_third {l : List Nat} (nd : l.Nodup) (r : List (Nat × Move)) (on : ∀ c ∈ r, c.2.of ∈ l) (e : Nat) {key : Nat → Nat} {a b : List Nat}
    (ha : ∀ i ∈ a, i ∈ l) (hb : ∀ i ∈ b, i ∈ l) (ta : Takes key (startOf r e) a) (tb : Takes key (startOf r e) b) :
    (startOf r e).total < 3 * weight (startOf r e).bonded l fun k => decide ((startOf r e).to k ∈ a) && decide ((startOf r e).to k ∈ b) := by
  have share := two_takes_share nd r on e ha hb ta tb
  have s : Seats.Sound l (startOf r e) := was_has _ (Seats.sound_none l) (after_sound nd r _ (Seats.sound_none l) on) e
  generalize startOf r e = S at share s ⊢
  let both : Nat → Bool := fun i => decide (i ∈ a) && decide (i ∈ b)
  have behind_ : weight S.weight l both ≤ weight (Finality.behind S.bonded l S.to) l both := by
    generalize hm : Finality.behind S.bonded l S.to = m
    clear share
    have each : ∀ j, S.weight j ≤ m j := fun j => by
      subst hm
      unfold Seats.weight
      split
      · exact Nat.zero_le _
      · next h => exact Nat.le_of_eq (s.behind_eq j (by simpa using fun g => h (.inl g)))
    clear s hm on ha hb nd
    induction l with
    | nil => exact Nat.le_refl _
    | cons j l ih => simp only [weight_cons]; have := each j; split <;> omega
  rw [weight_behind S.bonded l S.to both l nd] at behind_
  have fewer : weight S.bonded l (fun i => both (S.to i) && decide (S.to i ∈ l)) ≤ weight S.bonded l fun k => both (S.to k) :=
    weight_mono S.bonded fun i _ h => by simp only [Bool.and_eq_true] at h; exact h.1
  exact Nat.lt_of_lt_of_le share (Nat.mul_le_mul_left 3 (Nat.le_trans behind_ fewer))

/-- **A table that the vault still has is too old to certify.** Epochs of ten slots and a window of three. A stake leaves in slot 0, right after epoch 0 began, and may be paid back after slot 33. In epoch
4 the vault has the table of epoch 0 still, with the stake in it. The last certificate by that table was taken before slot 30. -/
#tooth tooth_a_kept_table_is_too_old :
    let R : Rules := ⟨1, 3, 0, 10, by decide⟩
    R.releasedAfter 0 = 33 ∧ (ring 5 [(0, 7), (3, 8)]).at_ 0 = some 5 ∧ until_ R 0 = 30 := by decide

/-! ## What is certified settles -/

/-- The places of the vault's digests: a batch's certified digest is in its place until it settles, and then the batch's own. -/
structure Digests where
  /-- Batches settled, and certified. -/
  next : Nat
  top : Nat
  place : Nat → Nat

/-- What the vault took and settled so far: a statement (`finality::take`), of a batch at most `A` ahead of the settled ones; and a batch (`SETTLE`) whose digest makes up the one
certified for its number. -/
inductive Digests.Holds (N A : Nat) (cert : Nat → Nat) : List Nat → List Nat → Digests → Prop
  | opened : Holds N A cert [] [] ⟨0, 0, fun _ => 0⟩
  | certify {cs bs d} (c : Nat) (h : Holds N A cert cs bs d) (near : d.top < d.next + A) : Holds N A cert (cs ++ [c]) bs ⟨d.next, d.top + 1, put d.place (d.top % N) c⟩
  | settle {cs bs d} (b : Nat) (h : Holds N A cert cs bs d) (ahead : d.next < d.top) (same : d.place (d.next % N) = cert b) :
      Holds N A cert cs (bs ++ [b]) ⟨d.next + 1, d.top, put d.place (d.next % N) b⟩

theorem places_apart {N i j : Nat} (ne : i ≠ j) (h₁ : i < j + N) (h₂ : j < i + N) : i % N ≠ j % N := fun e => by
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
    have := Nat.le_of_dvd (by omega) dvd
    omega
  · have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
    have := Nat.le_of_dvd (by omega) dvd
    omega

/-- **Each batch that settled is the one certified for its number**, and the vault still has the digest of every settled batch that is fewer than `N` before the last certified one. -/
theorem settles_as_certified {N A : Nat} {cert : Nat → Nat} (small : A ≤ N) {cs bs : List Nat} {d : Digests} (h : Digests.Holds N A cert cs bs d) :
    bs.map cert <+: cs ∧ ∀ s, s < bs.length → d.top ≤ s + N → bs[s]? = some (d.place (s % N)) := by
  suffices all : d.next = bs.length ∧ d.top = cs.length ∧ d.next ≤ d.top ∧ d.top ≤ d.next + A ∧ bs.map cert <+: cs ∧
      (∀ s, s < d.next → d.top ≤ s + N → bs[s]? = some (d.place (s % N))) ∧ ∀ s, d.next ≤ s → s < d.top → cs[s]? = some (d.place (s % N)) from
    ⟨all.2.2.2.2.1, fun s hs => all.2.2.2.2.2.1 s (all.1 ▸ hs)⟩
  induction h with
  | opened => simp
  | @certify cs bs d c h near ih =>
    obtain ⟨n, t, le, far, pre, old, new⟩ := ih
    refine ⟨n, by simp [t], by simp only; omega, by simp only; omega, pre.trans (List.prefix_append ..), fun s hs near' => ?_, fun s hs hs' => ?_⟩
    · simp only at hs near' ⊢
      rw [put_other _ _ (places_apart (by omega) (by omega) (by omega))]
      exact old s hs (by omega)
    · simp only at hs hs' ⊢
      by_cases e : s = d.top
      · subst e; rw [put_same, t]; simp
      · rw [put_other _ _ (places_apart e (by omega) (by omega)), List.getElem?_append_left (by omega)]
        exact new s hs (by omega)
  | @settle cs bs d b h ahead same ih =>
    obtain ⟨n, t, le, far, pre, old, new⟩ := ih
    refine ⟨by simp [n], t, by simp only; omega, by simp only; omega, ?_, fun s hs near => ?_, fun s hs hs' => ?_⟩
    · have here := new d.next (Nat.le_refl _) ahead
      rw [same, n] at here
      obtain ⟨rest, e⟩ := pre
      cases rest with
      | nil => rw [List.append_nil] at e; rw [← e, List.length_map] at t; omega
      | cons x rest =>
        rw [← e, List.getElem?_append_right (by simp)] at here
        simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at here
        exact ⟨rest, by rw [← e, List.map_append, here]; simp⟩
    · simp only at hs near ⊢
      by_cases e : s = d.next
      · subst e; rw [put_same, n]; simp
      · rw [put_other _ _ (places_apart e (by omega) (by omega)), List.getElem?_append_left (by omega)]
        exact old s (by omega) near
    · simp only at hs hs' ⊢
      rw [put_other _ _ (places_apart (by omega) (by omega) (by omega))]
      exact new s (by omega) hs'

/-! ## One statement a number -/

/-- **A staker on the rules is no culprit.** What it signed as certified are statements of `Finality`, one a number (`Net.Ruled.once`), each under the name `name`. So no two of
them are the evidence `twoFinals`, whoever shows them and however late. -/
theorem one_statement_a_number_is_no_fault {ι α : Type} {N : Finality.Net ι α} {i : ι} (ruled : N.Ruled i) (name : Finality.Statement α → Nat) {log : List Signed}
    (says : ∀ f, Signed.final f ∈ log → ∃ h, N.signs i h ∧ f.number = h.length ∧ f.name = name h) {verify : Signed → Bool} (key : ∀ m, verify m = true → m ∈ log)
    (stripOk : Nat → Nat → Nat → Bool) (c : FractalSolanaSquared.ChainView) (f₁ f₂ : FinalBlock) : judge verify stripOk c (.twoFinals f₁ f₂) = false := by
  refine Bool.eq_false_iff.mpr fun j => ?_
  simp only [judge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at j
  obtain ⟨⟨⟨⟨v₁, v₂⟩, _⟩, n⟩, ne⟩ := j
  obtain ⟨h₁, s₁, l₁, m₁⟩ := says f₁ (key _ v₁)
  obtain ⟨h₂, s₂, l₂, m₂⟩ := says f₂ (key _ v₂)
  exact ne (by rw [m₁, m₂, ruled.once h₁ h₂ s₁ s₂ (by omega)])

#assert_std_axioms Seats.weights_within_total Seats.nobody_is_held Seats.gone_counts_for_nothing weight_at_start total_at_start takes_is_certified two_takes_share
  slashable_while_certifying evidence_takes_it conflict_costs_a_third tooth_a_kept_table_is_too_old settles_as_certified one_statement_a_number_is_no_fault

end PanZk.Zkvm.Samasika.Certify
