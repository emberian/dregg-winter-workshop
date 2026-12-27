-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.MempoolLive

/-!
# Who keeps silent pays, and whoever proves goes on

`MempoolLive` shows that key holders who say nothing stop no batch: a sealed entry that nobody opened is void when its slots are over. That costs its sender the trade and the silent seats
nothing. And `Boundary` lets a vault freeze when nothing was settled for long enough, though anybody could have proved the next batch. Here are a rule for each, on the machine of those two files.

**Seats that keep silent.** Each of `n` seats has a bond and a key by which its share of an opening is checked; `t` shares open. An entry or a batch whose slots are over with fewer than `t` valid shares on
record is audited (`auditMissingShares`), one in an epoch. Every seat with a valid share there pays nothing. Every other one that still has a vote pays `leak`, which grows with the square of its `streak`. Up to
half goes to the senders who waited, no more than `comp` to each, and the rest is burnt.

* `honest_responder_never_leaked`: a seat whose valid share is on record at every audit keeps all its stake, whatever the others do.
* `withholding_coalition_bounded_and_ejected`: seats enough to stop an opening each lose stake at every audit, and have no vote after `k` epochs in a row with `quotient ≤ (k * rise)²`. The seats that answered are
  those that are left, so a key dealt to them has its quorum. `every_stall_is_paid_for`: taking turns does not help. If `w` seats with a vote are silent at each audit, there are no more than `stake / w` audits.
* `exact_bond_and_rebate_conservation`: bonds, rebates and what was burnt come to what there was. `silence_never_pays`: seats that are also the senders lose by it.

A share is checked against the seat's key alone, so a seat can answer for an envelope that opens to nothing. What nobody put on record cannot be told from what L1 did not let in: `keys` has to be long
enough for a share to get in. A new threshold is of a new key: what was sealed to the old one still needs `t` of the old seats, and is void without them.

**Batches that nobody proves.** `Step` is the machine of `Mail` with bonds, a fee with each entry and a bond of those whose turn it is to settle. When the oldest entry that waits has waited for half the
window, anybody with a proof settles, and has the fees of the entries it takes and `rate` for each out of that bond. While an entry waits, the vault can be frozen only when it has waited for the whole window.

* `permissionless_takeover_keeps_vault_live_and_executes_entry`, `anybody_takes_over`: from half the window on whoever has a proof goes on, on nobody's word. In the first the batch is given, in the second it is
  made of the entries that anybody can resolve.
* `two_tier_liveness_refines_boundary`: each instruction is one of `Mail` or changes nothing of it, so what `Boundary`, `WindOut` and `MempoolLive` prove holds; `an_entry_is_taken_or_returned`,
  `accountable_silence_never_freezes`: with the same bounds, and a supply of proofs (`ProofSupply`). `open_state_never_freezes`: where batches are run again the state under the root is that supply.
* `purse_is_conserved`; `parts_earn_what_the_whole_does`: a batch cut into parts earns no more. The reward is out of the bond of those whose turn it was, so whoever waits for it on purpose pays it to itself.
-/

namespace PanZk.Zkvm.AccountableLiveness

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared (Deposit Key Config Backend L2State net native net_bump)
open PanZk.Zkvm.SolanaSquared.Mempool (Law Faithful Keeps Shown Took replay took_is_replay credit back)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Mempool (Queue Post Sealing Word_ Turn Vouched sealedAs)

/-! ## Sums over seats -/

section Sums

variable {n : Nat}

def over (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

/-- How many seats have `p`. -/
def count (p : Fin n → Bool) : Nat := over fun i => if p i then 1 else 0

theorem over_le {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : over f ≤ over g := by
  unfold over
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

theorem over_add (f g : Fin n → Nat) : over (fun i => f i + g i) = over f + over g := by
  unfold over
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem over_one : over (fun _ : Fin n => 1) = n := by
  have : ∀ l : List (Fin n), (l.map fun _ => 1).sum = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  unfold over; rw [this, List.length_finRange]

theorem le_over (f : Fin n → Nat) (i : Fin n) : f i ≤ over f := by
  have : ∀ l : List (Fin n), i ∈ l → f i ≤ (l.map f).sum := fun l m => by
    induction l with
    | nil => cases m
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · have := ih m; omega
  exact this _ (List.mem_finRange i)

end Sums

/-! ## The audit -/

/-- What a vault was opened with. `t` valid shares open an entry within `keys` slots. -/
structure Rule (n : Nat) (ShareVk Batch Share : Type) where
  t : Nat
  keys : Nat
  publicShareKey : Fin n → ShareVk
  validShare : ShareVk → Batch → Share → Bool
  /-- A seat whose streak squared is this has nothing left. -/
  quotient : Nat
  /-- What a streak grows by at an audit at which the seat is silent. It falls by one at one at which it answers, and in an epoch without any. -/
  rise : Nat
  /-- With less stake a seat has no vote. -/
  least : Nat
  /-- The most that a sender is paid for one wait. -/
  comp : Nat
  /-- Slots of an epoch. There is one audit in each at most, so many entries of one epoch cost a seat that was away what one does. -/
  epoch : Nat
  epoch_pos : 0 < epoch
  quotient_pos : 0 < quotient
  rise_pos : 0 < rise
  least_pos : 0 < least

structure Bonds (n : Nat) where
  stake : Fin n → Nat
  streak : Fin n → Nat
  /-- The first epoch that may still be audited. -/
  next : Nat
  rebates : List (Dg × Nat)
  burnt : Nat

/-- What L1 has of a batch that is audited: the slot its time is counted from, the slot now, who waited for it, and the shares it was sent. -/
structure Record (n : Nat) (Batch Share : Type) where
  posted : Nat
  now : Nat
  batch : Batch
  senders : List Dg
  sent : Fin n → Option Share

/-- What a seat with the stake `s` and the streak `k` pays: `s * k² / quotient`, rounded up, and no more than it has. -/
def leak (quotient s k : Nat) : Nat := min s ((s * (k * k) + (quotient - 1)) / quotient)

theorem leak_le (q s k : Nat) : leak q s k ≤ s := Nat.min_le_left _ _

theorem leak_pos {q s k : Nat} (hq : 0 < q) (hs : 0 < s) (hk : 0 < k) : 0 < leak q s k := by
  have x := Nat.mul_pos hs (Nat.mul_pos hk hk)
  have : 1 ≤ (s * (k * k) + (q - 1)) / q := (Nat.le_div_iff_mul_le hq).2 (by omega)
  unfold leak; omega

theorem leak_all {q s k : Nat} (hq : 0 < q) (h : q ≤ k * k) : leak q s k = s := by
  have x := Nat.mul_le_mul_left s h
  have : s ≤ (s * (k * k) + (q - 1)) / q := (Nat.le_div_iff_mul_le hq).2 (by omega)
  unfold leak; omega

section Audit

variable {n : Nat} {ShareVk Batch Share : Type} (R : Rule n ShareVk Batch Share)

/-- Whether the seat's valid share is on record. -/
def present (r : Record n Batch Share) (i : Fin n) : Bool :=
  match r.sent i with
  | some s => R.validShare (R.publicShareKey i) r.batch s
  | none => false

/-- Whether the seat has a vote. -/
def active (b : Bonds n) (i : Fin n) : Bool := decide (R.least ≤ b.stake i)

def silent (b : Bonds n) (r : Record n Batch Share) (i : Fin n) : Bool := active R b i && !present R r i

/-- The epoch in which the batch's slots are over. -/
def epochOf (r : Record n Batch Share) : Nat := (r.posted + R.keys) / R.epoch

/-- The streak that a silent seat pays for. -/
def grown (b : Bonds n) (r : Record n Batch Share) (i : Fin n) : Nat := b.streak i - (epochOf R r - b.next) + R.rise

def debit (b : Bonds n) (r : Record n Batch Share) (i : Fin n) : Nat := if silent R b r i then leak R.quotient (b.stake i) (grown R b r i) else 0

/-- What each sender has: an equal part of half the debits, or `comp`. -/
def rebate (b : Bonds n) (r : Record n Batch Share) : Nat := min R.comp (over (debit R b r) / 2 / r.senders.length)

/-- The bonds after it. -/
def audited (b : Bonds n) (r : Record n Batch Share) : Bonds n where
  stake i := b.stake i - debit R b r i
  streak i := if silent R b r i then grown R b r i else b.streak i - (epochOf R r - b.next) - 1
  next := epochOf R r + 1
  rebates := r.senders.map (·, rebate R b r) ++ b.rebates
  burnt := b.burnt + (over (debit R b r) - r.senders.length * rebate R b r)

/-- **The audit of missing shares**, which anybody asks for: when the slots are over, fewer than `t` valid shares are on record, and the epoch has had none. -/
def auditMissingShares (b : Bonds n) (r : Record n Batch Share) : Option (Bonds n) :=
  if r.posted + R.keys < r.now ∧ b.next ≤ epochOf R r ∧ count (present R r) < R.t then some (audited R b r) else none

/-- Audits one after another, each with what `P` says of its number, the bonds before it and its record. -/
inductive Audits (P : Nat → Bonds n → Record n Batch Share → Prop) : Nat → Bonds n → Bonds n → Prop where
  | none_ (b : Bonds n) : Audits P 0 b b
  | more {k : Nat} {a b b' : Bonds n} (r : Record n Batch Share) (before : Audits P k a b) (is : auditMissingShares R b r = some b') (p : P k b r) : Audits P (k + 1) a b'

variable {R}

theorem audit_is {b b' : Bonds n} {r : Record n Batch Share} (h : auditMissingShares R b r = some b') :
    b' = audited R b r ∧ r.posted + R.keys < r.now ∧ b.next ≤ epochOf R r ∧ count (present R r) < R.t := by
  unfold auditMissingShares at h
  split at h
  · rename_i c; exact ⟨(Option.some.inj h).symm, c⟩
  · cases h

theorem debit_le (b : Bonds n) (r : Record n Batch Share) (i : Fin n) : debit R b r i ≤ b.stake i := by
  unfold debit; split
  · exact leak_le _ _ _
  · exact Nat.zero_le _

theorem present_pays_nothing {b : Bonds n} {r : Record n Batch Share} {i : Fin n} (h : present R r i = true) : debit R b r i = 0 := by
  simp [debit, silent, h]

theorem silent_pays {b : Bonds n} {r : Record n Batch Share} {i : Fin n} (h : silent R b r i = true) : 0 < debit R b r i := by
  have a : R.least ≤ b.stake i := by simp only [silent, active, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have := R.least_pos
  have := R.rise_pos
  rw [debit, ite_eq_left h]
  exact leak_pos R.quotient_pos (by omega) (by unfold grown; omega)

/-- **Who answers never pays.** Over any audits, whatever the other seats withhold and whoever asks: a seat whose valid share is on record at each has the stake it had. -/
theorem honest_responder_never_leaked {i : Fin n} {k : Nat} {a b : Bonds n}
    (h : Audits R (fun _ _ r => ∃ share, r.sent i = some share ∧ R.validShare (R.publicShareKey i) r.batch share = true) k a b) :
    b.stake i = a.stake i ∧ b.streak i ≤ a.streak i := by
  induction h with
  | none_ => exact ⟨rfl, Nat.le_refl _⟩
  | @more k a b b' r _ is p ih =>
    obtain ⟨share, sent, ok⟩ := p
    have here : present R r i = true := by simp only [present, sent, ok]
    obtain ⟨rfl, -⟩ := audit_is is
    refine ⟨?_, ?_⟩
    · show b.stake i - debit R b r i = a.stake i
      rw [present_pays_nothing here, ih.1]; rfl
    · have q : silent R b r i = false := by simp [silent, here]
      show (if silent R b r i then _ else _) ≤ _
      rw [q]
      have := ih.2
      simp only [Bool.false_eq_true, ite_false]
      omega

/-! ### Those who withhold -/

/-- None of the seats `W` has a valid share on record. -/
def Withheld (R : Rule n ShareVk Batch Share) (W : Fin n → Bool) (r : Record n Batch Share) : Prop := ∀ j, W j = true → present R r j = false

/-- An audit identifies the seats that really withheld. Any coalition
whose members lost stake failed to supply valid shares on this record. -/
theorem Withheld.of_losses {b b' : Bonds n} {r : Record n Batch Share} {W : Fin n → Bool}
    (audit : auditMissingShares R b r = some b') (lost : ∀ j, W j = true → b'.stake j < b.stake j) :
    Withheld R W r := by
  obtain ⟨rfl, _⟩ := audit_is audit
  intro j member
  cases p : present R r j with
  | false => rfl
  | true =>
    have loss : b.stake j - debit R b r j < b.stake j := lost j member
    rw [present_pays_nothing p] at loss
    omega

/-- More than `n - t` seats that withhold leave fewer than `t`. -/
theorem withheld_stalls {W : Fin n → Bool} (big : n < R.t + count W) {r : Record n Batch Share} (h : Withheld R W r) : count (present R r) < R.t := by
  have : count (present R r) + count W ≤ n := by
    rw [count, count, ← over_add]
    refine Nat.le_trans (over_le (g := fun _ => 1) fun i => ?_) (Nat.le_of_eq over_one)
    cases w : W i with
    | true => simp [h i w]
    | false => simp only [Bool.false_eq_true, ite_false]; split <;> omega
  omega

/-- The seats `W` withhold in one epoch after another. -/
abbrev InARow (R : Rule n ShareVk Batch Share) (W : Fin n → Bool) (k : Nat) (b : Bonds n) (r : Record n Batch Share) : Prop := Withheld R W r ∧ (k = 0 ∨ epochOf R r = b.next)

theorem streak_in_a_row {W : Fin n → Bool} {k : Nat} {a b : Bonds n} (h : Audits R (InARow R W) k a b) {j : Fin n} (w : W j = true) : b.stake j < R.least ∨ k * R.rise ≤ b.streak j := by
  induction h with
  | none_ => right; omega
  | @more k a b b' r _ is p ih =>
    obtain ⟨rfl, -⟩ := audit_is is
    rcases Nat.lt_or_ge (b.stake j) R.least with lt | ge
    · left; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt
    · right
      have q : silent R b r j = true := by simp [silent, active, ge, p.1 j w]
      show _ ≤ (if silent R b r j then grown R b r j else _)
      rw [ite_eq_left q, Nat.succ_mul]
      unfold grown
      rcases p.2 with rfl | e
      · omega
      · have := ih.resolve_left (by omega)
        omega

theorem ejected_in_a_row {W : Fin n → Bool} {k : Nat} {a b : Bonds n} (h : Audits R (InARow R W) k a b) (long : R.quotient ≤ (k * R.rise) * (k * R.rise)) {j : Fin n}
    (w : W j = true) : active R b j = false := by
  have := R.quotient_pos
  have := R.least_pos
  cases h with
  | none_ => simp only [Nat.zero_mul] at long; omega
  | @more k _ b _ r before is p =>
    obtain ⟨rfl, -⟩ := audit_is is
    refine decide_eq_false (Nat.not_le.2 ?_)
    show b.stake j - debit R b r j < R.least
    rcases Nat.lt_or_ge (b.stake j) R.least with lt | ge
    · omega
    · have q : silent R b r j = true := by simp [silent, active, ge, p.1 j w]
      have g : (k + 1) * R.rise ≤ grown R b r j := by
        rw [Nat.succ_mul]; unfold grown
        rcases p.2 with rfl | e
        · omega
        · have := (streak_in_a_row before w).resolve_left (by omega)
          omega
      rw [debit, ite_eq_left q, leak_all R.quotient_pos (Nat.le_trans long (Nat.mul_le_mul g g))]
      omega

/-- The seats that answered while `W` withheld have what they had. -/
theorem others_keep {W : Fin n → Bool} {k : Nat} {a b : Bonds n} (h : Audits R (fun k b r => InARow R W k b r ∧ ∀ i, W i = false → present R r i = true) k a b) :
    Audits R (InARow R W) k a b ∧ ∀ i, W i = false → b.stake i = a.stake i := by
  induction h with
  | none_ => exact ⟨.none_ _, fun _ _ => rfl⟩
  | @more k a b b' r _ is p ih =>
    refine ⟨.more r ih.1 is p.1, fun i wi => ?_⟩
    obtain ⟨rfl, -⟩ := audit_is is
    show b.stake i - debit R b r i = a.stake i
    rw [present_pays_nothing (p.2 i wi), ih.2 i wi]; rfl

/-- **Seats that can stop an opening pay each time they do, and soon have no vote.** `W` are more than `n - t` seats, whatever `n` and `t` are.
1. If they withhold until the slots are over, the epoch's audit goes through, whatever the others do, and each of them that has a vote loses stake at it.
2. After `k` epochs in a row, with `quotient ≤ (k * rise)²`, none of them has a vote. There is such a `k`.
3. If the others answered in those, the seats with a vote are exactly the others that had one. So any rule for the quorum of a new key that asks for no more seats than there are is met by the seats that answer. -/
theorem withholding_coalition_bounded_and_ejected {W : Fin n → Bool} (big : n < R.t + count W) (a : Bonds n) :
    (∀ b r, Withheld R W r → r.posted + R.keys < r.now → b.next ≤ epochOf R r →
      ∃ b', auditMissingShares R b r = some b' ∧ ∀ j, W j = true → active R b j = true → b'.stake j < b.stake j) ∧
    (∀ k b, Audits R (InARow R W) k a b → R.quotient ≤ (k * R.rise) * (k * R.rise) → ∀ j, W j = true → active R b j = false) ∧
    (∃ k, R.quotient ≤ (k * R.rise) * (k * R.rise)) ∧
    (∀ k b, Audits R (fun k b r => InARow R W k b r ∧ ∀ i, W i = false → present R r i = true) k a b → R.quotient ≤ (k * R.rise) * (k * R.rise) →
      (∀ i, active R b i = (active R a i && !W i)) ∧
      ∀ quorum : Nat → Nat, (∀ m, quorum m ≤ m) → quorum (count (active R b)) ≤ count fun i => active R b i && !W i) := by
  refine ⟨fun b r w late new => ⟨_, ite_eq_left ⟨late, new, withheld_stalls big w⟩, fun j wj aj => ?_⟩, fun k b h long j w => ejected_in_a_row h long w, ⟨R.quotient, ?_⟩, fun k b h long => ?_⟩
  · have p := silent_pays (R := R) (b := b) (r := r) (i := j) (by simp [silent, aj, w j wj])
    have := debit_le (R := R) b r j
    show b.stake j - debit R b r j < b.stake j
    omega
  · have x := Nat.le_mul_of_pos_right R.quotient R.rise_pos
    exact Nat.le_trans x (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le R.quotient_pos x))
  · obtain ⟨row, kept⟩ := others_keep h
    have left : ∀ i, active R b i = (active R a i && !W i) := fun i => by
      cases w : W i with
      | true => simp [ejected_in_a_row row long w]
      | false => simp [active, kept i w]
    refine ⟨left, fun quorum fits => Nat.le_trans (fits _) (over_le fun i => ?_)⟩
    cases w : W i with
    | true => simp [ejected_in_a_row row long w]
    | false => simp [w]

/-- **However the seats take turns, a stall is paid for.** Where at each audit `w` seats with a vote or more are silent, whichever they are and whenever it is, `w` times the number of audits is no more than the
stake that went. -/
theorem every_stall_is_paid_for {w k : Nat} {a b : Bonds n} (h : Audits R (fun _ b r => w ≤ count (silent R b r)) k a b) : k * w + over b.stake ≤ over a.stake := by
  induction h with
  | none_ => omega
  | @more k a b b' r _ is p ih =>
    obtain ⟨rfl, -⟩ := audit_is is
    have paid : count (silent R b r) + over (audited R b r).stake ≤ over b.stake := by
      rw [count, ← over_add]
      refine over_le fun i => ?_
      have := debit_le (R := R) b r i
      show _ + (b.stake i - debit R b r i) ≤ _
      split
      · rename_i q; have := silent_pays q; omega
      · omega
    rw [Nat.succ_mul]; omega

/-! ### Where it goes -/

theorem amt_each (l : List Dg) (x : Nat) : amt (l.map (·, x)) = l.length * x := by
  induction l with
  | nil => simp [amt]
  | cons a l ih => simp only [amt, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢; omega

theorem rebates_le_half (b : Bonds n) (r : Record n Batch Share) : r.senders.length * rebate R b r ≤ over (debit R b r) / 2 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (Nat.mul_div_le _ _)

/-- All that the bonds, the senders and the fire have. -/
def Bonds.total (b : Bonds n) : Nat := over b.stake + amt b.rebates + b.burnt

/-- **To the lamport**: over any audits, stake, rebates and what was burnt come to what they were. -/
theorem exact_bond_and_rebate_conservation {P : Nat → Bonds n → Record n Batch Share → Prop} {k : Nat} {a b : Bonds n} (h : Audits R P k a b) :
    over b.stake + amt b.rebates + b.burnt = over a.stake + amt a.rebates + a.burnt := by
  induction h with
  | none_ => rfl
  | @more k a b b' r _ is _ ih =>
    obtain ⟨rfl, -⟩ := audit_is is
    have s : over (audited R b r).stake + over (debit R b r) = over b.stake := by
      rw [← over_add]
      congr 1; funext i
      exact Nat.sub_add_cancel (debit_le b r i)
    have half := rebates_le_half (R := R) b r
    simp only [audited, amt_append, amt_each] at s ⊢
    omega

/-- **Nobody withholds for the rebate**: at an audit at which a seat with a vote is silent, the seats and the senders together have less after it. -/
theorem silence_never_pays {b b' : Bonds n} {r : Record n Batch Share} (h : auditMissingShares R b r = some b') {j : Fin n} (q : silent R b r j = true) :
    over b'.stake + amt b'.rebates < over b.stake + amt b.rebates := by
  have c := exact_bond_and_rebate_conservation (R := R) (P := fun _ _ _ => True) (.more r (.none_ b) h trivial)
  obtain ⟨rfl, -⟩ := audit_is h
  have half := rebates_le_half (R := R) b r
  have := Nat.lt_of_lt_of_le (silent_pays q) (le_over (debit R b r) j)
  simp only [audited] at c ⊢
  omega

/-- A second audit in the same epoch, or in an earlier one, is refused. -/
theorem once_an_epoch {b b' : Bonds n} {r r' : Record n Batch Share} (h : auditMissingShares R b r = some b') (same : epochOf R r' ≤ epochOf R r) : auditMissingShares R b' r' = none := by
  obtain ⟨rfl, -⟩ := audit_is h
  refine ite_eq_right fun c => ?_
  have : epochOf R r + 1 ≤ epochOf R r' := c.2.1
  omega

end Audit

/-! ## Settling in turn, and out of turn -/

/-- Who may settle first, what a late batch earns for each entry besides its fee, and the check of a proof that a batch leads from a root and a place in the queue to others, with these exits.
The proof names whom it pays, first: so nobody is paid for a proof of somebody else's that they saw. -/
structure Duty (Proof : Type) where
  leader : Nat → Dg
  rate : Nat
  verifies : Dg → Dg → Nat → Nat → List Deposit → List (Dg × Nat) → Dg → Proof → Bool

/-- The port with its queue, the seats' bonds, the fee of each entry, the bond of those whose turn it is, and what was paid out of fees and that bond. -/
structure Desk (C E : Type) (n : Nat) (Share : Type) where
  m : Mail C E
  b : Bonds n
  fees : List Nat
  bond : Nat
  earned : List (Dg × Nat)
  /-- All that was ever put into fees and that bond. -/
  funded : Nat
  /-- Valid shares accepted on L1, by the post index and the seat. -/
  shares : Nat → Fin n → Option Share

/-- The oldest entry that no batch took has waited for `half` slots (`Pressed`). -/
def waits (p : Port) (now half : Nat) : Bool :=
  match p.sent[p.v.inbox]? with
  | some t => decide (t + half ≤ now)
  | none => false

theorem waits_iff {p : Port} {now half : Nat} : waits p now half = true ↔ Pressed p now half := by
  unfold waits Pressed; split <;> simp_all

/-- The first tier: from here on whoever has a proof may settle. The second is the window itself. -/
def takeoverWindow (p : Port) : Nat := p.window / 2

section Machine

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg} {K X C E : Type} {n : Nat} {ShareVk Share Proof : Type}

/-- The resolved entries from the current cursor up to, but excluding, the new cursor. -/
def slice (ds : List Deposit) (lo hi : Nat) : List Deposit := (ds.drop lo).take (hi - lo)

/-- The check must authenticate the book under this vault, with these crossings,
the declared number of entries, and no actions beyond what they require. -/
def Duty.Authenticates {P : Type} (D : Duty Proof) (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (vault : Dg) : Prop :=
  ∀ who pre lo hi es post proof,
    D.verifies who pre lo hi (slice cfg.deposits lo hi) es post proof = true →
    ∃ x : Left, BookStep H Q pre vault post x ∧ (∀ y ∈ x.claims, Held H Q be vault y) ∧
      NextDeposits H Q cfg lo x.deposits ∧ hi = lo + x.deposits.length ∧
      x.acts = owes x.exits (w64 lo) x.deposits ∧ es = x.exits.map (fun e => (e.to, e.n.toNat))

/-- A reader checks the proof against the prover, roots, and resolved deposits,
returning the public crossings. The duty itself checks both counts and payouts. -/
def Duty.fromBook (leader : Nat → Dg) (rate : Nat)
    (read : Dg → Dg → Nat → List Deposit → Dg → Proof → Option Left) : Duty Proof where
  leader := leader
  rate := rate
  verifies who pre lo hi ds es post proof :=
    match read who pre lo ds post proof with
    | none => false
    | some x => decide (hi = lo + x.deposits.length ∧ ds.length = x.deposits.length ∧
        x.acts = owes x.exits (w64 lo) x.deposits ∧ es = x.exits.map (fun e => (e.to, e.n.toNat)))

/-- Local entry checks against the supplied slice become the book's absolute
indices. No assumption about the reader is needed for the cursor or payouts. -/
theorem Duty.fromBook_authenticates {P : Type} {be : Backend P} (cfg : Config)
    (leader : Nat → Dg) (rate : Nat) (read : Dg → Dg → Nat → List Deposit → Dg → Proof → Option Left)
    (sound : ∀ who pre lo ds post proof x, read who pre lo ds post proof = some x →
      BookStep H Q pre vault post x ∧ (∀ y ∈ x.claims, Held H Q be vault y) ∧
      ∀ i (h : i < x.deposits.length), ∃ d, ds[i]? = some d ∧ EntryIs H Q d x.deposits[i]) :
    (Duty.fromBook leader rate read).Authenticates H Q cfg be vault := by
  intro who pre lo hi es post proof ok
  simp only [Duty.fromBook] at ok
  split at ok
  · cases ok
  next x hx =>
    obtain ⟨size, _, actions, exits⟩ := of_decide_eq_true ok
    obtain ⟨step, held, entries⟩ := sound _ _ _ _ _ _ _ hx
    refine ⟨x, step, held, ?_, size, actions, exits⟩
    intro i h
    obtain ⟨d, got, entry⟩ := entries i h
    rw [slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at got
    exact ⟨d, got, entry⟩

/-- The kernel assumptions and the opening of the root from which the batch starts. -/
structure Opening {P : Type} (D : Duty Proof) (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P)
    (law : Law) (vault pre : Dg) (lo : Nat) (s : L2State) : Prop where
  checked : D.Authenticates H Q cfg be vault
  intact : ¬ Broken H Q
  book : BookCfg H Q cfg
  honest : Honest H Q cfg be law
  faithful : Faithful cfg be law
  keeps : Keeps law
  signatures : TakesSigs H Q be vault
  good : Good s
  state : StateIn H Q s
  root : RootIn H Q s
  opens : rootOf H s = pre
  cursor : s.inbox = lo

/-- Reconstruct the opening at any settled cursor by replaying the certified
prefix from the initial ledger. This includes the initial vault with no batches. -/
theorem Opening.of_chain {P : Type} [Nonempty P] {D : Duty Proof} {cfg : Config} {be : Backend P}
    {law : Law} {s₀ : L2State} {pre : Dg} {lo : Nat}
    (auth : D.Authenticates H Q cfg be vault) (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    (honest : Honest H Q cfg be law) (faithful : Faithful cfg be law) (keeps : Keeps law)
    (sigs : TakesSigs H Q be vault) (z : s₀.inbox = 0) (g : Good s₀) (w : StateIn H Q s₀) (ri : RootIn H Q s₀)
    (chain : Chained H Q cfg be vault s₀ pre lo) :
    Opening D H Q cfg be law vault pre lo (replay cfg law s₀ (cfg.deposits.take lo)) := by
  obtain ⟨cursor, good, state, root, opens, _⟩ := chained_is_replay nb bc honest faithful keeps sigs z g w ri chain
  exact ⟨auth, nb, bc, honest, faithful, keeps, sigs, good, state, root, opens, cursor⟩

/-- The root and the entire kernel run are determined by the resolved slice. -/
theorem Opening.executes {P : Type} [Nonempty P] {D : Duty Proof} {cfg : Config} {be : Backend P} {law : Law}
    {pre who post : Dg} {lo hi : Nat} {s : L2State} {es : List (Dg × Nat)} {proof : Proof}
    (o : Opening D H Q cfg be law vault pre lo s)
    (proved : D.verifies who pre lo hi (slice cfg.deposits lo hi) es post proof = true) :
    let u := replay cfg law s (slice cfg.deposits lo hi)
    (∃ as, Took cfg be law s as u) ∧ u.inbox = hi ∧ Good u ∧ StateIn H Q u ∧ RootIn H Q u ∧ rootOf H u = post := by
  obtain ⟨x, batch, held, entries, size, actions, _⟩ := o.checked _ _ _ _ _ _ _ proved
  obtain ⟨as, u, ran, end_, good, state, root, post'⟩ :=
    (entries_alone o.book o.honest o.signatures batch held o.good o.state o.root o.opens
      (by rw [o.cursor]; exact entries) (by rw [o.cursor]; exact actions)).resolve_left o.intact
  have atEnd : u.inbox = hi := by rw [end_, o.cursor, ← size]
  have eq := (took_is_replay o.faithful o.keeps ran).2
  rw [o.cursor, atEnd] at eq
  change u = replay cfg law s (slice cfg.deposits lo hi) at eq
  rw [← eq]
  exact ⟨⟨as, ran⟩, atEnd, good, state, root, post'⟩

/-- A verified continuation of a settled chain opens the replay of the longer
prefix. The kernel run connects the two prefix states at exactly these cursors. -/
theorem verified_continuation {P : Type} [Nonempty P] {D : Duty Proof} {cfg : Config} {be : Backend P}
    {law : Law} {s₀ : L2State} {pre who post : Dg} {lo hi : Nat} {es : List (Dg × Nat)} {proof : Proof}
    (auth : D.Authenticates H Q cfg be vault) (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg)
    (honest : Honest H Q cfg be law) (faithful : Faithful cfg be law) (keeps : Keeps law)
    (sigs : TakesSigs H Q be vault) (z : s₀.inbox = 0) (g : Good s₀) (w : StateIn H Q s₀) (ri : RootIn H Q s₀)
    (chain : Chained H Q cfg be vault s₀ pre lo)
    (proved : D.verifies who pre lo hi (slice cfg.deposits lo hi) es post proof = true) :
    Chained H Q cfg be vault s₀ post hi ∧
    Opening D H Q cfg be law vault post hi (replay cfg law s₀ (cfg.deposits.take hi)) ∧
    ∃ as, Took cfg be law (replay cfg law s₀ (cfg.deposits.take lo)) as (replay cfg law s₀ (cfg.deposits.take hi)) := by
  have before := Opening.of_chain auth nb bc honest faithful keeps sigs z g w ri chain
  obtain ⟨⟨as, ran⟩, _⟩ := before.executes proved
  obtain ⟨x, batch, held, entries, size, actions, _⟩ := auth _ _ _ _ _ _ _ proved
  have after : Chained H Q cfg be vault s₀ post hi := size.symm ▸ Chained.batch chain batch held entries actions
  refine ⟨after, Opening.of_chain auth nb bc honest faithful keeps sigs z g w ri after, as, ?_⟩
  have join : cfg.deposits.take lo ++ slice cfg.deposits lo hi = cfg.deposits.take hi := by
    rw [slice, ← List.take_add, Nat.add_sub_of_le (by omega)]
  rw [← join]
  simp only [replay, List.foldl_append]
  exact ran

/-- Changing just the settled root cannot preserve acceptance, even with another proof. -/
#tooth tooth_replay_fixes_the_root : ∀ {P : Type} [Nonempty P] {D : Duty Proof} {cfg : Config} {be : Backend P} {law : Law}
    {pre who post other : Dg} {lo hi : Nat} {s : L2State} {es : List (Dg × Nat)} {proof : Proof},
    Opening D H Q cfg be law vault pre lo s →
    D.verifies who pre lo hi (slice cfg.deposits lo hi) es post proof = true → other ≠ post →
    ∀ p, D.verifies who pre lo hi (slice cfg.deposits lo hi) es other p ≠ true := by
  intro P inst D cfg be law pre who post other lo hi s es proof o ok change_ p bad
  exact change_ ((o.executes bad).2.2.2.2.2.symm.trans (o.executes ok).2.2.2.2.2)

/-- The fees of the entries that a batch up to `inbox'` takes. -/
def Desk.purse (st : Desk C E n Share) (inbox' : Nat) : Nat := ((st.fees.take inbox').drop st.m.p.v.inbox).sum

/-- What it earns besides, out of the bond, if it comes late. -/
def Desk.bounty (D : Duty Proof) (st : Desk C E n Share) (now inbox' : Nat) : Nat :=
  if waits st.m.p now (takeoverWindow st.m.p) then min st.bond (D.rate * (inbox' - st.m.p.v.inbox)) else 0

/-- After `who` settled a batch. -/
def Desk.settled (D : Duty Proof) (st : Desk C E n Share) (now : Nat) (who : Dg) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) : Desk C E n Share :=
  { st with
    m := ⟨⟨{ st.m.p.v with inbox := inbox', exits := st.m.p.v.exits ++ es, root := root', settledAt := now }, st.m.p.sent, st.m.p.window, st.m.p.gap⟩, st.m.q⟩
    bond := st.bond - st.bounty D now inbox'
    earned := (who, st.purse inbox' + st.bounty D now inbox') :: st.earned }

variable (S : Sealing K X C E) (R : Rule n ShareVk Nat Share) (says : Nat → Word_ K X → Prop) [∀ i w, Decidable (says i w)] (D : Duty Proof)

/-- The new entry, its deposit, and its fee are stored at the same index. -/
def Desk.posted (st : Desk C E n Share) (now : Nat) (x : Post C E) (back : Dg) (l fee : Nat) : Desk C E n Share :=
  { st with
    m := ⟨⟨{ st.m.p.v with deposits := st.m.p.v.deposits ++ [(back, l)], lamports := st.m.p.v.lamports + l }, st.m.p.sent ++ [st.m.p.counts now], st.m.p.window, st.m.p.gap⟩,
      { st.m.q with posts := st.m.q.posts ++ [(st.m.p.counts now, x)] }⟩
    fees := st.fees ++ [fee]
    funded := st.funded + fee }

/-- One instruction in slot `now`, with whom the vault pays. -/
inductive Step (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Desk C E n Share → List (Dg × Nat) → Desk C E n Share → Prop where
  | post (st : Desk C E n Share) (x : Post C E) (back : Dg) (l fee : Nat) (live : st.m.p.v.frozen = false) :
      Step H Q N vault now st [] (st.posted now x back l fee)
  /-- Record a valid share once, for an unresolved sealed entry, before the deadline. -/
  | share (st : Desk C E n Share) (i s : Nat) (to : Key) (l : Nat) (c : C) (e : E) (j : Fin n) (x : Share)
      (at_ : st.m.q.posts[i]? = some (s, .sealed to l c e)) (pending : st.m.q.outs.length ≤ i)
      (timely : now ≤ s + R.keys) (fresh : st.shares i j = none) (valid : R.validShare (R.publicShareKey j) i x = true) :
      Step H Q N vault now st [] { st with shares := fun k a => if k = i ∧ a = j then some x else st.shares k a }
  /-- The first entry that waits becomes what its post allows. If it is sealed and its slots are over, `t` holders say that its envelope is none. -/
  | resolve (st : Desk C E n Share) (q' : Queue C E) (turn : Turn S n R.t R.keys says now st.m.q q') (same : q'.posts = st.m.q.posts)
      (heard : ∀ s to l c e, st.m.q.posts[st.m.q.outs.length]? = some (s, .sealed to l c e) → s + R.keys < now → Vouched (K := K) (M := X) n R.t says (.none_ st.m.q.outs.length)) :
      Step H Q N vault now st [] { st with m := ⟨st.m.p, q'⟩ }
  /-- Without that word it is void, and the audit uses the shares recorded for this entry. Where the epoch had its audit, or the shares are enough and nobody used them, the bonds stay. -/
  | lapse (st : Desk C E n Share) (s : Nat) (to : Key) (l : Nat) (c : C) (e : E) (back : Dg) (a : Nat)
      (at_ : st.m.q.posts[st.m.q.outs.length]? = some (s, .sealed to l c e)) (late : s + R.keys < now) (sender : st.m.p.v.deposits[st.m.q.outs.length]? = some (back, a)) :
      Step H Q N vault now st []
        { st with
          m := ⟨st.m.p, { st.m.q with outs := st.m.q.outs ++ [sealedAs to l S.void] }⟩
          b := (auditMissingShares R st.b ⟨s, now, st.m.q.outs.length, [back], st.shares st.m.q.outs.length⟩).getD st.b }
  /-- A batch with a proof, of resolved entries alone. It is by whoever's turn it is; or the oldest entry has waited for half the window, and it is by anybody and takes that entry. -/
  | settle (st : Desk C E n Share) (who : Dg) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (proof : Proof) (live : st.m.p.v.frozen = false) (on : st.m.p.v.inbox ≤ inbox')
      (resolved : inbox' ≤ st.m.q.outs.length) (recorded : inbox' ≤ st.m.p.v.deposits.length) (covered : amt (st.m.p.v.exits ++ es) ≤ amt (st.m.p.v.deposits.take inbox'))
      (timely : ∀ t, st.m.p.sent[inbox']? = some t → now ≤ t + st.m.p.window) (proved : D.verifies who st.m.p.v.root st.m.p.v.inbox inbox' (slice st.m.q.outs st.m.p.v.inbox inbox') es root' proof = true)
      (turn : who = D.leader now ∨ waits st.m.p now (takeoverWindow st.m.p) = true ∧ st.m.p.v.inbox < inbox') :
      Step H Q N vault now st [] (st.settled D now who inbox' es root')
  /-- The end, when the slots since the last batch are over, and the oldest entry that waits, if one does, has waited for the whole window. -/
  | freeze (st : Desk C E n Share) (live : st.m.p.v.frozen = false) (late : st.m.p.v.settledAt + st.m.p.v.lease + st.m.p.v.wind < now)
      (waited : ∀ t, st.m.p.sent[st.m.p.v.inbox]? = some t → t + st.m.p.window ≤ now) :
      Step H Q N vault now st [] { st with m := ⟨⟨{ st.m.p.v with frozen := true }, st.m.p.sent, st.m.p.window, st.m.p.gap⟩, st.m.q⟩ }
  /-- A claim, a reclaim or a way out. -/
  | rest (st : Desk C E n Share) (ps : List (Dg × Nat)) (v' : Vault) (mv : Moves H Q N vault now st.m.p.v ps v') (deposits : v'.deposits = st.m.p.v.deposits) (inbox : v'.inbox = st.m.p.v.inbox)
      (settled : v'.settledAt = st.m.p.v.settledAt) (frozen : v'.frozen = st.m.p.v.frozen) :
      Step H Q N vault now st ps { st with m := ⟨⟨v', st.m.p.sent, st.m.p.window, st.m.p.gap⟩, st.m.q⟩ }
  /-- The fee of an entry that no batch of a frozen vault will take goes back. -/
  | refund (st : Desk C E n Share) (i : Nat) (back : Dg) (a fee : Nat) (frozen : st.m.p.v.frozen = true) (untaken : st.m.p.v.inbox ≤ i) (is : st.m.p.v.deposits[i]? = some (back, a))
      (has : st.fees[i]? = some fee) : Step H Q N vault now st [] { st with fees := st.fees.set i 0, earned := (back, fee) :: st.earned }

/-- A vault that some instructions led to, the last of them in slot `clock`. -/
inductive Since' (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : Nat → Desk C E n Share → Prop where
  | opened (root : Dg) (lease wind window gap : Nat) (b : Bonds n) (bond : Nat) :
      Since' H Q N vault 0 ⟨⟨⟨⟨[], 0, [], root, 0, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩, ⟨[], []⟩⟩, b, [], bond, [], bond, fun _ _ => none⟩
  | then_ {clock : Nat} {st st' : Desk C E n Share} {ps : List (Dg × Nat)} (now : Nat) (on : clock ≤ now) (h : Since' H Q N vault clock st) (s : Step S R says D H Q N vault now st ps st') :
      Since' H Q N vault now st'

variable {S R says D}

/-! ### It is the machine of `Mail` -/

theorem step_goes {now : Nat} {st st' : Desk C E n Share} {ps : List (Dg × Nat)} (s : Step S R says D H Q N vault now st ps st') :
    st'.m = st.m ∨ Goes S n R.t R.keys says H Q N vault now st.m ps st'.m := by
  cases s with
  | post x back l fee live => exact .inr (.post _ x back l live)
  | share => exact .inl rfl
  | resolve q' turn same => exact .inr (.resolve _ q' turn same)
  | lapse s to l c e back a at_ late => exact .inr (.resolve _ _ (.expired _ s to l c e at_ late) rfl)
  | settle who inbox' es root' proof live on resolved recorded covered timely => exact .inr (.vault _ _ _ (.settle _ inbox' es root' live on recorded covered timely) rfl (.inr resolved))
  | freeze live late waited => exact .inr (.vault _ _ _ (.rest _ _ _ (.windOut _ live late) rfl rfl rfl) rfl (.inl rfl))
  | rest ps v' mv d i t f => exact .inr (.vault _ _ _ (.rest _ _ _ mv d i t) d (.inl i))
  | refund => exact .inl rfl

theorem since_running {clock : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) : ∃ c, c ≤ clock ∧ Running S n R.t R.keys says H Q N vault c st.m := by
  induction h with
  | opened root lease wind window gap => exact ⟨0, Nat.le_refl _, .opened root lease wind window gap⟩
  | @then_ clock st st' ps now on _ s ih =>
    obtain ⟨c, le, r⟩ := ih
    rcases step_goes s with e | g
    · exact ⟨c, Nat.le_trans le on, e ▸ r⟩
    · exact ⟨now, Nat.le_refl _, .then_ now (Nat.le_trans le on) r g⟩

/-- What the two halves of the machine know of each other. -/
theorem since_facts {clock : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) :
    (∃ c, c ≤ clock ∧ Since H Q N vault c st.m.p) ∧ st.m.q.outs.length ≤ st.m.p.v.deposits.length ∧ st.m.q.posts.length = st.m.p.v.deposits.length ∧ st.m.p.v.inbox ≤ st.m.q.outs.length ∧
      st.m.q.posts.map (·.1) = st.m.p.sent := by
  obtain ⟨c, le, r⟩ := since_running h
  have pr := running_paired r
  obtain ⟨c', le', port⟩ := pr.port
  have len : st.m.q.posts.length = st.m.p.v.deposits.length := by rw [← (since_timed port).all, ← pr.slots, List.length_map]
  exact ⟨⟨c', Nat.le_trans le' le, port⟩, len ▸ (PanZk.Zkvm.SolanaSquared.Mempool.in_order pr.queue).1, len, pr.resolved, pr.slots⟩

/-! ### The two tiers -/

/-- While an entry waits, nothing freezes the vault before it has waited for the whole window. -/
theorem live_until_the_window {now t : Nat} {st st' : Desk C E n Share} {ps : List (Dg × Nat)} (s : Step S R says D H Q N vault now st ps st') (live : st.m.p.v.frozen = false)
    (oldest : st.m.p.sent[st.m.p.v.inbox]? = some t) (early : now < t + st.m.p.window) : st'.m.p.v.frozen = false := by
  cases s with
  | freeze _ _ waited => have := waited t oldest; omega
  | rest ps v' mv d i u f => exact f.trans live
  | _ => exact live

private theorem takeover_step {clock now t : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) (live : st.m.p.v.frozen = false)
    (oldest : st.m.p.sent[st.m.p.v.inbox]? = some t) (due : t + takeoverWindow st.m.p ≤ now) (early : now < t + st.m.p.window) (who : Dg) {inbox' : Nat} {es : List (Dg × Nat)} {root' : Dg} {proof : Proof}
    (more : st.m.p.v.inbox < inbox') (resolved : inbox' ≤ st.m.q.outs.length) (covered : amt (st.m.p.v.exits ++ es) ≤ amt (st.m.p.v.deposits.take inbox'))
    (proved : D.verifies who st.m.p.v.root st.m.p.v.inbox inbox' (slice st.m.q.outs st.m.p.v.inbox inbox') es root' proof = true) :
    ∃ st', Step S R says D H Q N vault now st [] st' ∧ st'.m.p.v.frozen = false ∧ st.m.p.v.inbox < st'.m.p.v.inbox ∧ st'.m.p.v.inbox = inbox' ∧ st'.m.p.v.root = root' ∧ st'.m.p.v.settledAt = now ∧
      st'.earned = (who, st.purse inbox' + min st.bond (D.rate * (inbox' - st.m.p.v.inbox))) :: st.earned ∧
      (∀ ps st'', Step S R says D H Q N vault now st ps st'' → st''.m.p.v.frozen = false) ∧ st'.m.p.v.exits = st.m.p.v.exits ++ es := by
  obtain ⟨⟨c, _, port⟩, le, _⟩ := since_facts h
  have w : waits st.m.p now (takeoverWindow st.m.p) = true := waits_iff.2 ⟨t, oldest, due⟩
  refine ⟨st.settled D now who inbox' es root', .settle st who inbox' es root' proof live (Nat.le_of_lt more) resolved (Nat.le_trans resolved le) covered (fun u hu => ?_) proved (.inr ⟨w, more⟩),
    live, more, rfl, rfl, rfl, by simp only [Desk.settled, Desk.bounty, w, ite_true], (fun ps st'' s => live_until_the_window s live oldest early), rfl⟩
  have := (since_timed port).grow (inbox' - st.m.p.v.inbox) _ t u oldest (by rw [show st.m.p.v.inbox + (inbox' - st.m.p.v.inbox) = inbox' by omega]; exact hu)
  omega

/-- **From half the window on, whoever has a proof goes on with a vault that is live.** The oldest entry that waits is counted from slot `t`. `who` is anybody. Its batch takes that entry and as many more that are
resolved as it likes, and earns all their fees and the reward for a late batch. The check authenticates the book for the resolved queue. The resulting ledger is the kernel replay from the opened root, and no instruction in this slot freezes the vault. -/
theorem permissionless_takeover_keeps_vault_live_and_executes_entry {P : Type} [Nonempty P] {cfg : Config} {be : Backend P}
    {law : Law} {s : L2State} {clock now t : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) (live : st.m.p.v.frozen = false)
    (oldest : st.m.p.sent[st.m.p.v.inbox]? = some t) (due : t + takeoverWindow st.m.p ≤ now) (early : now < t + st.m.p.window) (who : Dg) {inbox' : Nat} {es : List (Dg × Nat)} {root' : Dg} {proof : Proof}
    (more : st.m.p.v.inbox < inbox') (resolved : inbox' ≤ st.m.q.outs.length) (covered : amt (st.m.p.v.exits ++ es) ≤ amt (st.m.p.v.deposits.take inbox'))
    (queue : cfg.deposits = st.m.q.outs) (o : Opening D H Q cfg be law vault st.m.p.v.root st.m.p.v.inbox s)
    (proved : D.verifies who st.m.p.v.root st.m.p.v.inbox inbox' (slice st.m.q.outs st.m.p.v.inbox inbox') es root' proof = true) :
    ∃ st', Step S R says D H Q N vault now st [] st' ∧ st'.m.p.v.frozen = false ∧ st.m.p.v.inbox < st'.m.p.v.inbox ∧ st'.m.p.v.inbox = inbox' ∧ st'.m.p.v.root = root' ∧ st'.m.p.v.settledAt = now ∧
      st'.earned = (who, st.purse inbox' + min st.bond (D.rate * (inbox' - st.m.p.v.inbox))) :: st.earned ∧
      (∀ ps st'', Step S R says D H Q N vault now st ps st'' → st''.m.p.v.frozen = false) ∧
      st'.m.p.v.exits = st.m.p.v.exits ++ es ∧
      let ds := slice st.m.q.outs st.m.p.v.inbox inbox'
      let u := replay cfg law s ds
      ds ≠ [] ∧ (∃ as, Took cfg be law s as u) ∧ u.inbox = st'.m.p.v.inbox ∧ Good u ∧ StateIn H Q u ∧ RootIn H Q u ∧ rootOf H u = st'.m.p.v.root := by
  have ran := o.executes (hi := inbox') (who := who) (es := es) (post := root') (proof := proof) (by rw [queue]; exact proved)
  rw [queue] at ran
  have nonempty : slice st.m.q.outs st.m.p.v.inbox inbox' ≠ [] := by
    intro empty
    have len := congrArg List.length empty
    simp only [slice, List.length_take, List.length_drop, List.length_nil] at len
    omega
  obtain ⟨st', step, alive, grew, eq, root, time, pay, safe, out⟩ := takeover_step h live oldest due early who more resolved covered proved
  refine ⟨st', step, alive, grew, eq, root, time, pay, safe, out, nonempty, ?_⟩
  rw [eq, root]
  exact ran

/-- What anybody's calls do to the queue (`Alone`), with the audits that come with them, whatever is on record. The bonds after them depend on the record. -/
theorem alone_steps {now : Nat} {q q' : Queue C E} (a : Alone S R.keys now q q') : ∀ {st : Desk C E n Share} {clock : Nat}, st.m.q = q → clock ≤ now →
    Since' S R says D H Q N vault clock st → ∃ b c, c ≤ now ∧ Since' S R says D H Q N vault c { st with m := ⟨st.m.p, q'⟩, b := b } := by
  induction a with
  | none_ q => intro st clock e on h; subst e; exact ⟨st.b, clock, on, h⟩
  | pass s d at_ _ ih =>
    intro st clock e on h; subst e
    exact ih (st := { st with m := ⟨st.m.p, { st.m.q with outs := st.m.q.outs ++ [d] }⟩ }) rfl (Nat.le_refl _)
      (.then_ now on h (.resolve st _ (.pass _ s d at_) rfl fun s' to l c e at' => by rw [at_] at at'; cases at'))
  | expired s to l c e at_ late _ ih =>
    intro st clock e' on h; subst e'
    obtain ⟨_, _, len, _⟩ := since_facts h
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    rw [len] at lt
    exact ih (st := { st with
        m := ⟨st.m.p, { st.m.q with outs := st.m.q.outs ++ [sealedAs to l S.void] }⟩
        b := (auditMissingShares R st.b ⟨s, now, st.m.q.outs.length, [(st.m.p.v.deposits[st.m.q.outs.length]'lt).1], st.shares st.m.q.outs.length⟩).getD st.b }) rfl (Nat.le_refl _)
      (.then_ now on h (.lapse st s to l c e _ _ at_ late (List.getElem?_eq_getElem lt)))

/-- **Whoever can prove takes over, on nobody's word.** The seats have fewer slots than half the window. Then, in any slot in which the oldest entry has waited for half of it, anybody's calls void what the seats
left sealed, with the audits that that costs them, and `who` settles that entry and all the resolved ones behind it. `prover`: whoever has the entries can prove a batch of them, which is there by
`the_whole_queue_progresses`. -/
theorem anybody_takes_over {clock now t : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) (on : clock ≤ now) (live : st.m.p.v.frozen = false)
    (oldest : st.m.p.sent[st.m.p.v.inbox]? = some t) (due : t + takeoverWindow st.m.p ≤ now) (early : now < t + st.m.p.window) (regime : R.keys < takeoverWindow st.m.p)
    (who : Dg) (prover : ∀ q', Alone S R.keys now st.m.q q' → ∀ k, st.m.p.v.inbox < k → k ≤ q'.outs.length →
      ∃ es root' proof, D.verifies who st.m.p.v.root st.m.p.v.inbox k (slice q'.outs st.m.p.v.inbox k) es root' proof = true ∧ amt (st.m.p.v.exits ++ es) ≤ amt (st.m.p.v.deposits.take k)) :
    ∃ q' b c st', Alone S R.keys now st.m.q q' ∧ c ≤ now ∧ Since' S R says D H Q N vault c { st with m := ⟨st.m.p, q'⟩, b := b } ∧
      Step S R says D H Q N vault now { st with m := ⟨st.m.p, q'⟩, b := b } [] st' ∧ st'.m.p.v.frozen = false ∧ st.m.p.v.inbox < st'.m.p.v.inbox ∧ st'.m.p.v.inbox = q'.outs.length ∧
      st'.earned = (who, st.purse q'.outs.length + min st.bond (D.rate * (q'.outs.length - st.m.p.v.inbox))) :: st.earned := by
  obtain ⟨_, le, len, res, slots⟩ := since_facts h
  obtain ⟨q', a, same, grew, fits, young⟩ := alone_resolves S R.keys now _ st.m.q (Nat.le_refl _) (len ▸ le)
  obtain ⟨b, c, le', h'⟩ := alone_steps a rfl on h
  -- The oldest entry is resolved: its slots are over.
  have more : st.m.p.v.inbox < q'.outs.length := by
    rcases Nat.lt_or_ge st.m.p.v.inbox q'.outs.length with lt | ge
    · exact lt
    · have e : q'.outs.length = st.m.p.v.inbox := by omega
      rw [← slots, ← same, List.getElem?_map, Option.map_eq_some_iff] at oldest
      obtain ⟨⟨s, x⟩, at_, rfl⟩ := oldest
      have := young s x (by rw [e]; exact at_)
      have due : s + takeoverWindow st.m.p ≤ now := due
      omega
  obtain ⟨es, root', proof, proved, covered⟩ := prover q' a q'.outs.length more (Nat.le_refl _)
  obtain ⟨st', s, l, m, i, _, _, e, _⟩ := takeover_step h' live oldest due early who more (Nat.le_refl _) covered proved
  exact ⟨q', b, c, st', a, le', h', s, l, m, i, e⟩

/-- **The two tiers are inside `Boundary`'s rule.** The machine is `Mail`'s: what is proved of its port, its queue and its vault holds. While an entry waits, no instruction freezes the vault before the whole window is over; and
if no batch comes until then, and the slots since the last one are over too, anybody freezes it. -/
theorem two_tier_liveness_refines_boundary {clock : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) :
    (∃ c, c ≤ clock ∧ Running S n R.t R.keys says H Q N vault c st.m) ∧ (∃ c, c ≤ clock ∧ Since H Q N vault c st.m.p) ∧
    (∀ now ps st', Step S R says D H Q N vault now st ps st' → st'.m = st.m ∨ Goes S n R.t R.keys says H Q N vault now st.m ps st'.m) ∧
    (st.m.p.v.frozen = false → ∀ t, st.m.p.sent[st.m.p.v.inbox]? = some t → ∀ now,
      (now < t + st.m.p.window → ∀ ps st', Step S R says D H Q N vault now st ps st' → st'.m.p.v.frozen = false) ∧
      (t + st.m.p.window ≤ now → st.m.p.v.settledAt + st.m.p.v.lease + st.m.p.v.wind < now → ∃ st', Step S R says D H Q N vault now st [] st' ∧ st'.m.p.v.frozen = true)) := by
  refine ⟨since_running h, (since_facts h).1, fun _ _ _ s => step_goes s, fun live t oldest now => ⟨fun early _ _ s => live_until_the_window s live oldest early, fun over_ late => ?_⟩⟩
  exact ⟨_, .freeze st live late (fun u hu => by rw [oldest] at hu; cases hu; exact over_), rfl⟩

/-- **An entry is taken or returned by the slot its sender can compute**, the same as in `taken_or_returned`: that a freeze waits for the oldest entry's window moves it by nothing. -/
theorem an_entry_is_taken_or_returned {clock : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) {i t a now : Nat} {back : Dg} (at_ : st.m.p.sent[i]? = some t)
    (is : st.m.p.v.deposits[i]? = some (back, a)) (late : max (t + st.m.p.window) st.m.p.v.settledAt + st.m.p.v.lease + st.m.p.v.wind < now) :
    i < st.m.p.v.inbox ∨ i ∈ st.m.p.v.reclaimed ∨
      ∃ st₁, (st.m.p.v.frozen = true ∧ st₁ = st ∨ Step S R says D H Q N vault now st [] st₁) ∧ ∃ st₂, Step S R says D H Q N vault now st₁ [(back, a)] st₂ := by
  by_cases taken : i < st.m.p.v.inbox
  · exact .inl taken
  by_cases gone_ : i ∈ st.m.p.v.reclaimed
  · exact .inr (.inl gone_)
  refine .inr (.inr ?_)
  obtain ⟨⟨_, _, port⟩, _⟩ := since_facts h
  have un : st.m.p.v.inbox ≤ i := by omega
  have rich : a ≤ st.m.p.v.lamports := by
    have x := still_ge gone_ st.m.p.v.untaken st.m.p.v.inbox un (by rw [Vault.untaken, List.getElem?_drop, show st.m.p.v.inbox + (i - st.m.p.v.inbox) = i by omega]; exact is)
    have y := (port_solvent port).1
    omega
  by_cases f : st.m.p.v.frozen = true
  · exact ⟨st, .inl ⟨f, rfl⟩, _, .rest st _ _ (.reclaim _ i back a f un is gone_ rich) rfl rfl rfl rfl⟩
  · refine ⟨_, .inr (.freeze st (by simpa using f) (by omega) fun u hu => ?_), _, .rest _ _ _ (.reclaim _ i back a rfl un is gone_ rich) rfl rfl rfl rfl⟩
    have := (since_timed port).grow (i - st.m.p.v.inbox) _ u t hu (by rw [show st.m.p.v.inbox + (i - st.m.p.v.inbox) = i by omega]; exact at_)
    omega

/-- **Whoever's turn it is can prove**: for each queue that anybody's calls lead to in slot `now`, and in each slot of the margin, the leader has a proof of the batch that takes all its resolved entries, and the
exits of that batch are within what was paid in. That there is one is no property of the desk (`tooth_supply_needs_a_prover`). A desk whose batches are run again has it from the state (`replayed_supply`). -/
structure ProofSupply (S : Sealing K X C E) (keys : Nat) (D : Duty Proof) (st : Desk C E n Share) (now margin : Nat) : Prop where
  proves : ∀ q', Alone S keys now st.m.q q' → (∀ s x, q'.posts[q'.outs.length]? = some (s, x) → now ≤ s + keys) → ∀ later, now ≤ later → later ≤ now + margin →
    ∃ es root' proof, D.verifies (D.leader later) st.m.p.v.root st.m.p.v.inbox q'.outs.length (slice q'.outs st.m.p.v.inbox q'.outs.length) es root' proof = true ∧
      amt (st.m.p.v.exits ++ es) ≤ amt (st.m.p.v.deposits.take q'.outs.length)

/-- With a prover for the resolved queue, anybody's calls enable settlement in
every slot of the margin, even when key holders withhold. The settlement path
stays live. If the oldest entry is still in its window, every instruction does. -/
theorem accountable_silence_never_freezes {clock now margin : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) (on : clock ≤ now) (live : st.m.p.v.frozen = false)
    (regime : R.keys + margin ≤ st.m.p.window)
    (prover : ProofSupply S R.keys D st now margin) :
    ∃ q' b, Alone S R.keys now st.m.q q' ∧ (∃ c, c ≤ now ∧ Since' S R says D H Q N vault c { st with m := ⟨st.m.p, q'⟩, b := b }) ∧
      ∀ later, now ≤ later → later ≤ now + margin →
        ∃ (st' : Desk C E n Share) (es : List (Dg × Nat)) (proof : Proof), D.verifies (D.leader later) st.m.p.v.root st.m.p.v.inbox q'.outs.length
            (slice q'.outs st.m.p.v.inbox q'.outs.length) es st'.m.p.v.root proof = true ∧
          Step S R says D H Q N vault later { st with m := ⟨st.m.p, q'⟩, b := b } [] st' ∧
          Since' S R says D H Q N vault later st' ∧ st'.m.p.v.frozen = false ∧ st'.m.p.v.settledAt = later ∧
          st'.m.p.v.inbox = q'.outs.length ∧ st'.m.p.v.exits = st.m.p.v.exits ++ es ∧
          ∀ t, st.m.p.sent[st.m.p.v.inbox]? = some t → later < t + st.m.p.window →
            ∀ ps u, Step S R says D H Q N vault later { st with m := ⟨st.m.p, q'⟩, b := b } ps u → u.m.p.v.frozen = false := by
  obtain ⟨_, le, len, res, slots⟩ := since_facts h
  obtain ⟨q', a, same, grew, fits, young⟩ := alone_resolves S R.keys now _ st.m.q (Nat.le_refl _) (len ▸ le)
  obtain ⟨b, c, le', h'⟩ := alone_steps a rfl on h
  refine ⟨q', b, a, ⟨c, le', h'⟩, ?_⟩
  intro later from_ to_
  obtain ⟨es, root', proof, proved, covered⟩ := prover.proves q' a young later from_ to_
  let mid := { st with m := ⟨st.m.p, q'⟩, b := b }
  have timely : ∀ s, st.m.p.sent[q'.outs.length]? = some s → later ≤ s + st.m.p.window := by
    intro s first
    rw [← slots, ← same, List.getElem?_map, Option.map_eq_some_iff] at first
    obtain ⟨⟨s', x⟩, got, rfl⟩ := first
    have := young s' x got
    omega
  have settle := Step.settle (S := S) (R := R) (says := says) (D := D) (H := H) (Q := Q) (N := N) (vault := vault)
    (now := later) mid (D.leader later) q'.outs.length es root' proof live (Nat.le_trans res grew) (Nat.le_refl _) (len ▸ fits) covered timely proved (.inl rfl)
  exact ⟨mid.settled D later (D.leader later) q'.outs.length es root', es, proof, proved, settle, .then_ later (Nat.le_trans le' from_) h' settle, live, rfl, rfl, rfl,
    fun _ oldest early _ _ move => live_until_the_window move live oldest early⟩

/-! ### A desk that runs the batch again -/

/-- Whether an entry goes back in the state `s`: no account can take it, or its message does not run (`Mempool.take`). -/
def goesBack (cfg : Config) (law : Law) (s : L2State) (d : Deposit) : Bool :=
  match credit cfg s d, d.call with
  | none, _ => true
  | some _, none => false
  | some u, some m => (law u m).isNone

/-- What a batch of entries pays on L1: each entry that goes back, to where its number came from. -/
def refunds (cfg : Config) (law : Law) (home : Nat → Dg) : L2State → List Deposit → List (Dg × Nat)
  | _, [] => []
  | s, d :: ds => (if goesBack cfg law s d then [(home s.inbox, d.amount)] else []) ++ refunds cfg law home (SolanaSquared.Mempool.take cfg law s d) ds

/-- **The check that runs the batch again.** What is shown is the state under the root. The entries are replayed from it: the new root is that of the replay, the exits are the entries that went back, and
the lamports of the vault and of the exits are those that it had and that came in. A batch in which a message sends lamports to L1 is refused: the replay does not say to whom. -/
noncomputable def Duty.replays (H : Comp) (cfg : Config) (law : Law) (home : Nat → Dg) (leader : Nat → Dg) (rate : Nat) : Duty L2State where
  leader := leader
  rate := rate
  verifies _ pre lo hi ds es post s := decide (rootOf H s = pre ∧ s.inbox = lo ∧ hi = lo + ds.length ∧ es = refunds cfg law home s ds ∧ rootOf H (replay cfg law s ds) = post ∧
    net (replay cfg law s ds).vault native + (amt es : Int) = net s.vault native + (((ds.map (·.amount)).sum : Nat) : Int))

/-- **What it takes is a batch of the kernel**, from the state that was shown to its replay, and that batch is there (`the_whole_queue_progresses`). -/
theorem Duty.replays_sound {P : Type} {cfg : Config} {be : Backend P} {law : Law} (shown : Shown cfg be law) (faithful : Faithful cfg be law) (keeps : Keeps law)
    {home leader : Nat → Dg} {rate : Nat} {who pre post : Dg} {lo hi : Nat} {es : List (Dg × Nat)} {s : L2State} (there : hi ≤ cfg.deposits.length)
    (ok : (Duty.replays H cfg law home leader rate).verifies who pre lo hi (slice cfg.deposits lo hi) es post s = true) :
    let u := replay cfg law s (slice cfg.deposits lo hi)
    rootOf H s = pre ∧ rootOf H u = post ∧ u.inbox = hi ∧ ∃ as, Took cfg be law s as u := by
  obtain ⟨opens, cursor, size, _, post', _⟩ := of_decide_eq_true ok
  obtain ⟨as, u, ran, at_⟩ := the_whole_queue_progresses shown keeps (hi - lo) (s := s) (by omega)
  have is := (took_is_replay faithful keeps ran).2
  rw [at_, Nat.add_sub_cancel_left, cursor] at is
  change u = replay cfg law s (slice cfg.deposits lo hi) at is
  subst is
  exact ⟨opens, post', by omega, as, ran⟩

/-- No message moves lamports from the ledger to L1. -/
def Stays (law : Law) : Prop := ∀ u w m, law u m = some w → net w.vault native = net u.vault native

section LocalReplay

open SolanaSquared (Digest Exec amounts exec exec_clears clear_some net_adjust net_neg)

/-- Replay an ordered call with the kernel. The replay desk pays refunds alone, so reject
a call with a native exit before running it. Other assets have separate accounts. -/
def replayCall {P : Type} (cfg : Config) (be : Backend P) (resolve : Digest → Option (Exec P)) : Law :=
  fun u m => match resolve m with
    | none => none
    | some e => match e.evidence with
      | .ordered _ =>
        if e.writes ≠ [] ∧ cfg.salt e.tx = some m ∧ net (amounts e.exits) native = 0 then
          exec cfg be u e
        else none
      | _ => none

variable {P : Type} {cfg : Config} {be : Backend P} {resolve : Digest → Option (Exec P)}

theorem replayCall_exec {u w : L2State} {m : Digest} (ok : replayCall cfg be resolve u m = some w) :
    ∃ (e : Exec P) (p : P), resolve m = some e ∧ e.evidence = .ordered p ∧ e.writes ≠ [] ∧
      cfg.salt e.tx = some m ∧ net (amounts e.exits) native = 0 ∧ exec cfg be u e = some w := by
  cases h : resolve m with
  | none => simp [replayCall, h] at ok
  | some e =>
    cases ev : e.evidence with
    | ordered p =>
      simp only [replayCall, h, ev] at ok
      split at ok
      · rename_i cond
        exact ⟨e, p, rfl, ev, cond.1, cond.2.1, cond.2.2, ok⟩
      · cases ok
    | _ => simp [replayCall, h, ev] at ok

/-- The kernel subtracts exactly the exits from the vault. No restriction on fees,
the account writes, or the number and order of non-native exits is needed. -/
theorem replayCall_stays (cfg : Config) (be : Backend P) (resolve : Digest → Option (Exec P)) :
    Stays (replayCall cfg be resolve) := by
  intro u w m ok
  obtain ⟨e, _, _, _, _, _, zero, ran⟩ := replayCall_exec ok
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := clear_some (exec_clears ran).2
  simp only [net_adjust, net_neg, SolanaSquared.net_paid (SolanaSquared.counted_native cfg), zero, Int.neg_zero, Int.add_zero]

theorem replayCall_shown (cfg : Config) (be : Backend P) (resolve : Digest → Option (Exec P)) :
    Shown cfg be (replayCall cfg be resolve) := by
  intro u w m ok _
  obtain ⟨e, p, _, ev, wrote, _, _, ran⟩ := replayCall_exec ok
  exact ⟨e, p, ev, wrote, ran⟩

theorem replayCall_keeps (cfg : Config) (be : Backend P) (resolve : Digest → Option (Exec P)) :
    Keeps (replayCall cfg be resolve) := by
  intro u w m ok
  obtain ⟨_, _, _, _, _, _, _, ran⟩ := replayCall_exec ok
  exact SolanaSquared.Mempool.exec_inbox ran

open SolanaSquared.Example in
/-- The 20-lamport transfer pays its fee. Replacing one lamport of the fee by
a native exit balances the kernel action too, but the desk cannot pay it. -/
#tooth tooth_replay_separates_fees_from_exits :
    let c := { SolanaSquared.Example.cfg with salt := fun _ => some 1#400, deposits := [⟨native, 1, payer, some 1#400, none, none⟩] }
    let b := { SolanaSquared.Example.be with ordered := fun _ _ => true }
    let u := { start with inbox := 1, vault := [(native, 100)] }
    let pay := { transfer with evidence := .ordered () }
    let out := { pay with fee := 4, exits := [(native, 1)] }
    (replayCall c b (fun _ => some pay) u 1#400).map (·.fees) = some 5 ∧
      (exec c b u out).isSome = true ∧ replayCall c b (fun _ => some out) u 1#400 = none := by
  decide +kernel

#assert_std_axioms replayCall_exec replayCall_stays replayCall_shown replayCall_keeps
  tooth_replay_separates_fees_from_exits

end LocalReplay

theorem take_moves {cfg : Config} {law : Law} (stays : Stays law) (s : L2State) (d : Deposit) (lamports : d.asset = native) :
    (goesBack cfg law s d = true ∧ net (SolanaSquared.Mempool.take cfg law s d).vault native = net s.vault native) ∨
    (goesBack cfg law s d = false ∧ net (SolanaSquared.Mempool.take cfg law s d).vault native = net s.vault native + (d.amount : Int)) := by
  unfold goesBack SolanaSquared.Mempool.take
  cases c : credit cfg s d with
  | none => exact .inl ⟨rfl, rfl⟩
  | some u =>
    have more : net u.vault native = net s.vault native + (d.amount : Int) := by
      unfold credit at c
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 c
      show net (if cfg.counted d.asset then SolanaSquared.bump d.asset d.amount s.vault else s.vault) native = _
      rw [lamports, SolanaSquared.counted_native, ite_eq_left rfl, net_bump, ite_eq_left rfl]
    cases k : d.call with
    | none => exact .inr ⟨rfl, more⟩
    | some m =>
      cases l : law u m with
      | none => exact .inl ⟨by simp [l], by simp [l, back]⟩
      | some w => exact .inr ⟨by simp [l], by simpa [l] using (stays u w m l).trans more⟩

/-- A lamport that came in is in the vault or went back, and no more goes back than came in. -/
theorem refunds_add_up {cfg : Config} {law : Law} (stays : Stays law) (home : Nat → Dg) : ∀ (ds : List Deposit) (s : L2State), (∀ d ∈ ds, d.asset = native) →
    net (replay cfg law s ds).vault native + (amt (refunds cfg law home s ds) : Int) = net s.vault native + (((ds.map (·.amount)).sum : Nat) : Int) ∧
      amt (refunds cfg law home s ds) ≤ (ds.map (·.amount)).sum
  | [], s, _ => by simp [replay, refunds, amt]
  | d :: ds, s, all => by
    obtain ⟨eq, le⟩ := refunds_add_up (cfg := cfg) stays home ds (SolanaSquared.Mempool.take cfg law s d) fun x m => all x (List.mem_cons_of_mem _ m)
    have one := take_moves (cfg := cfg) stays s d (all d List.mem_cons_self)
    change net (replay cfg law (SolanaSquared.Mempool.take cfg law s d) ds).vault native + (amt (_ ++ _) : Int) = _ ∧ amt (_ ++ _) ≤ _
    rw [amt_append, List.map_cons, List.sum_cons]
    rcases one with ⟨g, m⟩ | ⟨g, m⟩
    · have e : amt (if goesBack cfg law s d then [(home s.inbox, d.amount)] else []) = d.amount := by rw [g]; simp [amt]
      rw [e]; omega
    · have e : amt (if goesBack cfg law s d then [(home s.inbox, d.amount)] else []) = 0 := by rw [g]; simp [amt]
      rw [e]; omega

/-- What L1 took with a post is what the entry has, in lamports. -/
def PaidIn (st : Desk C E n Share) : Prop :=
  ∀ (i s : Nat) (x : Post C E) (b : Dg) (a : Nat), st.m.q.posts[i]? = some (s, x) → st.m.p.v.deposits[i]? = some (b, a) →
    match x with
    | .clear d => d.asset = native ∧ d.amount = a
    | .sealed _ l _ _ => l = a

theorem alone_posts {keys now : Nat} {q q' : Queue C E} (a : Alone S keys now q q') : q'.posts = q.posts := by
  induction a with
  | none_ => rfl
  | pass _ _ _ _ ih => exact ih
  | expired _ _ _ _ _ _ _ _ ih => exact ih

/-- The resolved entries have, one by one, what L1 took with them. -/
theorem outs_paid {clock : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) (paid : PaidIn st) :
    (∀ d ∈ st.m.q.outs, d.asset = native) ∧ st.m.q.outs.map (·.amount) = (st.m.p.v.deposits.take st.m.q.outs.length).map (·.2) := by
  obtain ⟨_, _, r⟩ := since_running h
  obtain ⟨_, fits, len, _⟩ := since_facts h
  have order := (SolanaSquared.Mempool.in_order (running_paired r).queue).2
  have each : ∀ (i : Nat) (d : Deposit), st.m.q.outs[i]? = some d → ∃ b, d.asset = native ∧ st.m.p.v.deposits[i]? = some (b, d.amount) := by
    intro i d at_
    obtain ⟨s, x, post, became⟩ := order i d at_
    obtain ⟨⟨b, a⟩, dep⟩ : ∃ y, st.m.p.v.deposits[i]? = some y := ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 post).1)⟩
    have p := paid i s x b a post dep
    refine ⟨b, ?_⟩
    cases became with
    | clear => exact ⟨p.1, by rw [dep, p.2]⟩
    | opened | refused | expired =>
      have p : _ = a := p
      exact ⟨rfl, by rw [dep, ← p]; rfl⟩
  refine ⟨fun d m => ?_, List.ext_getElem? fun i => ?_⟩
  · obtain ⟨i, lt, e⟩ := List.getElem_of_mem m
    obtain ⟨_, a, _⟩ := each i d (by rw [List.getElem?_eq_getElem lt, e])
    exact a
  · rw [List.getElem?_map, List.getElem?_map]
    by_cases lt : i < st.m.q.outs.length
    · obtain ⟨b, _, dep⟩ := each i _ (List.getElem?_eq_getElem lt)
      rw [List.getElem?_take_of_lt lt, dep, List.getElem?_eq_getElem lt]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]; rfl

/-- **Whoever has the state under the root can prove**, whatever was posted and whatever became of it: the prover of `accountable_silence_never_freezes` for a desk that runs the batch again. -/
theorem replayed_supply {cfg : Config} {law : Law} {home leader : Nat → Dg} {rate clock now margin : Nat} {st : Desk C E n Share}
    (h : Since' S R says (Duty.replays H cfg law home leader rate) H Q N vault clock st) (on : clock ≤ now) (stays : Stays law) (paid : PaidIn st)
    {s : L2State} (opens : rootOf H s = st.m.p.v.root) (cursor : s.inbox = st.m.p.v.inbox) :
    ProofSupply S R.keys (Duty.replays H cfg law home leader rate) st now margin := by
  refine ⟨fun q' a _ later _ _ => ?_⟩
  obtain ⟨b, c, _, h'⟩ := alone_steps a rfl on h
  obtain ⟨asset, amounts⟩ := outs_paid h' (fun i s x b l p => paid i s x b l (by rw [← alone_posts a]; exact p))
  obtain ⟨⟨_, _, port⟩, _, _, res, _⟩ := since_facts h'
  have res : st.m.p.v.inbox ≤ q'.outs.length := res
  have amounts : q'.outs.map (·.amount) = (st.m.p.v.deposits.take q'.outs.length).map (·.2) := amounts
  have all : slice q'.outs st.m.p.v.inbox q'.outs.length = q'.outs.drop st.m.p.v.inbox := by
    unfold slice
    exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
  have native_ : ∀ d ∈ q'.outs.drop st.m.p.v.inbox, d.asset = native := fun d m => asset d (List.mem_of_mem_drop m)
  obtain ⟨eq, le⟩ := refunds_add_up (cfg := cfg) stays home _ s native_
  have sum : ((q'.outs.drop st.m.p.v.inbox).map (·.amount)).sum = amt ((st.m.p.v.deposits.take q'.outs.length).drop st.m.p.v.inbox) := by
    rw [List.map_drop, amounts, ← List.map_drop]; rfl
  refine ⟨refunds cfg law home s (q'.outs.drop st.m.p.v.inbox), rootOf H (replay cfg law s (q'.outs.drop st.m.p.v.inbox)), s, ?_, ?_⟩
  · rw [all]
    exact decide_eq_true ⟨opens, cursor, by rw [List.length_drop]; omega, rfl, rfl, eq⟩
  · have before : amt st.m.p.v.exits ≤ amt (st.m.p.v.deposits.take st.m.p.v.inbox) :=
      Nat.le_trans (Nat.le_add_right _ _) (port_solvent port).2
    have parts := amt_take_drop (st.m.p.v.deposits.take q'.outs.length) st.m.p.v.inbox
    rw [List.take_take, Nat.min_eq_left res] at parts
    rw [amt_append]
    omega

/-- **Where batches are run again, one who has the state is enough, and silence stops no batch.** No proof is assumed: `s` is the state under the root that L1 has, at its cursor. In each slot of the margin the leader
settles all that anybody's calls resolved. The new root is that of a replay from a state under the old one, and what is paid is what went back. -/
theorem open_state_never_freezes {cfg : Config} {law : Law} {home leader : Nat → Dg} {rate clock now margin : Nat} {st : Desk C E n Share}
    (h : Since' S R says (Duty.replays H cfg law home leader rate) H Q N vault clock st) (on : clock ≤ now) (live : st.m.p.v.frozen = false)
    (regime : R.keys + margin ≤ st.m.p.window) (stays : Stays law) (paid : PaidIn st)
    {s : L2State} (opens : rootOf H s = st.m.p.v.root) (cursor : s.inbox = st.m.p.v.inbox) :
    ∃ q' b, Alone S R.keys now st.m.q q' ∧ ∀ later, now ≤ later → later ≤ now + margin →
      ∃ (st' : Desk C E n Share) (r : L2State), Step S R says (Duty.replays H cfg law home leader rate) H Q N vault later { st with m := ⟨st.m.p, q'⟩, b := b } [] st' ∧
        Since' S R says (Duty.replays H cfg law home leader rate) H Q N vault later st' ∧ st'.m.p.v.frozen = false ∧ st'.m.p.v.settledAt = later ∧ st'.m.p.v.inbox = q'.outs.length ∧
        let ds := slice q'.outs st.m.p.v.inbox q'.outs.length
        rootOf H r = st.m.p.v.root ∧ r.inbox = st.m.p.v.inbox ∧ st'.m.p.v.root = rootOf H (replay cfg law r ds) ∧ st'.m.p.v.exits = st.m.p.v.exits ++ refunds cfg law home r ds := by
  obtain ⟨q', b, a, _, all⟩ := accountable_silence_never_freezes h on live regime (replayed_supply h on stays paid opens cursor)
  refine ⟨q', b, a, fun later from_ to_ => ?_⟩
  obtain ⟨st', es, r, ok, step, next, alive, at_, inbox, out, _⟩ := all later from_ to_
  obtain ⟨op, cu, _, rfl, po, _⟩ := of_decide_eq_true ok
  exact ⟨st', r, step, next, alive, at_, inbox, op, cu, po.symm, out⟩

/-- **The same desk has a prover or has none.** One sealed entry was posted in slot `0`, nobody opened it, and its slots are over: every queue that anybody's calls lead to has it resolved. Whoever has the state under
the root proves the batch that takes it. Where the check takes nothing there is no prover, whoever has what. -/
#tooth tooth_supply_needs_a_prover : ∀ {cfg : Config} {law : Law} {home leader : Nat → Dg} {margin : Nat} (N : Native M) (vault : Dg) (s : L2State) (b : Bonds n) (to : Key) (c : C) (e : E) (payer : Dg),
    Stays law → s.inbox = 0 →
    let st : Desk C E n Share := Desk.posted ⟨⟨⟨⟨[], 0, [], rootOf H s, 0, 1, 1, false, [], [], [], [], 0, []⟩, [], R.keys + margin, 0⟩, ⟨[], []⟩⟩, b, [], 0, [], 0, fun _ _ => none⟩
      0 (.sealed to 10 c e) payer 10 3
    ProofSupply S R.keys (Duty.replays H cfg law home leader 0) st (R.keys + 1) margin ∧
    ¬ ProofSupply S R.keys (⟨leader, 0, fun _ _ _ _ _ _ _ _ => false⟩ : Duty L2State) st (R.keys + 1) margin ∧
    ∀ q', Alone S R.keys (R.keys + 1) st.m.q q' → (∀ t x, q'.posts[q'.outs.length]? = some (t, x) → R.keys + 1 ≤ t + R.keys) → q'.outs.length = 1 := by
  intro cfg law home leader margin N vault s b to c e payer stays z st
  have h : Since' S R (fun _ _ => False) (Duty.replays H cfg law home leader 0) H (fun _ _ => True) (N := N) vault 0 st :=
    .then_ 0 (Nat.le_refl _) (.opened _ _ _ _ _ _ _) (.post _ _ _ _ _ rfl)
  refine ⟨replayed_supply h (Nat.zero_le _) stays ?_ rfl z, fun none_ => ?_, fun q' a young => ?_⟩
  · intro i t x p l post dep
    cases i with
    | zero =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj post)
      exact (Prod.mk.inj (Option.some.inj dep)).2
    | succ i => cases post
  · obtain ⟨q', a, _, _, _, young⟩ := alone_resolves S R.keys (R.keys + 1) _ st.m.q (Nat.le_refl _) (Nat.zero_le _)
    obtain ⟨_, _, _, bad, _⟩ := none_.proves q' a young _ (Nat.le_refl _) (Nat.le_add_right _ _)
    cases bad
  · obtain ⟨_, _, _, h'⟩ := alone_steps a rfl (Nat.zero_le _) h
    have le : q'.outs.length ≤ 1 := (since_facts h').2.1
    have posts := alone_posts a
    by_cases zero : q'.outs.length = 0
    · have := young 0 (.sealed to 10 c e) (by rw [posts, zero]; rfl)
      omega
    · omega

/-- Proof supply matters even if every key has been released. A verifier
that rejects all candidates leaves the cursor and the settlement clock fixed. -/
#tooth tooth_without_proofs_no_settlement : ∀ {now : Nat} {st st' : Desk C E n Share} {ps : List (Dg × Nat)},
    (∀ who k es root' proof, D.verifies who st.m.p.v.root st.m.p.v.inbox k
      (slice st.m.q.outs st.m.p.v.inbox k) es root' proof = false) →
    Step S R says D H Q N vault now st ps st' →
    st'.m.p.v.inbox = st.m.p.v.inbox ∧ st'.m.p.v.settledAt = st.m.p.v.settledAt := by
  intro now st st' ps rejects go
  cases go with
  | settle who k es root' proof _ _ _ _ _ _ proved =>
    rw [rejects] at proved
    cases proved
  | rest ps v' mv d i u f => exact ⟨i, u⟩
  | _ => exact ⟨rfl, rfl⟩

/-- **No sealed entry is void for nothing.** An entry whose slots are over leaves the queue by the word of `t` seats that its envelope is none, or with an audit of the shares on record for it. In an epoch that had no
audit yet, and with fewer than `t` of them, every seat with a vote that has none there loses stake, and those that have one lose nothing. -/
theorem nothing_lapses_unaudited {now s l : Nat} {to : Key} {c : C} {e : E} {st st' : Desk C E n Share} {ps : List (Dg × Nat)} (go : Step S R says D H Q N vault now st ps st')
    (at_ : st.m.q.posts[st.m.q.outs.length]? = some (s, .sealed to l c e)) (late : s + R.keys < now) (left : st.m.q.outs.length < st'.m.q.outs.length)
    (unsaid : ¬ Vouched (K := K) (M := X) n R.t says (.none_ st.m.q.outs.length)) :
    ∃ back a sent, sent = st.shares st.m.q.outs.length ∧ st.m.p.v.deposits[st.m.q.outs.length]? = some (back, a) ∧
      let r : Record n Nat Share := ⟨s, now, st.m.q.outs.length, [back], sent⟩
      st'.b = (auditMissingShares R st.b r).getD st.b ∧
        (st.b.next ≤ epochOf R r → count (present R r) < R.t → auditMissingShares R st.b r = some st'.b ∧ ∀ j, (present R r j = true → st'.b.stake j = st.b.stake j) ∧
          (present R r j = false → active R st.b j = true → st'.b.stake j < st.b.stake j)) := by
  cases go with
  | resolve q' turn same heard => exact absurd (heard s to l c e at_ late) unsaid
  | lapse s' to' l' c' e' back a at' late' sender =>
    rw [at_] at at'; cases at'
    refine ⟨back, a, st.shares st.m.q.outs.length, rfl, sender, rfl, fun new few => ?_⟩
    have is : auditMissingShares R st.b ⟨s, now, st.m.q.outs.length, [back], st.shares st.m.q.outs.length⟩ = some _ := ite_eq_left ⟨late, new, few⟩
    dsimp only
    rw [is, Option.getD_some]
    refine ⟨rfl, fun j => ⟨fun p => ?_, fun p v => ?_⟩⟩
    · show _ - debit R _ _ j = _
      rw [present_pays_nothing p]; rfl
    · have x := silent_pays (R := R) (b := st.b) (r := ⟨s, now, st.m.q.outs.length, [back], st.shares st.m.q.outs.length⟩) (i := j) (by simp [silent, v, p])
      have := debit_le (R := R) st.b ⟨s, now, st.m.q.outs.length, [back], st.shares st.m.q.outs.length⟩ j
      show _ - debit R _ _ j < _
      omega
  | _ => exact absurd left (Nat.lt_irrefl _)

/-- No instruction can erase or substitute a share already on the record. -/
#tooth tooth_recorded_share_stays : ∀ {now i : Nat} {j : Fin n} {x : Share} {st st' : Desk C E n Share} {ps : List (Dg × Nat)},
    Step S R says D H Q N vault now st ps st' → st.shares i j = some x → st'.shares i j = some x := by
  intro now i j x st st' ps go is
  cases go with
  | share k s to l c e a y at_ pending timely fresh valid =>
    show (if i = k ∧ j = a then some y else st.shares i j) = some x
    split
    · rename_i eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [fresh] at is
      cases is
    · exact is
  | _ => exact is

/-! ### The purse -/

theorem sum_between (l : List Nat) {a k : Nat} (le : a ≤ k) : ((l.take k).drop a).sum + (l.drop k).sum = (l.drop a).sum := by
  have : l.drop a = (l.take k).drop a ++ l.drop k := by
    rw [List.drop_take, show l.drop k = (l.drop a).drop (k - a) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop]
  rw [this, List.sum_append]

theorem sum_set : ∀ {l : List Nat} {j f : Nat}, l[j]? = some f → (l.set j 0).sum + f = l.sum
  | [], _, _, h => by simp at h
  | a :: l, 0, f, h => by simp at h; subst h; simp only [List.set_cons_zero, List.sum_cons]; omega
  | a :: l, j + 1, f, h => by
    have := sum_set (l := l) (j := j) (f := f) (by simpa using h)
    simp only [List.set_cons_succ, List.sum_cons]; omega

/-- **Fees and the bond are paid out once**: the fees of the entries that wait, the bond and all that was paid are what was put in. -/
theorem purse_is_conserved {clock : Nat} {st : Desk C E n Share} (h : Since' S R says D H Q N vault clock st) :
    st.fees.length = st.m.p.v.deposits.length ∧ (st.fees.drop st.m.p.v.inbox).sum + st.bond + amt st.earned = st.funded := by
  induction h with
  | opened => exact ⟨rfl, by simp [amt]⟩
  | @then_ clock st st' ps now _ h s ih =>
    obtain ⟨len, sum⟩ := ih
    obtain ⟨_, le, _, res, _⟩ := since_facts h
    cases s with
    | post x back l fee live =>
      refine ⟨by simp [Desk.posted, len], ?_⟩
      show ((st.fees ++ [fee]).drop st.m.p.v.inbox).sum + st.bond + amt st.earned = st.funded + fee
      rw [List.drop_append_of_le_length (by omega), List.sum_append]
      simp only [List.sum_cons, List.sum_nil]; omega
    | settle who inbox' es root' proof live on resolved recorded covered timely proved turn =>
      refine ⟨len, ?_⟩
      have a := sum_between st.fees on
      have b : st.bounty D now inbox' ≤ st.bond := by unfold Desk.bounty; split <;> omega
      show (st.fees.drop inbox').sum + (st.bond - st.bounty D now inbox') + amt ((who, st.purse inbox' + st.bounty D now inbox') :: st.earned) = st.funded
      simp only [amt, List.map_cons, List.sum_cons, Desk.purse] at sum ⊢
      omega
    | rest ps v' mv d i u f =>
      refine ⟨by rw [d]; exact len, ?_⟩
      show (st.fees.drop v'.inbox).sum + _ + _ = _
      rw [i]; exact sum
    | refund i back a fee frozen untaken is has =>
      refine ⟨by simp [len], ?_⟩
      have x := sum_set (l := st.fees.drop st.m.p.v.inbox) (j := i - st.m.p.v.inbox) (f := fee) (by rw [List.getElem?_drop, show st.m.p.v.inbox + (i - st.m.p.v.inbox) = i by omega]; exact has)
      show ((st.fees.set i 0).drop st.m.p.v.inbox).sum + st.bond + amt ((back, fee) :: st.earned) = st.funded
      rw [List.drop_set, ite_eq_right (by omega)]
      simp only [amt, List.map_cons, List.sum_cons] at sum ⊢
      omega
    | _ => exact ⟨len, sum⟩

/-- **A late batch cut in two earns no more than the whole.** -/
theorem parts_earn_what_the_whole_does {st : Desk C E n Share} {now k m : Nat} {who : Dg} {es : List (Dg × Nat)} {root' : Dg} (on : st.m.p.v.inbox ≤ k) (le : k ≤ m)
    (late : waits st.m.p now (takeoverWindow st.m.p) = true) :
    let st' := st.settled D now who k es root'
    (st.purse k + st.bounty D now k) + (st'.purse m + st'.bounty D now m) ≤ st.purse m + st.bounty D now m := by
  intro st'
  have a := sum_between st.fees on
  have b := sum_between st.fees le
  have c := sum_between st.fees (Nat.le_trans on le)
  have x₁ : st.purse k = ((st.fees.take k).drop st.m.p.v.inbox).sum := rfl
  have x₂ : st.purse m = ((st.fees.take m).drop st.m.p.v.inbox).sum := rfl
  have x₃ : st'.purse m = ((st.fees.take m).drop k).sum := rfl
  have y₁ : st.bounty D now k = min st.bond (D.rate * (k - st.m.p.v.inbox)) := ite_eq_left late
  have y₂ : st.bounty D now m = min st.bond (D.rate * (k - st.m.p.v.inbox) + D.rate * (m - k)) := by
    rw [← Nat.mul_add, show k - st.m.p.v.inbox + (m - k) = m - st.m.p.v.inbox by omega]; exact ite_eq_left late
  have y₃ : st'.bounty D now m ≤ min (st.bond - st.bounty D now k) (D.rate * (m - k)) := by
    show (if waits st'.m.p now (takeoverWindow st'.m.p) then min (st.bond - st.bounty D now k) (D.rate * (m - k)) else 0) ≤ _
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  generalize D.rate * (k - st.m.p.v.inbox) = u at *
  generalize D.rate * (m - k) = w at *
  omega

/-- **Before half the window is over it is one settler's turn.** Then a batch that takes entries pays `leader` and nobody else, and pays no reward. -/
#tooth tooth_nobody_takes_over_early : ∀ {now : Nat} {st st' : Desk C E n Share} {ps : List (Dg × Nat)}, Step S R says D H Q N vault now st ps st' →
    st.m.p.v.inbox < st'.m.p.v.inbox → waits st.m.p now (takeoverWindow st.m.p) = false → st'.earned = (D.leader now, st.purse st'.m.p.v.inbox) :: st.earned := by
  intro now st st' ps s more early
  cases s with
  | settle who inbox' es root' proof live on resolved recorded covered timely proved turn =>
    rcases turn with rfl | ⟨w, _⟩
    · simp [Desk.settled, Desk.bounty, early]
    · rw [early] at w; cases w
  | rest ps v' mv d i u f => rw [show v'.inbox = _ from i] at more; exact absurd more (Nat.lt_irrefl _)
  | _ => exact absurd more (Nat.lt_irrefl _)

end Machine

/-! ## Four seats -/

/-- Three of four open. A share is valid if it is the seat's own number. -/
def four : Rule 4 Nat Nat Nat := ⟨3, 10, (·.val), fun k _ s => k == s, 64, 2, 500, 30, 100, by decide, by decide, by decide, by decide⟩

/-- The seats 0 and 1 answer for a batch of the epoch `e`, 2 sends what is not its share, and 3 nothing. -/
def twoAnswer (e : Nat) : Record 4 Nat Nat := ⟨100 * e, 100 * e + 11, e, [Dg.zero], fun i => if i.val = 3 then none else if i.val = 2 then some 7 else some i.val⟩

def after : Nat → Option (Bonds 4)
  | 0 => some ⟨fun _ => 1000, fun _ => 0, 0, [], 0⟩
  | k + 1 => (after k).bind fun b => auditMissingShares four b (twoAnswer k)

/-- Two of four seats that withhold lose 63 of 1,000, then a quarter of what they have, then over half of that, and have no vote; the other two lose nothing. After that nothing is left to take. -/
#tooth tooth_two_of_four_withhold : (List.range 5).map (fun k => (after k).map fun b => ((List.finRange 4).map b.stake, amt b.rebates, b.burnt)) =
    [some ([1000, 1000, 1000, 1000], 0, 0), some ([1000, 1000, 937, 937], 30, 96), some ([1000, 1000, 702, 702], 60, 536), some ([1000, 1000, 307, 307], 90, 1296),
      some ([1000, 1000, 307, 307], 90, 1296)] := by
  decide +kernel

#assert_std_axioms over_le over_add over_one le_over leak_le leak_pos leak_all audit_is debit_le present_pays_nothing silent_pays honest_responder_never_leaked Withheld.of_losses withheld_stalls streak_in_a_row
  ejected_in_a_row others_keep withholding_coalition_bounded_and_ejected every_stall_is_paid_for amt_each rebates_le_half exact_bond_and_rebate_conservation silence_never_pays once_an_epoch waits_iff
  Duty.fromBook_authenticates Opening.of_chain Opening.executes verified_continuation tooth_replay_fixes_the_root tooth_recorded_share_stays tooth_without_proofs_no_settlement takeover_step step_goes since_running since_facts live_until_the_window permissionless_takeover_keeps_vault_live_and_executes_entry alone_steps anybody_takes_over two_tier_liveness_refines_boundary
  Duty.replays_sound take_moves refunds_add_up alone_posts outs_paid replayed_supply open_state_never_freezes tooth_supply_needs_a_prover
  an_entry_is_taken_or_returned accountable_silence_never_freezes nothing_lapses_unaudited sum_between sum_set purse_is_conserved parts_earn_what_the_whole_does tooth_nobody_takes_over_early
  tooth_two_of_four_withhold

end PanZk.Zkvm.AccountableLiveness
