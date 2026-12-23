-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FractalSolanaSquared
import PanZk.Zkvm.Samasika.Types

/-!
# Stakers' bonds in the vault

The vault keeps an entry for each staker: what it has in the table of stakes, what is on its way out, and from when that may be paid. `Vault.apply` is the rule of each
instruction (`solana-squared-sbf`, `staking.rs` and `SETTLE`), `Run` any sequence of them at any times, sent by anybody.

* `offline_or_ddosed_staker_never_slashed`: a staker that signs one block a slot, one certified block a number, promises that are kept, and strips that open has at the end of every run all it put in, in the
  vault or paid back. The run may have any gaps, settle others' batches or none, and carry any evidence. It is not asked to be there.
* `others_do_not_matter`, `anyone_may_stake`, `released_by_anyone`: what one staker does or leaves undone takes nothing from another and keeps none from staking,
  and what waited out its window is paid back by whoever asks. `tooth_one_seat_is_squatted` is the vault with one seat for an operator.
* `slash_takes_its_own`, `a_conviction_is_once`: a conviction takes the convicted staker's stake, nine tenths burned, and no other's; and its key stakes no more.
* `covered`: the tokens the vault holds are enough for every staker's stake at once.
* `slashable_while_drawn`, `table_at_start`: an epoch is drawn with the table at the beginning of the one before, which the vault has; and what leaves the
  table stays at risk until the window after the last epoch that is drawn with it, and one epoch more, in which L1 still takes certificates by that table
  (`Certify.slashable_while_certifying`).
* `a_shown_strip_is_false`: L1 finds a strip false by another leaf under the same root.
-/

namespace PanZk.Zkvm.Samasika

open FractalSolanaSquared (Signed Fault ChainView judge HonestStaker honest_staker_convicted_only_by_forgery burnOf bountyOf slash_split)

set_option autoImplicit false

/-! ## The vault -/

/-- What the vault has of a staker. -/
structure Stake where
  bonded : Nat
  unbonding : Nat
  /-- The last slot of L1 in which `unbonding` stays. -/
  release : Nat
  convicted : Bool
  deriving DecidableEq, Repr

namespace Stake
def none : Stake := ⟨0, 0, 0, false⟩
/-- What a conviction takes. -/
def atRisk (s : Stake) : Nat := s.bonded + s.unbonding
end Stake

/-- The entry `s` for `k`. -/
def put {α : Type} (f : Nat → α) (k : Nat) (s : α) : Nat → α := fun j => if j = k then s else f j

@[simp] theorem put_same {α : Type} (f : Nat → α) (k : Nat) (s : α) : put f k s k = s := by simp [put]
theorem put_other {α : Type} (f : Nat → α) {k j : Nat} (s : α) (h : j ≠ k) : put f k s j = f j := by simp [put, h]

structure Vault where
  stake : Nat → Stake
  /-- The vault's token account. -/
  pool : Nat
  /-- Paid back to each staker's own account. -/
  paid : Nat → Nat
  burnt : Nat
  bounties : Nat
  /-- The digest of the batch settled at each number. -/
  settled : Nat → Option Nat

def Vault.opened : Vault := ⟨fun _ => .none, 0, fun _ => 0, 0, 0, fun _ => none⟩

/-- What the vault was opened with, in slots of L1. -/
structure Rules where
  least : Nat
  window : Nat
  genesis : Nat
  /-- Slots of an epoch. -/
  epoch : Nat
  epoch_pos : 0 < epoch

/-- The epoch at the slot `now`, from the genesis on. -/
def Rules.epochAt (R : Rules) (now : Nat) : Nat := (now - R.genesis) / R.epoch

/-- The last slot at risk of a stake that leaves the table at `now` (`released_after`). -/
def Rules.releasedAfter (R : Rules) (now : Nat) : Nat :=
  max now (if R.genesis ≤ now then R.genesis + (R.epochAt now + 3) * R.epoch else now) + R.window

/-- An instruction. `bond` and `unbond` are signed by the staker `k`; the others are sent by anybody. -/
inductive Op where
  | bond (k n : Nat)
  | unbond (k n : Nat)
  | release (k : Nat)
  | slash (k : Nat) (F : Fault)
  | settle (seq digest : Nat)

/-- What `k`'s signatures are, and what is a strip that opens. -/
structure Sight where
  verify : Nat → Signed → Bool
  stripOk : Nat → Nat → Nat → Bool

def Vault.view (v : Vault) : ChainView := ⟨fun _ seq => v.settled seq⟩

/-- An instruction at the slot `now`, if the vault takes it. -/
def Vault.apply (R : Rules) (E : Sight) (now : Nat) (v : Vault) : Op → Option Vault
  | .bond k n =>
    let s := v.stake k
    if s.convicted = false ∧ R.least ≤ s.bonded + n then
      some { v with stake := put v.stake k { s with bonded := s.bonded + n }, pool := v.pool + n }
    else none
  | .unbond k n =>
    let s := v.stake k
    if 0 < n ∧ n ≤ s.bonded ∧ (s.bonded = n ∨ R.least ≤ s.bonded - n) then
      some { v with stake := put v.stake k { s with bonded := s.bonded - n, unbonding := s.unbonding + n, release := R.releasedAfter now } }
    else none
  | .release k =>
    let s := v.stake k
    if 0 < s.unbonding ∧ s.release < now ∧ s.unbonding ≤ v.pool then
      some { v with
        stake := put v.stake k { s with unbonding := 0 }, pool := v.pool - s.unbonding, paid := put v.paid k (v.paid k + s.unbonding) }
    else none
  | .slash k F =>
    let s := v.stake k
    if 0 < s.atRisk ∧ s.atRisk ≤ v.pool ∧ judge (E.verify k) E.stripOk v.view F = true then
      some { v with
        stake := put v.stake k ⟨0, 0, s.release, true⟩, pool := v.pool - s.atRisk, burnt := v.burnt + burnOf s.atRisk
        bounties := v.bounties + bountyOf s.atRisk }
    else none
  | .settle seq d => if v.settled seq = none then some { v with settled := put v.settled seq (some d) } else none

/-- A run from `v` to `v'`: instructions the vault took, each at a slot no earlier than the one before. -/
inductive Run (R : Rules) (E : Sight) : Nat → Vault → List Op → Nat → Vault → Prop
  | stay {t v} : Run R E t v [] t v
  | wait {t t' v ops u v'} : t ≤ t' → Run R E t' v ops u v' → Run R E t v ops u v'
  | act {t v op w ops u v'} : v.apply R E t op = some w → Run R E t w ops u v' → Run R E t v (op :: ops) u v'

/-- The staker whose entry an instruction is about. -/
def Op.of : Op → Option Nat
  | .bond k _ | .unbond k _ | .release k | .slash k _ => some k
  | .settle _ _ => none

variable {R : Rules} {E : Sight} {now : Nat} {v w : Vault}

/-! ## Nobody waits for another -/

/-- **An instruction about one staker leaves every other's entry as it was.** -/
theorem others_do_not_matter {op : Op} (h : v.apply R E now op = some w) {j : Nat} (hj : op.of ≠ some j) :
    w.stake j = v.stake j ∧ w.paid j = v.paid j := by
  cases op with
  | settle seq d =>
    simp only [Vault.apply] at h
    split at h <;> cases h
    exact ⟨rfl, rfl⟩
  | _ k =>
    have ne : j ≠ k := fun e => hj (by simp [Op.of, e])
    simp only [Vault.apply] at h
    split at h <;> cases h
    first
      | exact ⟨put_other _ _ ne, rfl⟩
      | exact ⟨put_other _ _ ne, put_other _ _ ne⟩

/-- **Whoever is not convicted may stake**, whatever the other entries are: the vault has room for all of them. -/
theorem anyone_may_stake (R : Rules) (E : Sight) (now : Nat) (v : Vault) {k n : Nat} (free : (v.stake k).convicted = false) (enough : R.least ≤ n) :
    ∃ w, v.apply R E now (.bond k n) = some w ∧ (w.stake k).bonded = (v.stake k).bonded + n := by
  refine ⟨_, ite_eq_left ⟨free, by omega⟩, by simp⟩

/-- **What waited out its window is paid by whoever asks**: the rule does not say who sends it. -/
theorem released_by_anyone (R : Rules) (E : Sight) {now : Nat} {v : Vault} {k : Nat} (some_ : 0 < (v.stake k).unbonding) (over : (v.stake k).release < now)
    (pool : (v.stake k).atRisk ≤ v.pool) :
    ∃ w, v.apply R E now (.release k) = some w ∧ w.paid k = v.paid k + (v.stake k).unbonding ∧ (w.stake k).unbonding = 0 := by
  refine ⟨_, ite_eq_left ⟨some_, over, ?_⟩, by simp, by simp⟩
  simp only [Stake.atRisk] at pool; omega

/-! ## Being away costs nothing -/

/-- What is `k`'s: at risk, or paid back. -/
def Vault.of (v : Vault) (k : Nat) : Nat := (v.stake k).atRisk + v.paid k

/-- What `k` put in during a run. -/
def added (k : Nat) : List Op → Nat
  | .bond j n :: ops => (if j = k then n else 0) + added k ops
  | _ :: ops => added k ops
  | [] => 0

theorem settled_stays {op : Op} (h : v.apply R E now op = some w) {seq d : Nat} (hd : v.settled seq = some d) : w.settled seq = some d := by
  cases op with
  | settle s e =>
    simp only [Vault.apply] at h
    split at h
    · next hn =>
      cases h
      have : seq ≠ s := fun q => by rw [q, hn] at hd; cases hd
      simpa [put, this] using hd
    · cases h
  | _ =>
    simp only [Vault.apply] at h
    split at h <;> cases h
    exact hd

theorem Run.settled_stays {t u : Nat} {ops : List Op} {v v' : Vault} (r : Run R E t v ops u v') {seq d : Nat} (hd : v.settled seq = some d) :
    v'.settled seq = some d := by
  induction r with
  | stay => exact hd
  | wait _ _ ih => exact ih hd
  | act h _ ih => exact ih (Samasika.settled_stays h hd)

/-- What a step does to what is `k`'s, when no evidence against `k` is good. -/
theorem step_keeps {op : Op} (h : v.apply R E now op = some w) {k : Nat} (innocent : ∀ F, judge (E.verify k) E.stripOk v.view F = false) :
    w.of k = v.of k + added k [op] ∧ (w.stake k).convicted = (v.stake k).convicted := by
  by_cases hk : op.of = some k
  · cases op with
    | settle _ _ => cases hk
    | bond j n =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h <;> cases h
      simp [Vault.of, Stake.atRisk, added]; omega
    | unbond j n =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h
      · next g => cases h; simp [Vault.of, Stake.atRisk, added]; omega
      · cases h
    | release j =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h <;> cases h
      simp [Vault.of, Stake.atRisk, added]; omega
    | slash j F =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h
      · next g => rw [innocent F] at g; exact absurd g.2.2 (by decide)
      · cases h
  · have o := others_do_not_matter h hk
    refine ⟨?_, by rw [o.1]⟩
    have none_ : added k [op] = 0 := by
      cases op with
      | bond j n => simp only [added, Nat.add_zero, ite_eq_right_iff]; intro e; exact absurd (by simp [Op.of, e]) hk
      | _ => rfl
    simp [Vault.of, o.1, o.2, none_]

theorem added_cons (k : Nat) (op : Op) (ops : List Op) : added k (op :: ops) = added k [op] + added k ops := by
  cases op <;> simp [added]

/-- **A staker that is offline, or kept from the network, loses nothing.** `log` is all that the key of `k` ever signed: a block a slot, a certified block a number, promises that the vault never
contradicts (`BlindSequencing.promise_of_the_lock_is_kept`), strips that open. Then after any run, with any gaps in it, of anybody's instructions, with whatever evidence they
show, `k` has all that it had and all that it added, at risk or paid back, and is not convicted. Nothing is assumed of what `k` does, or when, or that it does anything. -/
theorem offline_or_ddosed_staker_never_slashed {t u : Nat} {ops : List Op} {v v' : Vault} (r : Run R E t v ops u v') {k : Nat} {log : List Signed}
    (honest : HonestStaker log E.stripOk v'.view) (key : ∀ m, E.verify k m = true → m ∈ log) :
    v'.of k = v.of k + added k ops ∧ (v'.stake k).convicted = (v.stake k).convicted := by
  induction r with
  | stay => exact ⟨rfl, rfl⟩
  | wait _ _ ih => exact ih honest
  | @act t v op w ops u v' h r ih =>
    have before : HonestStaker log E.stripOk v.view :=
      ⟨honest.block_once, honest.preconf_once, honest.final_once, fun p d hp hd => honest.preconf_kept p d hp (r.settled_stays (Samasika.settled_stays h hd)), honest.strips_ok⟩
    have innocent : ∀ F, judge (E.verify k) E.stripOk v.view F = false := fun F => by
      by_cases hj : judge (E.verify k) E.stripOk v.view F = true
      · obtain ⟨m, hm, out⟩ := honest_staker_convicted_only_by_forgery log _ _ _ before F hj
        exact absurd (key m hm) out
      · simpa using hj
    have s := step_keeps h innocent
    have i := ih honest
    rw [added_cons]
    exact ⟨by rw [i.1, s.1]; omega, i.2.trans s.2⟩

/-! ## What a conviction takes -/

/-- **A conviction takes the convicted staker's stake and nobody else's**: all of it, what is on its way out too; nine tenths at least are burned and a tenth at most is paid. -/
theorem slash_takes_its_own {k : Nat} {F : Fault} (h : v.apply R E now (.slash k F) = some w) :
    (w.stake k).atRisk = 0 ∧ (w.stake k).convicted = true ∧ (∀ j, j ≠ k → w.stake j = v.stake j) ∧
      w.pool + (v.stake k).atRisk = v.pool ∧ (w.burnt - v.burnt) + (w.bounties - v.bounties) = (v.stake k).atRisk ∧
      9 * (v.stake k).atRisk ≤ 10 * (w.burnt - v.burnt) ∧ 10 * (w.bounties - v.bounties) ≤ (v.stake k).atRisk := by
  have o := fun j (ne : j ≠ k) => (others_do_not_matter h (j := j) (by simpa [Op.of] using fun e => ne e.symm)).1
  simp only [Vault.apply] at h
  split at h
  · next g =>
    cases h
    have s := slash_split (v.stake k).atRisk
    refine ⟨by simp [Stake.atRisk], by simp, o, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · cases h

/-- Two blocks for one slot, or two promises for one slot or number, under the key of a staker with anything at risk: the vault takes the evidence, from anybody and at any time. -/
theorem the_guilty_is_convicted {k : Nat} {F : Fault} (some_ : 0 < (v.stake k).atRisk) (pool : (v.stake k).atRisk ≤ v.pool)
    (guilty : judge (E.verify k) E.stripOk v.view F = true) : ∃ w, v.apply R E now (.slash k F) = some w :=
  ⟨_, ite_eq_left ⟨some_, pool, guilty⟩⟩

/-- **A conviction is once.** What was signed stays evidence for good; the key that signed it stakes no more, so it costs one bond. -/
theorem a_conviction_is_once {t u : Nat} {ops : List Op} {v v' : Vault} (r : Run R E t v ops u v') {k : Nat} (h : (v.stake k).convicted = true) (none_ : (v.stake k).atRisk = 0) :
    v'.stake k = v.stake k := by
  induction r with
  | stay => rfl
  | wait _ _ ih => exact ih h none_
  | @act t v op w ops u v' a _ ih =>
    have same : w.stake k = v.stake k := by
      by_cases hk : op.of = some k
      · have parts : (v.stake k).bonded = 0 ∧ (v.stake k).unbonding = 0 := by simp only [Stake.atRisk] at none_; omega
        cases op with
        | settle _ _ => cases hk
        | _ j =>
          cases (Option.some.inj hk : j = k)
          simp only [Vault.apply] at a
          split at a
          · next g => first | (rw [h] at g; exact absurd g.1 (by decide)) | omega
          · cases a
      · exact (others_do_not_matter a hk).1
    exact (ih (same ▸ h) (same ▸ none_)).trans same

/-! ## The vault has what it owes -/

/-- The stakes of `l`. -/
def total (f : Nat → Stake) (l : List Nat) : Nat := (l.map fun k => (f k).atRisk).sum

theorem total_put (f : Nat → Stake) (k : Nat) (s : Stake) : ∀ l : List Nat, l.Nodup →
    total (put f k s) l + (if k ∈ l then (f k).atRisk else 0) = total f l + if k ∈ l then s.atRisk else 0
  | [], _ => rfl
  | j :: l, h => by
    have ih := total_put f k s l (List.nodup_cons.mp h).2
    have out := (List.nodup_cons.mp h).1
    simp only [total, List.map_cons, List.sum_cons, List.mem_cons] at ih ⊢
    by_cases e : k = j
    · subst e
      simp only [out, ite_false, true_or, ite_true, put_same] at ih ⊢; omega
    · have e' : j ≠ k := fun q => e q.symm
      simp only [e, false_or, put_other _ _ e'] at ih ⊢; omega

/-- The vault holds every stake at once. -/
def Covered (v : Vault) : Prop := ∀ l : List Nat, l.Nodup → total v.stake l ≤ v.pool

theorem Covered.one (h : Covered v) (k : Nat) : (v.stake k).atRisk ≤ v.pool := by simpa [total] using h [k] (by simp)

theorem covered_step {op : Op} (h : v.apply R E now op = some w) (c : Covered v) : Covered w := by
  intro l nd
  -- With `k` among them, whose entry alone changes.
  have grow : ∀ k, ∃ l' : List Nat, l'.Nodup ∧ k ∈ l' ∧ total w.stake l ≤ total w.stake l' := fun k => by
    by_cases hk : k ∈ l
    · exact ⟨l, nd, hk, Nat.le_refl _⟩
    · exact ⟨k :: l, List.nodup_cons.mpr ⟨hk, nd⟩, by simp, by simp [total]⟩
  cases op with
  | settle seq d =>
    simp only [Vault.apply] at h
    split at h <;> cases h
    exact c l nd
  | _ k =>
    obtain ⟨l', nd', hk, le⟩ := grow k
    refine Nat.le_trans le ?_
    have before := c l' nd'
    simp only [Vault.apply] at h
    split at h
    · next g =>
      cases h
      have t : ∀ s, total (put v.stake k s) l' + (v.stake k).atRisk = total v.stake l' + s.atRisk := fun s => by
        simpa only [ite_eq_left hk] using total_put v.stake k s l' nd'
      have one := c.one k
      refine Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq (t _)) ?_)
      simp only [Stake.atRisk] at g one ⊢
      omega
    · cases h

/-- **Every stake is there to be paid**, in every run from the opening: nobody's can be paid out of another's. -/
theorem covered {t u : Nat} {ops : List Op} {v : Vault} (r : Run R E t .opened ops u v) : Covered v := by
  have zero : ∀ l, total Vault.opened.stake l = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons _ l ih => simpa only [total, Vault.opened, List.map_cons, List.sum_cons, Stake.atRisk, Stake.none, Nat.zero_add] using ih
  have start : Covered .opened := fun l _ => Nat.le_of_eq (zero l)
  generalize Vault.opened = o at r start
  induction r with
  | stay => exact start
  | wait _ _ ih => exact ih start
  | act h _ ih => exact ih (covered_step h start)

/-! ## At risk for as long as it counts -/

/-- The epoch at whose beginning the table was as epoch `e` is drawn with it. -/
def drawnWith (e : Nat) : Nat := e - 1

/-- **A stake is at risk while anything is drawn with it, and for the window after.** The stake left the table at `now`, and epoch `e` is drawn with a table that still had it:
the one at the beginning of epoch `drawnWith e`, which was not after `now`. Then no slot of `e` is later than the window before the release. -/
theorem slashable_while_drawn (R : Rules) {now e t : Nat} (had : R.genesis + drawnWith e * R.epoch ≤ now) (within : t < R.genesis + (e + 1) * R.epoch) :
    t + R.window ≤ R.releasedAfter now := by
  have begun : R.genesis ≤ now := Nat.le_trans (Nat.le_add_right _ _) had
  have le : drawnWith e ≤ R.epochAt now := (Nat.le_div_iff_mul_le R.epoch_pos).mpr (by omega)
  have : e + 1 ≤ R.epochAt now + 3 := by unfold drawnWith at le; omega
  have := Nat.mul_le_mul_right R.epoch this
  simp only [Rules.releasedAfter, ite_eq_left begun]
  omega

/-- The tables the vault has: the one now, how many epochs have begun of which it has the table, and those of the last four, that of epoch `e` at `e % 4`. -/
structure Tables (α : Type) where
  now : α
  begun : Nat
  kept : Nat → α

namespace Tables
variable {α : Type}

/-- The latest epoch up to `e` whose place is `r`. -/
def latest (e r : Nat) : Nat := e - (e + 4 - r) % 4

/-- Take the table down for the epochs that began up to `e`, and then change it (`begin_epochs`, `set_table`). -/
def change (T : Tables α) (e : Nat) (x : α) : Tables α where
  now := x
  begun := max T.begun (e + 1)
  kept := fun r => if r ≤ e ∧ T.begun ≤ latest e r then T.now else T.kept r

/-- The table at the beginning of epoch `e` (`table_at`). -/
def at_ (T : Tables α) (e : Nat) : Option α :=
  if T.begun ≤ e then some T.now else if T.begun - e ≤ 4 then some (T.kept (e % 4)) else none

/-- What it was: the last change before epoch `e`. -/
def was (first : α) (l : List (Nat × α)) (e : Nat) : α := (l.filter fun c => decide (c.1 < e)).getLast?.elim first Prod.snd

/-- **The vault has the table with which each epoch is drawn**, whenever it changed since, for the last four epochs that began before the last change and for every one after. -/
theorem table_at_start (first : α) (l : List (Nat × α)) (order : (l.map Prod.fst).Pairwise (· ≤ ·)) :
    let T := l.foldl (fun T c => T.change c.1 c.2) (⟨first, 0, fun _ => first⟩ : Tables α)
    ∀ e, T.at_ e = if T.begun ≤ e + 4 then some (was first l e) else none := by
  -- From the last change back.
  have run : ∀ (l : List (Nat × α)), (l.map Prod.fst).Pairwise (· ≤ ·) →
      let T := l.foldl (fun T c => T.change c.1 c.2) (⟨first, 0, fun _ => first⟩ : Tables α)
      T.begun = l.getLast?.elim 0 (·.1 + 1) ∧ (∀ c ∈ l, c.1 < T.begun) ∧ (∀ e, T.begun ≤ e → was first l e = T.now) ∧
        ∀ e, e < T.begun → T.begun ≤ e + 4 → was first l e = T.kept (e % 4) := by
    intro l
    rw [← List.reverse_reverse l]
    induction l.reverse with
    | nil => intro _; exact ⟨rfl, by simp, fun e _ => rfl, fun e h => absurd h (Nat.not_lt_zero _)⟩
    | cons c m ih =>
      rw [List.reverse_cons]
      generalize m.reverse = l at ih
      intro order
      simp only [List.map_append, List.map_cons, List.map_nil, List.pairwise_append] at order
      have old := ih order.1
      have last : ∀ d ∈ l, d.1 ≤ c.1 := fun d hd => order.2.2 _ (List.mem_map_of_mem hd) _ (by simp)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize l.foldl (fun T c => T.change c.1 c.2) (⟨first, 0, fun _ => first⟩ : Tables α) = T at old ⊢
      obtain ⟨b, before, h1, h2⟩ := old
      have le : T.begun ≤ c.1 + 1 := by
        rw [b]
        cases e : l.getLast? with
        | none => exact Nat.zero_le _
        | some d => exact Nat.succ_le_succ (last d (List.mem_of_getLast? e))
      have begun : (T.change c.1 c.2).begun = c.1 + 1 := Nat.max_eq_right le
      have earlier : ∀ e, e ≤ c.1 → was first (l ++ [c]) e = was first l e := fun e he => by
        simp [was, List.filter_append, Nat.not_lt.mpr he]
      refine ⟨by simp [begun], ?_, ?_, ?_⟩
      · intro d hd
        rw [begun]
        rcases List.mem_append.mp hd with hd | hd
        · exact Nat.lt_succ_of_le (last d hd)
        · rw [List.mem_singleton.mp hd]; exact Nat.lt_succ_self _
      · intro e he
        rw [begun] at he
        simp [was, List.filter_append, change, show c.1 < e from he]
      · intro e he near
        rw [begun] at he near
        rw [earlier e (by omega)]
        have place : latest c.1 (e % 4) = e := by unfold latest; omega
        simp only [change, place]
        by_cases g : T.begun ≤ e
        · rw [ite_eq_left ⟨by omega, g⟩]; exact h1 e g
        · rw [ite_eq_right fun q => g q.2]; exact h2 e (by omega) (by omega)
  obtain ⟨_, _, h1, h2⟩ := run l order
  intro T e
  show (if T.begun ≤ e then some T.now else if T.begun - e ≤ 4 then some (T.kept (e % 4)) else none) = _
  by_cases g : T.begun ≤ e
  · rw [ite_eq_left g, ite_eq_left (by omega), h1 e g]
  · rw [ite_eq_right g]
    by_cases n : T.begun ≤ e + 4
    · rw [ite_eq_left (by omega), ite_eq_left n, h2 e (Nat.lt_of_not_le g) n]
    · rw [ite_eq_right (by omega), ite_eq_right n]

end Tables

/-! ## A false strip -/

section Strip
variable {D : Type} [DecidableEq D] (node : Nat → Nat → D → D → D)

/-- What is hashed at each level on the way up from leaf `i` by its siblings: level, place, left, right. -/
def climbed : Nat → Nat → D → List D → List (Nat × Nat × D × D)
  | _, _, _, [] => []
  | l, i, x, s :: path =>
    let q := if i % 2 = 0 then (l + 1, i / 2, x, s) else (l + 1, i / 2, s, x)
    q :: climbed (l + 1) (i / 2) (node q.1 q.2.1 q.2.2.1 q.2.2.2) path

/-- The root that a leaf climbs to (`bin_climb_path`). -/
def climb : Nat → Nat → D → List D → D
  | _, _, x, [] => x
  | l, i, x, s :: path => climb (l + 1) (i / 2) (if i % 2 = 0 then node (l + 1) (i / 2) x s else node (l + 1) (i / 2) s x) path

/-- Two different things among those hashed on the two ways, at one level, have one hash. -/
def Clash (a b : List (Nat × Nat × D × D)) : Prop :=
  ∃ q ∈ a, ∃ q' ∈ b, q ≠ q' ∧ q.1 = q'.1 ∧ node q.1 q.2.1 q.2.2.1 q.2.2.2 = node q'.1 q'.2.1 q'.2.2.1 q'.2.2.2

/-- **One root has one leaf at a place**, or the two openings show a collision of the hash. So when a staker signed the leaf with which its strip opens, nobody shows another without
one: an honest staker's strips convict it of nothing, and one that signed another leaf is convicted by the honest opening. -/
theorem a_shown_strip_is_false : ∀ (path path' : List D) (l i : Nat) (x y : D), path.length = path'.length →
    climb node l i x path = climb node l i y path' → x = y ∨ Clash node (climbed node l i x path) (climbed node l i y path')
  | [], [], _, _, _, _, _, h => .inl h
  | s :: path, s' :: path', l, i, x, y, len, h => by
    simp only [climb] at h
    have lift : ∀ {a b : List (Nat × Nat × D × D)} (q q'), Clash node a b → Clash node (q :: a) (q' :: b) := fun _ _ ⟨r, hr, r', hr', c⟩ =>
      ⟨r, List.mem_cons_of_mem _ hr, r', List.mem_cons_of_mem _ hr', c⟩
    have ih := a_shown_strip_is_false path path' (l + 1) (i / 2) _ _ (by simpa using len) h
    by_cases e : i % 2 = 0
    · simp only [climbed, ite_eq_left e] at ih ⊢
      rcases ih with ih | ih
      · by_cases xy : x = y
        · exact .inl xy
        · exact .inr ⟨_, List.mem_cons_self .., _, List.mem_cons_self .., by simp [xy], rfl, ih⟩
      · exact .inr (lift _ _ ih)
    · simp only [climbed, ite_eq_right e] at ih ⊢
      rcases ih with ih | ih
      · by_cases xy : x = y
        · exact .inl xy
        · exact .inr ⟨_, List.mem_cons_self .., _, List.mem_cons_self .., by simp [xy], rfl, ih⟩
      · exact .inr (lift _ _ ih)

end Strip

/-! ## What there was before -/

/-- A vault with one seat: who has it, and whether it said that it leaves. -/
structure Seat where
  operator : Option Nat
  leaving : Bool
  deriving DecidableEq

/-- Its rule: the seat is taken when it is empty; and it is empty again when who has it, having said that it leaves, comes back for its bond. -/
def Seat.apply (s : Seat) : Op → Option Seat
  | .bond k _ => if s.operator = none then some ⟨some k, false⟩ else none
  | .unbond k _ => if s.operator = some k ∧ s.leaving = false then some { s with leaving := true } else none
  | .release k => if s.operator = some k ∧ s.leaving = true then some ⟨none, false⟩ else none
  | _ => none

/-- **One seat is squatted for good.** An operator takes the seat, says that it leaves, and is not heard of again. Whatever the others do, however long, the seat is
its own. In the vault with an entry for each the same two instructions keep nobody from staking (`anyone_may_stake`). -/
#tooth tooth_one_seat_is_squatted : ∀ ops : List Op, (∀ op ∈ ops, op.of ≠ some 0) →
    ops.foldl (fun s op => (Seat.apply s op).getD s) ⟨some 0, true⟩ = ⟨some 0, true⟩ := by
  intro ops
  induction ops with
  | nil => intro _; rfl
  | cons op ops ih =>
    intro h
    have hop := h op (by simp)
    have stay : (Seat.apply ⟨some 0, true⟩ op).getD ⟨some 0, true⟩ = ⟨some 0, true⟩ := by
      cases op with
      | bond _ _ => simp [Seat.apply]
      | unbond _ _ => simp [Seat.apply]
      | release k =>
        have : (0 : Nat) ≠ k := fun e => hop (by simp [Op.of, ← e])
        simp [Seat.apply, this]
      | _ => rfl
    rw [List.foldl_cons, stay]
    exact ih fun o ho => h o (List.mem_cons_of_mem _ ho)

/-- **A lease pays for silence.** Under a rule that convicts whoever let a deadline pass, a staker that signed nothing at all loses its bond, and who kept it from the network
earns a tenth. The judge finds nothing in an empty log. -/
#tooth tooth_a_lease_pays_for_silence :
    let lapsed (deadline now : Nat) (settledAt : Option Nat) : Bool := decide (deadline < now) && settledAt.isNone
    lapsed 100 101 none = true ∧ bountyOf 1000 = 100 ∧
      ∀ (c : ChainView) (ok : Nat → Nat → Nat → Bool) (F : Fault), judge (fun _ => false) ok c F = false := by
  refine ⟨by decide, by decide, fun c ok F => ?_⟩
  cases F <;> rfl

#assert_std_axioms offline_or_ddosed_staker_never_slashed others_do_not_matter anyone_may_stake released_by_anyone slash_takes_its_own the_guilty_is_convicted
  a_conviction_is_once covered slashable_while_drawn Tables.table_at_start a_shown_strip_is_false tooth_one_seat_is_squatted tooth_a_lease_pays_for_silence

end PanZk.Zkvm.Samasika
