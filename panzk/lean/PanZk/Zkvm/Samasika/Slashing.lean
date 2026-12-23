-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FractalSolanaSquared
import PanZk.Zkvm.Samasika.Types

/-!
# Stakers' bonds in the vault

The vault keeps an entry for each staker: what it has in the table of stakes, what is on its way out, and from when that may be paid. `Vault.apply` is the rule of each
instruction (`solana-squared-sbf`, `staking.rs` and `SETTLE`), `VaultRun` any sequence of them at any times, sent by anybody.

* `offline_or_ddosed_staker_never_slashed`: a staker that signs one block a slot, one certified block a number, promises that are kept, and strips that open has at the end of every run all it put in, in the
  vault or paid back. The run may have any gaps, settle others' batches or none, and carry any evidence. It is not asked to be there. It is asked to have stood behind nobody else who signed two
  statements of one number: that is the one thing by which another's signature costs it something, and whom it stands behind is its own choice.
* `others_do_not_matter`, `anyone_may_stake`, `released_by_anyone`: what one staker does or leaves undone takes nothing from another and keeps none from staking,
  and what waited out its window is paid back by whoever asks. `tooth_one_seat_is_squatted` is the vault with one seat for an operator.
* `slash_takes_its_own`, `a_conviction_is_once`: a conviction takes the convicted staker's stake, nine tenths burned, and no other's; and its key stakes no more.
* `share_takes_it_all`: for two statements of one number, what stood behind the convicted staker in the table by which it signed them is taken too: exactly that, from those who stood there and from nobody else, and
  whatever they did with their stake since. `what_stood_is_there` is why it can be: until the evidence's time is over nothing of it is paid back, and after that nobody is found liable (`Sound`).
* `covered`: the tokens the vault holds are enough for every staker's stake at once.
* `slashable_while_drawn`, `table_at_start`: an epoch is drawn with the table at the beginning of the one before, which the vault has; and what leaves the
  table stays at risk until the window after the last epoch that is drawn with it, and one epoch more, in which L1 still takes certificates by that table
  (`Certify.slashable_while_certifying`).
* `a_shown_strip_is_false`: L1 finds a strip false by another leaf under the same root.
-/

namespace PanZk.Zkvm.Samasika

open FractalSolanaSquared (Signed Fault FinalBlock ChainView judge HonestStaker honest_staker_convicted_only_by_forgery burnOf bountyOf slash_split)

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
  /-- The staker each stake stands behind; for how many epochs its account says where it stood; and for those, behind whom and how much of it, less what was taken since. The program's
  account has the last four epochs, which are all that can be asked for (`Rules.deadline`). -/
  to : Nat → Nat
  begun : Nat → Nat
  stood : Nat → Nat → Nat × Nat
  /-- The tables by which a staker was found to have signed two statements of one number. -/
  liable : Nat → Nat → Bool

def Vault.opened : Vault := ⟨fun _ => .none, 0, fun _ => 0, 0, 0, fun _ => none, id, fun _ => 0, fun k _ => (k, 0), fun _ _ => false⟩

/-- Where the stake of `k` stood when epoch `e` began: behind whom, and how much of what stood there is not taken since. -/
def Vault.standing (v : Vault) (k e : Nat) : Nat × Nat := if e < v.begun k then v.stood k e else (v.to k, (v.stake k).bonded)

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

/-- How many epochs have begun at the slot `now`. -/
def Rules.begunAt (R : Rules) (now : Nat) : Nat := if R.genesis ≤ now then R.epochAt now + 1 else 0

/-- The last slot in which a staker may be found liable for the table of epoch `e` (`liable_until`): the window after the last certificate by it. -/
def Rules.deadline (R : Rules) (e : Nat) : Nat := R.genesis + (e + 3) * R.epoch + R.window

/-- An instruction. `bond`, which says behind whom the stake stands from now on, and `unbond` are signed by the staker `k`; the others are sent by anybody. `answer` finds the convicted staker `h` liable for
the table of epoch `e`; `share` takes from `k` what stood behind such a staker then. -/
inductive Op where
  | bond (k n t : Nat)
  | unbond (k n : Nat)
  | release (k : Nat)
  | slash (k : Nat) (F : Fault)
  | answer (h : Nat) (f₁ f₂ : FinalBlock) (e : Nat)
  | share (k e : Nat)
  | settle (seq digest : Nat)

/-- What `k`'s signatures are, and what is a strip that opens. -/
structure Sight where
  verify : Nat → Signed → Bool
  stripOk : Nat → Nat → Nat → Bool
  /-- Whether a statement was shown to follow one after which statements are measured by the table of an epoch (`finality::measured_by`). -/
  table : FinalBlock → Nat → Bool

def Vault.view (v : Vault) : ChainView := ⟨fun _ seq => v.settled seq⟩

/-- Whether `k` owes nothing for whom it stood behind (`owes_nothing`). -/
def Vault.Clear (R : Rules) (now : Nat) (v : Vault) (k : Nat) : Prop :=
  ∀ e, e < R.begunAt now → v.liable (v.standing k e).1 e = true → (v.standing k e).1 ≠ k → (v.standing k e).2 = 0

theorem standing_eq {v w : Vault} {k : Nat} (b : w.begun k = v.begun k) (s : w.stood k = v.stood k) (t : w.to k = v.to k) (n : (w.stake k).bonded = (v.stake k).bonded) (e : Nat) :
    w.standing k e = v.standing k e := by simp only [Vault.standing, b, s, t, n]

instance (R : Rules) (now : Nat) (v : Vault) (k : Nat) : Decidable (v.Clear R now k) := inferInstanceAs (Decidable (∀ e, e < _ → _))

/-- What `k` is asked for by the table of epoch `e`. -/
def Vault.owed (v : Vault) (k e : Nat) : Nat := min (v.standing k e).2 (v.stake k).atRisk

/-- The account of `k` with where it stood written down, and then the stake `s` behind `t`. -/
def Vault.restake (R : Rules) (now : Nat) (v : Vault) (k : Nat) (s : Stake) (t : Nat) : Vault :=
  { v with stake := put v.stake k s, to := put v.to k t, stood := put v.stood k (v.standing k), begun := put v.begun k (max (v.begun k) (R.begunAt now)) }

/-- `n` of the stake of `k` taken, of what is in the table first; and so much less stood wherever it did. -/
def Vault.take (R : Rules) (now : Nat) (v : Vault) (k n : Nat) : Vault :=
  let s := v.stake k
  { v with
    stake := put v.stake k { s with
      bonded := s.bonded - n, unbonding := s.unbonding - (n - s.bonded), release := if s.bonded = 0 then s.release else max s.release (R.releasedAfter now) }
    stood := put v.stood k (fun e => ((v.stood k e).1, (v.stood k e).2 - n))
    pool := v.pool - n
    burnt := v.burnt + burnOf n
    bounties := v.bounties + bountyOf n }

/-- An instruction at the slot `now`, if the vault takes it. -/
def Vault.apply (R : Rules) (E : Sight) (now : Nat) (v : Vault) : Op → Option Vault
  | .bond k n t =>
    let s := v.stake k
    if s.convicted = false ∧ R.least ≤ s.bonded + n ∧ v.Clear R now k then
      some { v.restake R now k { s with bonded := s.bonded + n } t with pool := v.pool + n }
    else none
  | .unbond k n =>
    let s := v.stake k
    if 0 < n ∧ n ≤ s.bonded ∧ (s.bonded = n ∨ R.least ≤ s.bonded - n) ∧ v.Clear R now k then
      some (v.restake R now k { s with bonded := s.bonded - n, unbonding := s.unbonding + n, release := R.releasedAfter now } (v.to k))
    else none
  | .release k =>
    let s := v.stake k
    if 0 < s.unbonding ∧ s.release < now ∧ s.unbonding ≤ v.pool ∧ v.Clear R now k then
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
  | .answer h f₁ f₂ e =>
    if (v.stake h).convicted = true ∧ judge (E.verify h) E.stripOk v.view (.twoFinals f₁ f₂) = true ∧ E.table f₁ e = true ∧ E.table f₂ e = true ∧ now ≤ R.deadline e ∧ e < R.begunAt now ∧
        v.liable h e = false then
      some { v with liable := put v.liable h (put (v.liable h) e true) }
    else none
  | .share k e =>
    if e < R.begunAt now ∧ v.liable (v.standing k e).1 e = true ∧ (v.standing k e).1 ≠ k ∧ 0 < v.owed k e ∧ v.owed k e ≤ v.pool then some (v.take R now k (v.owed k e)) else none
  | .settle seq d => if v.settled seq = none then some { v with settled := put v.settled seq (some d) } else none

/-- A run from `v` to `v'`: instructions the vault took, each at a slot no earlier than the one before. -/
inductive VaultRun (R : Rules) (E : Sight) : Nat → Vault → List Op → Nat → Vault → Prop
  | stay {t v} : VaultRun R E t v [] t v
  | wait {t t' v ops u v'} : t ≤ t' → VaultRun R E t' v ops u v' → VaultRun R E t v ops u v'
  | act {t v op w ops u v'} : v.apply R E t op = some w → VaultRun R E t w ops u v' → VaultRun R E t v (op :: ops) u v'

theorem VaultRun.append {R : Rules} {E : Sight} {t u x : Nat} {a b : List Op} {v w z : Vault} (r : VaultRun R E t v a u w) (q : VaultRun R E u w b x z) : VaultRun R E t v (a ++ b) x z := by
  induction r with
  | stay => exact q
  | wait h _ ih => exact .wait h (ih q)
  | act h _ ih => exact .act h (ih q)

/-- The staker whose entry an instruction is about. -/
def Op.of : Op → Option Nat
  | .bond k _ _ | .unbond k _ | .release k | .slash k _ | .share k _ => some k
  | .answer _ _ _ _ | .settle _ _ => none

variable {R : Rules} {E : Sight} {now : Nat} {v w : Vault}

/-! ## Nobody waits for another -/

/-- **An instruction about one staker leaves every other's entry as it was.** -/
theorem others_do_not_matter {op : Op} (h : v.apply R E now op = some w) {j : Nat} (hj : op.of ≠ some j) :
    w.stake j = v.stake j ∧ w.paid j = v.paid j := by
  cases op with
  | settle seq d | answer h f₁ f₂ e =>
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

/-- Nor does it say another stood elsewhere. -/
theorem others_leave_standing {op : Op} (h : v.apply R E now op = some w) {j : Nat} (hj : op.of ≠ some j) :
    w.standing j = v.standing j ∧ w.begun j = v.begun j := by
  cases op with
  | settle seq d | answer h f₁ f₂ e =>
    simp only [Vault.apply] at h
    split at h <;> cases h
    exact ⟨rfl, rfl⟩
  | _ k =>
    have ne : j ≠ k := fun e => hj (by simp [Op.of, e])
    simp only [Vault.apply] at h
    split at h <;> cases h
    refine ⟨funext fun e => ?_, ?_⟩ <;> simp [Vault.standing, Vault.restake, Vault.take, put_other _ _ ne]

/-- **Whoever is not convicted, and owes nothing, may stake**, whatever the other entries are: the vault has room for all of them. What it owes anybody has taken (`share_is_taken`). -/
theorem anyone_may_stake (R : Rules) (E : Sight) (now : Nat) (v : Vault) {k n : Nat} (t : Nat) (free : (v.stake k).convicted = false) (enough : R.least ≤ n) (clear : v.Clear R now k) :
    ∃ w, v.apply R E now (.bond k n t) = some w ∧ (w.stake k).bonded = (v.stake k).bonded + n := by
  refine ⟨_, ite_eq_left ⟨free, by omega, clear⟩, by simp [Vault.restake]⟩

/-- **What waited out its window is paid by whoever asks**: the rule does not say who sends it. -/
theorem released_by_anyone (R : Rules) (E : Sight) {now : Nat} {v : Vault} {k : Nat} (some_ : 0 < (v.stake k).unbonding) (over : (v.stake k).release < now)
    (pool : (v.stake k).atRisk ≤ v.pool) (clear : v.Clear R now k) :
    ∃ w, v.apply R E now (.release k) = some w ∧ w.paid k = v.paid k + (v.stake k).unbonding ∧ (w.stake k).unbonding = 0 := by
  refine ⟨_, ite_eq_left ⟨some_, over, ?_, clear⟩, by simp, by simp⟩
  simp only [Stake.atRisk] at pool; omega

/-! ## Being away costs nothing -/

/-- What is `k`'s: at risk, or paid back. -/
def Vault.of (v : Vault) (k : Nat) : Nat := (v.stake k).atRisk + v.paid k

/-- What `k` put in during a run. -/
def added (k : Nat) : List Op → Nat
  | .bond j n _ :: ops => (if j = k then n else 0) + added k ops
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

theorem VaultRun.settled_stays {t u : Nat} {ops : List Op} {v v' : Vault} (r : VaultRun R E t v ops u v') {seq d : Nat} (hd : v.settled seq = some d) :
    v'.settled seq = some d := by
  induction r with
  | stay => exact hd
  | wait _ _ ih => exact ih hd
  | act h _ ih => exact ih (Samasika.settled_stays h hd)

/-- Who a staker was found liable for stays. -/
theorem liable_stays {op : Op} (h : v.apply R E now op = some w) {j e : Nat} (l : v.liable j e = true) : w.liable j e = true := by
  cases op with
  | answer i f₁ f₂ e' =>
    simp only [Vault.apply] at h
    split at h <;> cases h
    by_cases a : j = i
    · subst a
      by_cases b : e = e' <;> simp [put, b, l]
    · simp [put, a, l]
  | _ =>
    simp only [Vault.apply] at h
    split at h <;> cases h
    exact l

/-- Behind whom a stake stood when an epoch began is not changed by what is done after. -/
theorem stood_stays {op : Op} (h : v.apply R E now op = some w) {k e : Nat} (begun : e < R.begunAt now) : (w.standing k e).1 = (v.standing k e).1 := by
  by_cases hk : op.of = some k
  · cases op with
    | settle _ _ | answer _ _ _ _ => cases hk
    | bond j n t | unbond j n =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h <;> cases h
      have : e < max (v.begun k) (R.begunAt now) := by omega
      simp [Vault.standing, Vault.restake, this]
    | release j | slash j F | share j e' =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h <;> cases h
      simp only [Vault.standing, Vault.take, put_same] <;> (split <;> rfl)
  · rw [(others_leave_standing h hk).1]

theorem Rules.begunAt_mono (R : Rules) {t u : Nat} (h : t ≤ u) : R.begunAt t ≤ R.begunAt u := by
  unfold Rules.begunAt Rules.epochAt
  split
  · rw [ite_eq_left (by omega)]
    exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  · exact Nat.zero_le _

theorem VaultRun.stays {t u : Nat} {ops : List Op} {v v' : Vault} (r : VaultRun R E t v ops u v') {k e : Nat} (begun : e < R.begunAt t) :
    (v'.standing k e).1 = (v.standing k e).1 ∧ ∀ j, v.liable j e = true → v'.liable j e = true := by
  induction r with
  | stay => exact ⟨rfl, fun _ h => h⟩
  | wait h _ ih => exact ih (Nat.lt_of_lt_of_le begun (R.begunAt_mono h))
  | act h _ ih => exact ⟨(ih begun).1.trans (stood_stays h begun), fun j l => (ih begun).2 j (liable_stays h l)⟩

/-- What a step does to what is `k`'s, when no evidence against `k` is good and it is asked for nothing. -/
theorem step_keeps {op : Op} (h : v.apply R E now op = some w) {k : Nat} (innocent : ∀ F, judge (E.verify k) E.stripOk v.view F = false) (spared : ∀ e, op ≠ .share k e) :
    w.of k = v.of k + added k [op] ∧ (w.stake k).convicted = (v.stake k).convicted := by
  by_cases hk : op.of = some k
  · cases op with
    | settle _ _ | answer _ _ _ _ => cases hk
    | share j e => cases (Option.some.inj hk : j = k); exact absurd rfl (spared e)
    | bond j n t =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h <;> cases h
      simp [Vault.of, Vault.restake, Stake.atRisk, added]; omega
    | unbond j n =>
      cases (Option.some.inj hk : j = k)
      simp only [Vault.apply] at h
      split at h
      · next g => cases h; simp [Vault.of, Vault.restake, Stake.atRisk, added]; omega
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
      | bond j n t => simp only [added, Nat.add_zero, ite_eq_right_iff]; intro e; exact absurd (by simp [Op.of, e]) hk
      | _ => rfl
    simp [Vault.of, o.1, o.2, none_]

theorem added_cons (k : Nat) (op : Op) (ops : List Op) : added k (op :: ops) = added k [op] + added k ops := by
  cases op <;> simp [added]

/-- **A staker that is offline, or kept from the network, loses nothing.** `log` is all that the key of `k` ever signed: a block a slot, a certified block a number, promises that the vault never
contradicts (`BlindSequencing.promise_of_the_lock_is_kept`), strips that open. Then after any run, with any gaps in it, of anybody's instructions, with whatever evidence they
show, `k` has all that it had and all that it added, at risk or paid back, and is not convicted. Nothing is assumed of what `k` does, or when, or that it does anything, but for `chose`: when no epoch began did its
stake stand behind another staker who was found to have signed two statements by the table of that epoch. One that stands behind itself has nothing to ask of anybody. -/
theorem offline_or_ddosed_staker_never_slashed {t u : Nat} {ops : List Op} {v v' : Vault} (r : VaultRun R E t v ops u v') {k : Nat} {log : List Signed}
    (honest : HonestStaker log E.stripOk v'.view) (key : ∀ m, E.verify k m = true → m ∈ log)
    (chose : ∀ e, v'.liable (v'.standing k e).1 e = true → (v'.standing k e).1 = k) :
    v'.of k = v.of k + added k ops ∧ (v'.stake k).convicted = (v.stake k).convicted := by
  induction r with
  | stay => exact ⟨rfl, rfl⟩
  | wait _ _ ih => exact ih honest chose
  | @act t v op w ops u v' h r ih =>
    have before : HonestStaker log E.stripOk v.view :=
      ⟨honest.block_once, honest.preconf_once, honest.final_once, fun p d hp hd => honest.preconf_kept p d hp (r.settled_stays (Samasika.settled_stays h hd)), honest.strips_ok⟩
    have innocent : ∀ F, judge (E.verify k) E.stripOk v.view F = false := fun F => by
      by_cases hj : judge (E.verify k) E.stripOk v.view F = true
      · obtain ⟨m, hm, out⟩ := honest_staker_convicted_only_by_forgery log _ _ _ before F hj
        exact absurd (key m hm) out
      · simpa using hj
    have spared : ∀ e, op ≠ .share k e := fun e q => by
      subst q
      have h' := h
      simp only [Vault.apply] at h'
      split at h'
      · next g =>
        have st := r.stays (k := k) g.1
        have same := st.1.trans (stood_stays h g.1)
        exact g.2.2.1 (same ▸ chose e (same ▸ st.2 _ (liable_stays h g.2.1)))
      · cases h'
    have s := step_keeps h innocent spared
    have i := ih honest chose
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
theorem a_conviction_is_once {t u : Nat} {ops : List Op} {v v' : Vault} (r : VaultRun R E t v ops u v') {k : Nat} (h : (v.stake k).convicted = true) (none_ : (v.stake k).atRisk = 0) :
    v'.stake k = v.stake k := by
  induction r with
  | stay => rfl
  | wait _ _ ih => exact ih h none_
  | @act t v op w ops u v' a _ ih =>
    have same : w.stake k = v.stake k := by
      by_cases hk : op.of = some k
      · have parts : (v.stake k).bonded = 0 ∧ (v.stake k).unbonding = 0 := by simp only [Stake.atRisk] at none_; omega
        cases op with
        | settle _ _ | answer _ _ _ _ => cases hk
        | _ j =>
          cases (Option.some.inj hk : j = k)
          simp only [Vault.apply] at a
          split at a
          · next g =>
            first
              | (rw [h] at g; exact absurd g.1 (by decide))
              | omega
              | (simp only [Vault.owed] at g; omega)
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
  | settle seq d | answer j f₁ f₂ e =>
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
      simp only [Vault.owed, Vault.restake, Vault.take, Stake.atRisk] at g one ⊢
      omega
    · cases h

/-- **Every stake is there to be paid**, in every run from the opening: nobody's can be paid out of another's. -/
theorem covered {t u : Nat} {ops : List Op} {v : Vault} (r : VaultRun R E t .opened ops u v) : Covered v := by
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

/-! ## What stood behind a convicted staker -/

/-- What stood in a table can be asked for: it is in the table of stakes still, or at risk to the end of the evidence's time at least; or that time is over and nobody was found liable. -/
def Vault.There (R : Rules) (now : Nat) (v : Vault) (k e : Nat) : Prop :=
  (v.standing k e).2 ≤ (v.stake k).bonded ∨ ((v.standing k e).2 ≤ (v.stake k).atRisk ∧ R.deadline e ≤ (v.stake k).release) ∨
    (R.deadline e < now ∧ ((v.standing k e).1 ≠ k → v.liable (v.standing k e).1 e = false))

/-- What is so in every vault that an opening leads to. -/
structure Sound (R : Rules) (now : Nat) (v : Vault) : Prop where
  begun : ∀ k, v.begun k ≤ R.begunAt now
  none_left : ∀ k, (v.stake k).convicted = true → (v.stake k).atRisk = 0
  there : ∀ k e, (v.stake k).convicted = true ∨ v.There R now k e

/-- A stake that leaves the table after epoch `e` began is at risk to the end of the evidence's time. -/
theorem deadline_le (R : Rules) {now e : Nat} (h : e < R.begunAt now) : R.deadline e ≤ R.releasedAfter now := by
  unfold Rules.begunAt at h
  split at h
  · next begun =>
    have := Nat.mul_le_mul_right R.epoch (show e + 3 ≤ R.epochAt now + 3 by omega)
    simp only [Rules.releasedAfter, ite_eq_left begun, Rules.deadline]
    omega
  · omega

theorem Sound.later {t u : Nat} (s : Sound R t v) (h : t ≤ u) : Sound R u v :=
  ⟨fun k => Nat.le_trans (s.begun k) (R.begunAt_mono h), s.none_left, fun k e =>
    (s.there k e).imp id fun x => x.imp id fun x => x.imp id fun x => ⟨Nat.lt_of_lt_of_le x.1 h, x.2⟩⟩

theorem sound_step {op : Op} (h : v.apply R E now op = some w) (s : Sound R now v) : Sound R now w := by
  by_cases hs : ∃ j f₁ f₂ e, op = .answer j f₁ f₂ e
  · obtain ⟨j, f₁, f₂, e', rfl⟩ := hs
    simp only [Vault.apply] at h
    split at h
    · next g =>
      cases h
      refine ⟨s.begun, s.none_left, fun k e => (s.there k e).imp id fun x => x.imp id fun x => x.imp id fun x => ⟨x.1, fun ne => ?_⟩⟩
      have := x.2 ne
      -- Whoever is found liable now is so in time.
      have : ¬ e = e' := fun q => by subst q; have := g.2.2.2.2.1; omega
      show put v.liable j (put (v.liable j) e' true) (v.standing k e).1 e = false
      by_cases a : (v.standing k e).1 = j
      · rw [a, put_same, put_other _ _ this, ← a]; assumption
      · rw [put_other _ _ a]; assumption
    · cases h
  · have liable : w.liable = v.liable := by
      cases op with
      | answer j f₁ f₂ e => exact absurd ⟨j, f₁, f₂, e, rfl⟩ hs
      | _ =>
        simp only [Vault.apply] at h
        split at h <;> cases h
        rfl
    have one : ∀ k, op.of ≠ some k → w.begun k ≤ R.begunAt now ∧ ((w.stake k).convicted = true → (w.stake k).atRisk = 0) ∧
        ∀ e, (w.stake k).convicted = true ∨ w.There R now k e := fun k hk => by
      have o := others_do_not_matter h hk
      have o' := others_leave_standing h hk
      unfold Vault.There
      rw [o.1, o'.1, o'.2, liable]
      exact ⟨s.begun k, s.none_left k, s.there k⟩
    suffices all : ∀ k, w.begun k ≤ R.begunAt now ∧ ((w.stake k).convicted = true → (w.stake k).atRisk = 0) ∧ ∀ e, (w.stake k).convicted = true ∨ w.There R now k e from
      ⟨fun k => (all k).1, fun k => (all k).2.1, fun k => (all k).2.2⟩
    intro k
    by_cases hk : op.of = some k
    · have b := s.begun k
      have z := s.none_left k
      cases op with
      | settle _ _ | answer _ _ _ _ => cases hk
      | bond j n t =>
        cases (Option.some.inj hk : j = k)
        simp only [Vault.apply] at h
        split at h
        · next g =>
          cases h
          refine ⟨by simp only [Vault.restake, put_same]; omega, by simp [Vault.restake, g.1], fun e => .inr ?_⟩
          have old := (s.there k e).resolve_left (by simp [g.1])
          simp only [Vault.There, Vault.standing, Vault.restake, put_same, Nat.max_eq_right b, Stake.atRisk] at old ⊢
          by_cases a : e < R.begunAt now
          · simp only [a, ite_true]
            rcases old with x | x | x
            · exact .inl (by omega)
            · exact .inr (.inl ⟨by omega, x.2⟩)
            · exact .inr (.inr x)
          · simp only [a, ite_false]; exact .inl (Nat.le_refl _)
        · cases h
      | unbond j n =>
        cases (Option.some.inj hk : j = k)
        simp only [Vault.apply] at h
        split at h
        · next g =>
          cases h
          refine ⟨by simp only [Vault.restake, put_same]; omega, ?_, fun e => ?_⟩
          · simp only [Vault.restake, put_same, Stake.atRisk] at z ⊢; intro c; have := z c; omega
          rcases s.there k e with c | old
          · exact .inl (by simpa [Vault.restake] using c)
          refine .inr ?_
          simp only [Vault.There, Vault.standing, Vault.restake, put_same, Nat.max_eq_right b, Stake.atRisk] at old ⊢
          by_cases a : e < R.begunAt now
          · have := deadline_le R a
            simp only [a, ite_true]
            rcases old with x | x | x
            · exact .inr (.inl ⟨by omega, this⟩)
            · exact .inr (.inl ⟨by omega, this⟩)
            · exact .inr (.inr x)
          · simp only [a, ite_false]; exact .inl (Nat.le_refl _)
        · cases h
      | release j =>
        cases (Option.some.inj hk : j = k)
        simp only [Vault.apply] at h
        split at h
        · next g =>
          cases h
          refine ⟨b, ?_, fun e => ?_⟩
          · simp only [put_same, Stake.atRisk] at z ⊢; intro c; have := z c; omega
          rcases s.there k e with c | old
          · exact .inl (by simpa using c)
          refine .inr ?_
          unfold Vault.There
          let u : Vault := { v with stake := put v.stake k { v.stake k with unbonding := 0 }, pool := v.pool - (v.stake k).unbonding, paid := put v.paid k (v.paid k + (v.stake k).unbonding) }
          rw [standing_eq (v := v) (w := u) (k := k) rfl rfl rfl (by simp [u]) e]
          simp only [put_same]
          rcases old with x | x | x
          · exact .inl x
          · have over : R.deadline e < now := Nat.lt_of_le_of_lt x.2 g.2.1
            by_cases l : v.liable (v.standing k e).1 e = true ∧ (v.standing k e).1 ≠ k
            · have in_ : e < R.begunAt now := by
                refine Classical.byContradiction fun a => ?_
                unfold Rules.begunAt at a
                split at a
                · next started =>
                  have m := Nat.lt_div_mul_add (a := now - R.genesis) R.epoch_pos
                  have := Nat.mul_le_mul_right R.epoch (show R.epochAt now + 1 ≤ e + 3 by omega)
                  simp only [Rules.deadline, Rules.epochAt, Nat.add_mul, Nat.one_mul] at over this m
                  omega
                · simp only [Rules.deadline] at over; omega
              have := g.2.2.2 e in_ l.1 l.2
              exact .inl (by omega)
            · refine .inr (.inr ⟨over, fun ne => ?_⟩)
              cases q : v.liable (v.standing k e).1 e
              · rfl
              · exact absurd ⟨q, ne⟩ l
          · exact .inr (.inr x)
        · cases h
      | slash j F =>
        cases (Option.some.inj hk : j = k)
        simp only [Vault.apply] at h
        split at h <;> cases h
        exact ⟨b, by simp [Stake.atRisk], fun e => .inl (by simp)⟩
      | share j e' =>
        cases (Option.some.inj hk : j = k)
        simp only [Vault.apply] at h
        split at h
        · next g =>
          cases h
          generalize v.owed k e' = n at g
          simp only [Vault.take]
          refine ⟨b, ?_, fun e => ?_⟩
          · simp only [put_same, Stake.atRisk] at z ⊢; intro c; have := z c; omega
          rcases s.there k e with c | old
          · exact .inl (by simpa using c)
          refine .inr ?_
          simp only [Vault.There, Vault.standing, put_same, Stake.atRisk] at old ⊢
          have rel : (v.stake k).release ≤ if (v.stake k).bonded = 0 then (v.stake k).release else max (v.stake k).release (R.releasedAfter now) := by split <;> omega
          by_cases a : e < v.begun k
          · simp only [a, ite_true] at old ⊢
            rcases old with x | x | x
            · exact .inl (by omega)
            · exact .inr (.inl ⟨by omega, Nat.le_trans x.2 rel⟩)
            · exact .inr (.inr x)
          · simp only [a, ite_false]; exact .inl (Nat.le_refl _)
        · cases h
    · exact one k hk

theorem sound {t u : Nat} {ops : List Op} {v : Vault} (r : VaultRun R E t .opened ops u v) : Sound R u v := by
  have start : Sound R t .opened := ⟨fun _ => Nat.zero_le _, fun _ h => by simp [Vault.opened, Stake.none] at h, fun k e => .inr (.inl (by simp [Vault.standing, Vault.opened]))⟩
  generalize Vault.opened = o at r start
  induction r with
  | stay => exact start
  | wait h _ ih => exact ih (start.later h)
  | act h _ ih => exact ih (sound_step h start)

/-- **What stood in a table is there until the evidence's time is over**, whatever its owner did since; less what was taken from it. -/
theorem what_stood_is_there (s : Sound R now v) {k e : Nat} (free : (v.stake k).convicted = false) (in_time : now ≤ R.deadline e) : (v.standing k e).2 ≤ (v.stake k).atRisk := by
  rcases (s.there k e).resolve_left (by simp [free]) with x | x | x
  · simp only [Stake.atRisk]; omega
  · exact x.1
  · omega

/-- **A share of a conviction takes exactly what stood behind the convicted staker** in the table for which it was found liable, less what was taken from that stake before: from the staker that stood there, all of
it, once, nine tenths at least burned. No other stake changes. -/
theorem share_takes_it_all (s : Sound R now v) {k e : Nat} (h : v.apply R E now (.share k e) = some w) :
    (w.stake k).atRisk + (v.standing k e).2 = (v.stake k).atRisk ∧ (w.standing k e).2 = 0 ∧ (∀ j, j ≠ k → w.stake j = v.stake j) ∧ w.pool + (v.standing k e).2 = v.pool ∧
      (w.burnt - v.burnt) + (w.bounties - v.bounties) = (v.standing k e).2 ∧ 9 * (v.standing k e).2 ≤ 10 * (w.burnt - v.burnt) ∧
      ∀ e', w.standing k e' = ((v.standing k e').1, (v.standing k e').2 - (v.standing k e).2) := by
  have o := fun j (ne : j ≠ k) => (others_do_not_matter h (j := j) (by simpa [Op.of] using fun e => ne e.symm)).1
  simp only [Vault.apply] at h
  split at h
  · next g =>
    have free : (v.stake k).convicted = false := by
      cases c : (v.stake k).convicted
      · rfl
      · have := s.none_left k c; have := g.2.2.2.1; simp only [Vault.owed] at this; omega
    have all : v.owed k e = (v.standing k e).2 := by
      refine Nat.min_eq_left ?_
      rcases (s.there k e).resolve_left (by simp [free]) with x | x | x
      · simp only [Stake.atRisk]; omega
      · exact x.1
      · have := x.2 g.2.2.1; rw [this] at g; exact absurd g.2.1 (by decide)
    have le : (v.standing k e).2 ≤ (v.stake k).atRisk := all ▸ Nat.min_le_right ..
    rw [all] at h g
    cases h
    have st : ∀ e', (v.take R now k (v.standing k e).2).standing k e' = ((v.standing k e').1, (v.standing k e').2 - (v.standing k e).2) := fun e' => by
      simp only [Vault.standing, Vault.take, put_same]
      by_cases a : e' < v.begun k <;> simp [a]
    have sp := slash_split (v.standing k e).2
    refine ⟨?_, by rw [st]; exact Nat.sub_self _, o, ?_, ?_, ?_, st⟩
    · simp only [Vault.take, put_same, Stake.atRisk] at le ⊢; omega
    all_goals simp only [Vault.take]; omega
  · cases h

/-- **Whoever asks has it taken**: nothing that the staker did, or that anybody does, is in the way. -/
theorem share_is_taken (s : Sound R now v) (c : Covered v) (E : Sight) {k e : Nat} (begun : e < R.begunAt now) (l : v.liable (v.standing k e).1 e = true) (other : (v.standing k e).1 ≠ k)
    (free : (v.stake k).convicted = false) (some_ : 0 < (v.standing k e).2) : ∃ w, v.apply R E now (.share k e) = some w := by
  have le : (v.standing k e).2 ≤ (v.stake k).atRisk := by
    rcases (s.there k e).resolve_left (by simp [free]) with x | x | x
    · simp only [Stake.atRisk]; omega
    · exact x.1
    · have := x.2 other; rw [this] at l; exact absurd l (by decide)
  have := c.one k
  exact ⟨_, ite_eq_left ⟨begun, l, other, by simp only [Vault.owed]; omega, by simp only [Vault.owed]; omega⟩⟩

/-- **Nobody covers for others by being convicted of less**: a convicted staker is found liable for each table by which two statements of its were signed, whatever took its own stake and when. -/
theorem answers_for_each_table (R : Rules) (E : Sight) {now : Nat} {v : Vault} {h e : Nat} {f₁ f₂ : FinalBlock} (convicted : (v.stake h).convicted = true)
    (guilty : judge (E.verify h) E.stripOk v.view (.twoFinals f₁ f₂) = true) (t₁ : E.table f₁ e = true) (t₂ : E.table f₂ e = true) (in_time : now ≤ R.deadline e) (begun : e < R.begunAt now) :
    v.liable h e = true ∨ ∃ w, v.apply R E now (.answer h f₁ f₂ e) = some w ∧ w.liable h e = true ∧ w.stake = v.stake := by
  cases l : v.liable h e
  · exact .inr ⟨_, ite_eq_left ⟨convicted, guilty, t₁, t₂, in_time, begun, l⟩, by simp, rfl⟩
  · exact .inl rfl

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
  | .bond k _ _ => if s.operator = none then some ⟨some k, false⟩ else none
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
      | bond _ _ _ => simp [Seat.apply]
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
  a_conviction_is_once covered what_stood_is_there share_takes_it_all share_is_taken answers_for_each_table sound slashable_while_drawn Tables.table_at_start a_shown_strip_is_false tooth_one_seat_is_squatted tooth_a_lease_pays_for_silence

end PanZk.Zkvm.Samasika
