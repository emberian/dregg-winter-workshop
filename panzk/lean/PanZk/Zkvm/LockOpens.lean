-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotEncryption
import PanZk.Zkvm.Samasika.Finality

/-!
# A locked batch opens by every honest member's share, so the opening's threshold can be the quorum

`BlindSequencing.locked_batch_opens` opens a locked batch with the shares of those who signed the lock, and needs
`t + f ≤ q`: with `n = 3f + 1` that is `t = f + 1` alone. Here every honest member that is shown the lock gives its
share, whether it signed or not, and `t` goes up to `n - f`.

1. **The opening** (`honest_shares_open`, `shown_lock_opens`, `sealed_opens_iff_locked`). With `f < t ≤ n - f`, a
   ticket opens if and only if a batch that holds it is locked. `tooth_signers_alone_do_not_open`: with the signers'
   shares alone and `q < t + f`, a locked batch may stay shut.
2. **What reading early takes** (`early_read_takes`, `early_read_takes_a_quorum`). Whoever reads a ticket that no
   locked batch holds has `t` members that break the release rule: at `t = n - f`, `n = 3f + 1`, `2f + 1` of them, as
   many as sign a lock that no honest member signs (`lock_without_honest_takes`), and so many are enough
   (`early_read_is_enough`). This is reading with **no lock at all**. `f + 1` members that vote twice can have two
   batches of one number locked, and by the release rule both open (`tooth_two_faults_lock_and_open_two_batches`):
   then the chain's own agreement is gone too, and their double votes are signed. So the opening asks for no more
   honest members than the chain does, and no threshold makes it ask for fewer.
3. **What stopping takes** (`quorum_silence_stops_both`, `fault_silence_stops_neither`). At `t = q = n - f`, `f + 1`
   silent members stop a lock, and `f + 1` stop an opening; `f` stop neither. An opening can be stopped after the lock.
4. **By weights** (`OpensBy`, `ReleaseRuleOf`): a member has `w i` shares. The counted statements are these at `w = 1`,
   and are proved from them. The lock is any predicate there, for it is counted by stake and the shares by seats:
   `by_stake_opens_iff_locked` is a table of stakes, its lock (`Samasika.Finality.Locked`) and `Finality.seats`.
   `tooth_no_threshold_for_signers_by_stake`: stakes 34, 33, 17, 16 in ten seats have no threshold if signers alone give.
   `dealt_opens_iff_locked`: any deal in which no third of the stake has the threshold, and all but any third have it.
   For the public network's stakes one share each is such a deal and three open (`one_share_each_opens_iff_locked`);
   with four it stops while a quarter of the stake is away (`tooth_four_of_the_public_stakes_stop_it`). A lease of a
   ticket is then by stake (`one_owner_by_stake`), for three signatures are not enough.
5. **Sums** (`sum_opened_was_locked`, `locked_batches_have_one_set`, `order_in_one_opened_sum`). What opens is the sum
   of one batch's orders at one venue. An order is in at most one opened sum, over all numbers.
6. **Notes** (`note_in_one_opened_sum`, `exchanged_orders_open_alike`, `opened_order_is_not_alone`). A sum that pays
   nobody leaves its notes unspent, and an order offered again is a new one of the same note. With `NoteChecks` a note is in
   one opened sum at most, and any two orders of a sum could have been each other's without anything that is opened being
   different. Two new orders in the later sum would not do (`tooth_two_new_orders_do_not_hide_an_old_one`).
   What this does not say: whoever has an order in a sum of two reads the other, and whoever offers the same terms again
   under a new note is not connected with the old one by the sums, and may be by the terms.

## What the node has to do for the premises

* `ReleaseDuty`: a member gives its share to whoever shows it the lock, also when it did not sign, and again after a
  restart. For blind orders the node does (`core/committee.rs`, `release`: from its log, to any asker). For sums and
  envelopes it does not: there the shares follow a seal and not a lock.
* `ReleaseRule` for a sum: the share is of the *batch's* sum, so it is bound to the batch's root. Today a share of a
  sum is bound to its venue and number (`log_seq`).
* `NoteChecks`: a member prevotes a batch only when no order in it spends a note that an order of an earlier locked batch
  spent or was to spend, no two orders spend one note, and there are two or more (`Seat::may_take`). It goes by the state
  before the batch, which has the nullifiers of the notes of opened sums (`DeskState::opened_notes`) beside those that are
  spent, and by its own log of what it gave shares for. `Consumes` does not hold of the node, for a sum that no venue pays
  leaves its orders unspent: `order_in_one_opened_sum` speaks of the batches that clear, and `note_in_one_opened_sum` of all.

That every honest member is shown the lock is a statement about the network (`learns`): it holds once messages arrive.
-/

namespace PanZk.Zkvm.LockOpens

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_split cnt_congr exists_of_cnt_pos)
open PanZk.Zkvm.SlotEncryption (cnt_mono cnt_eq_filter)
open PanZk.Zkvm.BlindSequencing
open PanZk.Zkvm.Samasika.Finality (weight weight_mono weight_split weight_disjoint weight_congr weight_le_all seats
  third_of_stake_third_of_seats Table weight_cons weight_nil weight_and_or)

/-! ## 1. By weights -/

/-- The key of ticket `j` of round `ρ` opens: those of `l` who handed out their shares of it have `T` between them. -/
abbrev OpensBy (w : Nat → Nat) (l : List Nat) (T : Nat) (S : Shares) (ρ j : Nat) : Prop := T ≤ weight w l (S ρ j)

/-- `BlindSequencing.ReleaseRule` for any lock: a member that is not corrupt hands out a share only of a ticket that a
locked batch holds. -/
def ReleaseRuleOf (corrupt : Nat → Bool) (locked : Nat → Prop) (holds : Nat → Nat → Nat → Bool) (S : Shares) : Prop :=
  ∀ i ρ j, corrupt i = false → S ρ j i = true → ∃ v, locked v ∧ holds v ρ j = true

/-- **The release duty.** A member of `l` that is not corrupt, and was shown the lock of a batch, hands out its shares
of every ticket the batch holds. Whether it signed the lock does not enter. -/
def ReleaseDutyOf (l : List Nat) (corrupt : Nat → Bool) (shown : Nat → Nat → Prop) (holds : Nat → Nat → Nat → Bool)
    (S : Shares) : Prop :=
  ∀ i, i ∈ l → ∀ v ρ j, corrupt i = false → shown i v → holds v ρ j = true → S ρ j i = true

section Weights

variable {w : Nat → Nat} {l : List Nat} {T F : Nat} {corrupt : Nat → Bool} {locked : Nat → Prop}
  {holds : Nat → Nat → Nat → Bool} {S : Shares} {ρ j : Nat}

/-- Those that `D` marks and the others are all of `l`. -/
theorem weight_not (w : Nat → Nat) (l : List Nat) (D : Nat → Bool) :
    weight w l (fun i => !D i) + weight w l D = weight w l (fun _ => true) := by
  rw [← weight_disjoint w l (a := fun i => !D i) (b := D) fun i _ h => by simpa using h]
  exact weight_congr w fun i _ => by cases D i <;> rfl

/-- **Every honest member's shares open**, up to the threshold that all but the corrupt shares make. -/
theorem honest_shares_open_by (hC : weight w l corrupt ≤ F) (ht : T + F ≤ weight w l (fun _ => true))
    (all : ∀ i, i ∈ l → corrupt i = false → S ρ j i = true) : OpensBy w l T S ρ j := by
  have h := weight_not w l corrupt
  have m : weight w l (fun i => !corrupt i) ≤ weight w l (S ρ j) :=
    weight_mono w fun i hi hc => all i hi (by simpa using hc)
  unfold OpensBy
  omega

/-- **What reading early takes**: when a ticket that no locked batch holds opens, the members that break the release
rule have `T` shares between them. -/
theorem early_read_takes_by {C : Nat → Bool} (hS : ReleaseRuleOf C locked holds S) (ho : OpensBy w l T S ρ j)
    (un : ∀ v, locked v → holds v ρ j = false) : T ≤ weight w l C := by
  refine Nat.le_trans ho (weight_mono w fun i _ hs => ?_)
  cases hc : C i with
  | true => rfl
  | false =>
    obtain ⟨v, hv, hj⟩ := hS i ρ j hc hs
    exact absurd (hj.symm.trans (un v hv)) (by decide)

/-- What opens was locked, while the corrupt members' shares are fewer than the threshold. -/
theorem opened_was_locked_by (hS : ReleaseRuleOf corrupt locked holds S) (hC : weight w l corrupt ≤ F) (ht : F < T)
    (ho : OpensBy w l T S ρ j) : ∃ v, locked v ∧ holds v ρ j = true := by
  refine Classical.byContradiction fun no => ?_
  have := early_read_takes_by hS ho fun v hv => by
    cases h : holds v ρ j with
    | false => rfl
    | true => exact absurd ⟨v, hv, h⟩ no
  omega

/-- **It opens exactly when it is locked**, for every threshold above the corrupt shares and up to all the others. -/
theorem sealed_opens_iff_locked_by {shown : Nat → Nat → Prop} (hS : ReleaseRuleOf corrupt locked holds S)
    (duty : ReleaseDutyOf l corrupt shown holds S) (learns : ∀ v, locked v → ∀ i, i ∈ l → corrupt i = false → shown i v)
    (hC : weight w l corrupt ≤ F) (lo : F < T) (hi : T + F ≤ weight w l (fun _ => true)) :
    OpensBy w l T S ρ j ↔ ∃ v, locked v ∧ holds v ρ j = true :=
  ⟨opened_was_locked_by hS hC lo, fun ⟨v, hv, hj⟩ =>
    honest_shares_open_by hC hi fun i m hc => duty i m v ρ j hc (learns v hv i m hc) hj⟩

/-- A member answers from the batches whose certificates it accepted. Multiple
deliveries of a certificate still give one share per seat. The members off
the rules can answer independently for each ticket. -/
def replies (corrupt : Nat → Bool) (other : Shares) (received : Nat → List Nat)
    (holds : Nat → Nat → Nat → Bool) : Shares := fun ρ j i =>
  if corrupt i then other ρ j i else (received i).any fun v => holds v ρ j

theorem replies_duty (l : List Nat) (corrupt : Nat → Bool) (other : Shares) (received : Nat → List Nat)
    (holds : Nat → Nat → Nat → Bool) :
    ReleaseDutyOf l corrupt (fun i v => v ∈ received i) holds (replies corrupt other received holds) := by
  intro i _ v ρ j hc seen has
  simp only [replies, hc, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
  exact ⟨v, seen, has⟩

/-- Only the authenticity and eventual delivery of the certificates remain
for the network to supply. The release rule and duty follow from the reply. -/
theorem replies_open_iff (other : Shares) (received : Nat → List Nat)
    (sound : ∀ i, corrupt i = false → ∀ v ∈ received i, locked v)
    (learns : ∀ v, locked v → ∀ i, i ∈ l → corrupt i = false → v ∈ received i)
    (hC : weight w l corrupt ≤ F) (lo : F < T) (hi : T + F ≤ weight w l (fun _ => true)) :
    OpensBy w l T (replies corrupt other received holds) ρ j ↔ ∃ v, locked v ∧ holds v ρ j = true := by
  apply sealed_opens_iff_locked_by _ (replies_duty l corrupt other received holds) learns hC lo hi
  intro i r k hc hs
  simp only [replies, hc, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hs
  obtain ⟨v, hv, has⟩ := hs
  exact ⟨v, sound i hc v hv, has⟩

/-- Repeated delivery to one of three seats does not add its weight twice.
The second seat reaches the threshold, for the named ticket only. -/
#tooth tooth_repeated_lock_is_one_reply :
    let r := replies (fun i => i == 2) (fun _ _ _ => false)
    let h := fun (v ρ j : Nat) => decide (v = 7 ∧ ρ = 3 ∧ j = 5)
    let opens := fun seen => OpensBy (fun _ => 1) [0, 1, 2] 2 (r seen h) 3
    ¬ opens (fun i => if i = 0 then [7, 7] else []) 5 ∧
      opens (fun _ => [7]) 5 ∧ ¬ opens (fun _ => [7]) 6 := by
  decide

#assert_std_axioms replies_duty replies_open_iff tooth_repeated_lock_is_one_reply

/-- **Silence**: when all but `D` act and `D` does not, `T` is reached exactly if the others have it. -/
theorem reached_iff_silent_by {s D : Nat → Bool} (h : ∀ i, i ∈ l → s i = !D i) :
    T ≤ weight w l s ↔ T + weight w l D ≤ weight w l (fun _ => true) := by
  have e := weight_congr w h
  have n := weight_not w l D
  omega

/-- If those that never give have more than all but `T`, nothing opens, whatever the others do. -/
theorem silence_stops_opening_by {D : Nat → Bool} (h : weight w l (fun _ => true) < T + weight w l D)
    (no : ∀ i, i ∈ l → D i = true → S ρ j i = false) : ¬ OpensBy w l T S ρ j := by
  intro ho
  have n := weight_not w l D
  have m : weight w l (S ρ j) ≤ weight w l (fun i => !D i) := weight_mono w fun i hi hs => by
    cases hd : D i with
    | false => rfl
    | true => exact absurd (hs.symm.trans (no i hi hd)) (by decide)
  unfold OpensBy at ho
  omega

end Weights

/-! ## 2. One share a member -/

/-- A count is a weight of ones. -/
theorem cnt_eq_weight (n : Nat) (s : Nat → Bool) : cnt n s = weight (fun _ => 1) (List.range n) s := by
  have h : ∀ l : List Nat, l.length = (l.map fun _ => 1).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  rw [cnt_eq_filter, h]
  rfl

theorem weight_all_ones (n : Nat) : weight (fun _ => 1) (List.range n) (fun _ => true) = n := by
  rw [← cnt_eq_weight]
  induction n with
  | zero => rfl
  | succ n ih => simp only [cnt, ih, ↓reduceIte]

/-- `Opens` is `OpensBy` with a share each. -/
theorem opensBy_one {n t : Nat} {S : Shares} {ρ j : Nat} : OpensBy (fun _ => 1) (List.range n) t S ρ j ↔ Opens n t S ρ j := by
  unfold OpensBy Opens; rw [cnt_eq_weight]

/-- `ReleaseRule` is `ReleaseRuleOf` for the committee's lock. -/
theorem releaseRuleOf_locked {n q : Nat} {corrupt : Nat → Bool} {V : Votes} {holds : Nat → Nat → Nat → Bool} {S : Shares} :
    ReleaseRuleOf corrupt (fun v => ∃ r, Locked n q V r v) holds S ↔ ReleaseRule n q corrupt V holds S :=
  ⟨fun h i ρ j hc hs => let ⟨v, ⟨r, hv⟩, hj⟩ := h i ρ j hc hs; ⟨r, v, hv, hj⟩,
   fun h i ρ j hc hs => let ⟨r, v, hv, hj⟩ := h i ρ j hc hs; ⟨v, ⟨r, hv⟩, hj⟩⟩

/-- The release duty of a committee of `n`. -/
def ReleaseDuty (n : Nat) (corrupt : Nat → Bool) (shown : Nat → Nat → Prop) (holds : Nat → Nat → Nat → Bool) (S : Shares) : Prop :=
  ∀ i v ρ j, i < n → corrupt i = false → shown i v → holds v ρ j = true → S ρ j i = true

section Counted

variable {n q t f : Nat} {corrupt : Nat → Bool} {V : Votes} {holds : Nat → Nat → Nat → Bool} {S : Shares} {ρ j : Nat}

/-- **Every honest member's share is enough**, for a threshold up to `n - f`. -/
theorem honest_shares_open (hC : cnt n corrupt ≤ f) (ht : t + f ≤ n)
    (all : ∀ i, i < n → corrupt i = false → S ρ j i = true) : Opens n t S ρ j :=
  opensBy_one.mp <| honest_shares_open_by (cnt_eq_weight n corrupt ▸ hC) (by rw [weight_all_ones]; exact ht)
    fun i hi => all i (List.mem_range.mp hi)

/-- **A batch opens once every honest member was shown its lock**, whoever signed it. -/
theorem shown_lock_opens {shown : Nat → Nat → Prop} (hC : cnt n corrupt ≤ f) (ht : t + f ≤ n)
    (duty : ReleaseDuty n corrupt shown holds S) {v : Nat} (every : ∀ i, i < n → corrupt i = false → shown i v)
    (hj : holds v ρ j = true) : Opens n t S ρ j :=
  honest_shares_open hC ht fun i hi hc => duty i v ρ j hi hc (every i hi hc) hj

/-- **A ticket opens exactly when a batch that holds it is locked**, for every `f < t ≤ n - f`. -/
theorem sealed_opens_iff_locked {shown : Nat → Nat → Prop} (hS : ReleaseRule n q corrupt V holds S)
    (duty : ReleaseDuty n corrupt shown holds S)
    (learns : ∀ r v, Locked n q V r v → ∀ i, i < n → corrupt i = false → shown i v)
    (hC : cnt n corrupt ≤ f) (lo : f < t) (hi : t + f ≤ n) :
    Opens n t S ρ j ↔ ∃ r v, Locked n q V r v ∧ holds v ρ j = true :=
  ⟨opened_was_locked hS hC lo, fun ⟨r, _, hv, hj⟩ => shown_lock_opens hC hi duty (learns r _ hv) hj⟩

/-- `opened_was_locked` at the threshold `n - f`. -/
theorem opened_was_locked_at_quorum (hS : ReleaseRule n q corrupt V holds S) (hC : cnt n corrupt ≤ f) (h : 2 * f < n)
    (ho : Opens n (n - f) S ρ j) : ∃ r v, Locked n q V r v ∧ holds v ρ j = true :=
  opened_was_locked hS hC (by omega) ho

/-- `excluded_order_stays_sealed` at the threshold and quorum `n - f`: it stays `n - 2f` shares short. -/
theorem excluded_order_stays_sealed_at_quorum (hV : Follows n (n - f) corrupt V)
    (hS : ReleaseRule n (n - f) corrupt V holds S) (hC : cnt n corrupt ≤ f) (h : 3 * f < n) {r v : Nat}
    (hv : Locked n (n - f) V r v) (hj : holds v ρ j = false) : cnt n (S ρ j) ≤ f ∧ ¬ Opens n (n - f) S ρ j :=
  excluded_order_stays_sealed hV hS hC (by omega) (by omega) (by omega) hv hj

/-! ### What reading early takes -/

/-- **To read what no locked batch holds takes `t` members that break the release rule.** `C` is whoever breaks it, however
many they are. -/
theorem early_read_takes {C : Nat → Bool} (hS : ReleaseRule n q C V holds S) (ho : Opens n t S ρ j)
    (un : ∀ r v, Locked n q V r v → holds v ρ j = false) : t ≤ cnt n C := by
  rw [cnt_eq_weight]
  exact early_read_takes_by (releaseRuleOf_locked.mpr hS) (opensBy_one.mpr ho) fun v ⟨r, hv⟩ => un r v hv

/-- At the threshold `n - f` that is a quorum's size: `2f + 1` of `3f + 1`. -/
theorem early_read_takes_a_quorum {C : Nat → Bool} (hS : ReleaseRule n q C V holds S) (ho : Opens n (n - f) S ρ j)
    (un : ∀ r v, Locked n q V r v → holds v ρ j = false) (hn : n = 3 * f + 1) : 2 * f + 1 ≤ cnt n C := by
  have := early_read_takes hS ho un
  omega

/-- A lock of a batch that none but `C` precommitted takes `q` members in `C`. -/
theorem lock_without_honest_takes {C : Nat → Bool} {r v : Nat} (none : ∀ i, C i = false → V.precommit r i v = false)
    (hv : Locked n q V r v) : q ≤ cnt n C := by
  refine Nat.le_trans hv (cnt_mono n _ _ fun i _ hp => ?_)
  cases hc : C i with
  | true => rfl
  | false => exact absurd (hp.symm.trans (none i hc)) (by decide)

/-- **And `t` are enough**, with no vote cast: the bound of `early_read_takes` is met by every set of `t` members. -/
theorem early_read_is_enough {C : Nat → Bool} (hq : 0 < q) (h : t ≤ cnt n C) :
    let V : Votes := ⟨fun _ _ _ => false, fun _ _ _ => false⟩
    let S : Shares := fun _ _ i => C i
    ReleaseRule n q C V holds S ∧ Opens n t S ρ j ∧ ∀ r v, ¬ Locked n q V r v := by
  refine ⟨fun i _ _ hc hs => absurd (hs.symm.trans hc) (by decide), h, fun r v hl => ?_⟩
  obtain ⟨_, _, hi⟩ := exists_of_cnt_pos n (fun _ => false) (Nat.lt_of_lt_of_le hq hl)
  cases hi

/-! ### What stopping takes -/

/-- When more than `n - t` members never give, nothing opens. -/
theorem silence_stops_opening {D : Nat → Bool} (h : n < t + cnt n D) (no : ∀ i, i < n → D i = true → S ρ j i = false) :
    ¬ Opens n t S ρ j := fun ho =>
  silence_stops_opening_by (by rw [weight_all_ones, ← cnt_eq_weight]; exact h) (fun i hi => no i (List.mem_range.mp hi))
    (opensBy_one.mpr ho)

/-- When more than `n - q` members do not precommit, nothing locks. -/
theorem silence_stops_lock {D : Nat → Bool} {r v : Nat} (h : n < q + cnt n D)
    (no : ∀ i, i < n → D i = true → V.precommit r i v = false) : ¬ Locked n q V r v :=
  silence_stops_opening (S := fun _ _ i => V.precommit r i v) (ρ := 0) (j := 0) h no

/-- **At `t = q = n - f`, `f + 1` silent members stop a lock, and `f + 1` stop an opening**, whatever the others do. -/
theorem quorum_silence_stops_both {D : Nat → Bool} {r v : Nat} (h : f + 1 ≤ cnt n D) :
    ((∀ i, i < n → D i = true → V.precommit r i v = false) → ¬ Locked n (n - f) V r v) ∧
      ((∀ i, i < n → D i = true → S ρ j i = false) → ¬ Opens n (n - f) S ρ j) :=
  ⟨silence_stops_lock (by omega), silence_stops_opening (by omega)⟩

/-- **No `f` members stop either**, when the others precommit and give. So `f + 1` is the least number for both. -/
theorem fault_silence_stops_neither {D : Nat → Bool} {r v : Nat} (h : cnt n D ≤ f) (hn : f ≤ n) :
    ((∀ i, i < n → D i = false → V.precommit r i v = true) → Locked n (n - f) V r v) ∧
      ((∀ i, i < n → D i = false → S ρ j i = true) → Opens n (n - f) S ρ j) :=
  ⟨honest_shares_open (S := fun _ _ i => V.precommit r i v) (ρ := 0) (j := 0) h (by omega),
    honest_shares_open h (by omega)⟩

end Counted

/-! ## 3. Shares by stake -/

section Stake

open PanZk.Zkvm.Samasika

/-- **By stake.** The lock is more than two thirds of the stake; the shares are `Z` seats dealt by stake, rounded down.
While at most a third of the stake is off the rules, a ticket opens exactly when it is locked, for every threshold
above a third of `Z` that the seats dealt leave room for when a third of `Z` is silent. -/
theorem by_stake_opens_iff_locked {T : Table Nat} {off : Nat → Bool} {V : Finality.Votes Nat Nat} {Z k : Nat}
    {holds : Nat → Nat → Nat → Bool} {S : Shares} {ρ j : Nat} {shown : Nat → Nat → Prop} (h0 : 0 < T.total)
    (ho : T.Third off) (hS : ReleaseRuleOf off (fun v => ∃ r, Finality.Locked T V r v) holds S)
    (duty : ReleaseDutyOf T.voters off shown holds S)
    (learns : ∀ r v, Finality.Locked T V r v → ∀ i, i ∈ T.voters → off i = false → shown i v) (lo : Z / 3 < k)
    (hi : k + Z / 3 ≤ weight (fun i => seats Z T.total (T.stake i)) T.voters (fun _ => true)) :
    OpensBy (fun i => seats Z T.total (T.stake i)) T.voters k S ρ j ↔
      ∃ v, (∃ r, Finality.Locked T V r v) ∧ holds v ρ j = true := by
  have third := third_of_stake_third_of_seats (S := Z) h0 T.stake T.voters off ho
  exact sealed_opens_iff_locked_by hS duty (fun v ⟨r, hv⟩ => learns r v hv) (F := Z / 3) (by omega) lo hi

/-- Stakes 34, 33, 17 and 16 of 100. -/
def fourStakes : Table Nat := ⟨[0, 1, 2, 3], fun i => [34, 33, 17, 16].getD i 0, 100, by decide, by decide⟩

/-- Their shares of ten seats: 3, 3, 1, 1. -/
def fourSeats : Nat → Nat := fun i => seats 10 fourStakes.total (fourStakes.stake i)

/-- Thresholds 4 and 5 are in the range of `by_stake_opens_iff_locked`, and no other. -/
theorem four_stakes_thresholds : [0, 1, 2, 3].map fourSeats = [3, 3, 1, 1] ∧
    ∀ k, (10 / 3 < k ∧ k + 10 / 3 ≤ weight fourSeats fourStakes.voters (fun _ => true)) ↔ k = 4 ∨ k = 5 := by
  have e : weight fourSeats fourStakes.voters (fun _ => true) = 8 := by decide
  exact ⟨by decide, fun k => by rw [e]; omega⟩

/-- **With the signers' shares alone these stakes have no threshold.** Member 1 has less than a third of the stake and
opens alone for `k ≤ 3`; for `k > 3`, members 0 and 1 lock a batch, member 1 gives nothing, and it stays shut. -/
#tooth tooth_no_threshold_for_signers_by_stake :
    fourStakes.Third (fun i => i == 1) ∧ fourStakes.Quorum (fun i => decide (i < 2)) ∧
      ∀ k, k ≤ weight fourSeats fourStakes.voters (fun i => i == 1) ∨
        weight fourSeats fourStakes.voters (fun i => decide (i < 2) && !(i == 1)) < k := by
  have a : weight fourSeats fourStakes.voters (fun i => i == 1) = 3 := by decide
  have b : weight fourSeats fourStakes.voters (fun i => decide (i < 2) && !(i == 1)) = 3 := by decide
  exact ⟨by decide, by decide, fun k => by rw [a, b]; omega⟩

/-- Weights 3, 3, 1, 1, at most 3 corrupt, threshold 5: the others' shares open when member 1 is silent, and member 1's do not. -/
theorem weights_3311_open : OpensBy (fun i => [3, 3, 1, 1].getD i 0) [0, 1, 2, 3] 5 (fun _ _ i => !(i == 1)) 0 0 ∧
    ¬ OpensBy (fun i => [3, 3, 1, 1].getD i 0) [0, 1, 2, 3] 5 (fun _ _ i => i == 1) 0 0 :=
  ⟨honest_shares_open_by (corrupt := fun i => i == 1) (F := 3) (by decide) (by decide) fun i _ hc => by simp [hc], by decide⟩

/-- **Shares dealt in any way.** The lock is more than two thirds of the stake, and `w i` are the shares of member `i`.
Where no third of the stake has `k` shares, and all but any third of it have, a ticket opens exactly when it is locked. -/
theorem dealt_opens_iff_locked {T : Table Nat} {off : Nat → Bool} {V : Finality.Votes Nat Nat} {w : Nat → Nat} {k : Nat}
    {holds : Nat → Nat → Nat → Bool} {S : Shares} {ρ j : Nat} {shown : Nat → Nat → Prop}
    (dealt : ∀ D, T.Third D → weight w T.voters D < k ∧ k + weight w T.voters D ≤ weight w T.voters (fun _ => true))
    (ho : T.Third off) (hS : ReleaseRuleOf off (fun v => ∃ r, Finality.Locked T V r v) holds S)
    (duty : ReleaseDutyOf T.voters off shown holds S)
    (learns : ∀ r v, Finality.Locked T V r v → ∀ i, i ∈ T.voters → off i = false → shown i v) :
    OpensBy w T.voters k S ρ j ↔ ∃ v, (∃ r, Finality.Locked T V r v) ∧ holds v ρ j = true :=
  sealed_opens_iff_locked_by hS duty (fun v ⟨r, hv⟩ => learns r v hv) (F := weight w T.voters off) (Nat.le_refl _)
    (dealt off ho).1 (dealt off ho).2

/-- Stakes 30, 25, 20, 15 and 10 of 100: those of the public network. -/
def publicStakes : Table Nat := ⟨[0, 1, 2, 3, 4], fun i => [30, 25, 20, 15, 10].getD i 0, 100, by decide, by decide⟩

/-- **One share each, and three open**: a third of these stakes is two members at the most, and the others are three. -/
theorem public_stakes_three_open (D : Nat → Bool) (h : publicStakes.Third D) :
    weight (fun _ => 1) publicStakes.voters D < 3 ∧
      3 + weight (fun _ => 1) publicStakes.voters D ≤ weight (fun _ => 1) publicStakes.voters (fun _ => true) := by
  simp only [Table.Third, Table.signed, publicStakes, weight_cons, weight_nil] at h ⊢
  revert h
  generalize D 0 = a, D 1 = b, D 2 = c, D 3 = d, D 4 = e
  revert a b c d e
  decide

/-- **On the public network a ticket opens exactly when it is locked**, with one share a member and three to open. -/
theorem one_share_each_opens_iff_locked {off : Nat → Bool} {V : Finality.Votes Nat Nat}
    {holds : Nat → Nat → Nat → Bool} {S : Shares} {ρ j : Nat} {shown : Nat → Nat → Prop} (ho : publicStakes.Third off)
    (hS : ReleaseRuleOf off (fun v => ∃ r, Finality.Locked publicStakes V r v) holds S)
    (duty : ReleaseDutyOf publicStakes.voters off shown holds S)
    (learns : ∀ r v, Finality.Locked publicStakes V r v → ∀ i, i ∈ publicStakes.voters → off i = false → shown i v) :
    OpensBy (fun _ => 1) publicStakes.voters 3 S ρ j ↔ ∃ v, (∃ r, Finality.Locked publicStakes V r v) ∧ holds v ρ j = true :=
  dealt_opens_iff_locked public_stakes_three_open ho hS duty learns

/-- **With four to open it stops.** Members 3 and 4 have a quarter of the stake. Without them the others lock a batch,
and are three. -/
#tooth tooth_four_of_the_public_stakes_stop_it :
    publicStakes.Third (fun i => decide (3 ≤ i)) ∧ publicStakes.Quorum (fun i => decide (i < 3)) ∧
      ¬ OpensBy (fun _ => 1) publicStakes.voters 4 (fun _ _ i => decide (i < 3)) 0 0 := by
  exact ⟨by decide, by decide, by decide⟩

/-- **A ticket has one owner by stake.** `L j o i`: member `i` signed that ticket `j` is owner `o`'s. A member on the
rules signs one owner a ticket, at most a third of the stake is off them, and more than two thirds signed for each. -/
theorem one_owner_by_stake {T : Table Nat} {off : Nat → Bool} {L : Nat → Nat → Nat → Bool} {j o o' : Nat}
    (once : ∀ i, i ∈ T.voters → off i = false → ∀ j o o', L j o i = true → L j o' i = true → o = o')
    (ho : T.Third off) (h : T.Quorum (L j o)) (h' : T.Quorum (L j o')) : o = o' := by
  refine Classical.byContradiction fun ne => ?_
  have both := weight_and_or T.stake T.voters (L j o) (L j o')
  have all := weight_le_all T.stake T.voters (fun i => L j o i || L j o' i)
  have part := weight_mono T.stake (l := T.voters) (a := fun i => L j o i && L j o' i) (b := off) fun i hi s => by
    simp only [Bool.and_eq_true] at s
    cases c : off i with
    | true => rfl
    | false => exact absurd (once i hi c j o o' s.1 s.2) ne
  have total := T.total_ge
  unfold Table.Quorum Table.signed at h h'
  unfold Table.Third Table.signed at ho
  omega

/-- **Three members, who open, are not enough for a lease.** Members 3 and 4 have a quarter of the stake and sign for two
owners, and members 0 and 1 for one each: either owner has three signatures. -/
#tooth tooth_three_of_the_public_stakes_lease_twice :
    publicStakes.Third (fun i => decide (3 ≤ i)) ∧
      3 ≤ weight (fun _ => 1) publicStakes.voters (fun i => decide (3 ≤ i) || i == 0) ∧
      3 ≤ weight (fun _ => 1) publicStakes.voters (fun i => decide (3 ≤ i) || i == 1) := by
  exact ⟨by decide, by decide, by decide⟩

end Stake

/-! ## 4. Sums -/

/-- One number of the chain: its committee, votes and shares, and the orders that each batch proposed for it has for each
venue (`orders v m`). -/
structure Number where
  n : Nat
  q : Nat
  f : Nat
  t : Nat
  corrupt : Nat → Bool
  votes : Votes
  shares : Shares
  orders : Nat → Nat → List Nat

/-- What a batch holds that can open: its own sum, at each venue it has orders for. -/
def sumOf (orders : Nat → Nat → List Nat) : Nat → Nat → Nat → Bool := fun v m b => decide (b = v) && !(orders v m).isEmpty

/-- Batch `v` is locked at this number. -/
abbrev Number.Lock (N : Number) (v : Nat) : Prop := ∃ r, Locked N.n N.q N.votes r v

/-- The sum of batch `v`'s orders for venue `m` opens. Its shares are of that batch's sum and no other's. -/
abbrev Number.SumOpens (N : Number) (v m : Nat) : Prop := Opens N.n N.t N.shares m v

/-- The rules of one number: the lock's, and the release rule with the sums as what is opened. -/
structure Number.Ruled (N : Number) : Prop where
  follows : Follows N.n N.q N.corrupt N.votes
  few : cnt N.n N.corrupt ≤ N.f
  quorum : N.n + N.f + 1 ≤ 2 * N.q
  low : N.f < N.q
  threshold : N.f < N.t
  release : ReleaseRule N.n N.q N.corrupt N.votes (sumOf N.orders) N.shares

section Sums

variable {N : Number}

/-- A sum that opens is that of a locked batch, which has orders for the venue. -/
theorem sum_opened_was_locked (hN : N.Ruled) {v m : Nat} (ho : N.SumOpens v m) : N.Lock v ∧ N.orders v m ≠ [] := by
  obtain ⟨r, u, hu, h⟩ := opened_was_locked hN.release hN.few hN.threshold ho
  simp only [sumOf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨⟨r, hu⟩, h⟩

/-- **Two locked batches of one number have the same sets.** -/
theorem locked_batches_have_one_set (hN : N.Ruled) {v v' : Nat} (hv : N.Lock v) (hv' : N.Lock v') :
    N.orders v = N.orders v' := by
  obtain ⟨_, a⟩ := hv
  obtain ⟨_, b⟩ := hv'
  rw [one_lock_per_seq hN.follows hN.few hN.quorum hN.low a b]

/-- A locked batch has the prevote of a member that is not corrupt. -/
theorem locked_was_prevoted (hN : N.Ruled) {v : Nat} (hv : N.Lock v) :
    ∃ i r, N.corrupt i = false ∧ N.votes.prevote r i v = true := by
  obtain ⟨r, hv⟩ := hv
  have p := lock_has_polka hN.follows hN.few hN.low hv
  have h := cnt_split N.n (fun i => N.votes.prevote r i v) N.corrupt
  have := hN.few
  have := hN.low
  obtain ⟨i, _, hi⟩ := exists_of_cnt_pos N.n (fun i => N.votes.prevote r i v && !N.corrupt i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact ⟨i, r, hi.2, hi.1⟩

/-- **What a member checks before it prevotes a batch**, at every number `s` of the chain. `spent s x`: order `x` is spent in
the state that number `s` stands on. -/
structure VoteChecks (chain : Nat → Number) (spent : Nat → Nat → Prop) : Prop where
  unspent : ∀ s i r v m x, (chain s).corrupt i = false → (chain s).votes.prevote r i v = true → x ∈ (chain s).orders v m → ¬ spent s x
  one_venue : ∀ s i r v m m' x, (chain s).corrupt i = false → (chain s).votes.prevote r i v = true →
    x ∈ (chain s).orders v m → x ∈ (chain s).orders v m' → m = m'
  once : ∀ s i r v m, (chain s).corrupt i = false → (chain s).votes.prevote r i v = true → ((chain s).orders v m).Nodup

/-- **Running a locked batch spends every order of its sets**, filled or not, and what is spent stays so. -/
def Consumes (chain : Nat → Number) (spent : Nat → Nat → Prop) : Prop :=
  ∀ s s' v m x, (chain s).Lock v → x ∈ (chain s).orders v m → s < s' → spent s' x

/-- An order of a locked batch is in no locked batch of a later number. -/
theorem locked_order_is_in_no_later_batch {chain : Nat → Number} {spent : Nat → Nat → Prop} (hN : ∀ s, (chain s).Ruled)
    (votes : VoteChecks chain spent) (run : Consumes chain spent) {s s' v v' m m' x : Nat} (lt : s < s')
    (hv : (chain s).Lock v) (hv' : (chain s').Lock v') (hx : x ∈ (chain s).orders v m) : x ∉ (chain s').orders v' m' := by
  intro hx'
  obtain ⟨i, r, hc, hp⟩ := locked_was_prevoted (hN s') hv'
  exact votes.unspent s' i r v' m' x hc hp hx' (run s s' v m x hv hx lt)

/-- **An order is in at most one opened sum**, of all numbers, batches and venues, and once in that one. So no two opened
sums differ by an order that both could have had. -/
theorem order_in_one_opened_sum {chain : Nat → Number} {spent : Nat → Nat → Prop} (hN : ∀ s, (chain s).Ruled)
    (votes : VoteChecks chain spent) (run : Consumes chain spent) {s s' v v' m m' x : Nat}
    (ho : (chain s).SumOpens v m) (ho' : (chain s').SumOpens v' m') (hx : x ∈ (chain s).orders v m)
    (hx' : x ∈ (chain s').orders v' m') : (s = s' ∧ v = v' ∧ m = m') ∧ ((chain s).orders v m).Nodup := by
  have hv := (sum_opened_was_locked (hN s) ho).1
  have hv' := (sum_opened_was_locked (hN s') ho').1
  obtain ⟨i, r, hc, hp⟩ := locked_was_prevoted (hN s) hv
  refine ⟨?_, votes.once s i r v m hc hp⟩
  rcases Nat.lt_trichotomy s s' with lt | rfl | lt
  · exact absurd hx' (locked_order_is_in_no_later_batch hN votes run lt hv hv' hx)
  · obtain ⟨_, a⟩ := hv
    obtain ⟨_, b⟩ := hv'
    obtain rfl := one_lock_per_seq (hN s).follows (hN s).few (hN s).quorum (hN s).low a b
    exact ⟨rfl, rfl, votes.one_venue s i r v m m' x hc hp hx hx'⟩
  · exact absurd hx (locked_order_is_in_no_later_batch hN votes run lt hv' hv hx')

/-- **What a member checks of the notes** before it prevotes a batch, where `note x` is the note that order `x` spends. An
order that is offered again is another order of the same note, so this is more than `VoteChecks.unspent`, and it needs
nothing of what running a batch does (`Consumes`): a sum that pays nobody leaves its notes unspent and in the open. -/
structure NoteChecks (chain : Nat → Number) (note : Nat → Nat) : Prop where
  fresh : ∀ s s' i r v v' m m' x x', (chain s).corrupt i = false → (chain s).votes.prevote r i v = true →
    x ∈ (chain s).orders v m → s' < s → (chain s').Lock v' → x' ∈ (chain s').orders v' m' → note x ≠ note x'
  distinct : ∀ s i r v m m' x x', (chain s).corrupt i = false → (chain s).votes.prevote r i v = true →
    x ∈ (chain s).orders v m → x' ∈ (chain s).orders v m' → note x = note x' → x = x' ∧ m = m'
  once : ∀ s i r v m, (chain s).corrupt i = false → (chain s).votes.prevote r i v = true → ((chain s).orders v m).Nodup
  two : ∀ s i r v m, (chain s).corrupt i = false → (chain s).votes.prevote r i v = true →
    (chain s).orders v m ≠ [] → 2 ≤ ((chain s).orders v m).length

/-- **A note is in at most one opened sum**, of all numbers, batches and venues, and by one order. -/
theorem note_in_one_opened_sum {chain : Nat → Number} {note : Nat → Nat} (hN : ∀ s, (chain s).Ruled)
    (votes : NoteChecks chain note) {s s' v v' m m' x x' : Nat} (ho : (chain s).SumOpens v m)
    (ho' : (chain s').SumOpens v' m') (hx : x ∈ (chain s).orders v m) (hx' : x' ∈ (chain s').orders v' m')
    (e : note x = note x') : s = s' ∧ v = v' ∧ m = m' ∧ x = x' := by
  have hv := (sum_opened_was_locked (hN s) ho).1
  have hv' := (sum_opened_was_locked (hN s') ho').1
  obtain ⟨i, r, hc, hp⟩ := locked_was_prevoted (hN s) hv
  obtain ⟨i', r', hc', hp'⟩ := locked_was_prevoted (hN s') hv'
  rcases Nat.lt_trichotomy s s' with lt | rfl | lt
  · exact absurd e.symm (votes.fresh s' s i' r' v' v m' m x' x hc' hp' hx' lt hv hx)
  · obtain ⟨_, a⟩ := hv
    obtain ⟨_, b⟩ := hv'
    obtain rfl := one_lock_per_seq (hN s).follows (hN s).few (hN s).quorum (hN s).low a b
    obtain ⟨h, h'⟩ := votes.distinct s i r v m m' x x' hc hp hx hx' e
    exact ⟨rfl, rfl, h', h⟩
  · exact absurd e (votes.fresh s s' i r v v' m m' x x' hc hp hx lt hv' hx')

/-- What the opened sum of these orders shows at price `p`, where `f a p` is what the owner of note `a` asks for there: a
sum shows every price by itself, and not one total. -/
def shows (note : Nat → Nat) (f : Nat → Nat → Nat) (orders : List Nat) (p : Nat) : Nat := (orders.map fun x => f (note x) p).sum

/-- The owners of notes `a` and `b` ask for what the other did. -/
def exchange (a b : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat := fun n => if n = a then f b else if n = b then f a else f n

private theorem exchange_sum {a b : Nat} (ne : a ≠ b) (f : Nat → Nat → Nat) (p : Nat) : ∀ l : List Nat, l.Nodup →
    (l.map fun n => exchange a b f n p).sum + (if a ∈ l then f a p else 0) + (if b ∈ l then f b p else 0) =
      (l.map fun n => f n p).sum + (if a ∈ l then f b p else 0) + (if b ∈ l then f a p else 0)
  | [], _ => by simp
  | n :: l, h => by
    obtain ⟨out, h⟩ := List.nodup_cons.mp h
    have ih := exchange_sum ne f p l h
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases ha : n = a
    · subst ha
      have hb : ¬ b = n := fun e => ne e.symm
      simp only [exchange, ite_true, true_or, out, ite_false, hb, false_or] at ih ⊢
      omega
    · by_cases hb : n = b
      · subst hb
        have ha' : ¬ a = n := fun e => ha e.symm
        simp only [exchange, ha, ite_true, true_or, out, ite_false, ha', false_or] at ih ⊢
        omega
      · have ha' : ¬ a = n := fun e => ha e.symm
        have hb' : ¬ b = n := fun e => hb e.symm
        have hn : exchange a b f n p = f n p := by simp [exchange, ha, hb]
        simp only [hn, ha', hb', false_or]
        omega

/-- **Any two orders of an opened sum could have been each other's.** If the owners of two notes of one opened sum had each
offered what the other did, every sum that is ever opened would show the same at every price. So whatever is computed from
all of them together, a difference or anything else, does not tell which of the two asked for what. -/
theorem exchanged_orders_open_alike {chain : Nat → Number} {note : Nat → Nat} (hN : ∀ s, (chain s).Ruled)
    (votes : NoteChecks chain note) {s v m x y : Nat} (ho : (chain s).SumOpens v m) (hx : x ∈ (chain s).orders v m)
    (hy : y ∈ (chain s).orders v m) (f : Nat → Nat → Nat) {s' v' m' : Nat} (ho' : (chain s').SumOpens v' m') (p : Nat) :
    shows note (exchange (note x) (note y) f) ((chain s').orders v' m') p = shows note f ((chain s').orders v' m') p := by
  by_cases e : note x = note y
  · have : exchange (note x) (note y) f = f := by
      funext n
      simp only [exchange, e]
      split
      · next h => rw [h]
      · rfl
    rw [this]
  by_cases h : ∃ z ∈ (chain s').orders v' m', note z = note x ∨ note z = note y
  · obtain ⟨z, hz, h⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ : s = s' ∧ v = v' ∧ m = m' := by
      rcases h with h | h
      · obtain ⟨a, b, c, _⟩ := note_in_one_opened_sum hN votes ho ho' hx hz h.symm
        exact ⟨a, b, c⟩
      · obtain ⟨a, b, c, _⟩ := note_in_one_opened_sum hN votes ho ho' hy hz h.symm
        exact ⟨a, b, c⟩
    obtain ⟨i, r, hc, hp⟩ := locked_was_prevoted (hN s) (sum_opened_was_locked (hN s) ho).1
    have nodup : (((chain s).orders v m).map note).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (votes.once s i r v m hc hp)
      intro a b ha hb hab e
      exact hab (votes.distinct s i r v m m a b hc hp ha hb e).1
    have key := exchange_sum e f p _ nodup
    simp only [List.map_map, List.mem_map_of_mem hx, List.mem_map_of_mem hy, ite_true] at key
    simp only [shows]
    simp only [Function.comp_def] at key
    omega
  · simp only [shows]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    have h1 : note z ≠ note x := fun a => h ⟨z, hz, .inl a⟩
    have h2 : note z ≠ note y := fun a => h ⟨z, hz, .inr a⟩
    simp [exchange, h1, h2]

/-- And there is another one: every order of an opened sum has one beside it that it could be exchanged with. -/
theorem opened_order_is_not_alone {chain : Nat → Number} {note : Nat → Nat} (hN : ∀ s, (chain s).Ruled)
    (votes : NoteChecks chain note) {s v m x : Nat} (ho : (chain s).SumOpens v m) (hx : x ∈ (chain s).orders v m) :
    ∃ y ∈ (chain s).orders v m, note y ≠ note x := by
  obtain ⟨hv, ne⟩ := sum_opened_was_locked (hN s) ho
  obtain ⟨i, r, hc, hp⟩ := locked_was_prevoted (hN s) hv
  have two := votes.two s i r v m hc hp ne
  have once := votes.once s i r v m hc hp
  have other : ∃ y ∈ (chain s).orders v m, y ≠ x := by
    match h : (chain s).orders v m with
    | [] => exact absurd h ne
    | [a] => rw [h] at two; simp at two
    | a :: b :: l =>
      rw [h] at once
      have hab : a ≠ b := by
        have := (List.nodup_cons.mp once).1
        intro e
        exact this (by simp [e])
      by_cases ha : a = x
      · exact ⟨b, by simp, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, by simp, ha⟩
  obtain ⟨y, hy, hne⟩ := other
  exact ⟨y, hy, fun e => hne (votes.distinct s i r v m m y x hc hp hy hx e).1⟩

end Sums

/-! ## 5. Runs that meet the premises -/

/-- Votes of round 0 alone: who prevotes a batch precommits it. -/
def oneRound (p : Nat → Nat → Bool) : Votes := ⟨fun r i v => decide (r = 0) && p i v, fun r i v => decide (r = 0) && p i v⟩

theorem oneRound_follows {n q : Nat} {corrupt : Nat → Bool} {p : Nat → Nat → Bool}
    (once : ∀ i v w, corrupt i = false → p i v = true → p i w = true → v = w)
    (polka : ∀ i v, corrupt i = false → p i v = true → q ≤ cnt n (fun k => p k v)) : Follows n q corrupt (oneRound p) where
  prevote_once i r v w hc a b := by
    simp only [oneRound, Bool.and_eq_true] at a b
    exact once i v w hc a.2 b.2
  precommit_polka i r v hc a := by
    simp only [oneRound, Bool.and_eq_true, decide_eq_true_eq] at a
    obtain ⟨rfl, a⟩ := a
    simpa [Polka, oneRound] using polka i v hc a
  locked i r r' v w _ lt _ b := by
    simp only [oneRound, Bool.and_eq_true, decide_eq_true_eq] at b
    omega

theorem cnt_first (n k : Nat) (h : k ≤ n) : cnt n (fun i => decide (i < k)) = k := by
  induction n with
  | zero => simp only [cnt]; omega
  | succ n ih =>
    simp only [cnt]
    by_cases e : k ≤ n
    · rw [ih e]; simp; omega
    · have : k = n + 1 := by omega
      subst this
      have a : cnt n (fun i => decide (i < n + 1)) = cnt n (fun _ => true) :=
        cnt_congr n _ _ fun i hi => by simp; omega
      rw [a, cnt_eq_weight, weight_all_ones]
      simp

/-- A number at which the last `f` members say nothing, the others lock batch 7 with the orders `o` for venue 0, and each
of them gives its share. Quorum and threshold are both `n - f`. -/
def calm (n f : Nat) (o : List Nat) : Number where
  n := n
  q := n - f
  f := f
  t := n - f
  corrupt i := !decide (i < n - f)
  votes := oneRound fun i v => decide (i < n - f) && decide (v = 7)
  shares m b i := decide (i < n - f) && (decide (b = 7) && decide (m = 0))
  orders v m := if v = 7 ∧ m = 0 then o else []

theorem calm_lock {n f : Nat} (o : List Nat) : (calm n f o).Lock 7 :=
  ⟨0, by simp [Locked, calm, oneRound, cnt_first n (n - f) (by omega)]⟩

theorem calm_opens {n f : Nat} (o : List Nat) : (calm n f o).SumOpens 7 0 := by
  simp [calm, cnt_first n (n - f) (by omega)]

theorem calm_ruled {n f : Nat} (h : 3 * f < n) {o : List Nat} (ne : o ≠ []) : (calm n f o).Ruled where
  follows := oneRound_follows (fun i v w _ a b => by simp only [Bool.and_eq_true, decide_eq_true_eq] at a b; omega)
    fun i v _ a => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a
      simp [calm, a.2, cnt_first n (n - f) (by omega)]
  few := by
    have a := weight_not (fun _ => 1) (List.range n) (fun i => decide (i < n - f))
    rw [weight_all_ones, ← cnt_eq_weight, ← cnt_eq_weight, cnt_first n (n - f) (by omega)] at a
    simp only [calm]
    omega
  quorum := by simp only [calm]; omega
  low := by simp only [calm]; omega
  threshold := by simp only [calm]; omega
  release i m b _ hs := by
    simp only [calm, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨r, hr⟩ := calm_lock (n := n) (f := f) o
    refine ⟨r, 7, hr, ?_⟩
    simp [sumOf, calm, hs.2.1, hs.2.2, ne]

/-- Each member that is not corrupt gives for the lock, once shown it. -/
theorem calm_duty {n f : Nat} (o : List Nat) :
    ReleaseDuty n (calm n f o).corrupt (fun _ v => (calm n f o).Lock v) (sumOf (calm n f o).orders) (calm n f o).shares := by
  intro i v m b _ hc _ hj
  simp only [calm, Bool.not_eq_false', decide_eq_true_eq] at hc
  simp only [sumOf, calm, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hj
  obtain ⟨rfl, hj⟩ := hj
  have e : b = 7 ∧ m = 0 := Classical.byContradiction fun no => hj (ite_eq_right no)
  simp [calm, hc, e.1, e.2]

/-- **The premises of `sealed_opens_iff_locked` hold together** for every `n > 3f`, and a batch is locked and opens. -/
theorem calm_premises {n f : Nat} (h : 3 * f < n) {o : List Nat} (ne : o ≠ []) (m b : Nat) :
    (Opens n (n - f) (calm n f o).shares m b ↔
      ∃ r v, Locked n (n - f) (calm n f o).votes r v ∧ sumOf (calm n f o).orders v m b = true) ∧
      Opens n (n - f) (calm n f o).shares 0 7 :=
  have R := calm_ruled h ne
  ⟨sealed_opens_iff_locked R.release (calm_duty o) (fun r _ hv _ _ _ => ⟨r, hv⟩) (f := f) R.few (by omega) (by omega), calm_opens o⟩

/-- A chain of such numbers with two new orders each, and what is spent before each. -/
def calmChain (n f : Nat) : Nat → Number := fun s => calm n f [2 * s, 2 * s + 1]
def calmSpent : Nat → Nat → Prop := fun s x => x < 2 * s

theorem calmChain_checked (n f : Nat) : VoteChecks (calmChain n f) calmSpent ∧ Consumes (calmChain n f) calmSpent := by
  have mem : ∀ s v m x, x ∈ (calmChain n f s).orders v m → m = 0 ∧ (x = 2 * s ∨ x = 2 * s + 1) := by
    intro s v m x hx
    simp only [calmChain, calm] at hx
    split at hx
    · rename_i c; exact ⟨c.2, by simpa using hx⟩
    · cases hx
  refine ⟨⟨fun s i r v m x _ _ hx => ?_, fun s i r v m m' x _ _ a b => ?_, fun s i r v m _ _ => ?_⟩, fun s s' v m x _ hx lt => ?_⟩
  · have := (mem s v m x hx).2; unfold calmSpent; omega
  · rw [(mem s v m x a).1, (mem s v m' x b).1]
  · simp only [calmChain, calm]
    split
    · simp
    · exact List.nodup_nil
  · have := (mem s v m x hx).2; unfold calmSpent; omega

/-- The checks of the notes hold of it too, where each order has a note of its own. -/
theorem calmChain_notes (n f : Nat) : NoteChecks (calmChain n f) id where
  fresh s s' i r v v' m m' x x' _ _ hx lt _ hx' := by
    simp only [calmChain, calm] at hx hx'
    simp only [id]
    split at hx <;> split at hx' <;> simp at hx hx'
    omega
  distinct s i r v m m' x x' _ _ hx hx' e := by
    simp only [calmChain, calm] at hx hx'
    simp only [id] at e
    split at hx <;> split at hx' <;> simp_all
  once s i r v m _ _ := by
    simp only [calmChain, calm]
    split <;> simp
  two s i r v m _ _ ne := by
    simp only [calmChain, calm] at ne ⊢
    split at ne <;> simp_all

/-- **The premises of `order_in_one_opened_sum` hold together**, and at every number a sum opens. -/
theorem calmChain_premises {n f : Nat} (h : 3 * f < n) : (∀ s, (calmChain n f s).Ruled) ∧
    VoteChecks (calmChain n f) calmSpent ∧ Consumes (calmChain n f) calmSpent ∧ ∀ s, (calmChain n f s).SumOpens 7 0 :=
  ⟨fun _ => calm_ruled h (by simp), (calmChain_checked n f).1, (calmChain_checked n f).2, fun _ => calm_opens _⟩

/-- Four members, one corrupt, threshold 3. -/
theorem premises_4_1_3 : (calmChain 4 1 0).t = 3 ∧ (∀ s, (calmChain 4 1 s).Ruled) ∧ VoteChecks (calmChain 4 1) calmSpent ∧
    Consumes (calmChain 4 1) calmSpent ∧ ∀ s, (calmChain 4 1 s).SumOpens 7 0 := ⟨rfl, calmChain_premises (by decide)⟩

/-- Seven members, two corrupt, threshold 5. -/
theorem premises_7_2_5 : (calmChain 7 2 0).t = 5 ∧ (∀ s, (calmChain 7 2 s).Ruled) ∧ VoteChecks (calmChain 7 2) calmSpent ∧
    Consumes (calmChain 7 2) calmSpent ∧ ∀ s, (calmChain 7 2 s).SumOpens 7 0 := ⟨rfl, calmChain_premises (by decide)⟩

/-! ## 6. Teeth -/

/-- **The signers alone do not open at `t = n - f`.** Of four members, 0, 1 and the corrupt 3 lock batch 7. Everyone on the
rules that signed gives its share of ticket 5, member 3 does not: two shares of three. With member 2's, which did not
sign, it opens. -/
#tooth tooth_signers_alone_do_not_open :
    let V := oneRound fun i v => (i == 0 || i == 1 || i == 3) && v == 7
    let S : Shares := fun ρ j i => decide (ρ = 0 ∧ j = 5 ∧ i < 2)
    let S' : Shares := fun ρ j i => decide (ρ = 0 ∧ j = 5 ∧ i < 3)
    Follows 4 3 toyCorrupt V ∧ ReleaseRule 4 3 toyCorrupt V toyHolds S ∧ cnt 4 toyCorrupt ≤ 1 ∧ Locked 4 3 V 0 7 ∧
      (∀ i, toyCorrupt i = false → V.precommit 0 i 7 = true → S 0 5 i = true) ∧ ¬ Opens 4 3 S 0 5 ∧ Opens 4 3 S' 0 5 := by
  refine ⟨oneRound_follows (fun i v w _ a b => ?_) (fun i v _ a => ?_), fun i ρ j _ hs => ⟨0, 7, by decide, ?_⟩, by decide,
    by decide, fun i hc hp => ?_, by decide, by decide⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at a b; exact a.2.trans b.2.symm
  · simp only [Bool.and_eq_true, beq_iff_eq] at a; rw [a.2]; decide
  · simp only [decide_eq_true_eq] at hs; simp [toyHolds, hs.1, hs.2.1]
  · simp only [oneRound, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨_, (rfl | rfl) | rfl, _⟩
    · decide
    · decide
    · exact absurd hc (by decide)

/-- **One fault more than `f`, and two batches of one number are locked and opened**, with everyone else on both rules and
the threshold at `n - f`. Of four members, 2 and 3 vote for both batches; 0 votes for batch 7 and 1 for batch 8. So a
reader with `f + 1` members that sign two votes needs no quorum of its own. -/
#tooth tooth_two_faults_lock_and_open_two_batches :
    let corrupt : Nat → Bool := fun i => decide (2 ≤ i)
    let V := oneRound fun i v => v == 7 && i != 1 || v == 8 && i != 0
    let holds : Nat → Nat → Nat → Bool := fun v ρ j => decide (ρ = 0 ∧ (v = 7 ∧ j = 5 ∨ v = 8 ∧ j = 6))
    let S : Shares := fun ρ j _ => decide (ρ = 0 ∧ (j = 5 ∨ j = 6))
    Follows 4 3 corrupt V ∧ ReleaseRule 4 3 corrupt V holds S ∧ cnt 4 corrupt = 2 ∧ Locked 4 3 V 0 7 ∧ Locked 4 3 V 0 8 ∧
      Opens 4 3 S 0 5 ∧ Opens 4 3 S 0 6 := by
  refine ⟨oneRound_follows (fun i v w hc a b => ?_) (fun i v _ a => ?_), fun i ρ j _ hs => ?_, by decide, by decide, by decide,
    by decide, by decide⟩
  · simp only [decide_eq_false_iff_not] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at a b
    omega
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at a
    rcases a with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · simp only [decide_eq_true_eq] at hs
    rcases hs with ⟨rfl, rfl | rfl⟩
    · exact ⟨0, 7, by decide, by decide⟩
    · exact ⟨0, 8, by decide, by decide⟩

/-- **Orders that a sum does not spend are read by a difference.** Two numbers on every rule of the lock and the release
open the sums of orders 1, 2, 3 and of 2, 3: order 1 is the first less the second. -/
#tooth tooth_an_unspent_order_is_read_by_difference :
    (calm 4 1 [1, 2, 3]).Ruled ∧ (calm 4 1 [2, 3]).Ruled ∧ (calm 4 1 [1, 2, 3]).SumOpens 7 0 ∧ (calm 4 1 [2, 3]).SumOpens 7 0 ∧
      ∀ amount : Nat → Nat, (((calm 4 1 [1, 2, 3]).orders 7 0).map amount).sum - (((calm 4 1 [2, 3]).orders 7 0).map amount).sum = amount 1 := by
  refine ⟨calm_ruled (by decide) (by decide), calm_ruled (by decide) (by decide), calm_opens _, calm_opens _, fun amount => ?_⟩
  simp [calm]

/-- **That a sum has two new orders beside those of an earlier one is not enough.** Order 1 is in a sum with 2, and offered
again in one with 3 and 4, which are both new; each asks at a price of its own. Exchanged with any of the others order 1
would show in one of the two sums, so everybody reads it: it is what the two have in common. -/
#tooth tooth_two_new_orders_do_not_hide_an_old_one :
    let own : Nat → Nat → Nat := fun n p => if p = n then 1 else 0
    ∀ y ∈ [2, 3, 4], ∃ l ∈ [[1, 2], [1, 3, 4]], ∃ p ∈ [1, 2, 3, 4], shows id (exchange 1 y own) l p ≠ shows id own l p := by
  decide

#assert_std_axioms weight_not honest_shares_open_by early_read_takes_by opened_was_locked_by sealed_opens_iff_locked_by
  reached_iff_silent_by silence_stops_opening_by cnt_eq_weight weight_all_ones opensBy_one releaseRuleOf_locked
  honest_shares_open shown_lock_opens sealed_opens_iff_locked opened_was_locked_at_quorum excluded_order_stays_sealed_at_quorum
  early_read_takes early_read_takes_a_quorum lock_without_honest_takes early_read_is_enough silence_stops_opening
  silence_stops_lock quorum_silence_stops_both fault_silence_stops_neither by_stake_opens_iff_locked four_stakes_thresholds
  tooth_no_threshold_for_signers_by_stake weights_3311_open dealt_opens_iff_locked one_share_each_opens_iff_locked
  public_stakes_three_open tooth_four_of_the_public_stakes_stop_it one_owner_by_stake tooth_three_of_the_public_stakes_lease_twice sum_opened_was_locked locked_batches_have_one_set
  locked_was_prevoted locked_order_is_in_no_later_batch order_in_one_opened_sum oneRound_follows cnt_first calm_lock
  calm_opens calm_ruled calm_duty calm_premises calmChain_checked calmChain_premises premises_4_1_3 premises_7_2_5
  tooth_signers_alone_do_not_open tooth_two_faults_lock_and_open_two_batches tooth_an_unspent_order_is_read_by_difference
  note_in_one_opened_sum exchanged_orders_open_alike opened_order_is_not_alone calmChain_notes
  tooth_two_new_orders_do_not_hide_an_old_one

end PanZk.Zkvm.LockOpens
