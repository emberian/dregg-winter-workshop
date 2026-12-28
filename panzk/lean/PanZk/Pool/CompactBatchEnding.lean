-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Retry after a single honest proposer logs a compact batch

Single-round model. There is no proposer replacement or round change.
The receipt theorem is conditional on delivery after recovery. It does not prove
distributed liveness against a Byzantine proposer. The member model checks the
inline lock against its durable release and persists its vote across restarts.
One index per unit of active stake. The row verifier, the lock and ballot verifiers, and
the clearing function are parameters. An honest proposer has a durable write-once log.
Time can pass without a row. A timeout proposes an unopened close only below threshold.
After any finite trace (including crashes), progress requires a timeout or sufficient
rows, followed by delivery of a quorum of replies to the logged proposal. No progress
is claimed through permanent voter loss or an equivocating proposer.

The outcome is unique along a run and across all continuations of a durable proposal.
Different delivery schedules *before* persistence can choose different outcomes.
-/
namespace PanZk.Pool.CompactBatchEnding

set_option autoImplicit false

structure Lock where
  seq : Nat
  cert : Nat
  publicPart : Nat
  deriving DecidableEq, Repr

structure Order where
  index : Nat
  nullifiers : List Nat
  deposit : Nat
  deriving DecidableEq, Repr

inductive Disposition where
  | valid (index terms : Nat)
  | malformed (index charge : Nat)
  deriving DecidableEq, Repr

structure Batch where
  lock : Lock
  orders : List Order
  seats : List Nat
  faults : Nat
  distinct : seats.Nodup
  bound : 3 * faults < seats.length
  spoilerFee : Nat
  verify : Nat → Nat → Bool
  decode : List (Nat × Nat) → Order → Option Nat
  clear : List (Nat × Nat) → List (Nat × Nat)

def Batch.threshold (b : Batch) := b.seats.length - b.faults

-- Count by traversing the distinct roster, never by the sender's ballot list.
private theorem overlap_bound (roster : List Nat) (a b bad : Nat → Bool)
    (h : ∀ i ∈ roster, a i → b i → bad i) :
    (roster.filter a).length + (roster.filter b).length ≤
      roster.length + (roster.filter bad).length := by
  induction roster with
  | nil => simp
  | cons i is ih =>
    have tail := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i (by simp)
    cases ha : a i <;> cases hb : b i <;> cases hc : bad i <;>
      simp [ha, hb, hc] at hi ⊢ <;> omega

theorem honest_intersection (b : Batch) (a c bad : Nat → Bool)
    (qa : b.threshold ≤ (b.seats.filter a).length)
    (qc : b.threshold ≤ (b.seats.filter c).length)
    (few : (b.seats.filter bad).length ≤ b.faults) :
    ∃ i ∈ b.seats, a i = true ∧ c i = true ∧ bad i = false := by
  apply Classical.byContradiction
  intro no
  have bound := overlap_bound b.seats a c bad (by
    intro i hi ha hc
    cases he : bad i
    · exact False.elim (no ⟨i, hi, ha, hc, he⟩)
    · rfl)
  have hb := b.bound
  unfold Batch.threshold at qa qc
  omega

theorem two_receipts_agree (b : Batch) (a c bad : Nat → Bool) (x y : Nat)
    (qa : b.threshold ≤ (b.seats.filter a).length)
    (qc : b.threshold ≤ (b.seats.filter c).length)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (once : ∀ i ∈ b.seats, bad i = false → a i → c i → x = y) : x = y := by
  obtain ⟨i, hi, ha, hc, hf⟩ := honest_intersection b a c bad qa qc few
  exact once i hi hf ha hc

def classify (b : Batch) (rows : List (Nat × Nat)) (o : Order) : Disposition :=
  match b.decode rows o with
  | some terms => .valid o.index terms
  | none => .malformed o.index (min b.spoilerFee o.deposit)

def traders (ds : List Disposition) : List (Nat × Nat) :=
  ds.filterMap fun
    | .valid j t => some (j, t)
    | .malformed .. => none

inductive Outcome where
  | closed
  | settled (entries : List Disposition) (payments : List (Nat × Nat))
  deriving DecidableEq, Repr

structure Proposal where
  lock : Lock
  rows : List (Nat × Nat)
  deriving DecidableEq, Repr

def decideBatch (b : Batch) (p : Proposal) : Outcome :=
  if p.rows.length < b.threshold then .closed
  else
    let ds := b.orders.map (classify b p.rows)
    .settled ds (b.clear (traders ds))

theorem every_valid_order_clears (b : Batch) (p : Proposal) (o : Order) (t : Nat)
    (ho : o ∈ b.orders) (ht : b.decode p.rows o = some t)
    (enough : b.threshold ≤ p.rows.length)
    (pays : ∀ xs, (o.index,t) ∈ xs → ∃ z, (o.index,z) ∈ b.clear xs) :
    ∃ ds payments z, decideBatch b p = .settled ds payments ∧
      .valid o.index t ∈ ds ∧ (o.index,z) ∈ payments := by
  have hv : Disposition.valid o.index t ∈ b.orders.map (classify b p.rows) :=
    List.mem_map.mpr ⟨o, ho, by simp [classify, ht]⟩
  obtain ⟨z,hz⟩ := pays (traders (b.orders.map (classify b p.rows)))
    (List.mem_filterMap.mpr ⟨_, hv, rfl⟩)
  exact ⟨_, _, z, by simp [decideBatch, enough], hv, hz⟩

theorem malformed_is_local (b : Batch) (p : Proposal) (o : Order)
    (bad : b.decode p.rows o = none) (rest : List Disposition) :
    classify b p.rows o = .malformed o.index (min b.spoilerFee o.deposit) ∧
    traders (classify b p.rows o :: rest) = traders rest := by
  simp [classify, bad, traders]

structure State where
  rows : List (Nat × Nat) := []
  wal : Option Proposal := none
  votes : List Nat := []

inductive Event where
  | row (seat value : Nat)
  | propose (timeout : Bool)
  | restart
  | replies (inlineLock : Lock) (signed : List Nat)

-- The 'signed' argument is the output of verifying ballots against the logged value.
-- Counting over the roster prevents replayed signatures from adding weight.
def step (b : Batch) (s : State) : Event → State
  | .row i r =>
    if i ∈ b.seats ∧ b.verify i r ∧ i ∉ s.rows.map Prod.fst then
      {s with rows := (i,r) :: s.rows}
    else s
  | .propose timed =>
    if s.wal.isNone ∧ (timed ∨ b.threshold ≤ s.rows.length) then
      {s with wal := some ⟨b.lock, s.rows⟩}
    else s
  | .restart => {wal := s.wal}
  | .replies l signed =>
    if s.wal.isSome ∧ l = b.lock then
      {s with votes := b.seats.filter fun i => signed.contains i || s.votes.contains i}
    else s

def run (b : Batch) (s : State) (events : List Event) := events.foldl (step b) s

def receipt (b : Batch) (s : State) : Option Outcome :=
  if b.threshold ≤ s.votes.length then s.wal.map (decideBatch b) else none

theorem only_verified_once (b : Batch) (s : State)
    (h : ∀ i r, (i,r) ∈ s.rows → b.verify i r = true)
    (unique : (s.rows.map Prod.fst).Nodup) (e : Event) :
    (∀ i r, (i,r) ∈ (step b s e).rows → b.verify i r = true) ∧
    ((step b s e).rows.map Prod.fst).Nodup := by
  cases e with
  | row i r =>
    simp only [step]
    split
    · rename_i ok
      refine ⟨?_, List.nodup_cons.mpr ⟨ok.2.2, unique⟩⟩
      intro j x hj
      rcases List.mem_cons.mp hj with he | he
      · cases he
        exact ok.2.1
      · exact h _ _ he
    · exact ⟨h, unique⟩
  | restart => simp [step]
  | _ => simp only [step]; split <;> exact ⟨h, unique⟩

theorem wal_survives (b : Batch) (s : State) (p : Proposal) (h : s.wal = some p)
    (events : List Event) : (run b s events).wal = some p := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e with
    | restart => exact h
    | propose => simp [step, h]
    | _ => simp only [step]; split <;> exact h

theorem receipt_agrees (b : Batch) (s : State) (p : Proposal) (h : s.wal = some p)
    (events : List Event) (o : Outcome) (ho : receipt b (run b s events) = some o) :
    o = decideBatch b p := by
  unfold receipt at ho
  rw [wal_survives b s p h events] at ho
  split at ho
  · exact (Option.some.inj ho).symm
  · contradiction

theorem retry (b : Batch) (s : State) (p : Proposal) (h : s.wal = some p)
    (signed : List Nat)
    (quorum : b.threshold ≤ (b.seats.filter fun i => signed.contains i).length) :
    let s' := run b s [.restart, .replies b.lock signed]
    receipt b s' = some (decideBatch b p) := by
  simp [run, step, h, receipt]
  simpa using quorum

/-- A finite arbitrary prefix can end with a lost reply, a restart, or a bad share.
After a timeout the WAL fixes the answer. A second crash on either side is harmless.
Every successful delivery of a quorum then gives that answer, including after retries. -/
theorem honest_proposer_retry_reaches_logged_outcome
    (b : Batch) (events : List Event) (signed : List Nat)
    (quorum : b.threshold ≤ (b.seats.filter fun i => signed.contains i).length) :
    let s := step b (run b {} events) (.propose true)
    ∃ o, (∀ more, receipt b (run b s (more ++ [.restart, .replies b.lock signed])) = some o) ∧
      ∀ more o', receipt b (run b s more) = some o' → o' = o := by
  intro s
  have persisted : ∃ p, s.wal = some p := by
    cases h : (run b {} events).wal with
    | none => exact ⟨⟨b.lock, (run b {} events).rows⟩, by simp [s, step, h]⟩
    | some p => exact ⟨p, by simp [s, step, h]⟩
  obtain ⟨p,h⟩ := persisted
  refine ⟨decideBatch b p, ?_, receipt_agrees b s p h⟩
  intro more
  unfold run
  rw [List.foldl_append]
  exact retry b _ p (wal_survives b s p h more) signed quorum

-- Member recovery does not rely on any volatile release cache. A conflicting
-- proposal after a crash cannot replace a durable vote.
structure Member where
  released : Lock
  row : Nat
  vote : Option Outcome := none
  cache : Option Lock := none

def reboot (m : Member) := {m with cache := none}

def respond (b : Batch) (m : Member) (p : Proposal) : Option Member :=
  if p.lock = m.released ∧ p.lock = b.lock ∧
      (m.vote = none ∨ m.vote = some (decideBatch b p)) then
    some {m with cache := some p.lock, vote := some (decideBatch b p)}
  else none

theorem member_resumes (b : Batch) (m : Member) (p : Proposal)
    (h : m.released = b.lock) (hp : p.lock = b.lock)
    (ok : m.vote = none ∨ m.vote = some (decideBatch b p)) :
    respond b (reboot m) p = some {m with cache := some p.lock, vote := some (decideBatch b p)} := by
  simp [respond, reboot, h, hp, ok]

theorem member_never_changes_vote (b : Batch) (m m' : Member) (p : Proposal) (x : Outcome)
    (old : m.vote = some x) (h : respond b (reboot m) p = some m') : m'.vote = some x := by
  simp only [respond, reboot, old] at h
  split at h
  · rename_i ok
    cases h
    rcases ok.2.2 with h | h
    · contradiction
    · exact h.symm
  · contradiction

theorem settled_if_ready (b : Batch) (s : State) (empty : s.wal = none)
    (ready : b.threshold ≤ s.rows.length) (timed : Bool) :
    ∃ p ds payments, (step b s (.propose timed)).wal = some p ∧
      decideBatch b p = .settled ds payments := by
  let ds := b.orders.map (classify b s.rows)
  refine ⟨⟨b.lock, s.rows⟩, ds, b.clear (traders ds), by simp [step, empty, ready], ?_⟩
  exact ite_eq_right (Nat.not_lt.mpr ready)

namespace HonestProposer

-- The members that actually answer after a crash. A previous vote may be
-- replayed but cannot be changed. The quorum premise counts reachable seats.
def responses (b : Batch) (p : Proposal) (available : List Nat) (log : Nat → Member) :=
  available.filter fun i => (respond b (reboot (log i)) p).isSome

theorem every_locked_compact_batch_reaches_unique_outcome
    (b : Batch) (s : State) (p : Proposal) (logged : s.wal = some p)
    (lock : p.lock = b.lock) (available : List Nat) (log : Nat → Member)
    (live : b.threshold ≤ (b.seats.filter fun i => available.contains i).length)
    (consistent : ∀ i ∈ available, (log i).released = b.lock ∧
      ((log i).vote = none ∨ (log i).vote = some (decideBatch b p))) :
    (∀ more, receipt b (run b s (more ++ [.restart, .replies b.lock (responses b p available log)])) =
       some (decideBatch b p)) ∧
    ∀ more o, receipt b (run b s more) = some o → o = decideBatch b p := by
  have answers : responses b p available log = available := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨h, hv⟩ := consistent i hi
    rw [member_resumes b (log i) p h lock hv]
    rfl
  refine ⟨?_, receipt_agrees b s p logged⟩
  intro more
  rw [answers]
  unfold run
  rw [List.foldl_append]
  exact retry b _ p (wal_survives b s p logged more) available live

end HonestProposer

-- Keep each unspent nullifier separately. On rollback even spent ones return.
def remember (b : Batch) (old spent : List Nat) (rollback : Bool) :=
  ((b.orders.flatMap Order.nullifiers ++ old).filter fun n => rollback || !spent.contains n)

def admit (opened inputs : List Nat) :=
  if inputs.any (fun n => opened.contains n) then "IN_A_SUM" else "ok"

theorem renew_before_reorder (b : Batch) (old spent inputs : List Nat)
    (rollback : Bool) (j : Order) (hj : j ∈ b.orders)
    (n : Nat) (hn : n ∈ j.nullifiers) (again : n ∈ inputs) (live : rollback ∨ n ∉ spent) :
    admit (remember b old spent rollback) inputs = "IN_A_SUM" := by
  unfold admit
  apply ite_eq_left
  refine List.any_eq_true.mpr ⟨n, again, List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨?_, ?_⟩)⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, hj, hn⟩)
  · simpa using live

private def demo : Batch :=
  ⟨⟨7,1,2⟩, [⟨0,[2],3⟩, ⟨1,[3],4⟩], [0,1,2,3], 1, by decide, by decide, 2,
   fun i r => i == r, fun _ o => if o.index == 0 then none else some 5, id⟩

#tooth junk_still_needs_renewal :
    admit (remember demo [] [3] false) [2] = "IN_A_SUM" := by decide

#tooth rollback_restores_both :
    remember demo [] [2,3] true = [2,3] := by decide

#tooth rejected_and_duplicate_do_not_count :
    (run demo {} [.row 0 9, .row 1 1, .row 1 1, .row 2 2, .propose false]).wal = none := by decide

#tooth crash_then_late_row_does_not_change_close :
    receipt demo (run demo {} [.propose true, .restart, .row 0 0, .row 1 1, .row 2 2,
      .propose false, .replies demo.lock [1,2,3]]) = some .closed := by decide

#tooth junk_does_not_cancel_neighbor :
    receipt demo (run demo {} [.row 0 0, .row 1 1, .row 2 2, .propose true,
      .restart, .replies demo.lock [1,2,3]]) =
    some (.settled [.malformed 0 2, .valid 1 5] [(1,5)]) := by decide

#tooth replayed_ballots_do_not_make_quorum :
    receipt demo (run demo {} [.propose true, .replies demo.lock [1,1,1]]) = none := by decide

end PanZk.Pool.CompactBatchEnding

#assert_std_axioms
  PanZk.Pool.CompactBatchEnding.HonestProposer.every_locked_compact_batch_reaches_unique_outcome
  PanZk.Pool.CompactBatchEnding.honest_proposer_retry_reaches_logged_outcome
  PanZk.Pool.CompactBatchEnding.honest_intersection
  PanZk.Pool.CompactBatchEnding.two_receipts_agree
  PanZk.Pool.CompactBatchEnding.member_resumes
  PanZk.Pool.CompactBatchEnding.member_never_changes_vote
  PanZk.Pool.CompactBatchEnding.settled_if_ready
  PanZk.Pool.CompactBatchEnding.junk_still_needs_renewal
  PanZk.Pool.CompactBatchEnding.rollback_restores_both
  PanZk.Pool.CompactBatchEnding.every_valid_order_clears
  PanZk.Pool.CompactBatchEnding.malformed_is_local
  PanZk.Pool.CompactBatchEnding.only_verified_once
  PanZk.Pool.CompactBatchEnding.renew_before_reorder
  PanZk.Pool.CompactBatchEnding.rejected_and_duplicate_do_not_count
  PanZk.Pool.CompactBatchEnding.crash_then_late_row_does_not_change_close
  PanZk.Pool.CompactBatchEnding.junk_does_not_cancel_neighbor
  PanZk.Pool.CompactBatchEnding.replayed_ballots_do_not_make_quorum
