-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
# Bonded row-stage liquidity

One line fixes the sponsor, writer and exclusive expiry slot derived into the
reserve PDA. Keys abstract authenticated account identities. The transition
relation projects successful instructions from `dsig-solana-sbf/src/row.rs`
and `vault.rs` onto this line. A valid allocation requires the correct PDA
and the separate writer transfer. A spend requires accepted settlement.
Ordinary cranks, failed transactions and activity on disjoint accounts
stutter in this projection. Network fees and other wallet flows are external.

All quantities are exact lamport counts. This models atomic ledger effects,
assuming correct account binding, checked arithmetic and runtime rent checks.
A path to recovery describes instructions that *can* be scheduled given
account discovery, a signing keeper, funded fees and successful admission.
There is no assumption that a block producer will eventually include them.
-/

namespace Dreggference.RowService.Reserve

set_option autoImplicit false

def bond : Nat := 25000
def reward : Nat := 15000
def penalty : Nat := bond - reward

/-- Rent missing after any third-party prefunding, with the entire reserve
    advanced if the remainder would be smaller than a zero-data minimum. -/
def advance (idle rent prefund floor : Nat) : Nat :=
  let need := rent - prefund
  if idle - need < floor then idle else need

theorem advance_bounds {idle rent prefund floor : Nat} (fits : rent - prefund ≤ idle) :
    let a := advance idle rent prefund floor
    a ≤ idle ∧ rent ≤ prefund + a ∧ (idle - a = 0 ∨ floor ≤ idle - a) ∧
    (a = rent - prefund ∨ a < rent - prefund + floor) := by
  simp only [advance]
  split <;> omega

structure Line where
  sponsor : Nat
  writer : Nat
  deadline : Nat
  deriving Repr

/-- The writer bond is always additional to these amounts. A gift can be
    prefunding at allocation or a later credit directly to an active stage. -/
structure Lease where
  key : Nat
  drawn : Nat
  gift : Nat
  deriving Repr

def locked : List Lease → Nat
  | [] => 0
  | l :: ls => l.drawn + l.gift + locked ls

@[simp] theorem locked_append (xs ys : List Lease) :
    locked (xs ++ ys) = locked xs + locked ys := by
  induction xs <;> simp_all [locked, Nat.add_assoc]

/-- Counters record cumulative flows. Recalled amounts belong to the
    sponsor even if it has already spent them outside the line. -/
@[ext] structure State where
  slot : Nat := 0
  idle : Nat := 0
  active : List Lease := []
  funded : Nat := 0
  recalled : Nat := 0
  supplements : Nat := 0
  opened : Nat := 0
  returnedBonds : Nat := 0
  swept : Nat := 0
  paidKeepers : Nat := 0
  deriving Repr

def initial : State := {}

/-- Project the entire sweep of one lease (partial or complete). -/
def sweepState (s : State) (l : Lease) (rest : List Lease) : State :=
  { s with active := rest, idle := s.idle + (l.drawn + l.gift + bond - reward)
           swept := s.swept + 1, paidKeepers := s.paidKeepers + reward }

def recallState (s : State) : State :=
  { s with idle := 0, recalled := s.recalled + s.idle }

/-- A split `xs ++ l :: ys` allows arbitrary order of settlement and
    recovery. Closing consumes exactly that account. The key can later be
    reused only by a new allocation with a fresh writer bond. -/
inductive Step (line : Line) : State → State → Prop
  | tick (s : State) (slot : Nat) (monotone : s.slot ≤ slot) :
      Step line s { s with slot }
  | fund (s : State) (amount : Nat) :
      Step line s { s with idle := s.idle + amount, funded := s.funded + amount }
  | allocate (s : State) (writer key rent prefund floor : Nat)
      (authorized : writer = line.writer) (live : s.slot < line.deadline)
      (fresh : key ∉ s.active.map Lease.key) (fits : rent - prefund ≤ s.idle) :
      Step line s
        { s with idle := s.idle - advance s.idle rent prefund floor
                 active := ⟨key, advance s.idle rent prefund floor, prefund⟩ :: s.active
                 supplements := s.supplements + prefund, opened := s.opened + 1 }
  | donate (s : State) (xs ys : List Lease) (l : Lease) (amount : Nat)
      (present : s.active = xs ++ l :: ys) :
      Step line s { s with active := xs ++ {l with gift := l.gift + amount} :: ys
                           supplements := s.supplements + amount }
  | settle (s : State) (xs ys : List Lease) (l : Lease)
      (present : s.active = xs ++ l :: ys) (live : s.slot < line.deadline) :
      Step line s { s with active := xs ++ ys, idle := s.idle + l.drawn + l.gift
                           returnedBonds := s.returnedBonds + bond }
  | sweep (s : State) (xs ys : List Lease) (l : Lease)
      (present : s.active = xs ++ l :: ys) (due : line.deadline ≤ s.slot) :
      Step line s (sweepState s l (xs ++ ys))
  | recall (s : State) (signer : Nat)
      (admissible : signer = line.sponsor ∨ line.deadline ≤ s.slot) :
      Step line s (recallState s)

/-- `n` counts abstract steps, not transaction packets. -/
inductive Path (line : Line) : Nat → State → State → Prop
  | nil (s : State) : Path line 0 s s
  | cons {n : Nat} {s t u : State} :
      Step line s t → Path line n t u → Path line (n+1) s u

def Runs (line : Line) (s t : State) : Prop := ∃ n, Path line n s t

def Accounted (s : State) : Prop :=
  s.idle + s.recalled + locked s.active = s.funded + s.supplements + penalty * s.swept ∧
  s.returnedBonds + bond * (s.swept + s.active.length) = bond * s.opened ∧
  s.paidKeepers = reward * s.swept

set_option maxRecDepth 4096
theorem Step.preserves {line : Line} {s t : State} (step : Step line s t)
    (h : Accounted s) : Accounted t := by
  cases step with
  | allocate _ _ _ _ floor _ _ _ fits =>
    have hdraw := (advance_bounds (floor := floor) fits).1
    simp only [Accounted, locked, List.length_cons, penalty, bond, reward] at *
    omega
  | donate _ _ _ _ present | settle _ _ _ present _ | sweep _ _ _ present _ =>
    simp only [Accounted, sweepState, present, locked_append, locked, List.length_append,
      List.length_cons, penalty, bond, reward] at *
    omega
  | tick | fund | «recall» =>
    simp only [Accounted, recallState] at *
    omega

theorem Runs.accounted {line : Line} {s t : State} (path : Runs line s t)
    (h : Accounted s) : Accounted t := by
  obtain ⟨_, p⟩ := path
  induction p with
  | nil => exact h
  | cons step _ ih => exact ih (step.preserves h)

theorem accounted {line : Line} {s : State} (run : Runs line initial s) : Accounted s :=
  run.accounted (by simp [Accounted, initial, locked])

theorem principal_safe {line : Line} {s : State} (run : Runs line initial s) :
    s.funded ≤ s.recalled + s.idle + locked s.active := by
  have h := (accounted run).1
  omega

/-- Concurrency is limited by the capital actually available, including
    third-party top-ups and retained expiry penalties. This also captures
    a sponsor recalling idle capital while other stages are still live. -/
theorem bounded_exposure {line : Line} {s : State} (run : Runs line initial s) :
    locked s.active ≤ s.funded + s.supplements + penalty * s.swept - s.recalled := by
  have h := (accounted run).1
  omega

theorem all_lamports {line : Line} {s : State} (run : Runs line initial s) :
    s.idle + s.recalled + locked s.active + bond * s.active.length +
      s.returnedBonds + s.paidKeepers = s.funded + s.supplements + bond * s.opened := by
  have h := accounted run
  simp only [Accounted, penalty, bond, reward] at *
  omega

/-- Each active key is unique, even when closures race. -/
theorem Step.unique {line : Line} {s t : State} (st : Step line s t)
    (h : (s.active.map Lease.key).Nodup) : (t.active.map Lease.key).Nodup := by
  cases st with
  | allocate _ _ _ _ _ _ _ fresh _ => exact List.nodup_cons.mpr ⟨fresh, h⟩
  | donate _ _ _ _ present =>
    simp only [present, List.map_append, List.map_cons] at h ⊢
    exact h
  | settle _ _ _ present _ | sweep _ _ _ present _ =>
    rw [present] at h
    refine List.Nodup.sublist ?_ h
    apply List.Sublist.map
    exact List.Sublist.append_left (List.Sublist.cons _ (List.Sublist.refl _)) _
  | tick | fund | «recall» => exact h

theorem unique_stages {line : Line} {s : State} (run : Runs line initial s) :
    (s.active.map Lease.key).Nodup := by
  suffices ∀ {n a b}, Path line n a b → (a.active.map Lease.key).Nodup →
      (b.active.map Lease.key).Nodup from this run.choose_spec (by simp [initial])
  intro n a b path ok
  induction path with
  | nil => exact ok
  | cons step _ ih => exact ih (step.unique ok)

/-- At or beyond the deadline, advancing time, cranking, donating,
    funding and withdrawing cannot increase the remaining lease count.
    No new lease or successful spend is possible on this line. -/
theorem Step.expired {line : Line} {s t : State} (st : Step line s t)
    (due : line.deadline ≤ s.slot) :
    line.deadline ≤ t.slot ∧ t.opened = s.opened ∧
    t.returnedBonds = s.returnedBonds ∧ t.active.length ≤ s.active.length := by
  cases st with
  | donate _ _ _ _ present | sweep _ _ _ present _ =>
    simp [sweepState, present, due]
  | allocate | settle => omega
  | tick | fund | «recall» => simp [recallState] <;> omega

def recovered (s : State) : State :=
  { s with active := [], idle := 0,
           recalled := s.recalled + s.idle + locked s.active + penalty * s.active.length
           swept := s.swept + s.active.length
           paidKeepers := s.paidKeepers + reward * s.active.length }

/-- Abstract cleanup plan for any finite set of concurrent stages, in
    at most one close per stage and one final recall. The signer for
    recall can be any key once the shared deadline has passed. -/
theorem recover_after_expiry (line : Line) (s : State) (signer : Nat)
    (due : line.deadline ≤ s.slot) :
    Path line (s.active.length + 1) s (recovered s) := by
  generalize h : s.active = xs
  induction xs generalizing s with
  | nil =>
    have eq : recovered s = recallState s := by
      simp [recovered, recallState, h, locked]
    rw [eq]
    exact .cons (.recall s signer (.inr due)) (.nil _)
  | cons l ls ih =>
    let t := sweepState s l ls
    have eq : recovered s = recovered t := by
      have hsum : l.drawn + l.gift + bond - reward = l.drawn + l.gift + penalty := by unfold penalty bond reward; omega
      simp only [recovered, t, sweepState, h, locked, hsum, List.length_cons, Nat.mul_succ]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [eq]
    have tail : Path line (ls.length + 1) t (recovered t) := by
      apply ih t
      · simpa only [t, sweepState] using due
      · rfl
    have step : Step line s t := .sweep s [] ls l h due
    exact Path.cons step tail

theorem recalled_after_expiry {line : Line} {s : State}
    (run : Runs line initial s) (due : line.deadline ≤ s.slot) :
    Runs line s (recovered s) ∧ s.funded ≤ (recovered s).recalled := by
  refine ⟨⟨_, recover_after_expiry line s 0 due⟩, ?_⟩
  exact Nat.le_trans (principal_safe run) (Nat.le_add_right _ _)

/-- Regardless of what other signers do after expiry, successful
    settlements cannot resume and the number of open stages cannot grow.
    This claim allows further idle deposits and donations. -/
theorem Runs.expired {line : Line} {s t : State} (path : Runs line s t)
    (due : line.deadline ≤ s.slot) :
    line.deadline ≤ t.slot ∧ t.opened = s.opened ∧
    t.returnedBonds = s.returnedBonds ∧ t.active.length ≤ s.active.length := by
  obtain ⟨_, p⟩ := path
  induction p with
  | nil => exact ⟨due, rfl, rfl, Nat.le_refl _⟩
  | cons step _ ih =>
    obtain ⟨d, o, b, len⟩ := step.expired due
    obtain ⟨d', o', b', len'⟩ := ih d
    exact ⟨d', o'.trans o, b'.trans b, Nat.le_trans len' len⟩

/-- Recovery is an available action, not automatic progress. An arbitrary
    delay can pass with no capital returned, even on an expired line. -/
theorem clock_alone_does_not_recover (line : Line) (s : State) (delay : Nat)
    (due : line.deadline ≤ s.slot) (active : 0 < locked s.active) :
    ∃ t, Runs line s t ∧ line.deadline + delay ≤ t.slot ∧
      t.recalled = s.recalled ∧ 0 < locked t.active := by
  refine ⟨{s with slot := s.slot + delay},
    ⟨1, .cons (.tick s _ (Nat.le_add_right _ _)) (.nil _)⟩, ?_, rfl, active⟩
  exact Nat.add_le_add_right due _

/-- Arbitrarily many sequential grants fit in a fixed capital budget,
    conditional on fresh accepted spends before the deadline. This is
    an accounting trace and does not impose compute or block limits. -/
theorem draw_reuse (line : Line) (seed rent floor n : Nat) (fits : rent ≤ seed)
    (live : 0 < line.deadline) :
    let s : State := { idle := seed, funded := seed }
    Path line (2*n) s { s with opened := n, returnedBonds := n * bond } := by
  intro s
  suffices cycles : ∀ k m : Nat, Path line (2*k)
      {s with opened := m, returnedBonds := m*bond}
      {s with opened := m+k, returnedBonds := (m+k)*bond} by
    simpa [s] using cycles n 0
  intro k
  induction k with
  | zero => intro m; simp; exact .nil _
  | succ k ih =>
    intro m
    let a := advance seed rent 0 floor
    have ha : a ≤ seed := (advance_bounds (rent := rent) (prefund := 0)
      (floor := floor) (idle := seed) fits).1
    let l : Lease := ⟨m, a, 0⟩
    let fromState : State := {s with opened := m, returnedBonds := m*bond}
    let mid : State := {fromState with idle := seed - a, active := [l], opened := m+1}
    have start : Step line fromState mid :=
      Step.allocate fromState line.writer m rent 0 floor rfl live (by simp [fromState,s]) fits
    have finish : Step line mid {s with opened := m+1, returnedBonds := (m+1)*bond} := by
      have st := Step.settle (line := line) mid [] [] l rfl live
      simpa only [mid, fromState, s, l, Nat.add_zero, Nat.sub_add_cancel ha, Nat.succ_mul,
        List.nil_append] using st
    rw [Nat.mul_succ, show m + (k+1) = m+1+k by omega]
    exact .cons start (.cons finish (ih (m+1)))

end Dreggference.RowService.Reserve
