/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame

/-!
# `Dsig.Crypto.BeltLatch`: a release latch binds one message per epoch, across crashes and restored disks

The record is `identity/crates/dregg-belt` (`BeltLatchState`, `FsBeltWal`). Two callers run it: the
keygate broker (`channel_vault.rs`: `begin_release_latched`, `commit_release_latched`,
`abandon_in_flight_latch`) and the browser vault (`panzk-passkey-wasm/src/chan.rs`:
`begin_snap2_attempt`, `commit_snap2_attempt`, `sync_superseded_belt`).

* `one_message_per_epoch`: whatever sequence of binds, clears, crashes and restored snapshots
  happens, two releases of one epoch are the same record, salt included. It asks that each log
  write is kept as the reopening floor before the next write or release (`Step`).
* `tooth_floor_kept_only_at_release`: keeping the floor only when something is released is not
  enough. Two unrecorded writes let a restored disk release a second message.
* `committed_epoch_reaches_floor`: a floor read from a quorum is at least every epoch a quorum
  committed, when `N + f < 2 t`. `two_of_three` is the size `chan.rs` uses, one enclave per vendor;
  it leaves no room for a lying one.
* `tooth_disjoint_quorums`: with a fourth enclave, two quorums of two can share nobody.

The file's MAC is modelled as exact: a reopened record is one the log wrote. That one process holds
the log, and that a write is durable when it returns, are `LockedRecord`'s to provide.
-/

namespace Dsig.Crypto.BeltLatch

open Dsig.Prelude.CountingGame

/-- `BeltLatchRecord`. -/
structure Rec where
  epoch : Nat
  digest : Nat
  salt : Nat
  deriving DecidableEq

/-- `BeltLatchState`: every epoch below `next` is consumed. -/
structure State where
  next : Nat
  inFlight : Option Rec
  deriving DecidableEq

/-- `BeltLatchState::new_empty`. -/
def State.empty : State := ⟨0, none⟩

/-- What the callers write over a state: bind an epoch at or above the mark when nothing is in
flight, or clear the record, keeping the mark or raising it to a floor learned elsewhere. -/
inductive Next : State → State → Prop
  | bind (n : Nat) (r : Rec) (h : n ≤ r.epoch) : Next ⟨n, none⟩ ⟨r.epoch + 1, some r⟩
  | clear (n m : Nat) (r : Rec) (h : n ≤ m) : Next ⟨n, some r⟩ ⟨m, none⟩

/-- One log write: its generation and the state stored. -/
abbrev Entry := Nat × State

structure World where
  /-- Every record the log ever wrote; whoever holds the disk may put any of them back. -/
  written : List Entry
  /-- The checkpoint kept off the disk (`LedgerCheckpoint`; its tag stands for the state). -/
  floor : Entry
  /-- What the running process holds. -/
  held : Entry
  released : List Rec

/-- `FsBeltWal::provision_genesis`. -/
def World.genesis : World := ⟨[(1, .empty)], (1, .empty), (1, .empty), []⟩

/-- `FsBeltWal::open_existing_at_least`: not older than the floor, and at its generation not another
record. -/
def Reopens (floor e : Entry) : Prop := floor.1 < e.1 ∨ e = floor

/-- One step. `write` asks that the last write is already the floor. -/
inductive Step : World → World → Prop
  | write (w : World) (s : State) (kept : w.floor = w.held) (h : Next w.held.2 s) :
      Step w { w with written := (w.held.1 + 1, s) :: w.written, held := (w.held.1 + 1, s) }
  | keep (w : World) : Step w { w with floor := w.held }
  | release (w : World) (r : Rec) (kept : w.floor = w.held) (h : w.held.2.inFlight = some r) :
      Step w { w with released := r :: w.released }
  | reopen (w : World) (e : Entry) (hw : e ∈ w.written) (h : Reopens w.floor e) :
      Step w { w with held := e }

inductive Reach : World → Prop
  | genesis : Reach .genesis
  | step {w w' : World} : Reach w → Step w w' → Reach w'

/-- A stored in-flight record is below its mark (`BeltLatchState::from_bytes`). -/
def Wf (s : State) : Prop := ∀ r, s.inFlight = some r → r.epoch < s.next

/-- Everything released is consumed in `s`, and is what `s` has in flight at that epoch. -/
def Covers (s : State) (rel : List Rec) : Prop :=
  ∀ r ∈ rel, r.epoch < s.next ∧ ∀ r', s.inFlight = some r' → r'.epoch = r.epoch → r' = r

theorem Next.wf {s s' : State} (h : Next s s') : Wf s' := by
  cases h with
  | bind n r _ => intro r' hr; cases hr; exact Nat.lt_succ_self _
  | clear => intro r' hr; cases hr

theorem Next.covers {s s' : State} {rel : List Rec} (h : Next s s') (hc : Covers s rel) :
    Covers s' rel := by
  intro r hr
  have h1 := (hc r hr).1
  cases h with
  | bind n b hb =>
    simp only at h1
    refine ⟨by simp only; omega, fun r' hr' he => ?_⟩
    cases hr'; omega
  | clear n m b hb => exact ⟨by simp only at *; omega, fun r' hr' => by cases hr'⟩

structure Inv (w : World) : Prop where
  floorWf : Wf w.floor.2
  covers : Covers w.floor.2 w.released
  /-- A record past the floor is one write past it. -/
  ahead : ∀ e ∈ w.written, w.floor.1 < e.1 → e.1 = w.floor.1 + 1 ∧ Next w.floor.2 e.2
  heldOk : Reopens w.floor w.held
  heldWritten : w.held ∈ w.written
  unique : ∀ r ∈ w.released, ∀ r' ∈ w.released, r.epoch = r'.epoch → r = r'

theorem inv_genesis : Inv .genesis where
  floorWf := by intro r h; cases h
  covers := by intro r h; cases h
  ahead := by
    intro e he h
    simp only [World.genesis, List.mem_singleton] at he h
    subst he
    exact absurd h (Nat.lt_irrefl _)
  heldOk := Or.inr rfl
  heldWritten := List.mem_singleton.mpr rfl
  unique := by intro r h; cases h

theorem Inv.step {w w' : World} (I : Inv w) (h : Step w w') : Inv w' := by
  cases h with
  | write s kept hn =>
    refine ⟨I.floorWf, I.covers, ?_, Or.inl ?_, List.mem_cons_self, I.unique⟩
    · intro e he hlt
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨by simp only [kept], by simpa only [kept] using hn⟩
      · exact I.ahead e he hlt
    · simp only [kept]; exact Nat.lt_succ_self _
  | keep =>
    rcases I.heldOk with hlt | heq
    · obtain ⟨hg, hn⟩ := I.ahead _ I.heldWritten hlt
      refine ⟨hn.wf, hn.covers I.covers, ?_, Or.inr rfl, I.heldWritten, I.unique⟩
      intro e he hlt'
      simp only at hlt' ⊢
      have := (I.ahead e he (by omega)).1
      omega
    · have hw : { w with floor := w.held } = w := by
        cases w; simp only at heq; subst heq; rfl
      rw [hw]; exact I
  | release r kept hr =>
    have hf : w.floor.2.inFlight = some r := by rw [kept]; exact hr
    refine ⟨I.floorWf, ?_, I.ahead, I.heldOk, I.heldWritten, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨I.floorWf _ hf, fun r' hr' _ => by rw [hf] at hr'; exact (Option.some.inj hr').symm⟩
      · exact I.covers a ha
    · intro a ha b hb he
      rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
      · rw [ea, eb]
      · rw [ea] at he ⊢; exact (I.covers b hb').2 _ hf he
      · rw [eb] at he ⊢; exact ((I.covers a ha').2 _ hf he.symm).symm
      · exact I.unique a ha' b hb' he
  | reopen e hw hr => exact ⟨I.floorWf, I.covers, I.ahead, hr, hw, I.unique⟩

theorem Reach.inv {w : World} (h : Reach w) : Inv w := by
  induction h with
  | genesis => exact inv_genesis
  | step _ hs ih => exact ih.step hs

/-- **An epoch releases one message.** -/
theorem one_message_per_epoch {w : World} (h : Reach w) :
    ∀ r ∈ w.released, ∀ r' ∈ w.released, r.epoch = r'.epoch → r = r' :=
  h.inv.unique

/-- A release does happen: the hypotheses above are met by a bind that is kept and released. -/
theorem a_release_is_reached (r : Rec) : ∃ w, Reach w ∧ w.released = [r] :=
  ⟨_, ((Reach.genesis.step (.write _ ⟨r.epoch + 1, some r⟩ rfl (.bind 0 r (Nat.zero_le _)))).step
    (.keep _)).step (.release _ r rfl rfl), rfl⟩

/-! ## The floor kept only when something is released -/

/-- `Step`, except that a write does not ask for the last one to be the floor. -/
inductive LazyStep : World → World → Prop
  | write (w : World) (s : State) (h : Next w.held.2 s) :
      LazyStep w { w with written := (w.held.1 + 1, s) :: w.written, held := (w.held.1 + 1, s) }
  | keep (w : World) : LazyStep w { w with floor := w.held }
  | release (w : World) (r : Rec) (kept : w.floor = w.held) (h : w.held.2.inFlight = some r) :
      LazyStep w { w with released := r :: w.released }
  | reopen (w : World) (e : Entry) (hw : e ∈ w.written) (h : Reopens w.floor e) :
      LazyStep w { w with held := e }

inductive LazyReach : World → Prop
  | genesis : LazyReach .genesis
  | step {w w' : World} : LazyReach w → LazyStep w w' → LazyReach w'

/-- Bind epoch 0, abandon it, bind epoch 1 to message 7, with no floor kept; put the first disk back
and release message 8 at epoch 1; put the third write back, which is newer than the floor, and
release message 7 at epoch 1. -/
theorem tooth_floor_kept_only_at_release :
    ∃ w, LazyReach w ∧ ∃ r ∈ w.released, ∃ r' ∈ w.released, r.epoch = r'.epoch ∧ r.digest ≠ r'.digest := by
  let a : Rec := ⟨0, 5, 0⟩
  let b : Rec := ⟨1, 7, 0⟩
  let c : Rec := ⟨1, 8, 0⟩
  have h1 := LazyReach.genesis.step (.write _ ⟨1, some a⟩ (.bind 0 a (Nat.zero_le _)))
  have h2 := h1.step (.write _ ⟨1, none⟩ (.clear 1 1 a (Nat.le_refl _)))
  have h3 := h2.step (.write _ ⟨2, some b⟩ (.bind 1 b (Nat.le_refl _)))
  have h4 := h3.step (.reopen _ (1, .empty) (by simp [World.genesis]) (Or.inr rfl))
  have h5 := h4.step (.write _ ⟨2, some c⟩ (.bind 0 c (Nat.zero_le _)))
  have h6 := (h5.step (.keep _)).step (.release _ c rfl rfl)
  have h7 := h6.step (.reopen _ (4, ⟨2, some b⟩) (by simp [World.genesis]) (Or.inl (by decide)))
  have h8 := (h7.step (.keep _)).step (.release _ b rfl rfl)
  exact ⟨_, h8, b, List.mem_cons_self, c, List.mem_cons_of_mem _ List.mem_cons_self, rfl, by decide⟩

/-! ## A floor read from a quorum -/

/-- How many of `n` satisfy `p`. -/
def countPred (n : Nat) (p : Fin n → Bool) : Nat :=
  qsum n fun i => if p i then 1 else 0

theorem countPred_and_add_n_ge (n : Nat) (p q : Fin n → Bool) :
    countPred n p + countPred n q ≤ countPred n (fun i => p i && q i) + n := by
  unfold countPred
  have hLe : qsum n (fun i => (if p i then 1 else 0) + (if q i then 1 else 0)) ≤
      qsum n (fun i => (if p i && q i then 1 else 0) + 1) := by
    apply qsum_le_qsum
    intro i
    cases p i <;> cases q i <;> decide
  rw [qsum_add, qsum_add, qsum_const, Nat.mul_one] at hLe
  exact hLe

theorem exists_outside {n : Nat} (S bad : Fin n → Bool) (h : countPred n bad < countPred n S) :
    ∃ i, S i = true ∧ bad i = false := by
  cases hFind : findFin? n (fun i => S i && !bad i) with
  | some i =>
    have hHit := findFin?_some hFind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHit
    exact ⟨i, hHit.1, hHit.2⟩
  | none =>
    exfalso
    have hAll := findFin?_none hFind
    have hLe : countPred n S ≤ countPred n bad := by
      unfold countPred
      apply qsum_le_qsum
      intro i
      have hi := hAll i
      cases hS : S i <;> cases hB : bad i <;> simp_all
    omega

/-- Two quorums of `t` among `N`, at most `f` of whom lie, share one who does not. -/
theorem quorums_share_an_honest_member {N t f : Nat} (hq : N + f < 2 * t)
    (honest S₁ S₂ : Fin N → Bool) (hf : countPred N (fun i => !honest i) ≤ f)
    (h₁ : t ≤ countPred N S₁) (h₂ : t ≤ countPred N S₂) :
    ∃ p, S₁ p = true ∧ S₂ p = true ∧ honest p = true := by
  have hInter := countPred_and_add_n_ge N S₁ S₂
  obtain ⟨p, hp, hb⟩ := exists_outside (fun i => S₁ i && S₂ i) (fun i => !honest i) (by omega)
  simp only [Bool.and_eq_true] at hp
  exact ⟨p, hp.1, hp.2, by simpa using hb⟩

/-- **A floor is at least every committed epoch.** `committed` are the enclaves that countersigned
epoch `e`; an honest one answers a later floor question with `e` or more. `floor` is the largest
answer (`verify_quorum_floor`). -/
theorem committed_epoch_reaches_floor {N t f e floor : Nat} (hq : N + f < 2 * t)
    (honest committed answered : Fin N → Bool) (answer : Fin N → Nat)
    (hf : countPred N (fun i => !honest i) ≤ f)
    (hc : t ≤ countPred N committed) (ha : t ≤ countPred N answered)
    (hKeeps : ∀ p, honest p = true → committed p = true → e ≤ answer p)
    (hMax : ∀ p, answered p = true → answer p ≤ floor) : e ≤ floor := by
  obtain ⟨p, hp₁, hp₂, hh⟩ := quorums_share_an_honest_member hq honest committed answered hf hc ha
  exact Nat.le_trans (hKeeps p hh hp₁) (hMax p hp₂)

/-- `chan.rs`: three enclaves, `ENCLAVE_QUORUM = 2`, and `f = 0` is all the inequality admits. -/
theorem two_of_three (f : Nat) : 3 + f < 2 * 2 ↔ f = 0 := by omega

/-- Two of four and the other two, as when one vendor has two enclaves pinned: both have the fixed
size two, and they share nobody. -/
theorem tooth_disjoint_quorums :
    ∃ S₁ S₂ : Fin 4 → Bool, 2 ≤ countPred 4 S₁ ∧ 2 ≤ countPred 4 S₂ ∧ ∀ p, ¬ (S₁ p = true ∧ S₂ p = true) :=
  ⟨fun i => decide (i.val < 2), fun i => decide (2 ≤ i.val), by decide, by decide, by decide⟩

#assert_std_axioms
  one_message_per_epoch
  a_release_is_reached
  tooth_floor_kept_only_at_release
  committed_epoch_reaches_floor
  two_of_three
  tooth_disjoint_quorums

end Dsig.Crypto.BeltLatch
