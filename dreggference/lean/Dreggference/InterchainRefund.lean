-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.InterchainConservation

/-!
# When a refund on one chain cannot meet a fill on the other

The refund with a challenge window (`asyncRequestOriginRefund`, `asyncFinalizeOriginRefund`), over every schedule of the two chains. The origin chain sees its own
clock, its escrow and the fills that were relayed to it, and nothing else. So what makes a refund safe is a fact about the relay and the clocks, and it is a parameter
here: a fill is made while the origin's clock is at most `skew` ahead of the target's, and is relayed before the origin's clock has gone `delay` past that moment.

* `refund_meets_no_fill`: where `skew + delay` is at most `gracePeriod + challengeWindow + 1`, no schedule reaches a state with the maker refunded and the order filled.
* `a_relayed_fill_is_paid`: there, whoever filled and had it relayed was paid by the escrow or can be now.
* `a_late_relay_loses`: one more, and some schedule reaches both. The solver has then paid on the target chain and has nothing.

`InterchainConservation.tooth_cannot_both_fill_target_and_refund_origin` is of another machine, whose refund reads the target chain's fills at the same instant.
No contract and no Rust is tied to either.
-/

namespace Dreggference.InterchainRefund

open Dreggference.InterchainConservation
set_option autoImplicit false

/-- The two chains, and the origin's clock when the fill was made. -/
structure Run where
  st : AsyncCrossChainState
  filledAt : Nat

/-- What may happen next. The chains do what their own checks let them; the premises beside those checks are the relay's and the clocks'. -/
inductive Step (skew delay : Nat) (s : Run) : Run → Prop where
  | fill {t} (ok : asyncTargetFill s.st = some t) (near : s.st.originClock ≤ s.st.targetClock + skew) : Step skew delay s ⟨t, s.st.originClock⟩
  | relay {t} (ts : Nat) (ok : asyncRelayFillToOrigin s.st ts = some t) : Step skew delay s ⟨t, s.filledAt⟩
  | request {t} (ok : asyncRequestOriginRefund s.st = some t) : Step skew delay s ⟨t, s.filledAt⟩
  | settle {t} (ts : Nat) (ok : asyncSettleOriginViaSpine s.st ts = some t) : Step skew delay s ⟨t, s.filledAt⟩
  | finalize {t} (ok : asyncFinalizeOriginRefund s.st = some t) : Step skew delay s ⟨t, s.filledAt⟩
  | targetTime (c : Nat) (later : s.st.targetClock ≤ c) : Step skew delay s ⟨{ s.st with targetClock := c }, s.filledAt⟩
  | originTime (c : Nat) (later : s.st.originClock ≤ c)
      (relayed : ∀ t ∈ s.st.targetFills, t ∉ s.st.originFinalizedFills → c ≤ s.filledAt + delay) :
      Step skew delay s ⟨{ s.st with originClock := c }, s.filledAt⟩

/-- An open order that nobody filled, at any two clocks. -/
def Fresh (st : AsyncCrossChainState) : Prop :=
  st.originEscrow = .open ∧ st.targetFills = [] ∧ st.originFinalizedFills = []

inductive Reached (skew delay : Nat) (st0 : AsyncCrossChainState) : Run → Prop where
  | start (at_ : Nat) : Reached skew delay st0 ⟨st0, at_⟩
  | step {s t} (r : Reached skew delay st0 s) (h : Step skew delay s t) : Reached skew delay st0 t

/-- When a refund that is requested as early as can be is finalized as early as can be, less one. -/
def closes (st : AsyncCrossChainState) : Nat := st.expiry + st.gracePeriod + st.challengeWindow + 1

structure Inv (skew delay : Nat) (s : Run) : Prop where
  requested : ∀ dl, s.st.originEscrow = .refundRequested dl → closes s.st ≤ dl
  near : ∀ t ∈ s.st.targetFills, t ≤ s.st.expiry ∧ s.filledAt ≤ s.st.expiry + skew
  relayed : ∀ t ∈ s.st.targetFills, t ∉ s.st.originFinalizedFills → s.st.originClock ≤ s.filledAt + delay
  known : ∀ t ∈ s.st.originFinalizedFills, t ∈ s.st.targetFills
  refunded : s.st.originEscrow = .refundedToMaker → s.st.targetFills = [] ∧ closes s.st < s.st.originClock

variable {skew delay : Nat}

theorem Inv.start {st : AsyncCrossChainState} (f : Fresh st) (at_ : Nat) : Inv skew delay ⟨st, at_⟩ := by
  obtain ⟨o, t, g⟩ := f
  constructor <;> simp [o, t, g]

/-- The windows do not change. -/
theorem Step.windows {s t : Run} (h : Step skew delay s t) :
    t.st.expiry = s.st.expiry ∧ t.st.gracePeriod = s.st.gracePeriod ∧ t.st.challengeWindow = s.st.challengeWindow := by
  cases h with
  | fill ok _ => unfold asyncTargetFill at ok; split at ok <;> cases ok; exact ⟨rfl, rfl, rfl⟩
  | relay _ ok => unfold asyncRelayFillToOrigin at ok; split at ok <;> cases ok; exact ⟨rfl, rfl, rfl⟩
  | request ok => unfold asyncRequestOriginRefund at ok; split at ok <;> cases ok; exact ⟨rfl, rfl, rfl⟩
  | settle _ ok =>
    unfold asyncSettleOriginViaSpine at ok
    split at ok <;> first | (split at ok <;> cases ok; exact ⟨rfl, rfl, rfl⟩) | cases ok
  | finalize ok =>
    unfold asyncFinalizeOriginRefund at ok
    split at ok <;> first | (split at ok <;> cases ok; exact ⟨rfl, rfl, rfl⟩) | cases ok
  | targetTime | originTime => exact ⟨rfl, rfl, rfl⟩

theorem Inv.step {s t : Run} (i : Inv skew delay s) (room : skew + delay ≤ s.st.gracePeriod + s.st.challengeWindow + 1)
    (h : Step skew delay s t) : Inv skew delay t := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := i
  cases h with
  | fill ok near =>
    unfold asyncTargetFill at ok
    split at ok <;> cases ok
    next hs =>
    obtain ⟨early, none_⟩ := hs
    have nr : s.st.originEscrow ≠ .refundedToMaker := fun e => by
      have := (i5 e).2; simp only [closes] at this; omega
    refine ⟨i1, fun t ht => ?_, fun t _ _ => Nat.le_add_right _ _, fun t ht => ?_, fun e => absurd e nr⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨early, by dsimp only; omega⟩
    · have := i4 t ht; rw [none_] at this; exact absurd this List.not_mem_nil
  | relay ts ok =>
    unfold asyncRelayFillToOrigin at ok
    split at ok <;> cases ok
    next hs =>
    refine ⟨i1, i2, fun t ht n => i3 t ht fun m => n (List.mem_cons_of_mem _ m), fun t ht => ?_, i5⟩
    rcases List.mem_cons.mp ht with rfl | m
    · exact hs.1
    · exact i4 t m
  | request ok =>
    unfold asyncRequestOriginRefund at ok
    split at ok <;> cases ok
    next hs =>
    refine ⟨fun dl e => ?_, i2, i3, i4, fun e => nomatch e⟩
    cases e
    have := hs.2.1
    simp only [closes]; omega
  | settle ts ok =>
    unfold asyncSettleOriginViaSpine at ok
    split at ok <;> first
      | (split at ok <;> cases ok; exact ⟨fun _ e => (nomatch e), i2, i3, i4, fun e => nomatch e⟩)
      | cases ok
  | finalize ok =>
    unfold asyncFinalizeOriginRefund at ok
    split at ok
    · next dl e =>
      split at ok <;> cases ok
      next hs =>
      have c := i1 dl e
      refine ⟨fun _ e => (nomatch e), i2, i3, i4, fun _ => ⟨?_, by simp only [closes] at c ⊢; omega⟩⟩
      refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
      have a := i3 t ht (by rw [hs.2]; exact List.not_mem_nil)
      have b := (i2 t ht).2
      simp only [closes] at c
      omega
    · cases ok
  | targetTime c later => exact ⟨i1, i2, i3, i4, i5⟩
  | originTime c later relayed => exact ⟨i1, i2, relayed, i4, fun e => ⟨(i5 e).1, Nat.lt_of_lt_of_le (i5 e).2 later⟩⟩

theorem Reached.inv {st0 : AsyncCrossChainState} (f : Fresh st0) (room : skew + delay ≤ st0.gracePeriod + st0.challengeWindow + 1) {s : Run}
    (r : Reached skew delay st0 s) : Inv skew delay s ∧ s.st.gracePeriod = st0.gracePeriod ∧ s.st.challengeWindow = st0.challengeWindow := by
  induction r with
  | start at_ => exact ⟨.start f at_, rfl, rfl⟩
  | step _ h ih =>
    obtain ⟨i, g, w⟩ := ih
    exact ⟨i.step (by rw [g, w]; exact room) h, h.windows.2.1.trans g, h.windows.2.2.trans w⟩

/-- **No schedule has the maker refunded and the order filled**, where the relay and the clocks together are within the grace period and the challenge window. -/
theorem refund_meets_no_fill {st0 : AsyncCrossChainState} (f : Fresh st0) (room : skew + delay ≤ st0.gracePeriod + st0.challengeWindow + 1) {s : Run}
    (r : Reached skew delay st0 s) (refunded : s.st.originEscrow = .refundedToMaker) : s.st.targetFills = [] :=
  ((r.inv f room).1.refunded refunded).1

/-- **A fill that was relayed was paid, or is by the next call.** -/
theorem a_relayed_fill_is_paid {st0 : AsyncCrossChainState} (f : Fresh st0) (room : skew + delay ≤ st0.gracePeriod + st0.challengeWindow + 1) {s : Run}
    (r : Reached skew delay st0 s) {t : Nat} (relayed : t ∈ s.st.originFinalizedFills) :
    s.st.originEscrow = .settledToSolver ∨ ∃ s', asyncSettleOriginViaSpine s.st t = some s' ∧ s'.originEscrow = .settledToSolver := by
  have i := (r.inv f room).1
  have mem := i.known t relayed
  have early := (i.near t mem).1
  unfold asyncSettleOriginViaSpine
  split
  · exact .inr ⟨_, by rw [ite_eq_left ⟨relayed, early⟩], rfl⟩
  · exact .inr ⟨_, by rw [ite_eq_left ⟨relayed, early⟩], rfl⟩
  · next e => exact .inl e
  · next e => rw [(i.refunded e).1] at mem; exact absurd mem List.not_mem_nil

/-- **One more, and there is a schedule with both**: whatever the expiry and the windows, the order was filled at its expiry and the maker has the refund. -/
theorem a_late_relay_loses (id e g w : Nat) (late : g + w + 1 < skew + delay) :
    ∃ st0 s, Fresh st0 ∧ st0.intentId = id ∧ st0.expiry = e ∧ st0.gracePeriod = g ∧ st0.challengeWindow = w ∧
      Reached skew delay st0 s ∧ s.st.targetFills = [e] ∧ s.st.originEscrow = .refundedToMaker := by
  by_cases h : skew ≤ g + 1
  · -- Filled first, then asked back, then finalized, before the relay had to come.
    let st0 : AsyncCrossChainState := ⟨id, e, g, w, e + skew, e, .open, [], []⟩
    refine ⟨st0, ⟨{ st0 with originClock := e + g + w + 2, targetFills := [e], originEscrow := .refundedToMaker }, e + skew⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      ?_, rfl, rfl⟩
    have r1 : Reached skew delay st0 ⟨{ st0 with targetFills := [e] }, e + skew⟩ :=
      .step (.start 0) (.fill (by simp [asyncTargetFill, st0]) (by simp [st0]))
    have r2 := Reached.step r1 (.originTime (e + g + 1) (by simp only [st0]; omega) fun _ _ _ => by dsimp only; omega)
    have r3 := Reached.step r2 (.request (t := { st0 with originClock := e + g + 1, targetFills := [e], originEscrow := .refundRequested (e + g + 1 + w) })
      (by simp [asyncRequestOriginRefund, st0]))
    have r4 := Reached.step r3 (.originTime (e + g + w + 2) (by dsimp only; omega) fun _ _ _ => by dsimp only; omega)
    exact .step r4 (.finalize (by simp only [asyncFinalizeOriginRefund, st0]; rw [ite_eq_left ⟨by omega, trivial⟩]))
  · -- Asked back first; the target's clock is so far behind that the fill is still in time.
    let st0 : AsyncCrossChainState := ⟨id, e, g, w, e + g + 1, e, .open, [], []⟩
    let f := min (e + skew) (e + g + w + 2)
    refine ⟨st0, ⟨{ st0 with originClock := e + g + w + 2, targetFills := [e], originEscrow := .refundedToMaker }, f⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      ?_, rfl, rfl⟩
    have r1 : Reached skew delay st0 ⟨{ st0 with originEscrow := .refundRequested (e + g + 1 + w) }, 0⟩ :=
      .step (.start 0) (.request (by simp [asyncRequestOriginRefund, st0]))
    have r2 := Reached.step r1 (.originTime f (by simp only [st0, f]; omega) fun _ m _ => absurd m List.not_mem_nil)
    have r3 := Reached.step r2 (.fill (t := { st0 with originClock := f, targetFills := [e], originEscrow := .refundRequested (e + g + 1 + w) })
      (by simp [asyncTargetFill, st0]) (by simp only [st0, f]; omega))
    have r4 := Reached.step r3 (.originTime (e + g + w + 2) (by simp only [f]; omega) fun _ _ _ => by simp only [f]; omega)
    exact .step r4 (.finalize (by simp only [asyncFinalizeOriginRefund, st0]; rw [ite_eq_left ⟨by omega, trivial⟩]))

#assert_std_axioms refund_meets_no_fill a_relayed_fill_is_paid a_late_relay_loses

end Dreggference.InterchainRefund
