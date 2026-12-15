-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
# Deadlines for bonded row proof submission

A packet can include several SBF instructions. The unit here is a successful
packet of a *fixed* plan. The last packet attempts the spend and includes
any fee distribution. Count upload, crank and spend packets exactly once.
In particular, the measured Everyday80 service quote used 21 upload packets
and 29 more packets including the spend.

We model a single lease from admission until its stage closes. As in
`dsig-solana-sbf/src/{row,vault}.rs`, the spend checks `slot < deadline`
and the keeper can close any unfinished stage at `slot ≥ deadline`.
Writes or cranks may still be attempted after expiry. `swept` means that
the balance has returned to the reserve. Returning the idle reserve to
the sponsor is a separate instruction which can share that transaction.

The packet bounds are hypotheses in slots, including retries, processing
and handoff delays. They are not estimates of cluster latency. The model
assumes other guards on a successful packet (valid proof, still-live input,
funding, matching accounts) and a single committed chain history.
-/
namespace Dreggference.RowService.Liveness

set_option autoImplicit false

/-- `openStage n` still needs n nonterminal packets and one spend packet.
    This includes the initial allocation if the plan starts before upload. -/
inductive Stage where
  | openStage (nonterminal : Nat)
  | settled
  | swept
  deriving Repr, DecidableEq

/-- `packet` is the next valid packet of the plan, subject to the deadline.
    A failed transaction or a slot without inclusion is modeled as `idle`.
    A sweep is submitted by a keeper with the required accounts. -/
inductive Action where
  | idle
  | packet
  | sweep
  deriving Repr, DecidableEq

def advance (deadline slot : Nat) (s : Stage) (action : Action) : Stage :=
  match s, action with
  | .openStage 0, .packet => if slot < deadline then .settled else s
  | .openStage (n + 1), .packet => .openStage n
  | .openStage _, .sweep => if deadline ≤ slot then .swept else s
  | _, _ => s

def Closed (s : Stage) : Prop := s = .settled ∨ s = .swept

theorem closed_stays_closed {s : Stage} (h : Closed s) (deadline slot : Nat) (a : Action) :
    advance deadline slot s a = s := by
  rcases h with rfl | rfl <;> rfl

theorem exclusive_boundary (d n : Nat) :
    advance d d (.openStage 0) .packet = .openStage 0 ∧
    advance d d (.openStage n) .sweep = .swept := by
  simp [advance]

/-- Run the next valid packets after the given successive delays. Zero
    allows multiple ordered transactions in one slot. -/
def run (d : Nat) : Nat → Stage → List Nat → Stage
  | _, s, [] => s
  | now, s, gap :: rest => run d (now + gap) (advance d (now + gap) s .packet) rest

/-- A complete list of landing times suffices exactly when the last one
    is strictly before the deadline. A late spend leaves the stage open. -/
theorem run_complete {d now n : Nat} {gaps : List Nat} (len : gaps.length = n + 1) :
    run d now (.openStage n) gaps =
      if now + gaps.sum < d then .settled else .openStage 0 := by
  induction n generalizing now gaps with
  | zero =>
    cases gaps with
    | nil => simp at len
    | cons gap rest =>
      have : rest = [] := by simpa using len
      subst rest
      by_cases h : now + gap < d <;> simp [run, advance, h]
  | succ n ih =>
    cases gaps with
    | nil => simp at len
    | cons gap rest =>
      have h : rest.length = n + 1 := by simpa using len
      rw [run, show advance d (now + gap) (.openStage (n + 1)) .packet = .openStage n from rfl,
        ih h, List.sum_cons, Nat.add_assoc]

/-- Worst-case admission for a fixed packet plan. -/
def admit (now deadline packets perPacket : Nat) : Bool :=
  decide (now + packets * perPacket < deadline)

def Bounded (gaps : List Nat) (cap : Nat) : Prop :=
  ∀ g ∈ gaps, g ≤ cap

theorem sum_bound {gaps : List Nat} {cap : Nat} (h : Bounded gaps cap) :
    gaps.sum ≤ gaps.length * cap := by
  induction gaps with
  | nil => simp
  | cons g rest ih =>
    have first := h g (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem sum_repeat (n cap : Nat) :
    (List.replicate n cap).sum = n * cap := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- The rule is tight under independent per-packet delay bounds. A rejected
    request has a legal schedule which misses settlement. It may still
    succeed on faster schedules. -/
theorem admit_iff (now d n cap : Nat) :
    admit now d (n + 1) cap = true ↔
      ∀ gaps : List Nat, gaps.length = n + 1 → Bounded gaps cap →
        run d now (.openStage n) gaps = .settled := by
  simp only [admit, decide_eq_true_eq]
  constructor
  · intro budget gaps len bound
    have h := sum_bound bound
    rw [len] at h
    rw [run_complete len, ite_eq_left (by omega)]
  · intro robust
    have ok := robust (List.replicate (n+1) cap) (by simp) (by
      intro g hg
      have eq := (List.mem_replicate.mp hg).2
      exact Nat.le_of_eq eq)
    rw [run_complete (by simp), sum_repeat] at ok
    split at ok
    · assumption
    · contradiction

/-- After a successful prefix, the same bound admits the entire
    remaining plan. The inequality allows faster packets to create slack. -/
theorem admit_suffix {now d cap remaining : Nat} {done : List Nat}
    (h : admit now d (done.length + remaining) cap = true) (b : Bounded done cap) :
    admit (now + done.sum) d remaining cap = true := by
  simp only [admit, decide_eq_true_eq, Nat.add_mul] at *
  have := sum_bound b
  omega

/-- Separate upload and continuation providers can have different bounds.
    A one-time handoff delay belongs in the budget even if nobody sends a
    transaction during the gap. -/
theorem handoff_settles {now d uploads cranks uCap cCap wait : Nat}
    {up tail : List Nat} {first : Nat}
    (u : up.length = uploads) (c : tail.length = cranks)
    (bu : Bounded up uCap) (bc : Bounded (first :: tail) cCap)
    (budget : now + uploads * uCap + wait + (cranks + 1) * cCap < d) :
    run d now (.openStage (uploads + cranks)) (up ++ (wait + first) :: tail) = .settled := by
  have hu := sum_bound bu
  have hc := sum_bound bc
  rw [u] at hu
  rw [List.sum_cons, List.length_cons, c] at hc
  rw [run_complete (by simp [u, c, Nat.add_assoc]), List.sum_append, List.sum_cons,
    ite_eq_left (by omega)]

/-- Tightness with a bounded handoff. Taking the maximal delay at
    every step is a valid schedule even when the two providers have
    different bounds. The final packet belongs to the second provider. -/
theorem handoff_iff (now d uploads cranks uCap cCap wait : Nat) :
    now + uploads * uCap + wait + (cranks + 1) * cCap < d ↔
      ∀ (up tail : List Nat) (handoff first : Nat),
        up.length = uploads → tail.length = cranks → handoff ≤ wait →
        Bounded up uCap → Bounded (first :: tail) cCap →
        run d now (.openStage (uploads + cranks))
          (up ++ (handoff + first) :: tail) = .settled := by
  constructor
  · intro budget up tail handoff first u c w bu bc
    exact handoff_settles u c bu bc (by omega)
  · intro robust
    have repeated (k cap : Nat) : Bounded (List.replicate k cap) cap := by
      intro g hg
      exact Nat.le_of_eq (List.mem_replicate.mp hg).2
    have bc := repeated (cranks+1) cCap
    rw [List.replicate_succ] at bc
    have ok := robust (List.replicate uploads uCap) (List.replicate cranks cCap)
      wait cCap (by simp) (by simp) (Nat.le_refl _) (repeated uploads uCap) bc
    rw [run_complete (by simp [Nat.add_assoc]), List.sum_append, List.sum_cons,
      sum_repeat, sum_repeat] at ok
    rw [Nat.succ_mul]
    split at ok
    · omega
    · contradiction

/-- History of one *allocated* account. An index represents an ordered
    event, so slots may repeat or jump. Index i gives the state just
    before event i. An allocation rejected at expiry has no funds to sweep. -/
def history (d : Nat) (s : Stage) (clock : Nat → Nat) (act : Nat → Action) : Nat → Stage
  | 0 => s
  | i+1 => advance d (clock i) (history d s clock act i) (act i)

theorem terminal_unique {d : Nat} {s : Stage} {clock : Nat → Nat}
    {act : Nat → Action} {i : Nat} (h : Closed (history d s clock act i)) (k : Nat) :
    history d s clock act (i + k) = history d s clock act i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, history, ih, closed_stays_closed h]

/-- A late crank can change the work cursor but cannot newly settle.
    No scheduling fairness is needed for the exclusion. -/
theorem cannot_settle_late {d slot : Nat} {s : Stage}
    (h : d ≤ slot) (hs : s ≠ .settled) (a : Action) :
    advance d slot s a ≠ .settled := by
  cases s with
  | openStage n =>
    cases n <;> cases a <;> simp [advance, h, Nat.not_lt.mpr h]
  | settled => contradiction
  | swept => cases a <;> simp [advance]

/-- One included keeper call at or after expiry suffices for *any*
    earlier history, including an abandoned upload or a verified but
    unspent proof. An already closed account stays closed. -/
theorem settled_or_swept {d : Nat} {s : Stage} {clock : Nat → Nat}
    {act : Nat → Action} {i : Nat} (eligible : d ≤ clock i) (keeper : act i = .sweep) :
    Closed (history d s clock act (i+1)) ∧
    (history d s clock act i ≠ .settled → history d s clock act (i+1) = .swept) := by
  rw [history, keeper]
  cases history d s clock act i <;> simp [advance, eligible, Closed]

/-- Conditional liveness in slots. The bound applies to a committed
    sweep opportunity, not a local submission or tentative receipt.
    No hypothesis on the number of uploaders, failed packets or handoffs
    appears. A valid earlier spend also satisfies the conclusion. -/
theorem recovery_bound {d δ : Nat} {s : Stage} {clock : Nat → Nat} {act : Nat → Action}
    (coverage : ∃ i, d ≤ clock i ∧ clock i ≤ d + δ ∧ act i = .sweep) :
    ∃ i, clock i ≤ d + δ ∧ Closed (history d s clock act (i+1)) ∧
      ∀ k, history d s clock act (i+1+k) = history d s clock act (i+1) := by
  obtain ⟨i, lo, hi, sweep⟩ := coverage
  have done := (settled_or_swept (s := s) lo sweep).1
  exact ⟨i, hi, done, terminal_unique done⟩

/-- If the observed clock passes the deadline, an observation is at
    most `skipped` slots late, given a bound on the gap between consecutive
    observations. The clock need not visit the deadline slot itself. -/
theorem observes_expiry {clock : Nat → Nat} {d skipped n : Nat}
    (start : clock 0 ≤ d) (gap : ∀ i, clock (i+1) ≤ clock i + skipped + 1)
    (cross : d ≤ clock n) : ∃ i, d ≤ clock i ∧ clock i ≤ d + skipped := by
  induction n with
  | zero => exact ⟨0, cross, by omega⟩
  | succ n ih =>
    by_cases h : d ≤ clock n
    · exact ih h
    · have := gap n
      exact ⟨n+1, cross, by omega⟩

/-- A weaker fairness condition than scheduled sweeping. A keeper only
    has to respond while a stage is still open. Slot skips and the
    inclusion delay after discovery both count toward recovery time. -/
theorem keeper_liveness {d skipped delay : Nat} {s : Stage}
    {clock : Nat → Nat} {act : Nat → Action}
    (start : clock 0 ≤ d) (ordered : ∀ i j : Nat, i ≤ j → clock i ≤ clock j)
    (gap : ∀ i, clock (i+1) ≤ clock i + skipped + 1)
    (progress : ∃ n, d ≤ clock n)
    (fair : ∀ i, d ≤ clock i → ¬ Closed (history d s clock act i) →
      ∃ j, i ≤ j ∧ clock j ≤ clock i + delay ∧ act j = .sweep) :
    ∃ i, clock i ≤ d + skipped + delay ∧ Closed (history d s clock act (i+1)) ∧
      ∀ k, history d s clock act (i+1+k) = history d s clock act (i+1) := by
  obtain ⟨n, cross⟩ := progress
  obtain ⟨i, eligible, bound⟩ := observes_expiry start gap cross
  by_cases done : Closed (history d s clock act i)
  · have still : Closed (history d s clock act (i+1)) := by
      rw [terminal_unique done 1]
      exact done
    exact ⟨i, by omega, still, terminal_unique still⟩
  · obtain ⟨j, later, soon, sweep⟩ := fair i eligible done
    have ok := Nat.le_trans eligible (ordered i j later)
    have closed := (settled_or_swept (s := s) ok sweep).1
    exact ⟨j, by omega, closed, terminal_unique closed⟩

/-- A strictly increasing clock and unlimited late spend attempts
    still fail to recover a ready stage when no keeper intervenes. -/
theorem starvation (d : Nat) :
    let clock := fun i => d + i
    (∀ i, clock i < clock (i+1)) ∧
    (∀ i, ¬ Closed (history d (.openStage 0) clock (fun _ => .packet) i)) := by
  dsimp
  constructor
  · intro i
    omega
  · intro i
    have h : history d (.openStage 0) (fun j => d+j) (fun _ => .packet) i = .openStage 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [history, ih]; simp [advance]
    simp [h, Closed]

/-- Signed Everyday80 quote fixture. 50 includes the final spend.
    With ten-slot delays a lease of exactly 500 slots loses the final
    packet. One extra slot restores the guarantee under that bound. -/
theorem fixture_boundary (now : Nat) :
    admit now (now + 500) 50 10 = false ∧
    run (now + 500) now (.openStage 49) (List.replicate 50 10) = .openStage 0 ∧
    (∀ gaps : List Nat, gaps.length = 50 → Bounded gaps 10 →
      run (now + 501) now (.openStage 49) gaps = .settled) := by
  refine ⟨?_, ?_, (admit_iff now (now + 501) 49 10).mp ?_⟩
  · simp [admit]
  · rw [run_complete (by simp), sum_repeat]
    simp
  · simp [admit]

/-- If uploads each need at most 5 slots, continuation packets at most
    10, and takeover at most 20, the tight 416-slot plan suffices.
    These bounds are hypothetical. Only the packet counts were measured. -/
theorem fixture_handoff (now : Nat) (up tail : List Nat) (first : Nat)
    (u : up.length = 21) (c : tail.length = 28)
    (bu : Bounded up 5) (bc : Bounded (first :: tail) 10) :
    run (now + 416) now (.openStage 49) (up ++ (20 + first) :: tail) = .settled := by
  exact handoff_settles u c bu bc (by omega)

end Dreggference.RowService.Liveness
