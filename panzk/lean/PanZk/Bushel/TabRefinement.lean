import PanZk.Bushel.Examples

/-! # `PanZk.Bushel.TabRefinement` — the tab escrow bushel refines the two-phase adjudicator

There are three specifications of a tab escrow in this workshop: `TabEscrowBushel` here
(`PanZk.Bushel.Examples.tabStep`), the neutral adjudicator of `Qsag.Cred.TabAllowance`, and the
on-chain escrow of `Dreggference.TabEscrow`. The last two close an escrow in two phases: a
reclaim is initiated after the claim deadline, and finalized no earlier than a minimum number of
eras later. The bushel closes in one call, `expire`, that compares the verified era with
`expiry + grace`.

`Adj` and `adjStep` are the two-phase adjudicator the other two have in common, over `Nat`. Its
four invariants are proved for every trace of actions, accepted or not:

* `no_overpay`: the amount paid never exceeds the budget;
* `refund_conservation`: once refunded, paid plus refund is the budget;
* `monotone_watermark`: the amount paid never decreases;
* `public_challenge_window_before_reclaim`: a refund is preceded by an initiation after
  `expiry + grace` and a finalization at least `minGrace` eras after the initiation
  (`refund_needs_window`), so no trace whose finalizations all come before
  `expiry + grace + 1 + minGrace` refunds anything.

`tab_step_sim` is the simulation: with the abstraction relation `Abs`, every accepted step of the
bushel is matched by the adjudicator actions `absActions` gives it, all of which the adjudicator
accepts, and the deltas the step emits take out of the escrow exactly what the adjudicator's
outflow grows by. `settle` is one `claim`, `roll` one `extend`, and `expire` at verified era `E`
is `initiateReclaim (E - minGrace)` followed by `finalizeReclaim E`: the one-phase reclaim is the
two-phase reclaim whose challenge window `[E - minGrace, E]` has already passed, which the
verified era witnesses. A refused call is matched by no action. `tab_fold_refines` and
`tab_run_refines` extend this to journals and runs, and the four invariants then hold of the
bushel (`tab_no_overpay`, `tab_refund_conservation`, `tab_monotone_watermark`,
`tab_public_challenge_window_before_reclaim`, `tab_closed_run_pays_out_budget`).

## The abstraction map

`minGrace` is a parameter of the refinement; it needs `minGrace + 1 ≤ grace` of the bushel.

| adjudicator `Adj`       | `Examples.TabState`              | `Qsag.Cred.TabAllowance`, one allowance | `Dreggference.TabEscrow`               |
|-------------------------|----------------------------------|------------------------------------------|----------------------------------------|
| `budget`                | `budget.toNat`                   | `spec.cap = unitPrice * maxTicks`        | `maxTicks * unitPrice`                 |
| `paid`                  | `settled.toNat`                  | `highestClaimedTick * unitPrice`         | `paid = settledTick * unitPrice`       |
| `expiry`                | `expiry.toNat`                   | `spec.eraTtl`                            | `expirySlot`                           |
| `grace`                 | `grace.toNat - (minGrace + 1)`   | `spec.claimGrace`                        | `claimGraceSlots`                      |
| `minGrace`              | the parameter                    | `minClaimGrace`                          | `minGrace`                             |
| `reclaimAt`             | not stored: inside `expire`      | `reclaimInit`                            | `expiryInitiatedSlot`, `Status.expiring` |
| `refunded = some r`     | `closed ≠ 0`, `r = budget - settled` | closed with `CloseReason.expiredReclaim` | `Ledger.refunded = some r`             |
| `claim t`               | `settle t`                       | `payeeClaimVoucher`                      | `Action.claim`                         |
| `extend e`              | `roll e`                         | none                                     | none                                   |
| `initiateReclaim now`   | `expire`, first half             | `initiateReclaim`, `claimDeadline < era` | `Action.initiate`, `expirySlot + claimGraceSlots < now` |
| `finalizeReclaim now`   | `expire`, second half            | `finalizeReclaim`, `e0 + minClaimGrace ≤ era` | `Action.finalize`, `expiryInitiatedSlot + minGrace ≤ now` |

Both adjudicators use the strict comparison for initiation, and so does `adjStep`; this is the
`+ 1` in the bushel's `grace`. Both accept a claim while a reclaim is pending, and so does
`adjStep`.

What the map leaves out. The two adjudicators count ticks of a fixed unit price and authenticate
a claim by a PayWord preimage; the bushel counts amounts and authenticates a call by its
`AuthCtx`. `Dreggference.TabEscrow` bounds the size of one claim (`stepCap`) and
`Qsag.Cred.TabAllowance` also has a cooperative close, sub-tabs and a registry of budget
intervals; `Adj` has none of these. The adjudicators read the era from their own clock; here it
is the argument of the action. The two columns on the right are a reading of those files: the
`panzk` package does not import them, so only the first two columns are related by theorems in
this file.

## Lanes

The last section is about the multi-lane escrow of `Dreggference.TabLanes`, whose lanes change
payee while they are live. It stands apart from the refinement above: `Lane` and `laneStep` model
one lane and its handoff, and `handoff_preserves_budget_cap` and
`old_worker_guaranteed_earned_ticks_within_grace` are proved of that model for every trace. -/

namespace PanZk.Bushel.TabRefinement

open PanZk.Bushel.Examples

set_option autoImplicit false

/-! ## The two-phase adjudicator -/

/-- The adjudicator's record of one escrow. -/
structure Adj where
  budget : Nat
  /-- The watermark: the cumulative amount paid to the payee. -/
  paid : Nat
  expiry : Nat
  /-- The claim grace: no reclaim is initiated at or before `expiry + grace`. -/
  grace : Nat
  /-- The era the reclaim was initiated at, once it has been. -/
  reclaimAt : Option Nat
  /-- The amount returned to the payer, once the escrow is closed. -/
  refunded : Option Nat

/-- What can be submitted to the adjudicator. -/
inductive AdjAction where
  | claim (tick : Nat)
  | extend (newExpiry : Nat)
  | initiateReclaim (now : Nat)
  | finalizeReclaim (now : Nat)

/-- One action. A refused action leaves the record as it was. `minGrace` is the least number of
eras between the initiation of a reclaim and its finalization. -/
def adjStep (minGrace : Nat) (a : Adj) : AdjAction → Adj
  | .claim t =>
    if a.refunded = none ∧ a.paid < t ∧ t ≤ a.budget then { a with paid := t } else a
  | .extend e =>
    if a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry ≤ e then { a with expiry := e } else a
  | .initiateReclaim now =>
    if a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry + a.grace < now then
      { a with reclaimAt := some now }
    else a
  | .finalizeReclaim now =>
    match a.reclaimAt with
    | some t0 =>
      if a.refunded = none ∧ t0 + minGrace ≤ now then
        { a with refunded := some (a.budget - a.paid) }
      else a
    | none => a

/-- Every action of a trace, in order. -/
def adjRun (minGrace : Nat) (a : Adj) (acts : List AdjAction) : Adj :=
  acts.foldl (adjStep minGrace) a

/-- A freshly funded escrow. -/
def fresh (budget expiry grace : Nat) : Adj := ⟨budget, 0, expiry, grace, none, none⟩

/-- What has left the escrow: paid to the payee, plus refunded to the payer. -/
def Adj.outflow (a : Adj) : Nat := a.paid + a.refunded.getD 0

section Adjudicator

variable (m : Nat)

theorem adjStep_claim (a : Adj) (t : Nat) :
    adjStep m a (.claim t) =
      if a.refunded = none ∧ a.paid < t ∧ t ≤ a.budget then { a with paid := t } else a := rfl

theorem adjStep_extend (a : Adj) (e : Nat) :
    adjStep m a (.extend e) =
      if a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry ≤ e then { a with expiry := e }
      else a := rfl

theorem adjStep_initiate (a : Adj) (now : Nat) :
    adjStep m a (.initiateReclaim now) =
      if a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry + a.grace < now then
        { a with reclaimAt := some now }
      else a := rfl

theorem adjStep_finalize_none {a : Adj} (now : Nat) (h : a.reclaimAt = none) :
    adjStep m a (.finalizeReclaim now) = a := by
  simp [adjStep, h]

theorem adjStep_finalize_some {a : Adj} {t0 : Nat} (now : Nat) (h : a.reclaimAt = some t0) :
    adjStep m a (.finalizeReclaim now) =
      if a.refunded = none ∧ t0 + m ≤ now then { a with refunded := some (a.budget - a.paid) }
      else a := by
  simp [adjStep, h]

theorem adjRun_cons (a : Adj) (act : AdjAction) (acts : List AdjAction) :
    adjRun m a (act :: acts) = adjRun m (adjStep m a act) acts := rfl

theorem adjRun_append (a : Adj) (l₁ l₂ : List AdjAction) :
    adjRun m a (l₁ ++ l₂) = adjRun m (adjRun m a l₁) l₂ := by
  simp [adjRun, List.foldl_append]

/-- What every reachable record satisfies, for an escrow opened with budget `b`, expiry `e₀` and
claim grace `g`. -/
structure AdjInv (b e₀ g : Nat) (a : Adj) : Prop where
  budget : a.budget = b
  grace : a.grace = g
  paid_le : a.paid ≤ a.budget
  expiry_ge : e₀ ≤ a.expiry
  reclaim_late : ∀ t0, a.reclaimAt = some t0 → a.expiry + a.grace < t0
  refund : ∀ r, a.refunded = some r → a.paid + r = a.budget

theorem fresh_inv (b e₀ g : Nat) : AdjInv b e₀ g (fresh b e₀ g) :=
  ⟨rfl, rfl, Nat.zero_le _, Nat.le_refl _, fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem adjInv_step {b e₀ g : Nat} {a : Adj} (act : AdjAction) (hi : AdjInv b e₀ g a) :
    AdjInv b e₀ g (adjStep m a act) := by
  cases act with
  | claim t =>
    rw [adjStep_claim]
    by_cases hc : a.refunded = none ∧ a.paid < t ∧ t ≤ a.budget
    · rw [ite_eq_left hc]
      have hrefund : ∀ r, a.refunded = some r → t + r = a.budget := fun r hr => by
        rw [hc.1] at hr
        cases hr
      exact ⟨hi.budget, hi.grace, hc.2.2, hi.expiry_ge, hi.reclaim_late, hrefund⟩
    · rw [ite_eq_right hc]
      exact hi
  | extend e =>
    rw [adjStep_extend]
    by_cases hc : a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry ≤ e
    · rw [ite_eq_left hc]
      have hlate : ∀ t0, a.reclaimAt = some t0 → e + a.grace < t0 := fun t0 ht => by
        rw [hc.2.1] at ht
        cases ht
      exact ⟨hi.budget, hi.grace, hi.paid_le, Nat.le_trans hi.expiry_ge hc.2.2, hlate, hi.refund⟩
    · rw [ite_eq_right hc]
      exact hi
  | initiateReclaim now =>
    rw [adjStep_initiate]
    by_cases hc : a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry + a.grace < now
    · rw [ite_eq_left hc]
      have hlate : ∀ t0, some now = some t0 → a.expiry + a.grace < t0 := fun t0 ht => by
        cases ht
        exact hc.2.2
      exact ⟨hi.budget, hi.grace, hi.paid_le, hi.expiry_ge, hlate, hi.refund⟩
    · rw [ite_eq_right hc]
      exact hi
  | finalizeReclaim now =>
    cases hra : a.reclaimAt with
    | none =>
      rw [adjStep_finalize_none m now hra]
      exact hi
    | some t0 =>
      rw [adjStep_finalize_some m now hra]
      by_cases hc : a.refunded = none ∧ t0 + m ≤ now
      · rw [ite_eq_left hc]
        have hrefund : ∀ r, some (a.budget - a.paid) = some r → a.paid + r = a.budget :=
          fun r hr => by
            cases hr
            have := hi.paid_le
            omega
        exact ⟨hi.budget, hi.grace, hi.paid_le, hi.expiry_ge, hi.reclaim_late, hrefund⟩
      · rw [ite_eq_right hc]
        exact hi

theorem adjInv_run {b e₀ g : Nat} : ∀ (acts : List AdjAction) (a : Adj), AdjInv b e₀ g a →
    AdjInv b e₀ g (adjRun m a acts)
  | [], _, hi => hi
  | act :: acts, _, hi => adjInv_run acts _ (adjInv_step m act hi)

/-- **The adjudicator never overpays.** -/
theorem no_overpay (b e₀ g : Nat) (acts : List AdjAction) :
    (adjRun m (fresh b e₀ g) acts).paid ≤ b := by
  have hi := adjInv_run m acts _ (fresh_inv b e₀ g)
  have h := hi.paid_le
  rw [hi.budget] at h
  exact h

/-- **Refund conservation.** Once the escrow is refunded, what was paid plus the refund is the
budget. -/
theorem refund_conservation (b e₀ g : Nat) (acts : List AdjAction) (r : Nat)
    (h : (adjRun m (fresh b e₀ g) acts).refunded = some r) :
    (adjRun m (fresh b e₀ g) acts).paid + r = b := by
  have hi := adjInv_run m acts _ (fresh_inv b e₀ g)
  have h' := hi.refund r h
  rw [hi.budget] at h'
  exact h'

theorem adjStep_paid_le (a : Adj) (act : AdjAction) : a.paid ≤ (adjStep m a act).paid := by
  cases act with
  | claim t =>
    rw [adjStep_claim]
    by_cases hc : a.refunded = none ∧ a.paid < t ∧ t ≤ a.budget
    · rw [ite_eq_left hc]
      exact Nat.le_of_lt hc.2.1
    · rw [ite_eq_right hc]
      exact Nat.le_refl _
  | extend e =>
    rw [adjStep_extend]
    split <;> exact Nat.le_refl _
  | initiateReclaim now =>
    rw [adjStep_initiate]
    split <;> exact Nat.le_refl _
  | finalizeReclaim now =>
    cases hra : a.reclaimAt with
    | none =>
      rw [adjStep_finalize_none m now hra]
      exact Nat.le_refl _
    | some t0 =>
      rw [adjStep_finalize_some m now hra]
      split <;> exact Nat.le_refl _

/-- **The watermark is monotone.** No trace of actions lowers the amount paid. -/
theorem monotone_watermark : ∀ (acts : List AdjAction) (a : Adj), a.paid ≤ (adjRun m a acts).paid
  | [], _ => Nat.le_refl _
  | act :: acts, a => Nat.le_trans (adjStep_paid_le m a act) (monotone_watermark acts _)

/-- An action other than a finalization refunds nothing. -/
theorem adjStep_refunded_of_not_finalize (a : Adj) (act : AdjAction)
    (h : ∀ now, act ≠ .finalizeReclaim now) : (adjStep m a act).refunded = a.refunded := by
  cases act with
  | claim t =>
    rw [adjStep_claim]
    split <;> rfl
  | extend e =>
    rw [adjStep_extend]
    split <;> rfl
  | initiateReclaim now =>
    rw [adjStep_initiate]
    split <;> rfl
  | finalizeReclaim now => exact absurd rfl (h now)

/-- **A refund needs its window.** If a trace refunds an escrow that was open, the trace contains
a finalization at an era `now` such that a reclaim had been initiated at some `t0` after
`e₀ + g`, and `now` is at least `minGrace` eras after `t0`. -/
theorem refund_needs_window {b e₀ g : Nat} : ∀ (acts : List AdjAction) (a : Adj),
    AdjInv b e₀ g a → a.refunded = none → ∀ r, (adjRun m a acts).refunded = some r →
      ∃ t0 now, AdjAction.finalizeReclaim now ∈ acts ∧ e₀ + g < t0 ∧ t0 + m ≤ now
  | [], a, _, hnone, r, h => by
    have h' : a.refunded = some r := h
    rw [hnone] at h'
    cases h'
  | act :: acts, a, hi, hnone, r, h => by
    rw [adjRun_cons] at h
    cases hr' : (adjStep m a act).refunded with
    | none =>
      obtain ⟨t0, now, hmem, h1, h2⟩ :=
        refund_needs_window acts _ (adjInv_step m act hi) hr' r h
      exact ⟨t0, now, List.mem_cons_of_mem _ hmem, h1, h2⟩
    | some r1 =>
      cases act with
      | claim t =>
        rw [adjStep_refunded_of_not_finalize m a _ (fun _ e => by cases e), hnone] at hr'
        cases hr'
      | extend e =>
        rw [adjStep_refunded_of_not_finalize m a _ (fun _ e => by cases e), hnone] at hr'
        cases hr'
      | initiateReclaim now =>
        rw [adjStep_refunded_of_not_finalize m a _ (fun _ e => by cases e), hnone] at hr'
        cases hr'
      | finalizeReclaim now =>
        cases hra : a.reclaimAt with
        | none =>
          rw [adjStep_finalize_none m now hra, hnone] at hr'
          cases hr'
        | some t0 =>
          rw [adjStep_finalize_some m now hra] at hr'
          by_cases hc : a.refunded = none ∧ t0 + m ≤ now
          · have hl := hi.reclaim_late t0 hra
            have he := hi.expiry_ge
            have hgr := hi.grace
            exact ⟨t0, now, List.mem_cons_self, by omega, hc.2⟩
          · rw [ite_eq_right hc, hnone] at hr'
            cases hr'

/-- A finalization that names an era before `bound`; other actions are unconstrained. -/
def AdjAction.FinalizesBefore (bound : Nat) : AdjAction → Prop
  | .finalizeReclaim now => now < bound
  | _ => True

/-- **The public challenge window comes before the reclaim.** While every finalization names an
era before `e₀ + g + 1 + minGrace`, no trace of claims, extensions, initiations and
finalizations refunds anything. -/
theorem public_challenge_window_before_reclaim (b e₀ g : Nat) (acts : List AdjAction)
    (hall : ∀ act ∈ acts, AdjAction.FinalizesBefore (e₀ + g + 1 + m) act) :
    (adjRun m (fresh b e₀ g) acts).refunded = none := by
  cases h : (adjRun m (fresh b e₀ g) acts).refunded with
  | none => rfl
  | some r =>
    obtain ⟨t0, now, hmem, h1, h2⟩ := refund_needs_window m acts _ (fresh_inv b e₀ g) rfl r h
    have hb : now < e₀ + g + 1 + m := hall _ hmem
    omega

end Adjudicator

/-! ## The simulation -/

/-- The abstraction relation between a state of the tab escrow bushel and a record of the
adjudicator with minimum challenge window `m`. -/
structure Abs (m : Nat) (s : TabState) (a : Adj) : Prop where
  budget : a.budget = s.budget.toNat
  paid : a.paid = s.settled.toNat
  expiry : a.expiry = s.expiry.toNat
  grace : a.grace + (m + 1) = s.grace.toNat
  open_ : s.closed = 0#64 → a.reclaimAt = none ∧ a.refunded = none
  closed : s.closed ≠ 0#64 → a.refunded = some (s.budget.toNat - s.settled.toNat)

/-- The adjudicator actions of one accepted call of the bushel. -/
def absActions (m : Nat) (c : AuthCtx) : TabOp → List AdjAction
  | .settle t => [.claim t.toNat]
  | .roll e => [.extend e.toNat]
  | .expire => [.initiateReclaim (c.verifiedEra.toNat - m), .finalizeReclaim c.verifiedEra.toNat]

/-- The adjudicator's record of the escrow opened with parameters `p`. -/
def adjOf (m : Nat) (p : TabParams) : Adj :=
  fresh p.budget.toNat p.expiry.toNat (p.grace.toNat - (m + 1))

theorem abs_init (m : Nat) (p : TabParams) (hg : m + 1 ≤ p.grace.toNat) :
    Abs m (TabEscrowBushel.init p) (adjOf m p) :=
  ⟨rfl, rfl, rfl, by show p.grace.toNat - (m + 1) + (m + 1) = p.grace.toNat; omega,
    fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

/-- **One accepted step of the bushel is its adjudicator actions.** From related states, the
adjudicator run on the actions of an accepted call ends in a record related to the new state,
and the deltas of the step take out of the escrow what the adjudicator's outflow grew by. -/
theorem tab_step_sim (m : Nat) (c : AuthCtx) (p : TabParams) (s s' : TabState) (o : TabOp)
    (ds : DeltaVec) (a : Adj) (hi : TabInv p s) (hr : Abs m s a)
    (h : tabStep c s o = .accepted (s', ds)) :
    Abs m s' (adjRun m a (absActions m c o)) ∧
      DeltaVec.net ds p.asset + ((adjRun m a (absActions m c o)).outflow : Int) =
        (a.outflow : Int) := by
  cases o with
  | settle tick =>
    have hpay := tab_settle_pays_exactly c p s s' tick ds hi h
    obtain ⟨_, _, hc, ht, hb, _, _, rfl, rfl⟩ := tabStep_settle_accepted h
    obtain ⟨_, hrf⟩ := hr.open_ hc
    have hpaid := hr.paid
    have hcond : a.refunded = none ∧ a.paid < tick.toNat ∧ tick.toNat ≤ a.budget :=
      ⟨hrf, by rw [hr.paid]; exact ht, by rw [hr.budget]; exact hb⟩
    have hrun : adjRun m a (absActions m c (.settle tick)) = { a with paid := tick.toNat } := by
      show adjStep m a (.claim tick.toNat) = _
      rw [adjStep_claim, ite_eq_left hcond]
    rw [hrun, hpay]
    refine ⟨⟨hr.budget, rfl, hr.expiry, hr.grace, fun h0 => hr.open_ h0, fun h0 => absurd hc h0⟩,
      ?_⟩
    simp only [Adj.outflow, hrf, Option.getD_none]
    omega
  | roll e =>
    obtain ⟨_, hc, he, rfl, rfl⟩ := tabStep_roll_accepted h
    obtain ⟨hra, hrf⟩ := hr.open_ hc
    have hcond : a.refunded = none ∧ a.reclaimAt = none ∧ a.expiry ≤ e.toNat :=
      ⟨hrf, hra, by rw [hr.expiry]; exact he⟩
    have hrun : adjRun m a (absActions m c (.roll e)) = { a with expiry := e.toNat } := by
      show adjStep m a (.extend e.toNat) = _
      rw [adjStep_extend, ite_eq_left hcond]
    rw [hrun]
    refine ⟨⟨hr.budget, hr.paid, rfl, hr.grace, fun h0 => hr.open_ h0, fun h0 => absurd hc h0⟩, ?_⟩
    simp only [DeltaVec.net_nil, Adj.outflow]
    omega
  | expire =>
    obtain ⟨_, hc, hge, hgr, rfl, rfl⟩ := tabStep_expire_accepted h
    obtain ⟨hra, hrf⟩ := hr.open_ hc
    obtain ⟨h1a, h2a, _, _, _, _, h7⟩ := hi
    have hsub : (c.verifiedEra - s.expiry).toNat = c.verifiedEra.toNat - s.expiry.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
    rw [hsub] at hgr
    have hgrace := hr.grace
    have hexp := hr.expiry
    have hbud := hr.budget
    have hpaid := hr.paid
    have hinit : adjStep m a (.initiateReclaim (c.verifiedEra.toNat - m)) =
        { a with reclaimAt := some (c.verifiedEra.toNat - m) } := by
      rw [adjStep_initiate, ite_eq_left ⟨hrf, hra, by omega⟩]
    have hfin : adjStep m { a with reclaimAt := some (c.verifiedEra.toNat - m) }
        (.finalizeReclaim c.verifiedEra.toNat) =
        { a with reclaimAt := some (c.verifiedEra.toNat - m),
                 refunded := some (a.budget - a.paid) } := by
      rw [adjStep_finalize_some m (t0 := c.verifiedEra.toNat - m) _ rfl,
        ite_eq_left ⟨hrf, by omega⟩]
    have hrun : adjRun m a (absActions m c .expire) =
        { a with reclaimAt := some (c.verifiedEra.toNat - m),
                 refunded := some (a.budget - a.paid) } := by
      show adjStep m (adjStep m a (.initiateReclaim (c.verifiedEra.toNat - m)))
        (.finalizeReclaim c.verifiedEra.toNat) = _
      rw [hinit, hfin]
    have hsb : (s.budget - s.settled).toNat = s.budget.toNat - s.settled.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr h7)
    have hlt : (s.budget - s.settled).toNat < 2 ^ 63 := by
      have hbl := p.budget_lt
      rw [← h2a] at hbl
      omega
    have hnet : DeltaVec.net [⟨s.asset, 0#64 - (s.budget - s.settled)⟩] p.asset =
        -((s.budget.toNat - s.settled.toNat : Nat) : Int) := by
      show (if s.asset = p.asset then (0#64 - (s.budget - s.settled)).toInt else 0) + 0 = _
      simp only [h1a, eq_self, ↓reduceIte, Int.add_zero]
      rw [toInt_zero_sub _ hlt, hsb]
    rw [hrun, hnet]
    refine ⟨⟨hr.budget, hr.paid, hr.expiry, hr.grace,
      fun h0 => absurd (show (1#64 : BitVec 64) = 0#64 from h0) (by decide),
      fun _ => by
        show some (a.budget - a.paid) = some (s.budget.toNat - s.settled.toNat)
        rw [hr.budget, hr.paid]⟩, ?_⟩
    simp only [Adj.outflow, hrf, Option.getD_none, Option.getD_some]
    omega

/-- The adjudicator trace of a journal: the actions of the accepted calls, in order. A refused
call contributes none. -/
def absTrace (m : Nat) : TabState → List TabEscrowBushel.Call → List AdjAction
  | _, [] => []
  | s, x :: xs =>
    match tabStep x.1 s x.2 with
    | .accepted r => absActions m x.1 x.2 ++ absTrace m r.1 xs
    | .refused _ => absTrace m s xs

/-- **A journal of the bushel is a trace of the adjudicator.** Whatever calls are submitted,
accepted or refused, the state the journal ends in is related to the record the adjudicator
reaches on the journal's trace. -/
theorem tab_fold_refines (m : Nat) (p : TabParams) :
    ∀ (xs : List TabEscrowBushel.Call) (s : TabState) (a : Adj), TabInv p s → Abs m s a →
      TabInv p (TabEscrowBushel.fold p s xs) ∧
        Abs m (TabEscrowBushel.fold p s xs) (adjRun m a (absTrace m s xs))
  | [], _, _, hi, hr => ⟨hi, hr⟩
  | (c, o) :: xs, s, a, hi, hr => by
    rw [BushelSpec.fold_cons]
    cases h : tabStep c s o with
    | accepted r =>
      obtain ⟨s', ds⟩ := r
      have hn : TabEscrowBushel.next p (c, o) s = s' :=
        BushelSpec.next_accepted TabEscrowBushel (p := p) h
      have ht : absTrace m s ((c, o) :: xs) = absActions m c o ++ absTrace m s' xs := by
        simp only [absTrace, h]
      rw [hn, ht, adjRun_append]
      exact tab_fold_refines m p xs s' _ (tabInv_step c p s o s' ds hi h)
        (tab_step_sim m c p s s' o ds a hi hr h).1
    | refused r =>
      have hn : TabEscrowBushel.next p (c, o) s = s :=
        BushelSpec.next_refused TabEscrowBushel (p := p) h
      have ht : absTrace m s ((c, o) :: xs) = absTrace m s xs := by
        simp only [absTrace, h]
      rw [hn, ht]
      exact tab_fold_refines m p xs s a hi hr

/-- **A run of the bushel is a trace of the adjudicator, delta for delta.** The deltas of a run
of accepted calls take out of the escrow exactly what the adjudicator's outflow grew by. -/
theorem tab_run_refines (m : Nat) (p : TabParams) :
    ∀ (os : List TabEscrowBushel.Call) (s : TabState) (a : Adj) (s' : TabState) (ds : DeltaVec),
      TabInv p s → Abs m s a → TabEscrowBushel.run p s os = some (s', ds) →
      Abs m s' (adjRun m a (absTrace m s os)) ∧
        DeltaVec.net ds p.asset + ((adjRun m a (absTrace m s os)).outflow : Int) =
          (a.outflow : Int)
  | [], s, a, s', ds, _, hr, h => by
    simp only [BushelSpec.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hr, by simp [absTrace, adjRun]⟩
  | (c, o) :: os, s, a, s', ds, hi, hr, h => by
    simp only [BushelSpec.run] at h
    cases hs : TabEscrowBushel.step? c p s o with
    | none => simp [hs] at h
    | some r =>
      obtain ⟨s1, d1⟩ := r
      simp only [hs] at h
      cases hrun : TabEscrowBushel.run p s1 os with
      | none => simp [hrun] at h
      | some r2 =>
        obtain ⟨s2, d2⟩ := r2
        simp only [hrun, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hstep : tabStep c s o = .accepted (s1, d1) := TabEscrowBushel.step?_eq_some.mp hs
        obtain ⟨hr1, ho1⟩ := tab_step_sim m c p s s1 o d1 a hi hr hstep
        have ht : absTrace m s ((c, o) :: os) = absActions m c o ++ absTrace m s1 os := by
          simp only [absTrace, hstep]
        obtain ⟨hr2, ho2⟩ := tab_run_refines m p os s1 _ s2 d2
          (tabInv_step c p s o s1 d1 hi hstep) hr1 hrun
        rw [ht, adjRun_append]
        refine ⟨hr2, ?_⟩
        rw [DeltaVec.net_append]
        omega

/-! ## The adjudicator's invariants, of the bushel -/

section Transfer

variable (m : Nat) (p : TabParams) (hg : m + 1 ≤ p.grace.toNat)

include hg

/-- **`no_overpay`, of the bushel.** In the state any journal ends in, the amount settled is at
most the budget: it is the adjudicator's watermark, which never exceeds the budget. -/
theorem tab_no_overpay (xs : List TabEscrowBushel.Call) :
    (TabEscrowBushel.fold p (TabEscrowBushel.init p) xs).settled.toNat ≤ p.budget.toNat := by
  obtain ⟨_, hr⟩ := tab_fold_refines m p xs _ _ (tabInv_init p) (abs_init m p hg)
  rw [← hr.paid]
  exact no_overpay m _ _ _ _

/-- **`refund_conservation`, of the bushel.** When a journal ends closed, the adjudicator has
refunded, and the amount settled plus the refund is the budget. -/
theorem tab_refund_conservation (xs : List TabEscrowBushel.Call)
    (hclosed : (TabEscrowBushel.fold p (TabEscrowBushel.init p) xs).closed ≠ 0#64) :
    ∃ r, (adjRun m (adjOf m p) (absTrace m (TabEscrowBushel.init p) xs)).refunded = some r ∧
      (TabEscrowBushel.fold p (TabEscrowBushel.init p) xs).settled.toNat + r =
        p.budget.toNat := by
  obtain ⟨_, hr⟩ := tab_fold_refines m p xs _ _ (tabInv_init p) (abs_init m p hg)
  have hrf := hr.closed hclosed
  have hcons : (adjRun m (adjOf m p) (absTrace m (TabEscrowBushel.init p) xs)).paid + _ =
      p.budget.toNat := refund_conservation m _ _ _ _ _ hrf
  rw [hr.paid] at hcons
  exact ⟨_, hrf, hcons⟩

/-- **`monotone_watermark`, of the bushel.** Extending a journal never lowers the amount
settled. -/
theorem tab_monotone_watermark (xs ys : List TabEscrowBushel.Call) :
    (TabEscrowBushel.fold p (TabEscrowBushel.init p) xs).settled.toNat ≤
      (TabEscrowBushel.fold p (TabEscrowBushel.init p) (xs ++ ys)).settled.toNat := by
  obtain ⟨hi₁, hr₁⟩ := tab_fold_refines m p xs _ _ (tabInv_init p) (abs_init m p hg)
  obtain ⟨_, hr₂⟩ := tab_fold_refines m p ys _ _ hi₁ hr₁
  have happ : TabEscrowBushel.fold p (TabEscrowBushel.init p) (xs ++ ys) =
      TabEscrowBushel.fold p (TabEscrowBushel.fold p (TabEscrowBushel.init p) xs) ys := by
    simp [BushelSpec.fold, List.foldl_append]
  rw [happ, ← hr₁.paid, ← hr₂.paid]
  exact monotone_watermark m _ _

/-- **`public_challenge_window_before_reclaim`, of the bushel.** When a journal ends closed, its
adjudicator trace contains a finalization at an era `now` with `expiry + grace ≤ now`, preceded
by an initiation at some `t0` that is at least `m` eras before `now` and after the adjudicator's
claim deadline. The era of a finalization in the trace is the verified era of an accepted
`expire`. -/
theorem tab_public_challenge_window_before_reclaim (xs : List TabEscrowBushel.Call)
    (hclosed : (TabEscrowBushel.fold p (TabEscrowBushel.init p) xs).closed ≠ 0#64) :
    ∃ t0 now, AdjAction.finalizeReclaim now ∈ absTrace m (TabEscrowBushel.init p) xs ∧
      p.expiry.toNat + (p.grace.toNat - (m + 1)) < t0 ∧ t0 + m ≤ now ∧
      p.expiry.toNat + p.grace.toNat ≤ now := by
  obtain ⟨_, hr⟩ := tab_fold_refines m p xs _ _ (tabInv_init p) (abs_init m p hg)
  obtain ⟨t0, now, hmem, h1, h2⟩ := refund_needs_window m _ _ (fresh_inv _ _ _) rfl _
    (hr.closed hclosed)
  exact ⟨t0, now, hmem, h1, h2, by omega⟩

/-- **A closed run pays out exactly the budget.** The deltas of a run that ends closed sum, on
the escrow's asset, to minus the budget: the payee received what was settled and the payer the
rest. -/
theorem tab_closed_run_pays_out_budget (os : List TabEscrowBushel.Call) (s' : TabState)
    (ds : DeltaVec) (h : TabEscrowBushel.run p (TabEscrowBushel.init p) os = some (s', ds))
    (hclosed : s'.closed ≠ 0#64) : DeltaVec.net ds p.asset = -(p.budget.toNat : Int) := by
  obtain ⟨hr, ho⟩ := tab_run_refines m p os _ _ s' ds (tabInv_init p) (abs_init m p hg) h
  have hrf := hr.closed hclosed
  have hcons := refund_conservation m _ _ _ _ _ hrf
  have hout : (adjRun m (adjOf m p) (absTrace m (TabEscrowBushel.init p) os)).outflow =
      p.budget.toNat := by
    simp only [Adj.outflow, hrf, Option.getD_some]
    exact hcons
  have h0 : (adjOf m p).outflow = 0 := rfl
  rw [hout, h0] at ho
  omega

/-- An open run has paid out exactly what was settled. -/
theorem tab_open_run_pays_out_settled (os : List TabEscrowBushel.Call) (s' : TabState)
    (ds : DeltaVec) (h : TabEscrowBushel.run p (TabEscrowBushel.init p) os = some (s', ds))
    (hopen : s'.closed = 0#64) : DeltaVec.net ds p.asset = -(s'.settled.toNat : Int) := by
  obtain ⟨hr, ho⟩ := tab_run_refines m p os _ _ s' ds (tabInv_init p) (abs_init m p hg) h
  have hrf := (hr.open_ hopen).2
  have hpaid := hr.paid
  have hout : (adjRun m (adjOf m p) (absTrace m (TabEscrowBushel.init p) os)).outflow =
      s'.settled.toNat := by
    simp only [Adj.outflow, hrf, Option.getD_none]
    omega
  have h0 : (adjOf m p).outflow = 0 := rfl
  rw [hout, h0] at ho
  omega

end Transfer

/-! ## Lanes: handing a chain from one worker to the next

`Dreggference.TabLanes` (`dreggference-wire::tab_lanes`) splits one deposit into lanes. A lane is
a tab of its own in ticks, except that its payee can change: the payer names a next worker
(`startHandoff`), the current worker keeps being paid for `g` slots (or until it `release`s), and
only then does `finalizeHandoff` make the next worker the payee, of the same chain at the tick
it has settled. A claim pays whoever is active when it lands.

`Lane` and `laneStep` are that state machine over `Nat`, with workers numbered and a ghost
ledger `earned` of the ticks paid to each. As for `Adj`, the clock is the argument of the
action, a refused action leaves the lane as it was, and the size bound on one claim is left out.
The payer's authority (a hash-chain preimage revealed against an aged commitment) is not
modelled: `bind` and `startHandoff` stand for actions the payer authorized, and the theorems
hold for every sequence of them, so they hold against a payer that colludes with any worker.

* `lane_no_overdraft`, `lane_remainder_conservation`: a lane settles at most its budget, and the
  budget is what it settled plus what is left to refund.
* `handoff_preserves_budget_cap`: if a handoff is finalized when the lane has settled `c`, then
  from then on no worker, the new one included, is paid more than `maxTicks - c` further ticks.
* `old_worker_guaranteed_earned_ticks_within_grace`: while the grace of a handoff started at
  `t₀` has not run and the old worker has not released, the old worker stays the payee whatever
  else is submitted, every tick settled is paid to it, and a claim of any tick it holds is
  settled. -/

/-- One lane, in ticks. -/
structure Lane where
  maxTicks : Nat
  /-- The watermark: the highest tick settled, by any worker. -/
  settled : Nat
  /-- The worker claims pay, once the lane is bound. -/
  active : Option Nat
  /-- The pending handoff: the next worker, and the slot the handoff started at. -/
  pending : Option (Nat × Nat)
  /-- Whether the active worker waived the rest of the pending handoff's grace. -/
  released : Bool
  /-- Ghost ledger: the ticks paid to each worker. -/
  earned : Nat → Nat

/-- What can be submitted for a lane. -/
inductive LaneAction where
  | bind (worker : Nat)
  | claim (tick : Nat)
  | startHandoff (worker now : Nat)
  | release (signer : Nat)
  | finalizeHandoff (now : Nat)

/-- The ledger after paying `d` ticks to `w`. -/
def laneCredit (earned : Nat → Nat) (w d : Nat) : Nat → Nat :=
  fun x => if x = w then earned x + d else earned x

/-- One action. `g` is the grace, in slots, between the start of a handoff and the earliest
finalization the active worker has not released. -/
def laneStep (g : Nat) (s : Lane) : LaneAction → Lane
  | .bind w =>
    match s.active with
    | none => { s with active := some w }
    | some _ => s
  | .claim t =>
    match s.active with
    | some w =>
      if s.settled < t ∧ t ≤ s.maxTicks then
        { s with settled := t, earned := laneCredit s.earned w (t - s.settled) }
      else s
    | none => s
  | .startHandoff w now =>
    match s.active with
    | some a =>
      if w = a then { s with pending := none, released := false }
      else { s with pending := some (w, now), released := false }
    | none => s
  | .release signer =>
    match s.active, s.pending with
    | some a, some _ => if signer = a then { s with released := true } else s
    | _, _ => s
  | .finalizeHandoff now =>
    match s.pending with
    | some (w, t0) =>
      if s.released = true ∨ t0 + g ≤ now then
        { s with active := some w, pending := none, released := false }
      else s
    | none => s

/-- Every action of a trace, in order. -/
def laneRun (g : Nat) (s : Lane) (acts : List LaneAction) : Lane :=
  acts.foldl (laneStep g) s

/-- A freshly opened lane: unbound, nothing settled, nobody paid. -/
def freshLane (maxTicks : Nat) : Lane := ⟨maxTicks, 0, none, none, false, fun _ => 0⟩

section Lanes

variable (g : Nat)

theorem laneRun_cons (s : Lane) (act : LaneAction) (acts : List LaneAction) :
    laneRun g s (act :: acts) = laneRun g (laneStep g s act) acts := rfl

/-- A claim, of a bound lane. -/
theorem laneStep_claim_some {s : Lane} {w : Nat} (t : Nat) (h : s.active = some w) :
    laneStep g s (.claim t) =
      if s.settled < t ∧ t ≤ s.maxTicks then
        { s with settled := t, earned := laneCredit s.earned w (t - s.settled) }
      else s := by
  simp [laneStep, h]

theorem laneStep_claim_none {s : Lane} (t : Nat) (h : s.active = none) :
    laneStep g s (.claim t) = s := by
  simp [laneStep, h]

/-- An action other than a claim settles nothing and pays nobody. -/
theorem laneStep_ledger_of_not_claim (s : Lane) (act : LaneAction)
    (h : ∀ t, act ≠ .claim t) :
    (laneStep g s act).settled = s.settled ∧ (laneStep g s act).earned = s.earned ∧
      (laneStep g s act).maxTicks = s.maxTicks := by
  cases act with
  | claim t => exact absurd rfl (h t)
  | bind w => simp only [laneStep]; split <;> exact ⟨rfl, rfl, rfl⟩
  | startHandoff w now =>
    simp only [laneStep]
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | release signer =>
    simp only [laneStep]
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | finalizeHandoff now =>
    simp only [laneStep]
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- What one action does to the ledger: the budget is fixed, the watermark stays inside it and
does not fall, and no worker is paid more than the watermark rises. -/
theorem laneStep_ledger (s : Lane) (act : LaneAction) (hi : s.settled ≤ s.maxTicks) (w : Nat) :
    (laneStep g s act).maxTicks = s.maxTicks ∧
      (laneStep g s act).settled ≤ s.maxTicks ∧
      s.settled ≤ (laneStep g s act).settled ∧
      (laneStep g s act).earned w + s.settled ≤ s.earned w + (laneStep g s act).settled := by
  by_cases hc : ∃ t, act = .claim t
  · obtain ⟨t, rfl⟩ := hc
    cases ha : s.active with
    | none =>
      rw [laneStep_claim_none g t ha]
      exact ⟨rfl, hi, Nat.le_refl _, Nat.le_refl _⟩
    | some a =>
      rw [laneStep_claim_some g t ha]
      by_cases hcond : s.settled < t ∧ t ≤ s.maxTicks
      · rw [ite_eq_left hcond]
        refine ⟨rfl, hcond.2, Nat.le_of_lt hcond.1, ?_⟩
        show laneCredit s.earned a (t - s.settled) w + s.settled ≤ s.earned w + t
        unfold laneCredit
        by_cases hw : w = a
        · rw [ite_eq_left hw]; omega
        · rw [ite_eq_right hw]; omega
      · rw [ite_eq_right hcond]
        exact ⟨rfl, hi, Nat.le_refl _, Nat.le_refl _⟩
  · have hn : ∀ t, act ≠ .claim t := fun t ht => hc ⟨t, ht⟩
    obtain ⟨h1, h2, h3⟩ := laneStep_ledger_of_not_claim g s act hn
    rw [h1, h2, h3]
    exact ⟨rfl, hi, Nat.le_refl _, Nat.le_refl _⟩

/-- `laneStep_ledger`, of a trace. -/
theorem laneRun_ledger (w : Nat) : ∀ (acts : List LaneAction) (s : Lane),
    s.settled ≤ s.maxTicks →
    (laneRun g s acts).maxTicks = s.maxTicks ∧
      (laneRun g s acts).settled ≤ s.maxTicks ∧
      s.settled ≤ (laneRun g s acts).settled ∧
      (laneRun g s acts).earned w + s.settled ≤ s.earned w + (laneRun g s acts).settled
  | [], _, hi => ⟨rfl, hi, Nat.le_refl _, Nat.le_refl _⟩
  | act :: acts, s, hi => by
    obtain ⟨h1, h2, h3, h4⟩ := laneStep_ledger g s act hi w
    have hi' : (laneStep g s act).settled ≤ (laneStep g s act).maxTicks := by rw [h1]; exact h2
    obtain ⟨k1, k2, k3, k4⟩ := laneRun_ledger w acts (laneStep g s act) hi'
    rw [laneRun_cons]
    rw [h1] at k1 k2
    exact ⟨k1, k2, Nat.le_trans h3 k3, by omega⟩

/-- **A lane never overdraws.** Whatever is submitted, in whatever order and for however many
workers, the ticks settled never exceed the lane's budget. -/
theorem lane_no_overdraft (m : Nat) (acts : List LaneAction) :
    (laneRun g (freshLane m) acts).settled ≤ m :=
  (laneRun_ledger g 0 acts (freshLane m) (Nat.zero_le _)).2.1

/-- **Remainder conservation.** The budget is what the lane settled plus the remainder its
expiry refunds. -/
theorem lane_remainder_conservation (m : Nat) (acts : List LaneAction) :
    (laneRun g (freshLane m) acts).settled +
      ((laneRun g (freshLane m) acts).maxTicks - (laneRun g (freshLane m) acts).settled) = m := by
  obtain ⟨h1, h2, _, _⟩ := laneRun_ledger g 0 acts (freshLane m) (Nat.zero_le _)
  have hm : (freshLane m).maxTicks = m := rfl
  omega

/-- A worker is never paid more than the lane has settled. -/
theorem lane_earned_le_settled (m : Nat) (acts : List LaneAction) (w : Nat) :
    (laneRun g (freshLane m) acts).earned w ≤ (laneRun g (freshLane m) acts).settled := by
  obtain ⟨_, _, _, h4⟩ := laneRun_ledger g w acts (freshLane m) (Nat.zero_le _)
  have h0 : (freshLane m).earned w = 0 := rfl
  have hs : (freshLane m).settled = 0 := rfl
  omega

/-- A finalization the lane accepts makes the pending worker the payee. -/
theorem laneStep_finalize_active {s : Lane} {b t0 : Nat} (now : Nat)
    (hp : s.pending = some (b, t0)) (hr : s.released = true ∨ t0 + g ≤ now) :
    (laneStep g s (.finalizeHandoff now)).active = some b := by
  simp [laneStep, hp, hr]

/-- **A handoff preserves the budget cap.** Let a lane have settled `c = s.settled` of its
`maxTicks` when a handoff is finalized. Whatever is submitted afterwards, every worker, and so
the one the handoff made the payee (`laneStep_finalize_active`), is paid at most `maxTicks - c`
ticks beyond what it had been paid before: the new worker's budget is the unspent remainder,
and no sequence of handoffs lets a payer and a colluding worker draw on what an earlier worker
settled. -/
theorem handoff_preserves_budget_cap (s : Lane) (hi : s.settled ≤ s.maxTicks) (now : Nat)
    (acts : List LaneAction) (w : Nat) :
    (laneRun g (laneStep g s (.finalizeHandoff now)) acts).earned w
      ≤ s.earned w + (s.maxTicks - s.settled) := by
  obtain ⟨h1, h2, h3⟩ :=
    laneStep_ledger_of_not_claim g s (.finalizeHandoff now) (fun t ht => by cases ht)
  have hi' : (laneStep g s (.finalizeHandoff now)).settled ≤
      (laneStep g s (.finalizeHandoff now)).maxTicks := by rw [h1, h3]; exact hi
  obtain ⟨_, k2, _, k4⟩ := laneRun_ledger g w acts _ hi'
  rw [h3] at k2
  rw [h1, h2] at k4
  omega

/-- An action that leaves the grace of a handoff started at `t₀` to the active worker `a`: a
finalization before the grace has run, a handoff restarted no earlier than `t₀`, a release
signed by anyone but `a`, or anything else. -/
def LaneAction.RespectsGrace (a t₀ g : Nat) : LaneAction → Prop
  | .finalizeHandoff now => now < t₀ + g
  | .startHandoff _ now => t₀ ≤ now
  | .release signer => signer ≠ a
  | .bind _ => True
  | .claim _ => True

/-- What holds of a lane throughout the grace of its active worker `a`. -/
structure InGrace (a t₀ : Nat) (s : Lane) : Prop where
  active : s.active = some a
  unreleased : s.released = false
  started : ∀ w t, s.pending = some (w, t) → t₀ ≤ t

theorem inGrace_step {a t₀ : Nat} {s : Lane} (act : LaneAction) (hj : InGrace a t₀ s)
    (hr : act.RespectsGrace a t₀ g) : InGrace a t₀ (laneStep g s act) := by
  obtain ⟨hact, hrel, hst⟩ := hj
  cases act with
  | bind w =>
    have : laneStep g s (.bind w) = s := by simp [laneStep, hact]
    rw [this]; exact ⟨hact, hrel, hst⟩
  | claim t =>
    rw [laneStep_claim_some g t hact]
    split
    · exact ⟨hact, hrel, hst⟩
    · exact ⟨hact, hrel, hst⟩
  | startHandoff w now =>
    have hnow : t₀ ≤ now := hr
    by_cases hw : w = a
    · have : laneStep g s (.startHandoff w now) = { s with pending := none, released := false } := by
        simp [laneStep, hact, hw]
      rw [this]
      exact ⟨hact, rfl, fun w' t h => by cases h⟩
    · have : laneStep g s (.startHandoff w now) =
          { s with pending := some (w, now), released := false } := by
        simp [laneStep, hact, hw]
      rw [this]
      refine ⟨hact, rfl, fun w' t h => ?_⟩
      have h' : some (w, now) = some (w', t) := h
      cases h'
      exact hnow
  | release signer =>
    have hne : signer ≠ a := hr
    have : laneStep g s (.release signer) = s := by
      cases hp : s.pending with
      | none => simp [laneStep, hact, hp]
      | some p => simp [laneStep, hact, hp, hne]
    rw [this]; exact ⟨hact, hrel, hst⟩
  | finalizeHandoff now =>
    have hlt : now < t₀ + g := hr
    have : laneStep g s (.finalizeHandoff now) = s := by
      cases hp : s.pending with
      | none => simp [laneStep, hp]
      | some p =>
        obtain ⟨w, t⟩ := p
        have ht : t₀ ≤ t := hst w t hp
        have hno : ¬ (s.released = true ∨ t + g ≤ now) := by
          rw [hrel]
          intro h
          cases h with
          | inl h => cases h
          | inr h => omega
        simp [laneStep, hp, hno]
    rw [this]; exact ⟨hact, hrel, hst⟩

/-- While `a` is the payee, every tick an action settles is paid to `a`. -/
theorem laneStep_earned_active {a : Nat} {s : Lane} (act : LaneAction) (hact : s.active = some a) :
    (laneStep g s act).earned a + s.settled = s.earned a + (laneStep g s act).settled := by
  by_cases hc : ∃ t, act = .claim t
  · obtain ⟨t, rfl⟩ := hc
    rw [laneStep_claim_some g t hact]
    by_cases hcond : s.settled < t ∧ t ≤ s.maxTicks
    · rw [ite_eq_left hcond]
      show laneCredit s.earned a (t - s.settled) a + s.settled = s.earned a + t
      unfold laneCredit
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right hcond]
  · have hn : ∀ t, act ≠ .claim t := fun t ht => hc ⟨t, ht⟩
    obtain ⟨h1, h2, _⟩ := laneStep_ledger_of_not_claim g s act hn
    rw [h1, h2]

/-- `inGrace_step` and `laneStep_earned_active`, of a trace. -/
theorem inGrace_run {a t₀ : Nat} : ∀ (acts : List LaneAction) (s : Lane), InGrace a t₀ s →
    (∀ act ∈ acts, act.RespectsGrace a t₀ g) →
    InGrace a t₀ (laneRun g s acts) ∧
      (laneRun g s acts).earned a + s.settled = s.earned a + (laneRun g s acts).settled
  | [], _, hj, _ => ⟨hj, rfl⟩
  | act :: acts, s, hj, hr => by
    have hstep := inGrace_step g act hj (hr act (List.mem_cons_self ..))
    have hearn := laneStep_earned_active g act hj.active
    obtain ⟨k1, k2⟩ := inGrace_run acts (laneStep g s act) hstep
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    rw [laneRun_cons]
    exact ⟨k1, by omega⟩

/-- **The old worker is paid what it earned, within the grace.** Let `a` be the payee of a lane
when a handoff to `b` starts at slot `t₀`, and let `a` not release. Take any trace `pre` in
which every finalization comes before slot `t₀ + g` (and time does not run backwards): claims by
anyone, further handoff starts and cancellations by the payer, releases signed by others. Then
`a` is still the payee after `pre`; a claim of any tick `h` within the budget, which `a` can
make for every tick it holds, leaves the lane settled to at least `h`; and every tick settled
since the handoff started, by `pre` or by that claim, was paid to `a`. -/
theorem old_worker_guaranteed_earned_ticks_within_grace (a b t₀ : Nat) (s : Lane)
    (hact : s.active = some a) (hpend : s.pending = some (b, t₀)) (hrel : s.released = false)
    (hi : s.settled ≤ s.maxTicks)
    (pre : List LaneAction) (hpre : ∀ act ∈ pre, act.RespectsGrace a t₀ g)
    (h : Nat) (hh : h ≤ s.maxTicks) :
    (laneRun g s pre).active = some a ∧
      h ≤ (laneStep g (laneRun g s pre) (.claim h)).settled ∧
      (laneStep g (laneRun g s pre) (.claim h)).earned a + s.settled
        = s.earned a + (laneStep g (laneRun g s pre) (.claim h)).settled := by
  have hj : InGrace a t₀ s :=
    ⟨hact, hrel, fun w t hp => by rw [hpend] at hp; cases hp; exact Nat.le_refl _⟩
  obtain ⟨hj1, he1⟩ := inGrace_run g pre s hj hpre
  obtain ⟨hm, _, _, _⟩ := laneRun_ledger g a pre s hi
  have he2 := laneStep_earned_active g (.claim h) hj1.active
  refine ⟨hj1.active, ?_, by omega⟩
  rw [laneStep_claim_some g h hj1.active]
  by_cases hcond : (laneRun g s pre).settled < h ∧ h ≤ (laneRun g s pre).maxTicks
  · rw [ite_eq_left hcond]
    exact Nat.le_refl _
  · rw [ite_eq_right hcond]
    rw [hm] at hcond
    omega

end Lanes

end PanZk.Bushel.TabRefinement
