import PanZk.Bushel.Meta
import PanZk.Bushel.Examples

/-! # `PanZk.Bushel.TabFloorInstance` — a `FloorTheory` for the tab escrow

`PanZk.Bushel.Meta` proves its upgrade theorems for every `FloorTheory`. This file gives one, over
the tab escrow of `PanZk.Bushel.Examples`, and runs the theorems on it.

* **Code.** A `TabCode` is a step function of the shape of `tabStep`. A `TabRegistry` says which
  code a digest stands for (`decode`), and which digest is the floor; the floor decodes to
  `tabStep`.
* **Behaviour.** A `TabBehaviour` is one accepted call: context, state before, operation, state
  after, deltas. A digest admits the behaviours its code accepts.
* **Situation, liveness, progress.** A situation is an escrow state. The floor counts it live
  when it is `Movable`: not closed, and either some budget is still undrawn or the reclaim
  deadline `expiry + grace` is an era that exists (below `2^64`). A behaviour makes progress out
  of a state when it starts there and either closes the escrow or raises the amount settled.
  `roll` is accepted and is not progress.
* **`closed = 0` alone is not liveness.** `tabStep` itself has an open state nothing leaves: the
  budget fully drawn and the lease rolled so far that `expiry + grace` is past the last era
  (`tab_spent_unexpirable_stuck`). The payer reaches it by one `roll`. Nothing of value is held
  there, which is why `Movable` leaves it out; no theory whose floor is `tabStep` can count it
  live.
* **Certificates carry their proofs.** A `TabCert` names a code digest and holds a proof that
  its code refines `tabStep` and a proof that it leaves no movable state without an exit, and
  the layout changes it vouches for. `check` compares digests. This is the specification of a
  checker; what a deployed checker verifies in its place is outside this file.
* **An honest upgrade.** `tabStepCapped` refuses a `roll` that would push the reclaim deadline
  past the last era, and is `tabStep` otherwise. It refines `tabStep` (`capped_refines`), keeps
  every movable state live (`capped_live`), and under it the deadline of an escrow never leaves
  the era range (`capped_keeps_deadline`), so the stuck state is unreachable from an escrow
  opened with a real deadline.
* **A dead upgrade.** Code that refuses every call has no certificate
  (`dead_tab_has_no_certificate`), and a method table that decodes to it is refused by
  `metaStep` whoever asks, with `floorRegression` from the controller
  (`dead_tab_upgrade_refused`).
* **A closed example.** `demoRegistry` is a registry with three digests and two method tables.
  From `demoGenesis` the controller's upgrade to the capped table is accepted
  (`demo_honest_upgrade_accepted`), the upgrade to the dead table is refused
  (`demo_dead_upgrade_refused`), and after any history of accepted meta-operations every movable
  escrow has an exit under the code then installed (`demo_upgrade_never_bricks`).

What stays a parameter of `tabFloorTheory`: the registry. `decode` is a function, so a digest
stands for one code; that a deployed digest is collision-free for the tables it is computed from
is assumed there, not proved here. -/

namespace PanZk.Bushel.TabFloor

open PanZk.Bushel.Examples

set_option autoImplicit false

/-- Code for the tab escrow: a step function of the shape of `tabStep`. -/
abbrev TabCode := AuthCtx → TabState → TabOp → StepOutcome TabRefusal (TabState × DeltaVec)

/-- One accepted call. -/
structure TabBehaviour where
  ctx : AuthCtx
  pre : TabState
  op : TabOp
  post : TabState
  deltas : DeltaVec

/-- The code accepts the call of `b` with the result of `b`. -/
def TabCode.shows (code : TabCode) (b : TabBehaviour) : Prop :=
  code b.ctx b.pre b.op = .accepted (b.post, b.deltas)

/-- The reclaim deadline of the escrow is an era that exists. -/
def DeadlineFits (s : TabState) : Prop := s.expiry.toNat + s.grace.toNat < 2 ^ 64

/-- The escrow is open and one of its parties can still move something: the payee an undrawn
part of the budget, or the payer the remainder once the deadline comes. -/
def Movable (s : TabState) : Prop :=
  s.closed = 0#64 ∧ (s.settled.toNat < s.budget.toNat ∨ DeadlineFits s)

/-- The behaviour starts in `s` and closes the escrow or raises the amount settled. -/
def Progress (s : TabState) (b : TabBehaviour) : Prop :=
  b.pre = s ∧ (b.post.closed ≠ 0#64 ∨ s.settled.toNat < b.post.settled.toNat)

/-- Every call the code accepts, `tabStep` accepts with the same result. -/
def CodeRefines (code : TabCode) : Prop := ∀ b, code.shows b → TabCode.shows tabStep b

/-- Out of every movable state the code accepts a call that makes progress. -/
def CodeLive (code : TabCode) : Prop := ∀ s, Movable s → ∃ b, Progress s b ∧ code.shows b

/-! ## `tabStep` keeps every movable state live -/

/-- The payer, on its own authority, closes an open escrow at the era `expiry + grace`. -/
theorem tab_payer_can_expire (s : TabState) (hc : s.closed = 0#64) (hd : DeadlineFits s) :
    tabStep (AuthCtx.self s.payer ⟨0#64, 0#400⟩ (s.expiry + s.grace)) s .expire =
      .accepted ({ s with closed := 1#64 }, [⟨s.asset, 0#64 - (s.budget - s.settled)⟩]) := by
  have ha : (AuthCtx.self s.payer ⟨0#64, 0#400⟩ (s.expiry + s.grace)).actsFor 2 = s.payer :=
    AuthCtx.self_actsFor _ _ _ _
  have hera : (s.expiry + s.grace).toNat = s.expiry.toNat + s.grace.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hd
  have h1 : s.expiry.toNat ≤
      (AuthCtx.self s.payer ⟨0#64, 0#400⟩ (s.expiry + s.grace)).verifiedEra.toNat := by
    show s.expiry.toNat ≤ (s.expiry + s.grace).toNat
    omega
  have h2 : s.grace.toNat ≤
      ((AuthCtx.self s.payer ⟨0#64, 0#400⟩ (s.expiry + s.grace)).verifiedEra - s.expiry).toNat := by
    show s.grace.toNat ≤ ((s.expiry + s.grace) - s.expiry).toNat
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  simp only [tabStep, ha, hc, h1, h2, and_self, ↓reduceIte]

/-- The context of a payee holding the payer's whole allowance: every object, every operation,
every unit, no expiry, no caveat. -/
def allowanceCtx (payer payee : PrincipalId) : AuthCtx where
  caller := payee
  grant := ⟨payer, payee, .any, 18446744073709551615#64, 0#64, 18446744073709551615#64,
    18446744073709551615#64, []⟩
  target := ⟨0#64, 0#400⟩
  verifiedEra := 0#64
  amplifier := none
  discharges := []
  holder_eq := rfl
  live := by
    show (0#64 : BitVec 64).toNat ≤ (18446744073709551615#64 : BitVec 64).toNat
    decide
  no_wrap := by
    show (0#64 : BitVec 64).toNat + (18446744073709551615#64 : BitVec 64).toNat < 2 ^ 64
    decide
  companion_ok := fun _ h => by cases h
  discharges_live := fun _ h => by cases h

theorem allowanceCtx_actsFor (payer payee : PrincipalId) :
    (allowanceCtx payer payee).actsFor 0 = payer := by
  have hd : (allowanceCtx payer payee).direct (allowanceCtx payer payee).target 0 = true := by
    simp [AuthCtx.direct, AuthCtx.applies, GrantScope.covers, AuthGrant.discharged,
      AuthGrant.permits, allowanceCtx]
  unfold AuthCtx.actsFor AuthCtx.actsForOn
  rw [hd]
  rfl

/-- The payee, holding the payer's allowance, draws one more unit of an open escrow whose budget
is not exhausted. -/
theorem tab_payee_can_draw (s : TabState) (hc : s.closed = 0#64)
    (hlt : s.settled.toNat < s.budget.toNat) :
    (s.settled + 1#64).toNat = s.settled.toNat + 1 ∧
      tabStep (allowanceCtx s.payer s.payee) s (.settle (s.settled + 1#64)) =
        .accepted ({ s with settled := s.settled + 1#64 },
          [⟨s.asset, 0#64 - (s.settled + 1#64 - s.settled)⟩]) := by
  have hb := s.budget.isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have htick : (s.settled + 1#64).toNat = s.settled.toNat + 1 := by
    rw [BitVec.toNat_add, h1]
    omega
  refine ⟨htick, ?_⟩
  have hend : (allowanceCtx s.payer s.payee).sliceEnd.toNat = 18446744073709551615 := by
    rw [AuthCtx.sliceEnd_toNat]
    show (0#64 : BitVec 64).toNat + (18446744073709551615#64 : BitVec 64).toNat = _
    decide
  exact tab_payee_can_settle (allowanceCtx s.payer s.payee) s (s.settled + 1#64) rfl
    (allowanceCtx_actsFor s.payer s.payee) hc (by omega) (by omega)
    (by show (0#64 : BitVec 64).toNat ≤ s.settled.toNat; exact Nat.zero_le _) (by omega)

/-- Out of a movable state `tabStep` accepts a `settle` or an `expire` that makes progress. -/
theorem tab_exit (s : TabState) (hm : Movable s) :
    ∃ b, Progress s b ∧ TabCode.shows tabStep b ∧ ∀ e, b.op ≠ .roll e := by
  obtain ⟨hc, hm⟩ := hm
  by_cases hd : DeadlineFits s
  · exact ⟨⟨_, s, .expire, _, _⟩,
      ⟨rfl, .inl (show (1#64 : BitVec 64) ≠ 0#64 by decide)⟩,
      tab_payer_can_expire s hc hd, fun _ h => by cases h⟩
  · have hlt : s.settled.toNat < s.budget.toNat := hm.resolve_right hd
    obtain ⟨htick, hstep⟩ := tab_payee_can_draw s hc hlt
    exact ⟨⟨_, s, .settle (s.settled + 1#64), _, _⟩,
      ⟨rfl, .inr (show s.settled.toNat < (s.settled + 1#64).toNat by omega)⟩,
      hstep, fun _ h => by cases h⟩

theorem tab_refines : CodeRefines tabStep := fun _ h => h

theorem tab_live : CodeLive tabStep := fun s hm =>
  let ⟨b, hp, hb, _⟩ := tab_exit s hm
  ⟨b, hp, hb⟩

/-- **An open escrow can be stuck.** With the budget fully drawn and the reclaim deadline past
the last era, `tabStep` accepts no call that closes the escrow or raises the amount settled. -/
theorem tab_spent_unexpirable_stuck (s : TabState) (hs : s.settled = s.budget)
    (hd : ¬ DeadlineFits s) : ¬ ∃ b, Progress s b ∧ TabCode.shows tabStep b := by
  rintro ⟨⟨c, pre, o, post, ds⟩, ⟨hpre, hprog⟩, hb⟩
  have hpre' : pre = s := hpre
  subst hpre'
  have hstep : tabStep c pre o = .accepted (post, ds) := hb
  have hprog' : post.closed ≠ 0#64 ∨ pre.settled.toNat < post.settled.toNat := hprog
  cases o with
  | settle tick =>
    obtain ⟨_, _, _, ht, hbud, _, _, _, _⟩ := tabStep_settle_accepted hstep
    rw [hs] at ht
    omega
  | roll e =>
    obtain ⟨_, hc, _, rfl, _⟩ := tabStep_roll_accepted hstep
    rcases hprog' with h | h
    · exact h hc
    · exact Nat.lt_irrefl _ h
  | expire =>
    obtain ⟨_, _, hge, hgr, _, _⟩ := tabStep_expire_accepted hstep
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)] at hgr
    have hera := c.verifiedEra.isLt
    exact hd (show pre.expiry.toNat + pre.grace.toNat < 2 ^ 64 by omega)

/-- The state of `tab_spent_unexpirable_stuck` is open, so no theory whose floor is `tabStep`
can take "not closed" as its liveness. -/
theorem open_is_not_movable : ∃ s : TabState, s.closed = 0#64 ∧
    ¬ ∃ b, Progress s b ∧ TabCode.shows tabStep b :=
  ⟨⟨0#64, 1#64, 1#64, 18446744073709551615#64, 1#64, 0#64, 0#64, 0#64⟩, rfl,
    tab_spent_unexpirable_stuck _ rfl (by
      show ¬ (18446744073709551615#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat < 2 ^ 64
      decide)⟩

/-! ## An honest upgrade: the lease cannot be rolled out of the era range -/

/-- `tabStep`, except that a `roll` whose new deadline `newExpiry + grace` is not an era is
refused. -/
def tabStepCapped : TabCode := fun c s o =>
  match o with
  | .settle tick => tabStep c s (.settle tick)
  | .roll e =>
    if e.toNat + s.grace.toNat < 2 ^ 64 then tabStep c s (.roll e) else .refused .expiryRegress
  | .expire => tabStep c s .expire

theorem capped_roll_accepted {c : AuthCtx} {s s' : TabState} {e : BitVec 64} {ds : DeltaVec}
    (h : tabStepCapped c s (.roll e) = .accepted (s', ds)) :
    e.toNat + s.grace.toNat < 2 ^ 64 ∧ tabStep c s (.roll e) = .accepted (s', ds) := by
  simp only [tabStepCapped] at h
  split at h
  · rename_i hfit
    exact ⟨hfit, h⟩
  · cases h

/-- The roll checks the new expiry, independently of the old deadline. -/
theorem capped_roll_deadline {c : AuthCtx} {s s' : TabState} {e : BitVec 64} {ds : DeltaVec}
    (h : tabStepCapped c s (.roll e) = .accepted (s', ds)) : DeadlineFits s' := by
  obtain ⟨hfit, hstep⟩ := capped_roll_accepted h
  obtain ⟨_, _, _, rfl, _⟩ := tabStep_roll_accepted hstep
  exact hfit

/-- The payer can reclaim at the newly admitted deadline. -/
theorem capped_roll_can_expire {c : AuthCtx} {s s' : TabState} {e : BitVec 64} {ds : DeltaVec}
    (h : tabStepCapped c s (.roll e) = .accepted (s', ds)) :
    tabStep (AuthCtx.self s'.payer ⟨0#64, 0#400⟩ (s'.expiry + s'.grace)) s' .expire =
      .accepted ({ s' with closed := 1#64 }, [⟨s'.asset, 0#64 - (s'.budget - s'.settled)⟩]) :=
  tab_payer_can_expire s' (by
    obtain ⟨_, hc, _, rfl, _⟩ := tabStep_roll_accepted (capped_roll_accepted h).2
    exact hc) (capped_roll_deadline h)

theorem capped_refines : CodeRefines tabStepCapped := by
  rintro ⟨c, s, o, s', ds⟩ h
  have h' : tabStepCapped c s o = .accepted (s', ds) := h
  show tabStep c s o = .accepted (s', ds)
  cases o with
  | settle tick => exact h'
  | roll e => exact (capped_roll_accepted h').2
  | expire => exact h'

theorem capped_live : CodeLive tabStepCapped := by
  intro s hm
  obtain ⟨⟨c, pre, o, post, ds⟩, hp, hb, hnr⟩ := tab_exit s hm
  refine ⟨⟨c, pre, o, post, ds⟩, hp, ?_⟩
  have hb' : tabStep c pre o = .accepted (post, ds) := hb
  show tabStepCapped c pre o = .accepted (post, ds)
  cases o with
  | settle tick => exact hb'
  | roll e => exact absurd rfl (hnr e)
  | expire => exact hb'

/-- **Under the capped code the reclaim deadline stays an era.** -/
theorem capped_keeps_deadline (c : AuthCtx) (s s' : TabState) (o : TabOp) (ds : DeltaVec)
    (h : tabStepCapped c s o = .accepted (s', ds)) (hd : DeadlineFits s) : DeadlineFits s' := by
  cases o with
  | settle tick =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ :=
      tabStep_settle_accepted (show tabStep c s (.settle tick) = .accepted (s', ds) from h)
    exact hd
  | roll e => exact capped_roll_deadline h
  | expire =>
    obtain ⟨_, _, _, _, rfl, _⟩ :=
      tabStep_expire_accepted (show tabStep c s .expire = .accepted (s', ds) from h)
    exact hd

/-- So under the capped code every open state reached from one with a real deadline is movable:
the stuck state of `tab_spent_unexpirable_stuck` is unreachable. -/
theorem capped_open_stays_movable (c : AuthCtx) (s s' : TabState) (o : TabOp) (ds : DeltaVec)
    (h : tabStepCapped c s o = .accepted (s', ds)) (hd : DeadlineFits s)
    (hopen : s'.closed = 0#64) : Movable s' :=
  ⟨hopen, .inr (capped_keeps_deadline c s s' o ds h hd)⟩

/-- `tabStep` does not have that property: it accepts the roll the capped code refuses. So the
capped code is a proper refinement. -/
theorem capped_refuses_what_tab_accepts : ∃ (c : AuthCtx) (s : TabState) (o : TabOp),
    (tabStep c s o).toOption.isSome = true ∧ (tabStepCapped c s o).toOption = none := by
  refine ⟨AuthCtx.self 0#64 ⟨0#64, 0#400⟩ 0#64,
    ⟨0#64, 1#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩, .roll 18446744073709551615#64, ?_, ?_⟩
  · have ha : (AuthCtx.self 0#64 ⟨0#64, 0#400⟩ 0#64).actsFor 1 = 0#64 :=
      AuthCtx.self_actsFor _ _ _ _
    have he : (0#64 : BitVec 64).toNat ≤ (18446744073709551615#64 : BitVec 64).toNat := by decide
    simp only [tabStep, ha, he, ↓reduceIte, StepOutcome.toOption, Option.isSome_some]
  · have hno : ¬ (18446744073709551615#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat <
        2 ^ 64 := by decide
    simp only [tabStepCapped, hno, ↓reduceIte, StepOutcome.toOption]

/-! ## Who can strand the reclaim under the uncapped floor

The floor is `tabStep`, which accepts the roll the capped code refuses, and an exit proved under
the floor (`admitsTurnVk`) is proved under `tabStep`. Two facts bound what that costs. Only the
payer's own roll takes the deadline out of the era range; and an escrow so rolled with budget
undrawn stays movable, by the payee's draw, which the floor accepts. So the escape hatch strands
no value that a party other than the payer holds, and the payer only by its own call. -/

/-- **Only the payer's roll takes the deadline out of the era range.** -/
theorem deadline_leaves_range_only_by_payer_roll (c : AuthCtx) (s s' : TabState) (o : TabOp)
    (ds : DeltaVec) (h : tabStep c s o = .accepted (s', ds)) (hd : DeadlineFits s)
    (hd' : ¬ DeadlineFits s') : ∃ e, o = .roll e ∧ c.actsFor 1 = s.payer := by
  cases o with
  | settle tick =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := tabStep_settle_accepted h
    exact absurd hd hd'
  | roll e =>
    obtain ⟨ha, _, _, _, _⟩ := tabStep_roll_accepted h
    exact ⟨e, rfl, ha⟩
  | expire =>
    obtain ⟨_, _, _, _, rfl, _⟩ := tabStep_expire_accepted h
    exact absurd hd hd'

/-- **Budget left behind an overflowed deadline is still drawn under the floor.** An open escrow
with budget undrawn admits, under `tabStep`, a call that raises the amount settled, whatever its
deadline. -/
theorem overflowed_budget_still_drawable (s : TabState) (hc : s.closed = 0#64)
    (hlt : s.settled.toNat < s.budget.toNat) (_hd : ¬ DeadlineFits s) :
    ∃ b, Progress s b ∧ TabCode.shows tabStep b ∧ ∀ e, b.op ≠ .roll e :=
  tab_exit s ⟨hc, .inl hlt⟩

/-! ## Dead code -/

/-- Code that refuses every call. -/
def tabDead : TabCode := fun _ _ _ => .refused .alreadyClosed

theorem tabDead_shows_nothing (b : TabBehaviour) : ¬ TabCode.shows tabDead b := by
  intro h
  have h' : (StepOutcome.refused TabRefusal.alreadyClosed :
      StepOutcome TabRefusal (TabState × DeltaVec)) = .accepted (b.post, b.deltas) := h
  cases h'

/-- A freshly funded escrow of one unit. -/
def openTab : TabState := ⟨0#64, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

theorem openTab_movable : Movable openTab :=
  ⟨rfl, .inl (show (0#64 : BitVec 64).toNat < (1#64 : BitVec 64).toNat by decide)⟩

theorem dead_not_live : ¬ CodeLive tabDead := fun h =>
  let ⟨b, _, hb⟩ := h openTab openTab_movable
  tabDead_shows_nothing b hb

/-! ## The theory -/

/-- Which code a digest stands for, which digest is the floor, how a layout commits to a state,
and how a method table is digested. -/
structure TabRegistry where
  decode : Digest50 → TabCode
  floor : Digest50
  floor_is_tab : decode floor = tabStep
  /-- The commitment of an escrow state under a layout. -/
  commit : (layout : Digest50) → TabState → Digest50
  tableDigest : List MethodEntry → Digest50

/-- A layout reads a commitment when it is the commitment of some state under that layout. -/
def TabRegistry.Reads (R : TabRegistry) (layout commit : Digest50) : Prop :=
  ∃ s, R.commit layout s = commit

/-- A certificate for the code of digest `vk`: it refines `tabStep`, it leaves no movable state
without an exit, and each layout change in `layouts` loses no commitment. -/
structure TabCert (R : TabRegistry) where
  vk : Digest50
  refines : CodeRefines (R.decode vk)
  live : CodeLive (R.decode vk)
  layouts : List (Digest50 × Digest50)
  layouts_ok : ∀ p ∈ layouts, ∀ commit, R.Reads p.1 commit → R.Reads p.2 commit

/-- **The floor theory of the tab escrow.** -/
def tabFloorTheory (R : TabRegistry) : FloorTheory where
  Behaviour := TabBehaviour
  admits := fun d b => (R.decode d).shows b
  Situation := TabState
  liveAt := fun floor s => floor = R.floor ∧ Movable s
  progress := Progress
  Cert := TabCert R
  check := fun vk floor cert => decide (vk = cert.vk) && decide (floor = R.floor)
  sound := by
    intro vk floor cert hc b hb
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    have e1 : vk = cert.vk := of_decide_eq_true h1
    have e2 : floor = R.floor := of_decide_eq_true h2
    subst e1 e2
    show (R.decode R.floor).shows b
    rw [R.floor_is_tab]
    exact cert.refines b hb
  live := by
    intro vk floor cert hc s hs
    obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hc
    have e1 : vk = cert.vk := of_decide_eq_true h1
    subst e1
    exact cert.live s hs.2
  reads := R.Reads
  checkLayout := fun old new cert => decide ((old, new) ∈ cert.layouts)
  layout_sound := fun old new cert hc commit hr =>
    cert.layouts_ok (old, new) (of_decide_eq_true hc) commit hr
  tableDigest := R.tableDigest

/-- The certificate of a digest that decodes to `tabStep`. -/
def honestCert (R : TabRegistry) (vk : Digest50) (h : R.decode vk = tabStep) : TabCert R where
  vk := vk
  refines := by rw [h]; exact tab_refines
  live := by rw [h]; exact tab_live
  layouts := []
  layouts_ok := fun _ hp => by cases hp

/-- The certificate of a digest that decodes to `tabStepCapped`. -/
def cappedCertOf (R : TabRegistry) (vk : Digest50) (h : R.decode vk = tabStepCapped) :
    TabCert R where
  vk := vk
  refines := by rw [h]; exact capped_refines
  live := by rw [h]; exact capped_live
  layouts := []
  layouts_ok := fun _ hp => by cases hp

/-- A digest that decodes to `tabStep` refines the floor and keeps it live. -/
theorem honest_refines_and_live (R : TabRegistry) (vk : Digest50) (h : R.decode vk = tabStep) :
    (tabFloorTheory R).Refines vk R.floor ∧ (tabFloorTheory R).FloorLive vk R.floor :=
  have hc : (tabFloorTheory R).check vk R.floor (honestCert R vk h) = true := by
    show (decide (vk = vk) && decide (R.floor = R.floor)) = true
    simp
  ⟨(tabFloorTheory R).sound vk R.floor _ hc, (tabFloorTheory R).live vk R.floor _ hc⟩

/-- **The capped code refines the floor and keeps it live.** -/
theorem capped_refines_and_live (R : TabRegistry) (vk : Digest50)
    (h : R.decode vk = tabStepCapped) :
    (tabFloorTheory R).Refines vk R.floor ∧ (tabFloorTheory R).FloorLive vk R.floor :=
  have hc : (tabFloorTheory R).check vk R.floor (cappedCertOf R vk h) = true := by
    show (decide (vk = vk) && decide (R.floor = R.floor)) = true
    simp
  ⟨(tabFloorTheory R).sound vk R.floor _ hc, (tabFloorTheory R).live vk R.floor _ hc⟩

/-- **Dead code has no certificate.** No `TabCert` names a digest that decodes to code refusing
every call. -/
theorem dead_tab_has_no_certificate (R : TabRegistry) (cert : TabCert R) :
    R.decode cert.vk ≠ tabDead := fun h =>
  dead_not_live (h ▸ cert.live)

/-- A digest that decodes to `tabDead` is dead in the theory. -/
theorem dead_of_decode (R : TabRegistry) (vk : Digest50) (h : R.decode vk = tabDead) :
    (tabFloorTheory R).Dead vk := by
  intro b hb
  have hb' : (R.decode vk).shows b := hb
  rw [h] at hb'
  exact tabDead_shows_nothing b hb'

/-- **A dead tab upgrade is refused.** A method table whose digest decodes to code refusing
every call, offered to a class whose floor is the tab floor, is accepted from nobody with any
certificate; from the controller the refusal is `floorRegression`. -/
theorem dead_tab_upgrade_refused (R : TabRegistry) (c : AuthCtx) (cls : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : TabCert R)
    (hfloor : cls.floorSpec = R.floor) (hdead : R.decode (R.tableDigest newTable) = tabDead) :
    (metaStep (tabFloorTheory R) c cls (.upgradeVk newTable newLayout cert)).toOption = none ∧
      (cls.upgradePolicy.allows c 0 →
        metaStep (tabFloorTheory R) c cls (.upgradeVk newTable newLayout cert) =
          .refused .floorRegression) :=
  tooth_dead_upgrade_refused_by_metaStep (tabFloorTheory R) c cls newTable newLayout cert
    (dead_of_decode R _ hdead) openTab ⟨hfloor, openTab_movable⟩

/-- **No history of upgrades bricks a tab escrow.** In every state a class reaches from a
genesis whose floor is the tab floor, by accepted meta-operations, the code then installed
accepts out of every movable escrow state a call that closes it or raises the amount settled. -/
theorem tab_upgrade_never_bricks (R : TabRegistry) (g : MetaGenesis (tabFloorTheory R))
    (hfloor : g.state.floorSpec = R.floor)
    (os : List (MetaBushel (tabFloorTheory R)).Call) (cls : MetaState) (ds : DeltaVec)
    (h : (MetaBushel (tabFloorTheory R)).run g ((MetaBushel (tabFloorTheory R)).init g) os =
      some (cls, ds))
    (s : TabState) (hs : Movable s) :
    ∃ b, Progress s b ∧ (R.decode cls.vk).shows b :=
  upgrade_never_bricks (tabFloorTheory R) g os cls ds h s ⟨hfloor, hs⟩

/-- And every call that code accepts, `tabStep` accepts with the same result. -/
theorem tab_upgrade_stays_tab (R : TabRegistry) (g : MetaGenesis (tabFloorTheory R))
    (hfloor : g.state.floorSpec = R.floor)
    (os : List (MetaBushel (tabFloorTheory R)).Call) (cls : MetaState) (ds : DeltaVec)
    (h : (MetaBushel (tabFloorTheory R)).run g ((MetaBushel (tabFloorTheory R)).init g) os =
      some (cls, ds)) :
    CodeRefines (R.decode cls.vk) := by
  intro b hb
  have hr := (meta_floor_invariant (tabFloorTheory R) g os cls ds h).2 b hb
  have hr' : (R.decode g.state.floorSpec).shows b := hr
  rw [hfloor, R.floor_is_tab] at hr'
  exact hr'

/-! ## A closed example -/

-- Comparing two 400-bit digest literals evaluates `2 ^ 400`.
set_option exponentiation.threshold 400

def demoFloorDigest : Digest50 := 1#400
def demoHonestDigest : Digest50 := 2#400
def demoCappedDigest : Digest50 := 3#400
/-- The digest of every table the example does not know. -/
def demoUnknownDigest : Digest50 := 0#400

/-- The floor and the honest digest are `tabStep`, the capped digest is `tabStepCapped`, and a
digest nothing is registered under refuses every call. -/
def demoDecode (d : Digest50) : TabCode :=
  if d = demoFloorDigest ∨ d = demoHonestDigest then tabStep
  else if d = demoCappedDigest then tabStepCapped
  else tabDead

/-- The three methods of the escrow; `rollCircuit` is the digest of the circuit of `roll`. -/
def demoTable (rollCircuit : Digest50) : List MethodEntry :=
  [⟨0#64, 10#400, false, false⟩, ⟨1#64, rollCircuit, false, false⟩, ⟨2#64, 12#400, false, true⟩]

def honestTable : List MethodEntry := demoTable 11#400
def cappedTable : List MethodEntry := demoTable 21#400
/-- A table of no methods. -/
def deadTable : List MethodEntry := []

def demoTableDigest (t : List MethodEntry) : Digest50 :=
  if t = honestTable then demoHonestDigest
  else if t = cappedTable then demoCappedDigest
  else demoUnknownDigest

theorem demoDecode_floor : demoDecode demoFloorDigest = tabStep := by
  simp [demoDecode]

theorem demoDecode_honest : demoDecode demoHonestDigest = tabStep := by
  simp [demoDecode]

theorem demoDecode_capped : demoDecode demoCappedDigest = tabStepCapped := by
  simp [demoDecode, demoCappedDigest, demoFloorDigest, demoHonestDigest]

theorem demoDecode_unknown : demoDecode demoUnknownDigest = tabDead := by
  simp [demoDecode, demoUnknownDigest, demoCappedDigest, demoFloorDigest, demoHonestDigest]

theorem demoTableDigest_honest : demoTableDigest honestTable = demoHonestDigest := by
  simp [demoTableDigest]

theorem demoTableDigest_capped : demoTableDigest cappedTable = demoCappedDigest := by
  simp [demoTableDigest, cappedTable, honestTable, demoTable]

theorem demoTableDigest_dead : demoTableDigest deadTable = demoUnknownDigest := by
  simp [demoTableDigest, deadTable, cappedTable, honestTable, demoTable]

def demoRegistry : TabRegistry where
  decode := demoDecode
  floor := demoFloorDigest
  floor_is_tab := demoDecode_floor
  commit := fun layout s => layout ^^^ BitVec.ofNat 400 s.settled.toNat
  tableDigest := demoTableDigest

abbrev demoTheory : FloorTheory := tabFloorTheory demoRegistry

def demoController : PrincipalId := 7#64

/-- The class object of the escrow bushel at genesis: the honest table under the tab floor. -/
def demoClass : MetaState where
  vk := demoHonestDigest
  floorSpec := demoFloorDigest
  upgradePolicy := { controller := demoController }
  defaultDomain := some .localPeer
  minConservationGrade := .immediateZk
  transferHook := none
  methodTable := honestTable
  layout := 0#400
  layoutEpoch := 0

def demoGenesis : MetaGenesis demoTheory where
  state := demoClass
  refines := (honest_refines_and_live demoRegistry demoHonestDigest demoDecode_honest).1
  live := (honest_refines_and_live demoRegistry demoHonestDigest demoDecode_honest).2
  digest := demoTableDigest_honest.symm

def demoCappedCert : TabCert demoRegistry :=
  cappedCertOf demoRegistry demoCappedDigest demoDecode_capped

/-- **The honest upgrade is accepted.** The controller, at any era, replaces the honest table by
the capped one under the same layout. -/
theorem demo_honest_upgrade_accepted (t : Target) (era : BitVec 64) :
    metaStep demoTheory (AuthCtx.self demoController t era) demoClass
        (.upgradeVk cappedTable demoClass.layout demoCappedCert) =
      .accepted (demoClass.upgraded demoTheory cappedTable demoClass.layout, []) := by
  have ha : demoClass.upgradePolicy.allows (AuthCtx.self demoController t era) 0 :=
    AuthCtx.self_actsFor _ _ _ _
  have hc : demoTheory.check (demoTheory.tableDigest cappedTable) demoClass.floorSpec
      demoCappedCert = true := by
    show (decide (demoTableDigest cappedTable = demoCappedDigest) &&
      decide (demoFloorDigest = demoFloorDigest)) = true
    simp [demoTableDigest_capped]
  simp only [metaStep, ha, hc, true_or, ↓reduceIte]

/-- After it the class runs the capped code, which refines the floor and keeps it live. -/
theorem demo_upgraded_class :
    (demoClass.upgraded demoTheory cappedTable demoClass.layout).vk = demoCappedDigest ∧
      demoTheory.Refines demoCappedDigest demoClass.floorSpec ∧
      demoTheory.FloorLive demoCappedDigest demoClass.floorSpec :=
  ⟨demoTableDigest_capped,
    capped_refines_and_live demoRegistry demoCappedDigest demoDecode_capped⟩

/-- **The dead upgrade is refused.** The controller, with any certificate, cannot replace the
table by one that refuses every call. -/
theorem demo_dead_upgrade_refused (t : Target) (era : BitVec 64) (newLayout : Digest50)
    (cert : TabCert demoRegistry) :
    metaStep demoTheory (AuthCtx.self demoController t era) demoClass
        (.upgradeVk deadTable newLayout cert) = .refused .floorRegression :=
  (dead_tab_upgrade_refused demoRegistry _ demoClass deadTable newLayout cert rfl
    (by
      show demoDecode (demoTableDigest deadTable) = tabDead
      rw [demoTableDigest_dead]
      exact demoDecode_unknown)).2
    (AuthCtx.self_actsFor _ _ _ _)

/-- **No history of upgrades from the example's genesis bricks an escrow.** -/
theorem demo_upgrade_never_bricks (os : List (MetaBushel demoTheory).Call) (cls : MetaState)
    (ds : DeltaVec)
    (h : (MetaBushel demoTheory).run demoGenesis ((MetaBushel demoTheory).init demoGenesis) os =
      some (cls, ds))
    (s : TabState) (hs : Movable s) :
    ∃ b, Progress s b ∧ (demoDecode cls.vk).shows b :=
  tab_upgrade_never_bricks demoRegistry demoGenesis rfl os cls ds h s hs

end PanZk.Bushel.TabFloor
