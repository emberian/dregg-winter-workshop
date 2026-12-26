import PanZk.Bushel.Modality
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.Meta` — a bushel is an instance of `MetaBushel`

> "a bushel is more like a class than an object iykwim. (but in a weird metaprogrammable system
> where a class itself is an instance of something and that something is maybedistributed)"
> — Ember, 2026-12-07

A bushel is a class, and a class is an object. Its state is a `MetaState`: the digest `vk` of its
method table, the digest `floorSpec` of the specification its code may never fall below, who may
change it (`upgradePolicy`), advisory defaults (`defaultDomain`, `minConservationGrade`,
`transferHook`), and the method table itself. Mutable ordering custody (`OrderingDomain`) lives
strictly per-cell in `CellAnchorRecord` keyed by `CellId = (BushelId, ObjectName)`, never on
`MetaState`, so freezing or migrating one cell never freezes sibling cells or the class.
`MetaBushel` is the `BushelSpec` whose instances are these class objects, so a class is changed by
ordinary calls: `upgradeVk`, `setDefaultDomain`, `setTransferHook`, and `setMinConservationGrade`
are operations with an `AuthCtx`, typed refusals and receipts like any other.

* **The fixed point.** The class object of bushel `id` is the instance `id` of `metaBushelId`
  (`classInstance`). `MetaBushel`'s own class object is the instance `metaBushelId` of
  `metaBushelId` (`meta_is_instance_of_itself`). Both are how the ids are assigned; the
  statements are definitional.
* **Why `asset_id` is the issuer's `bushelId`.** `AssetId` is `BushelId`. An accepted `upgradeVk`
  changes `MetaState.vk` and leaves the class object's `instanceId`, which is the bushel's id and
  the id of every asset it issues, where it was (`upgrade_keeps_identity`); every object that was
  an instance of the bushel still is (`upgrade_keeps_instances`). An id computed from `vk` could
  not do this: `vk_derived_id_forks`.
* **Upgrades are gated three times.** By authority: the caller must act for the policy's
  controller on this class object (`meta_unauthorized_refused`); a grant scoped to the bushel's
  instances is not a grant on its class object (`tooth_tab_grant_cannot_upgrade_class`). By the
  floor: the new code must come with a certificate the `FloorTheory` checks, and a checked
  certificate means two things. Every behaviour of the new code is one the floor permits
  (`upgrade_accepted_refines_floor`), and in every situation the floor counts as live the new
  code admits a behaviour that makes progress out of it (`FloorTheory.FloorLive`). The second
  half is what the first cannot say: code that refuses every call shows no behaviour, so it
  refines every floor (`dead_code_refines_every_floor`), and it would leave every instance
  where it stands for good. No certificate checks for it (`dead_code_has_no_certificate`), so
  the upgrade is refused (`tooth_dead_upgrade_refused_by_metaStep`). The code of every
  reachable class object refines its floor and keeps it live, and the floor never changes
  (`meta_floor_invariant`, `upgrade_never_bricks`). By the layout: instance states are committed
  under the class's `layout`, and an upgrade that names another layout needs the certificate to
  show that every commitment the old one reads the new one reads
  (`upgrade_keeps_commitments_readable`, `tooth_incompatible_layout_refused`). Each change of
  layout advances `layoutEpoch` by one (`layout_change_advances_epoch`).
* **The floor is a permanent exit.** A verifier admits a turn under the current code, and an
  exit under the floor (`admitsTurnVk`). In every reachable class object, whatever `vk` is and
  whether or not its circuit was ever published, an exit proved under the genesis floor is
  admitted, and out of every live situation the floor has one
  (`unilateral_floor_exit_survives_any_upgrade`). The floor admits no other turn when it is not
  the code (`tooth_floor_refused_for_non_exit`).
* **Ordering domains are plural and can be left.** `migrate` moves a class to another
  `OrderingDomain` on the controller's authority, from any domain to any domain
  (`no_domain_inescapable`), and changes neither identity nor code (`migrate_keeps_code`).
  `OrderingDomain.judge` is what a verifier holding a root of era `rootEra` concludes at its own
  era `nowEra`: a federation's root is accepted up to `staleGraceEras` eras late, with the lag
  reported as a warning (`federation_stale_within_grace`), and refused after that; a local log is
  never stale; a checkpoint chain has no grace.

* **Leaving a live anchor takes two phases.** `migrate` says where a class is anchored; the
  anchors themselves move an object by `freezeOnSource`, a `FinalityReceipt` of the frozen slot,
  and `activateOnTarget` (`migStep`). A frozen slot accepts no transition
  (`frozen_source_refuses`), a target activates only on the receipt of a slot that is frozen for
  it (`activate_needs_freeze`), and a receipt activates once (`receipt_single_use`). In every
  world reached from one live anchor by any events in any order, refused ones included, at most
  one anchor accepts a transition: `no_dual_spend_window_across_anchors`. The protocol completes
  (`two_phase_moves_commitment`), and an accepted `migrate` is carried out by it
  (`migrate_two_phase`). Activating without freezing leaves both anchors live
  (`one_phase_migration_double_spends`).

What `FloorTheory` leaves abstract: what a behaviour, a situation and progress are, what a
layout reads, and how a certificate is checked. The theorems hold for every such theory;
`PanZk.Bushel.TabFloorInstance` gives one, for the tab escrow. What the two-phase protocol
assumes: an anchor can check that a `FinalityReceipt` is the one its source issued; `migStep`
reads the source slot for that. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- Who may change a class: the principal its meta-operations are done for, and whether anyone
else may lower the cost of its code. -/
structure AuthPolicy where
  controller : PrincipalId
  /-- `some d` with `0 < d`: any principal may submit a `ratchetOptimize` that lowers the class's
  measure by at least `d`. `none` or `some 0`: only the controller may ratchet. -/
  ratchetMinDrop : Option Nat := none
  deriving DecidableEq, Repr

/-- The context acts for the policy's controller on operation `bit`. -/
def AuthPolicy.allows (pol : AuthPolicy) (c : AuthCtx) (bit : Nat) : Prop :=
  c.actsFor bit = pol.controller

instance (pol : AuthPolicy) (c : AuthCtx) (bit : Nat) : Decidable (pol.allows c bit) := by
  unfold AuthPolicy.allows; infer_instance

/-- Ratchets are open to every principal: the policy names a positive least drop. -/
def AuthPolicy.openRatchet (pol : AuthPolicy) : Bool :=
  match pol.ratchetMinDrop with
  | some d => decide (0 < d)
  | none => false

/-- The least measure drop an accepted ratchet achieves: the policy's, and never less than one,
so a ratchet that leaves the measure where it was is refused from everyone. -/
def AuthPolicy.ratchetDrop (pol : AuthPolicy) : Nat := max 1 (pol.ratchetMinDrop.getD 0)

theorem AuthPolicy.ratchetDrop_pos (pol : AuthPolicy) : 0 < pol.ratchetDrop :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

theorem AuthPolicy.openRatchet_iff (pol : AuthPolicy) :
    pol.openRatchet = true ↔ ∃ d, pol.ratchetMinDrop = some d ∧ 0 < d := by
  unfold AuthPolicy.openRatchet
  cases pol.ratchetMinDrop with
  | none => simp
  | some d => simp

/-- One method of a class: its selector, the digest of its compiled circuit, and its classes. -/
structure MethodEntry where
  selector : BitVec 64
  circuit : Digest50
  confluent : Bool
  readsEra : Bool
  deriving DecidableEq

/-- The state of a class object (strictly anchor-free: mutable ordering custody lives per-cell
in `CellAnchorRecord` keyed by `CellId = (BushelId, ObjectName)`). -/
structure MetaState where
  /-- The digest of the method table: the code the class runs now. -/
  vk : Digest50
  /-- The digest of the specification the code may never fall below. It never changes. -/
  floorSpec : Digest50
  upgradePolicy : AuthPolicy
  /-- Advisory default ordering domain suggested for newly opened cells of this class. -/
  defaultDomain : Option OrderingDomain := some .localPeer
  /-- Minimum certification grade required for conservation/settlement turns of this class. -/
  minConservationGrade : CertGrade := .immediateZk
  /-- Optional pinned `SVB6` residual membrane book digest (`IssuerHook` / Token Hook) required
  on every `MixedJoint` / `CoReceipt` turn moving non-zero delta for this `AssetId`. -/
  transferHook : Option Digest50 := none
  methodTable : List MethodEntry
  /-- The digest of the schema the states of the class's instances are committed under. -/
  layout : Digest50
  /-- How many times the layout has changed. -/
  layoutEpoch : Nat
  /-- The measure (`FloorTheory.measureOf`) of the code the class runs now. Every accepted change
  of code sets it; a ratchet must bring it down. -/
  currentMeasure : Nat := 0

/-- The id of `MetaBushel`, the bushel whose instances are bushels. -/
def metaBushelId : BushelId := 0#64

/-- What "code refines a floor and keeps it live" means, what a layout reads, and how both are
certified. -/
structure FloorTheory where
  Behaviour : Type
  /-- The behaviours a digest admits: of code, the ones it can show; of a floor, the ones it
  permits. -/
  admits : Digest50 → Behaviour → Prop
  /-- The situations an instance can stand in. -/
  Situation : Type
  /-- The floor counts the situation as live: an instance standing in it still holds something
  its owners must be able to move. -/
  liveAt : Digest50 → Situation → Prop
  /-- The behaviour makes progress out of the situation: an exit, or a step toward one. -/
  progress : Situation → Behaviour → Prop
  Cert : Type
  check : (vk floor : Digest50) → Cert → Bool
  /-- A checked certificate is a refinement. -/
  sound : ∀ vk floor cert, check vk floor cert = true → ∀ b, admits vk b → admits floor b
  /-- A checked certificate shows the code leaves no live situation without a way on. -/
  live : ∀ vk floor cert, check vk floor cert = true →
    ∀ σ, liveAt floor σ → ∃ b, progress σ b ∧ admits vk b
  /-- The state commitments a layout can read. -/
  reads : (layout commit : Digest50) → Prop
  checkLayout : (old new : Digest50) → Cert → Bool
  /-- A checked layout change loses no commitment. -/
  layout_sound : ∀ old new cert, checkLayout old new cert = true →
    ∀ commit, reads old commit → reads new commit
  /-- The digest of a method table. -/
  tableDigest : List MethodEntry → Digest50
  /-- What running the code a digest names costs: rows, multiplications, constraints. A theory
  that does not measure leaves every code at `0`, and no ratchet is ever accepted. -/
  measureOf : Digest50 → Nat := fun _ => 0
  /-- Checks that the code `newVk` shows every behaviour the code `oldVk` shows. -/
  checkPreserves : (oldVk newVk : Digest50) → Cert → Bool := fun _ _ _ => false
  /-- A checked preservation certificate loses no behaviour. -/
  preserves_sound : ∀ oldVk newVk cert, checkPreserves oldVk newVk cert = true →
    ∀ b, admits oldVk b → admits newVk b := by
    intro _ _ _ h
    exact absurd h (by simp)

/-- `vk ≤ᶠ floor`: every behaviour of the code is one the floor permits. -/
def FloorTheory.Refines (T : FloorTheory) (vk floor : Digest50) : Prop :=
  ∀ b, T.admits vk b → T.admits floor b

/-- **Anti-Goodhart.** The new code shows every behaviour the old code shows, the ones beyond
the floor's exit included, so a cheaper circuit cannot be had by refusing features. -/
def FloorTheory.PreservesDefined (T : FloorTheory) (oldVk newVk : Digest50) : Prop :=
  ∀ b, T.admits oldVk b → T.admits newVk b

/-- The certificate check of a ratchet from `oldVk` to `newVk` under `floor`: the floor check of
the new code, and the preservation check against the old. -/
def FloorTheory.checkRatchet (T : FloorTheory) (oldVk newVk floor : Digest50) (cert : T.Cert) :
    Bool :=
  T.check newVk floor cert && T.checkPreserves oldVk newVk cert

/-- The code admits a behaviour that makes progress out of the situation. -/
def FloorTheory.canExit (T : FloorTheory) (vk : Digest50) (σ : T.Situation) : Prop :=
  ∃ b, T.progress σ b ∧ T.admits vk b

/-- The code leaves no situation the floor counts as live without a way on. -/
def FloorTheory.FloorLive (T : FloorTheory) (vk floor : Digest50) : Prop :=
  ∀ σ, T.liveAt floor σ → T.canExit vk σ

/-- **A checked ratchet certificate means three things**: the new code refines the floor, keeps
it live, and shows every behaviour of the old code. -/
theorem FloorTheory.checkRatchet_sound (T : FloorTheory) (oldVk newVk floor : Digest50)
    (cert : T.Cert) (h : T.checkRatchet oldVk newVk floor cert = true) :
    T.Refines newVk floor ∧ T.FloorLive newVk floor ∧ T.PreservesDefined oldVk newVk := by
  obtain ⟨hc, hp⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨T.sound _ _ cert hc, T.live _ _ cert hc, T.preserves_sound _ _ cert hp⟩

/-- The code admits no behaviour: it refuses every call. -/
def FloorTheory.Dead (T : FloorTheory) (vk : Digest50) : Prop := ∀ b, ¬ T.admits vk b

/-- **Refinement alone admits dead code.** Code with no behaviour refines every floor, so a gate
that asks only for refinement lets an upgrade replace a class's methods with ones that refuse
every call. -/
theorem dead_code_refines_every_floor (T : FloorTheory) (vk floor : Digest50) (h : T.Dead vk) :
    T.Refines vk floor :=
  fun b hb => absurd hb (h b)

/-- Dead code keeps no floor live that has a live situation. -/
theorem dead_code_not_live (T : FloorTheory) (vk floor : Digest50) (h : T.Dead vk)
    (σ : T.Situation) (hσ : T.liveAt floor σ) : ¬ T.FloorLive vk floor :=
  fun hl => let ⟨b, _, hb⟩ := hl σ hσ; h b hb

/-- **No certificate checks for dead code** under a floor that has a live situation. -/
theorem dead_code_has_no_certificate (T : FloorTheory) (vk floor : Digest50) (cert : T.Cert)
    (h : T.Dead vk) (σ : T.Situation) (hσ : T.liveAt floor σ) : T.check vk floor cert = false := by
  cases hc : T.check vk floor cert with
  | false => rfl
  | true => exact absurd (T.live vk floor cert hc) (dead_code_not_live T vk floor h σ hσ)

/-- The operations on a class. -/
inductive MetaOp (T : FloorTheory) where
  /-- Replace the method table and name the layout its instances are committed under, with a
  certificate that the new code refines the floor and keeps it live and, when the layout is not
  the current one, that it reads every commitment the current one reads. -/
  | upgradeVk (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
  /-- Update the advisory default ordering domain for newly created cells of this class
  (never freezes or migrates any existing live cell). -/
  | setDefaultDomain (to : Option OrderingDomain)
  /-- Pin or clear the class's `SVB6` `IssuerHook` (Token Hook) book digest. -/
  | setTransferHook (hook : Option Digest50)
  /-- Update the minimum certification grade required for conservation turns of this class. -/
  | setMinConservationGrade (grade : CertGrade)
  /-- Replace the method table by cheaper code: a certificate that the new code refines the floor,
  keeps it live and shows every behaviour of the current code, and a measure at least the
  policy's drop below the current one. Open to every principal when the policy says so. -/
  | ratchetOptimize (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)

/-- Why a class refuses a meta-operation. -/
inductive MetaRefusal where
  | unauthorizedCaller
  /-- The certificate does not show that the new code refines the floor and keeps it live. -/
  | floorRegression
  /-- The upgrade names another layout and the certificate does not show that it reads every
  commitment the current one reads. -/
  | layoutIncompatible
  /-- The ratchet's code is not at least the policy's drop cheaper than the current code. -/
  | measureNotReduced
  /-- The certificate does not show that the ratchet's code keeps every behaviour of the
  current code. -/
  | goodhartFeatureLoss
  deriving DecidableEq, Repr

/-- The bit of a meta-operation in the mask of a grant. -/
def metaBit {T : FloorTheory} : MetaOp T → Nat
  | .upgradeVk _ _ _ => 0
  | .setDefaultDomain _ => 1
  | .setTransferHook _ => 2
  | .setMinConservationGrade _ => 3
  | .ratchetOptimize _ _ _ => 4

/-- The operation is open to every principal under the policy: a ratchet, when the policy opens
ratchets. -/
def MetaOp.permissionless {T : FloorTheory} (pol : AuthPolicy) : MetaOp T → Bool
  | .ratchetOptimize _ _ _ => pol.openRatchet
  | _ => false

/-- The class after a change of code to `newTable` under `newLayout`: the epoch advances exactly
when the layout changes, and the measure is the new code's. -/
def MetaState.upgraded (T : FloorTheory) (s : MetaState) (newTable : List MethodEntry)
    (newLayout : Digest50) : MetaState :=
  { s with
    vk := T.tableDigest newTable
    methodTable := newTable
    layout := newLayout
    layoutEpoch := if newLayout = s.layout then s.layoutEpoch else s.layoutEpoch + 1
    currentMeasure := T.measureOf (T.tableDigest newTable) }

def metaStep (T : FloorTheory) (c : AuthCtx) (s : MetaState) :
    MetaOp T → StepOutcome MetaRefusal (MetaState × DeltaVec)
  | .upgradeVk newTable newLayout cert =>
    if s.upgradePolicy.allows c 0 then
      if T.check (T.tableDigest newTable) s.floorSpec cert = true then
        if newLayout = s.layout ∨ T.checkLayout s.layout newLayout cert = true then
          .accepted (s.upgraded T newTable newLayout, [])
        else .refused .layoutIncompatible
      else .refused .floorRegression
    else .refused .unauthorizedCaller
  | .ratchetOptimize newTable newLayout cert =>
    if s.upgradePolicy.allows c 4 ∨ s.upgradePolicy.openRatchet = true then
      if T.measureOf (T.tableDigest newTable) + s.upgradePolicy.ratchetDrop ≤ s.currentMeasure then
        if T.check (T.tableDigest newTable) s.floorSpec cert = true then
          if T.checkPreserves s.vk (T.tableDigest newTable) cert = true then
            if newLayout = s.layout ∨ T.checkLayout s.layout newLayout cert = true then
              .accepted (s.upgraded T newTable newLayout, [])
            else .refused .layoutIncompatible
          else .refused .goodhartFeatureLoss
        else .refused .floorRegression
      else .refused .measureNotReduced
    else .refused .unauthorizedCaller
  | .setDefaultDomain to =>
    if s.upgradePolicy.allows c 1 then .accepted ({ s with defaultDomain := to }, [])
    else .refused .unauthorizedCaller
  | .setTransferHook hook =>
    if s.upgradePolicy.allows c 2 then .accepted ({ s with transferHook := hook }, [])
    else .refused .unauthorizedCaller
  | .setMinConservationGrade grade =>
    if s.upgradePolicy.allows c 3 then .accepted ({ s with minConservationGrade := grade }, [])
    else .refused .unauthorizedCaller

theorem metaStep_upgrade_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {newTable : List MethodEntry} {newLayout : Digest50} {cert : T.Cert} {ds : DeltaVec}
    (h : metaStep T c s (.upgradeVk newTable newLayout cert) = .accepted (s', ds)) :
    s.upgradePolicy.allows c 0 ∧ T.check (T.tableDigest newTable) s.floorSpec cert = true ∧
      (newLayout = s.layout ∨ T.checkLayout s.layout newLayout cert = true) ∧
      s' = s.upgraded T newTable newLayout ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hc
      split at h
      · rename_i hl
        obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
        exact ⟨ha, hc, hl, e1.symm, e2.symm⟩
      · cases h
    · cases h
  · cases h

theorem metaStep_setDefaultDomain_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {to : Option OrderingDomain} {ds : DeltaVec}
    (h : metaStep T c s (.setDefaultDomain to) = .accepted (s', ds)) :
    s.upgradePolicy.allows c 1 ∧ s' = { s with defaultDomain := to } ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
    exact ⟨ha, e1.symm, e2.symm⟩
  · cases h

theorem metaStep_setTransferHook_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {hook : Option Digest50} {ds : DeltaVec}
    (h : metaStep T c s (.setTransferHook hook) = .accepted (s', ds)) :
    s.upgradePolicy.allows c 2 ∧ s' = { s with transferHook := hook } ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
    exact ⟨ha, e1.symm, e2.symm⟩
  · cases h

theorem metaStep_setMinConservationGrade_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {grade : CertGrade} {ds : DeltaVec}
    (h : metaStep T c s (.setMinConservationGrade grade) = .accepted (s', ds)) :
    s.upgradePolicy.allows c 3 ∧ s' = { s with minConservationGrade := grade } ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
    exact ⟨ha, e1.symm, e2.symm⟩
  · cases h

theorem metaStep_ratchet_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {newTable : List MethodEntry} {newLayout : Digest50} {cert : T.Cert} {ds : DeltaVec}
    (h : metaStep T c s (.ratchetOptimize newTable newLayout cert) = .accepted (s', ds)) :
    (s.upgradePolicy.allows c 4 ∨ s.upgradePolicy.openRatchet = true) ∧
      T.measureOf (T.tableDigest newTable) + s.upgradePolicy.ratchetDrop ≤ s.currentMeasure ∧
      T.check (T.tableDigest newTable) s.floorSpec cert = true ∧
      T.checkPreserves s.vk (T.tableDigest newTable) cert = true ∧
      (newLayout = s.layout ∨ T.checkLayout s.layout newLayout cert = true) ∧
      s' = s.upgraded T newTable newLayout ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hm
      split at h
      · rename_i hc
        split at h
        · rename_i hp
          split at h
          · rename_i hl
            obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
            exact ⟨ha, hm, hc, hp, hl, e1.symm, e2.symm⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- A genesis class descriptor: its code refines its floor and keeps it live, and its `vk` is the
digest of its method table. -/
structure MetaGenesis (T : FloorTheory) where
  state : MetaState
  refines : T.Refines state.vk state.floorSpec
  live : T.FloorLive state.vk state.floorSpec
  digest : state.vk = T.tableDigest state.methodTable

/-- The floor is the genesis floor, the code refines it and keeps it live, `vk` is the digest of
the table, the layout reads every commitment the genesis layout reads, and the layout epoch has
not gone back. -/
def MetaInv (T : FloorTheory) (g : MetaGenesis T) (s : MetaState) : Prop :=
  s.floorSpec = g.state.floorSpec ∧ T.Refines s.vk s.floorSpec ∧ T.FloorLive s.vk s.floorSpec ∧
    s.vk = T.tableDigest s.methodTable ∧
    (∀ commit, T.reads g.state.layout commit → T.reads s.layout commit) ∧
    g.state.layoutEpoch ≤ s.layoutEpoch

/-- **An accepted upgrade loses no commitment.** Every state commitment the layout before the
upgrade reads, the layout after it reads. -/
theorem upgrade_keeps_commitments_readable (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.upgradeVk newTable newLayout cert) = .accepted (s', ds)) :
    ∀ commit, T.reads s.layout commit → T.reads s'.layout commit := by
  obtain ⟨_, _, hl, rfl, _⟩ := metaStep_upgrade_accepted h
  intro commit hr
  show T.reads newLayout commit
  rcases hl with e | hk
  · rw [e]
    exact hr
  · exact T.layout_sound _ _ cert hk commit hr

/-- **A change of layout advances the epoch by one; an upgrade that keeps the layout keeps the
epoch.** -/
theorem layout_change_advances_epoch (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.upgradeVk newTable newLayout cert) = .accepted (s', ds)) :
    s'.layout = newLayout ∧ (newLayout = s.layout → s'.layoutEpoch = s.layoutEpoch) ∧
      (newLayout ≠ s.layout → s'.layoutEpoch = s.layoutEpoch + 1) := by
  obtain ⟨_, _, _, rfl, _⟩ := metaStep_upgrade_accepted h
  refine ⟨rfl, fun e => ?_, fun e => ?_⟩
  · show (if newLayout = s.layout then s.layoutEpoch else s.layoutEpoch + 1) = s.layoutEpoch
    simp [e]
  · show (if newLayout = s.layout then s.layoutEpoch else s.layoutEpoch + 1) = s.layoutEpoch + 1
    simp [e]

/-- A change of code never turns the layout epoch back. -/
theorem upgraded_epoch_monotone (T : FloorTheory) (s : MetaState) (newTable : List MethodEntry)
    (newLayout : Digest50) : s.layoutEpoch ≤ (s.upgraded T newTable newLayout).layoutEpoch := by
  show s.layoutEpoch ≤ if newLayout = s.layout then s.layoutEpoch else s.layoutEpoch + 1
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

/-- **An accepted ratchet loses no commitment.** -/
theorem ratchet_keeps_commitments_readable (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.ratchetOptimize newTable newLayout cert) = .accepted (s', ds)) :
    ∀ commit, T.reads s.layout commit → T.reads s'.layout commit := by
  obtain ⟨_, _, _, _, hl, rfl, _⟩ := metaStep_ratchet_accepted h
  intro commit hr
  show T.reads newLayout commit
  rcases hl with e | hk
  · rw [e]
    exact hr
  · exact T.layout_sound _ _ cert hk commit hr

/-- The layout epoch never goes back. -/
theorem layout_epoch_monotone (T : FloorTheory) (c : AuthCtx) (s s' : MetaState) (o : MetaOp T)
    (ds : DeltaVec) (h : metaStep T c s o = .accepted (s', ds)) :
    s.layoutEpoch ≤ s'.layoutEpoch := by
  cases o with
  | upgradeVk newTable newLayout cert =>
    obtain ⟨_, he, hne⟩ := layout_change_advances_epoch T c s s' newTable newLayout cert ds h
    by_cases e : newLayout = s.layout
    · rw [he e]
      exact Nat.le_refl _
    · rw [hne e]
      exact Nat.le_succ _
  | ratchetOptimize newTable newLayout cert =>
    obtain ⟨_, _, _, _, _, rfl, _⟩ := metaStep_ratchet_accepted h
    exact upgraded_epoch_monotone T s newTable newLayout
  | setDefaultDomain to =>
    obtain ⟨_, rfl, _⟩ := metaStep_setDefaultDomain_accepted h
    exact Nat.le_refl _
  | setTransferHook hook =>
    obtain ⟨_, rfl, _⟩ := metaStep_setTransferHook_accepted h
    exact Nat.le_refl _
  | setMinConservationGrade grade =>
    obtain ⟨_, rfl, _⟩ := metaStep_setMinConservationGrade_accepted h
    exact Nat.le_refl _

theorem metaInv_step (T : FloorTheory) (c : AuthCtx) (g : MetaGenesis T) (s : MetaState)
    (o : MetaOp T) (s' : MetaState) (ds : DeltaVec) (hi : MetaInv T g s)
    (h : metaStep T c s o = .accepted (s', ds)) : MetaInv T g s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi
  have hep := layout_epoch_monotone T c s s' o ds h
  cases o with
  | upgradeVk newTable newLayout cert =>
    have hrd := upgrade_keeps_commitments_readable T c s s' newTable newLayout cert ds h
    obtain ⟨_, hc, _, rfl, _⟩ := metaStep_upgrade_accepted h
    exact ⟨h1, T.sound _ _ cert hc, T.live _ _ cert hc, rfl,
      fun commit hr => hrd commit (h5 commit hr), Nat.le_trans h6 hep⟩
  | ratchetOptimize newTable newLayout cert =>
    have hrd := ratchet_keeps_commitments_readable T c s s' newTable newLayout cert ds h
    obtain ⟨_, _, hc, _, _, rfl, _⟩ := metaStep_ratchet_accepted h
    exact ⟨h1, T.sound _ _ cert hc, T.live _ _ cert hc, rfl,
      fun commit hr => hrd commit (h5 commit hr), Nat.le_trans h6 hep⟩
  | setDefaultDomain to =>
    obtain ⟨_, rfl, _⟩ := metaStep_setDefaultDomain_accepted h
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  | setTransferHook hook =>
    obtain ⟨_, rfl, _⟩ := metaStep_setTransferHook_accepted h
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  | setMinConservationGrade grade =>
    obtain ⟨_, rfl, _⟩ := metaStep_setMinConservationGrade_accepted h
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The bushel of bushels.** Its instances are class objects; its operations change a class. -/
def MetaBushel (T : FloorTheory) : BushelSpec where
  State := MetaState
  Params := MetaGenesis T
  Op := MetaOp T
  Refusal := MetaRefusal
  init := fun g => g.state
  step := fun c _ s o => metaStep T c s o
  cohort := fun _ s => [s.upgradePolicy.controller]
  Inv := MetaInv T
  inv_init := fun g => ⟨rfl, g.refines, g.live, g.digest, fun _ h => h, Nat.le_refl _⟩
  inv_step := fun c g s o s' ds hi h => metaInv_step T c g s o s' ds hi h

/-- A class starts within its floor. -/
theorem metaInv_genesis (T : FloorTheory) (g : MetaGenesis T) : MetaInv T g g.state := (MetaBushel T).inv_init g

/-- **Whatever its controllers and optimizers did to a class, its code refines the genesis floor and keeps it live**, and its layout reads every
commitment that the first one read. -/
theorem metaInv_reachable (T : FloorTheory) (g : MetaGenesis T) (os : List (MetaBushel T).Call) (s : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g g.state os = some (s, ds)) : MetaInv T g s :=
  (MetaBushel T).inv_reachable g os s ds h

/-! ## Identity -/

/-- The class object of bushel `id`: the object of `MetaBushel` named by the index `id`. -/
def classInstance (H : MetaState → Digest50) (id : BushelId) (ms : MetaState) : BushelInstance :=
  ⟨metaBushelId, ObjectName.index id, H ms⟩

/-- `obj` is an instance of the class whose class object is `cls`. -/
def InstanceOf (obj cls : BushelInstance) : Prop :=
  cls.bushelId = metaBushelId ∧ ObjectName.index obj.bushelId = cls.instanceId

/-- The class object of `MetaBushel` is an instance of the class it is the object of. -/
theorem meta_is_instance_of_itself (H : MetaState → Digest50) (ms : MetaState) :
    InstanceOf (classInstance H metaBushelId ms) (classInstance H metaBushelId ms) :=
  ⟨rfl, rfl⟩

/-- Every class object is an instance of `MetaBushel`. -/
theorem class_is_instance_of_meta (H : MetaState → Digest50) (id : BushelId) (ms mm : MetaState) :
    InstanceOf (classInstance H id ms) (classInstance H metaBushelId mm) :=
  ⟨rfl, rfl⟩

/-- The asset a bushel issues is named by the bushel's id: the low 64 bits of the name of its
class object, which is the index of that id (`issuedAsset_classInstance`). -/
def issuedAsset (cls : BushelInstance) : AssetId := cls.instanceId.setWidth 64

theorem issuedAsset_classInstance (H : MetaState → Digest50) (id : BushelId) (ms : MetaState) :
    issuedAsset (classInstance H id ms) = id := by
  apply BitVec.eq_of_toNat_eq
  simp only [issuedAsset, classInstance, BitVec.toNat_setWidth, ObjectName.index_toNat]
  exact Nat.mod_eq_of_lt id.isLt

/-- **An upgrade keeps the bushel's identity.** After any accepted meta-operation the class
object has the same bushel id, the same instance id, and so the same asset id; only its state
commitment moved. -/
theorem upgrade_keeps_identity (T : FloorTheory) (H : MetaState → Digest50) (id : BushelId)
    (c : AuthCtx) (ms ms' : MetaState) (o : MetaOp T) (ds : DeltaVec)
    (_h : metaStep T c ms o = .accepted (ms', ds)) :
    (classInstance H id ms').bushelId = (classInstance H id ms).bushelId ∧
      (classInstance H id ms').instanceId = (classInstance H id ms).instanceId ∧
      issuedAsset (classInstance H id ms') = issuedAsset (classInstance H id ms) :=
  ⟨rfl, rfl, rfl⟩

/-- **An upgrade orphans no object.** An instance of the bushel before a meta-operation is an
instance of it after. -/
theorem upgrade_keeps_instances (H : MetaState → Digest50) (id : BushelId) (ms ms' : MetaState)
    (obj : BushelInstance) (h : InstanceOf obj (classInstance H id ms)) :
    InstanceOf obj (classInstance H id ms') :=
  ⟨rfl, h.2⟩

/-- An accepted upgrade to a different table digest does change the code. -/
theorem upgrade_changes_vk (T : FloorTheory) (c : AuthCtx) (ms ms' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c ms (.upgradeVk newTable newLayout cert) = .accepted (ms', ds)) :
    ms'.vk = T.tableDigest newTable := by
  obtain ⟨_, _, _, rfl, _⟩ := metaStep_upgrade_accepted h
  rfl

/-- **An id computed from the code forks on upgrade.** For any derivation `idOf : Digest50 → BushelId`,
an accepted upgrade to different code either gives the bushel (and every asset it issues) a
different id (`idOf ms'.vk ≠ idOf ms.vk`), or exhibits a direct collision of `idOf` on the old
and new code digests (`ms'.vk ≠ ms.vk ∧ idOf ms'.vk = idOf ms.vk`). -/
theorem vk_derived_id_forks (T : FloorTheory) (idOf : Digest50 → BushelId)
    (c : AuthCtx) (ms ms' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c ms (.upgradeVk newTable newLayout cert) = .accepted (ms', ds))
    (hne : T.tableDigest newTable ≠ ms.vk) :
    idOf ms'.vk ≠ idOf ms.vk ∨ (ms'.vk ≠ ms.vk ∧ idOf ms'.vk = idOf ms.vk) := by
  have hvk : ms'.vk ≠ ms.vk := by
    rw [upgrade_changes_vk T c ms ms' newTable newLayout cert ds h]
    exact hne
  if heq : idOf ms'.vk = idOf ms.vk then
    exact Or.inr ⟨hvk, heq⟩
  else
    exact Or.inl heq

/-! ## The gates -/

/-- **An unauthorized caller changes no class.** A caller who does not act for the controller on
the operation's bit is refused, unless the operation is open to everyone under the policy (a
ratchet, when the policy opens ratchets). -/
theorem meta_unauthorized_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState) (o : MetaOp T)
    (h : ¬ s.upgradePolicy.allows c (metaBit o))
    (hp : o.permissionless s.upgradePolicy = false) :
    metaStep T c s o = .refused .unauthorizedCaller := by
  cases o <;> simp only [metaBit] at h <;> simp only [MetaOp.permissionless] at hp <;>
    simp only [metaStep, h, hp, Bool.false_eq_true, or_self, ↓reduceIte]

/-- Every operation but a ratchet needs the controller, whatever the policy. -/
theorem permissionless_only_ratchet {T : FloorTheory} (pol : AuthPolicy) (o : MetaOp T)
    (h : o.permissionless pol = true) :
    ∃ newTable newLayout cert, o = .ratchetOptimize newTable newLayout cert := by
  cases o with
  | ratchetOptimize newTable newLayout cert => exact ⟨newTable, newLayout, cert, rfl⟩
  | _ => simp [MetaOp.permissionless] at h

/-- A caller who is not the controller and holds no grant rooted at the controller is refused
every operation the policy does not open to everyone. -/
theorem meta_stranger_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState) (o : MetaOp T)
    (hc : c.caller ≠ s.upgradePolicy.controller) (hr : c.grant.root ≠ s.upgradePolicy.controller)
    (hp : o.permissionless s.upgradePolicy = false) :
    metaStep T c s o = .refused .unauthorizedCaller :=
  meta_unauthorized_refused T c s o (c.actsFor_ne _ _ hc hr) hp

/-- **A closed ratchet is the controller's.** When the policy names no positive least drop, a
caller who does not act for the controller is refused every ratchet. -/
theorem ratchet_closed_refuses_stranger (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
    (h : ¬ s.upgradePolicy.allows c 4) (hclosed : s.upgradePolicy.openRatchet = false) :
    metaStep T c s (.ratchetOptimize newTable newLayout cert) = .refused .unauthorizedCaller :=
  meta_unauthorized_refused T c s _ h hclosed

/-- **A grant on a bushel's instances is no authority over its class.** Bit `0` is `settle` on
an escrow and `upgradeVk` on a class object, and bit `1` is `roll` and `migrate`. A caller who
is not the controller, holding a grant scoped to the instances of a bushel other than
`MetaBushel` or to one of them, is refused every meta-operation on every class object that the
policy does not open to everyone, whatever the grant's root and mask. -/
theorem tooth_tab_grant_cannot_upgrade_class (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (o : MetaOp T) (b : BushelId)
    (hs : c.grant.scope = .bushel b ∨ ∃ i, c.grant.scope = .object b i) (hb : b ≠ metaBushelId)
    (ht : c.target.bushelId = metaBushelId) (hc : c.caller ≠ s.upgradePolicy.controller)
    (hp : o.permissionless s.upgradePolicy = false) :
    metaStep T c s o = .refused .unauthorizedCaller := by
  refine meta_unauthorized_refused T c s o (fun h => hc ?_) hp
  have hout : c.actsFor (metaBit o) = c.caller :=
    c.bushel_grant_cannot_cross_class b c.target (metaBit o) hs (by rw [ht]; exact Ne.symm hb)
  exact hout.symm.trans h

/-- **Self-bound class refusal (no trusted `c.target` hypothesis).** Dispatching a meta-operation
the policy does not open to everyone to the class object `⟨metaBushelId, ObjectName.index b⟩` under a grant scoped
to bushel `b`'s instances is refused unconditionally, even if `c.target` was spoofed to match the
grant's scope. -/
theorem tooth_tab_grant_cannot_upgrade_class_selfBound (T : FloorTheory) (c : AuthCtx)
    (g : MetaGenesis T) (s : MetaState) (o : MetaOp T) (b : BushelId)
    (hs : c.grant.scope = .bushel b ∨ ∃ i, c.grant.scope = .object b i) (hb : b ≠ metaBushelId)
    (hc : c.caller ≠ s.upgradePolicy.controller)
    (hp : o.permissionless s.upgradePolicy = false) :
    (MetaBushel T).stepOn ⟨metaBushelId, ObjectName.index b⟩ c g s o = none := by
  by_cases ht : c.target = ⟨metaBushelId, ObjectName.index b⟩
  · rw [(MetaBushel T).stepOn_eq_step?_of_eq ⟨metaBushelId, ObjectName.index b⟩ c g s o ht]
    show (metaStep T c s o).toOption = none
    rw [tooth_tab_grant_cannot_upgrade_class T c s o b hs hb (by rw [ht]) hc hp]
    rfl
  · exact (MetaBushel T).stepOn_refuses_spoofed_target ⟨metaBushelId, ObjectName.index b⟩ c g s o ht

/-- **An accepted upgrade refines the floor.** -/
theorem upgrade_accepted_refines_floor (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.upgradeVk newTable newLayout cert) = .accepted (s', ds)) :
    T.Refines s'.vk s.floorSpec := by
  obtain ⟨_, hc, _, rfl, _⟩ := metaStep_upgrade_accepted h
  exact T.sound _ _ cert hc

/-- **An accepted upgrade keeps the floor safe and live.** The new code shows only behaviours
the floor permits, and out of every situation the floor counts as live it admits a behaviour
that makes progress. -/
theorem upgrade_preserves_liveness_and_safety (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.upgradeVk newTable newLayout cert) = .accepted (s', ds)) :
    T.Refines s'.vk s.floorSpec ∧ T.FloorLive s'.vk s.floorSpec := by
  obtain ⟨_, hc, _, rfl, _⟩ := metaStep_upgrade_accepted h
  exact ⟨T.sound _ _ cert hc, T.live _ _ cert hc⟩

/-- An upgrade without a checked certificate is refused, whoever asks. -/
theorem upgrade_without_cert_not_accepted (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
    (hbad : T.check (T.tableDigest newTable) s.floorSpec cert = false) :
    (metaStep T c s (.upgradeVk newTable newLayout cert)).toOption = none := by
  cases h : metaStep T c s (.upgradeVk newTable newLayout cert) with
  | refused r => rfl
  | accepted r =>
    have hc := (metaStep_upgrade_accepted (s' := r.1) (ds := r.2) h).2.1
    rw [hbad] at hc
    cases hc

/-- **A dead upgrade is refused.** A method table whose code admits no behaviour, offered to a
class whose floor has a live situation, is accepted from nobody with any certificate; from the
controller the refusal is `floorRegression`. -/
theorem tooth_dead_upgrade_refused_by_metaStep (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
    (hdead : T.Dead (T.tableDigest newTable)) (σ : T.Situation) (hσ : T.liveAt s.floorSpec σ) :
    (metaStep T c s (.upgradeVk newTable newLayout cert)).toOption = none ∧
      (s.upgradePolicy.allows c 0 →
        metaStep T c s (.upgradeVk newTable newLayout cert) = .refused .floorRegression) := by
  have hbad := dead_code_has_no_certificate T _ s.floorSpec cert hdead σ hσ
  refine ⟨upgrade_without_cert_not_accepted T c s newTable newLayout cert hbad, fun ha => ?_⟩
  simp only [metaStep, ha, hbad, ↓reduceIte, Bool.false_eq_true]

/-- **An upgrade to a layout that drops commitments is refused.** The controller, with a
certificate that checks for the code, naming a layout other than the current one that the
certificate does not show compatible, is refused as `layoutIncompatible`. -/
theorem tooth_incompatible_layout_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
    (ha : s.upgradePolicy.allows c 0)
    (hc : T.check (T.tableDigest newTable) s.floorSpec cert = true) (hne : newLayout ≠ s.layout)
    (hbad : T.checkLayout s.layout newLayout cert = false) :
    metaStep T c s (.upgradeVk newTable newLayout cert) = .refused .layoutIncompatible := by
  simp only [metaStep, ha, hc, hne, hbad, ↓reduceIte, Bool.false_eq_true, or_self]

/-- **The floor holds along every history.** In every state a class reaches from its genesis by
accepted meta-operations, the floor is the genesis floor and the code refines it. -/
theorem meta_floor_invariant (T : FloorTheory) (g : MetaGenesis T)
    (os : List (MetaBushel T).Call) (s' : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g ((MetaBushel T).init g) os = some (s', ds)) :
    s'.floorSpec = g.state.floorSpec ∧ T.Refines s'.vk g.state.floorSpec := by
  obtain ⟨h1, h2, _⟩ := (MetaBushel T).inv_reachable g os s' ds h
  exact ⟨h1, h1 ▸ h2⟩

/-- **No history of upgrades bricks a class.** In every state a class reaches from its genesis
by accepted meta-operations, out of every situation the genesis floor counts as live the code
admits a behaviour that makes progress. -/
theorem upgrade_never_bricks (T : FloorTheory) (g : MetaGenesis T)
    (os : List (MetaBushel T).Call) (s' : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g ((MetaBushel T).init g) os = some (s', ds))
    (σ : T.Situation) (hσ : T.liveAt g.state.floorSpec σ) : T.canExit s'.vk σ := by
  obtain ⟨h1, _, h3, _⟩ := (MetaBushel T).inv_reachable g os s' ds h
  exact h3 σ (h1 ▸ hσ)

/-- **No history of upgrades loses a commitment or turns the layout epoch back.** -/
theorem meta_layout_invariant (T : FloorTheory) (g : MetaGenesis T)
    (os : List (MetaBushel T).Call) (s' : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g ((MetaBushel T).init g) os = some (s', ds)) :
    (∀ commit, T.reads g.state.layout commit → T.reads s'.layout commit) ∧
      g.state.layoutEpoch ≤ s'.layoutEpoch := by
  obtain ⟨_, _, _, _, h5, h6⟩ := (MetaBushel T).inv_reachable g os s' ds h
  exact ⟨h5, h6⟩

/-! ## The floor as a permanent exit

An accepted upgrade proves that the new code refines the floor and keeps it live, but a proof is
not code: if the controller publishes `vk` and withholds the circuit it names, nobody can prove
a turn under it, and every instance is frozen however live the certificate says it is. So a
verifier admits a turn under the class's current code, and, for an exit, under the floor itself.
The floor never changes (`meta_floor_invariant`), so its circuit is the one every holder already
has from genesis. -/

/-- **The circuits a verifier admits a turn under**: the current code, and for an exit the floor. -/
def admitsTurnVk (ms : MetaState) (isExit : Bool) (turnVk : Digest50) : Bool :=
  decide (turnVk = ms.vk) || (isExit && decide (turnVk = ms.floorSpec))

theorem admitsTurnVk_iff (ms : MetaState) (isExit : Bool) (turnVk : Digest50) :
    admitsTurnVk ms isExit turnVk = true ↔
      turnVk = ms.vk ∨ (isExit = true ∧ turnVk = ms.floorSpec) := by
  simp [admitsTurnVk]

/-- A turn that is not an exit is admitted only under the current code. -/
theorem admitsTurnVk_nonExit (ms : MetaState) (turnVk : Digest50) :
    admitsTurnVk ms false turnVk = true ↔ turnVk = ms.vk := by
  simp [admitsTurnVk]

/-- **The floor is no general bypass.** When the code is not the floor, a turn that is not an
exit is refused under the floor. -/
theorem tooth_floor_refused_for_non_exit (ms : MetaState) (hne : ms.floorSpec ≠ ms.vk) :
    admitsTurnVk ms false ms.floorSpec = false := by
  cases h : admitsTurnVk ms false ms.floorSpec with
  | false => rfl
  | true => exact absurd ((admitsTurnVk_nonExit ms _).1 h) hne

/-- **A turn under superseded code is refused**, exit or not. -/
theorem tooth_stale_vk_refused (ms : MetaState) (isExit : Bool) (oldVk : Digest50)
    (hv : oldVk ≠ ms.vk) (hf : oldVk ≠ ms.floorSpec) : admitsTurnVk ms isExit oldVk = false := by
  cases h : admitsTurnVk ms isExit oldVk with
  | false => rfl
  | true =>
    rcases (admitsTurnVk_iff ms isExit oldVk).1 h with e | ⟨_, e⟩
    · exact absurd e hv
    · exact absurd e hf

/-- **A unilateral exit under the floor survives every upgrade.** In every state a class reaches
from its genesis by accepted meta-operations, whatever its current `vk` is, and whether or not
anyone holds the circuit that `vk` names:

* an exit proved under the genesis floor is admitted;
* out of every situation the genesis floor counts as live, the floor admits a behaviour that
  makes progress, so such an exit exists to be proved.

The second half holds because the genesis code refines the floor and keeps it live. -/
theorem unilateral_floor_exit_survives_any_upgrade (T : FloorTheory) (g : MetaGenesis T)
    (os : List (MetaBushel T).Call) (s' : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g ((MetaBushel T).init g) os = some (s', ds)) :
    (∀ vk : Digest50, admitsTurnVk { s' with vk := vk } true g.state.floorSpec = true) ∧
      ∀ σ, T.liveAt g.state.floorSpec σ → T.canExit g.state.floorSpec σ := by
  have hf := (meta_floor_invariant T g os s' ds h).1
  refine ⟨fun vk => (admitsTurnVk_iff _ true _).2 (.inr ⟨rfl, hf.symm⟩), fun σ hσ => ?_⟩
  obtain ⟨b, hp, hb⟩ := g.live σ hσ
  exact ⟨b, hp, g.refines b hb⟩

/-! ## The measure ratchet

`ratchetOptimize` replaces a class's code by cheaper code. When the policy names a positive least
drop, anyone may submit one, so the class can be optimized by whoever finds a cheaper circuit
without the controller's say. What such a stranger can do is bounded three ways. The new code is
held to the floor exactly as an upgrade is (`ratchet_preserves_floor_and_exit`). It must show
every behaviour the current code shows (`ratchet_preserves_old_behaviours`): a measure that only
counts rows rewards refusing calls, and code that keeps the exit and drops everything else is
cheap, refines the floor and keeps it live, and is refused
(`tooth_goodhart_feature_lobotomy_refused`). And it must be cheaper by at least the policy's drop,
never less than one (`ratchet_strictly_decreases_measure`), so a no-op ratchet is refused from
everyone and a run of ratchets is no longer than the measure it starts from
(`ratchet_chain_finite_bounded_by_initial_measure`, `tooth_zero_drop_ratchet_grief_refused`).
The ratchet is a `MetaOp`, so `meta_floor_invariant`, `upgrade_never_bricks` and
`unilateral_floor_exit_survives_any_upgrade` cover every history mixing upgrades and ratchets. -/

/-- Every meta-operation keeps the policy. -/
theorem metaStep_keeps_policy (T : FloorTheory) (c : AuthCtx) (s s' : MetaState) (o : MetaOp T)
    (ds : DeltaVec) (h : metaStep T c s o = .accepted (s', ds)) :
    s'.upgradePolicy = s.upgradePolicy := by
  cases o with
  | upgradeVk newTable newLayout cert =>
    obtain ⟨_, _, _, rfl, _⟩ := metaStep_upgrade_accepted h
    rfl
  | ratchetOptimize newTable newLayout cert =>
    obtain ⟨_, _, _, _, _, rfl, _⟩ := metaStep_ratchet_accepted h
    rfl
  | setDefaultDomain to =>
    obtain ⟨_, rfl, _⟩ := metaStep_setDefaultDomain_accepted h
    rfl
  | setTransferHook hook =>
    obtain ⟨_, rfl, _⟩ := metaStep_setTransferHook_accepted h
    rfl
  | setMinConservationGrade grade =>
    obtain ⟨_, rfl, _⟩ := metaStep_setMinConservationGrade_accepted h
    rfl

/-- **The recorded measure is the measure of the code.** If it was before a meta-operation, it is
after. -/
theorem currentMeasure_tracks_vk (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (o : MetaOp T) (ds : DeltaVec) (h : metaStep T c s o = .accepted (s', ds))
    (hm : s.currentMeasure = T.measureOf s.vk) : s'.currentMeasure = T.measureOf s'.vk := by
  cases o with
  | upgradeVk newTable newLayout cert =>
    obtain ⟨_, _, _, rfl, _⟩ := metaStep_upgrade_accepted h
    rfl
  | ratchetOptimize newTable newLayout cert =>
    obtain ⟨_, _, _, _, _, rfl, _⟩ := metaStep_ratchet_accepted h
    rfl
  | setDefaultDomain to =>
    obtain ⟨_, rfl, _⟩ := metaStep_setDefaultDomain_accepted h
    exact hm
  | setTransferHook hook =>
    obtain ⟨_, rfl, _⟩ := metaStep_setTransferHook_accepted h
    exact hm
  | setMinConservationGrade grade =>
    obtain ⟨_, rfl, _⟩ := metaStep_setMinConservationGrade_accepted h
    exact hm

/-- Along any run of accepted calls, a recorded measure that is the code's stays the code's. -/
theorem currentMeasure_tracks_vk_run (T : FloorTheory) (g : MetaGenesis T) :
    ∀ (os : List (MetaBushel T).Call) (s s' : MetaState) (ds : DeltaVec),
      s.currentMeasure = T.measureOf s.vk → (MetaBushel T).run g s os = some (s', ds) →
      s'.currentMeasure = T.measureOf s'.vk
  | [], s, s', ds, hm, h => by
    simp only [BushelSpec.run] at h
    obtain ⟨rfl, _⟩ := h
    exact hm
  | (c, o) :: os, s, s', ds, hm, h => by
    simp only [BushelSpec.run] at h
    cases hs : (MetaBushel T).step? c g s o with
    | none => simp [hs] at h
    | some r =>
      obtain ⟨s1, d1⟩ := r
      simp only [hs] at h
      cases hr : (MetaBushel T).run g s1 os with
      | none => simp [hr] at h
      | some r2 =>
        obtain ⟨s2, d2⟩ := r2
        simp only [hr] at h
        obtain ⟨rfl, _⟩ := h
        have hstep : metaStep T c s o = .accepted (s1, d1) := (MetaBushel T).step?_eq_some.mp hs
        exact currentMeasure_tracks_vk_run T g os s1 _ d2
          (currentMeasure_tracks_vk T c s s1 o d1 hstep hm) hr

/-- **The recorded measure of every reachable class is the measure of its code**, when the
genesis records its own. -/
theorem currentMeasure_reachable (T : FloorTheory) (g : MetaGenesis T)
    (hg : g.state.currentMeasure = T.measureOf g.state.vk)
    (os : List (MetaBushel T).Call) (s' : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g ((MetaBushel T).init g) os = some (s', ds)) :
    s'.currentMeasure = T.measureOf s'.vk :=
  currentMeasure_tracks_vk_run T g os _ s' ds hg h

/-- **An accepted ratchet lowers the measure by at least the policy's drop**, and so strictly. -/
theorem ratchet_strictly_decreases_measure (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.ratchetOptimize newTable newLayout cert) = .accepted (s', ds)) :
    s'.currentMeasure + s.upgradePolicy.ratchetDrop ≤ s.currentMeasure ∧
      s'.currentMeasure < s.currentMeasure := by
  obtain ⟨_, hm, _, _, _, rfl, _⟩ := metaStep_ratchet_accepted h
  have hd := s.upgradePolicy.ratchetDrop_pos
  have hm' : (s.upgraded T newTable newLayout).currentMeasure + s.upgradePolicy.ratchetDrop ≤
      s.currentMeasure := hm
  exact ⟨hm', by omega⟩

/-- **A run of ratchets is no longer than the measure it starts from.** From any class object,
calls that are all ratchets and all accepted lower the measure by at least the policy's drop
each, so there are at most `s.currentMeasure` of them. -/
theorem ratchet_chain_finite_bounded_by_initial_measure (T : FloorTheory) (g : MetaGenesis T) :
    ∀ (os : List (MetaBushel T).Call) (s s' : MetaState) (ds : DeltaVec),
      (∀ p ∈ os, ∃ newTable newLayout cert, p.2 = MetaOp.ratchetOptimize newTable newLayout cert) →
      (MetaBushel T).run g s os = some (s', ds) →
      s'.currentMeasure + os.length * s.upgradePolicy.ratchetDrop ≤ s.currentMeasure ∧
        s'.upgradePolicy = s.upgradePolicy
  | [], s, s', ds, _, h => by
    simp only [BushelSpec.run] at h
    obtain ⟨rfl, _⟩ := h
    simp
  | (c, o) :: os, s, s', ds, hall, h => by
    simp only [BushelSpec.run] at h
    cases hs : (MetaBushel T).step? c g s o with
    | none => simp [hs] at h
    | some r =>
      obtain ⟨s1, d1⟩ := r
      simp only [hs] at h
      cases hr : (MetaBushel T).run g s1 os with
      | none => simp [hr] at h
      | some r2 =>
        obtain ⟨s2, d2⟩ := r2
        simp only [hr] at h
        obtain ⟨rfl, _⟩ := h
        have hstep : metaStep T c s o = .accepted (s1, d1) := (MetaBushel T).step?_eq_some.mp hs
        obtain ⟨newTable, newLayout, cert, ho⟩ := hall (c, o) (List.mem_cons_self ..)
        simp only at ho
        subst ho
        have hdec := (ratchet_strictly_decreases_measure T c s s1 newTable newLayout cert d1 hstep).1
        have hpol := metaStep_keeps_policy T c s s1 _ d1 hstep
        obtain ⟨ih, ihp⟩ := ratchet_chain_finite_bounded_by_initial_measure T g os s1 _ d2
          (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hr
        rw [hpol] at ih
        refine ⟨?_, ihp.trans hpol⟩
        rw [List.length_cons, Nat.succ_mul]
        omega

/-- The number of accepted ratchets in a row is at most the starting measure. -/
theorem ratchet_chain_length_le_initial_measure (T : FloorTheory) (g : MetaGenesis T)
    (os : List (MetaBushel T).Call) (s s' : MetaState) (ds : DeltaVec)
    (hall : ∀ p ∈ os, ∃ newTable newLayout cert, p.2 = MetaOp.ratchetOptimize newTable newLayout cert)
    (h : (MetaBushel T).run g s os = some (s', ds)) : os.length ≤ s.currentMeasure := by
  have hb := (ratchet_chain_finite_bounded_by_initial_measure T g os s s' ds hall h).1
  have hk : os.length * 1 ≤ os.length * s.upgradePolicy.ratchetDrop :=
    Nat.mul_le_mul_left _ s.upgradePolicy.ratchetDrop_pos
  rw [Nat.mul_one] at hk
  omega

/-- **An accepted ratchet keeps the floor and its exit.** The floor is unchanged, the new code
refines it and keeps it live, and an exit proved under the floor is admitted whatever the code. -/
theorem ratchet_preserves_floor_and_exit (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.ratchetOptimize newTable newLayout cert) = .accepted (s', ds)) :
    s'.floorSpec = s.floorSpec ∧ T.Refines s'.vk s.floorSpec ∧ T.FloorLive s'.vk s.floorSpec ∧
      ∀ vk, admitsTurnVk { s' with vk := vk } true s.floorSpec = true := by
  obtain ⟨_, _, hc, _, _, rfl, _⟩ := metaStep_ratchet_accepted h
  exact ⟨rfl, T.sound _ _ cert hc, T.live _ _ cert hc,
    fun _ => (admitsTurnVk_iff _ true _).2 (.inr ⟨rfl, rfl⟩)⟩

/-- **An accepted ratchet loses no behaviour.** Every behaviour the code showed before, it shows
after. -/
theorem ratchet_preserves_old_behaviours (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.ratchetOptimize newTable newLayout cert) = .accepted (s', ds)) :
    T.PreservesDefined s.vk s'.vk := by
  obtain ⟨_, _, _, hp, _, rfl, _⟩ := metaStep_ratchet_accepted h
  exact T.preserves_sound _ _ cert hp

/-- An accepted ratchet's certificate passes `checkRatchet` from the old code to the new. -/
theorem ratchet_accepted_checkRatchet (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.ratchetOptimize newTable newLayout cert) = .accepted (s', ds)) :
    T.checkRatchet s.vk s'.vk s.floorSpec cert = true := by
  obtain ⟨_, _, hc, hp, _, rfl, _⟩ := metaStep_ratchet_accepted h
  exact Bool.and_eq_true_iff.mpr ⟨hc, hp⟩

/-- **A ratchet that is not cheaper enough is refused**, from anyone allowed to ratchet. -/
theorem ratchet_without_drop_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
    (ha : s.upgradePolicy.allows c 4 ∨ s.upgradePolicy.openRatchet = true)
    (hm : s.currentMeasure < T.measureOf (T.tableDigest newTable) + s.upgradePolicy.ratchetDrop) :
    metaStep T c s (.ratchetOptimize newTable newLayout cert) = .refused .measureNotReduced := by
  have hn := Nat.not_le.mpr hm
  simp only [metaStep, ha, hn, ↓reduceIte]

/-- **A ratchet that drops a behaviour is refused**, however cheap and however floor-safe. -/
theorem ratchet_feature_loss_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (newLayout : Digest50) (cert : T.Cert)
    (ha : s.upgradePolicy.allows c 4 ∨ s.upgradePolicy.openRatchet = true)
    (hm : T.measureOf (T.tableDigest newTable) + s.upgradePolicy.ratchetDrop ≤ s.currentMeasure)
    (hc : T.check (T.tableDigest newTable) s.floorSpec cert = true)
    (hp : T.checkPreserves s.vk (T.tableDigest newTable) cert = false) :
    metaStep T c s (.ratchetOptimize newTable newLayout cert) = .refused .goodhartFeatureLoss := by
  simp only [metaStep, ha, hm, hc, hp, Bool.false_eq_true, ↓reduceIte]

/-! ### A concrete ratchet

A floor that permits an exit and a partial spend, code that shows both at measure `1000`, an
optimization that shows both at `600`, and a lobotomy that keeps only the exit at `200`. -/

namespace RatchetDemo

set_option exponentiation.threshold 512

inductive Feature where
  | exit
  | spendPartial
  deriving DecidableEq, Repr

def floorVk : Digest50 := 1#400
def oldVk : Digest50 := 2#400
def optVk : Digest50 := 3#400
def lobotomizedVk : Digest50 := 4#400

/-- What each code shows, and what the floor permits. -/
def features (d : Digest50) : List Feature :=
  if d = floorVk ∨ d = oldVk ∨ d = optVk then [.exit, .spendPartial]
  else if d = lobotomizedVk then [.exit] else []

def measure (d : Digest50) : Nat :=
  if d = oldVk then 1000 else if d = optVk then 600 else if d = lobotomizedVk then 200 else 0

def tableOf (d : Digest50) : List MethodEntry := [⟨0#64, d, false, false⟩]

def digestOf : List MethodEntry → Digest50
  | e :: _ => e.circuit
  | [] => 0#400

/-- The floor check asks for refinement and an exit; the preservation check asks that every
feature of the old code is a feature of the new. -/
def theory : FloorTheory where
  Behaviour := Feature
  admits := fun d b => b ∈ features d
  Situation := Unit
  liveAt := fun floor _ => floor = floorVk
  progress := fun _ b => b = .exit
  Cert := Unit
  check := fun vk floor _ =>
    decide (floor = floorVk) && decide (∀ b ∈ features vk, b ∈ features floor) &&
      decide (Feature.exit ∈ features vk)
  sound := by
    intro vk floor _ hc b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2 b hb
  live := by
    intro vk floor _ hc _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨.exit, rfl, hc.2⟩
  reads := fun _ _ => True
  checkLayout := fun _ _ _ => true
  layout_sound := fun _ _ _ _ _ h => h
  tableDigest := digestOf
  measureOf := measure
  checkPreserves := fun old new _ => decide (∀ b ∈ features old, b ∈ features new)
  preserves_sound := fun _ _ _ h b hb => of_decide_eq_true h b hb

def controller : PrincipalId := 7#64
def stranger : PrincipalId := 99#64

/-- The class runs the old code at measure `1000`; `minDrop` is its ratchet policy. -/
def cls (minDrop : Option Nat) : MetaState where
  vk := oldVk
  floorSpec := floorVk
  upgradePolicy := { controller := controller, ratchetMinDrop := minDrop }
  methodTable := tableOf oldVk
  layout := 0#400
  layoutEpoch := 0
  currentMeasure := 1000

theorem stranger_not_controller (minDrop : Option Nat) (t : Target) (era : BitVec 64) (bit : Nat) :
    ¬ (cls minDrop).upgradePolicy.allows (AuthCtx.self stranger t era) bit := by
  rw [AuthPolicy.allows, AuthCtx.self_actsFor]
  show ¬ (99#64 : PrincipalId) = 7#64
  decide

/-- **A stranger's honest optimization is accepted.** Under a policy with least drop `100`, a
principal who is not the controller replaces the code by the optimization, which keeps both
features, and the measure goes from `1000` to `600`. -/
theorem stranger_optimization_accepted (t : Target) (era : BitVec 64) :
    metaStep theory (AuthCtx.self stranger t era) (cls (some 100))
        (.ratchetOptimize (tableOf optVk) (0#400) ()) =
      .accepted ((cls (some 100)).upgraded theory (tableOf optVk) (0#400), []) ∧
    ((cls (some 100)).upgraded theory (tableOf optVk) (0#400)).currentMeasure = 600 := by
  have ha : (cls (some 100)).upgradePolicy.openRatchet = true := by decide
  have hm : theory.measureOf (theory.tableDigest (tableOf optVk)) +
      (cls (some 100)).upgradePolicy.ratchetDrop ≤ (cls (some 100)).currentMeasure := by decide
  have hc : theory.check (theory.tableDigest (tableOf optVk)) (cls (some 100)).floorSpec () =
      true := by decide
  have hp : theory.checkPreserves (cls (some 100)).vk (theory.tableDigest (tableOf optVk)) () =
      true := by decide
  have hl : (0#400 : Digest50) = (cls (some 100)).layout := rfl
  refine ⟨?_, by decide⟩
  simp only [metaStep, ha, hm, hc, hp, hl, or_true, true_or, ↓reduceIte]

/-- **The optimizer cannot buy a smaller circuit by dropping a feature.** The lobotomized code
keeps only the exit. It refines the floor, keeps the floor live, passes the floor check, and is
cheap enough (`200` against `1000`, least drop `100`), so a gate that asked only for floor safety
and a lower measure would take it. It does not show the partial spend the old code shows, and
`metaStep` refuses it from every caller as `goodhartFeatureLoss`. -/
#tooth tooth_goodhart_feature_lobotomy_refused :
    theory.Refines lobotomizedVk floorVk ∧ theory.FloorLive lobotomizedVk floorVk ∧
      theory.check lobotomizedVk floorVk () = true ∧
      measure lobotomizedVk + (cls (some 100)).upgradePolicy.ratchetDrop ≤
        (cls (some 100)).currentMeasure ∧
      ¬ theory.PreservesDefined oldVk lobotomizedVk ∧
      ∀ c : AuthCtx, metaStep theory c (cls (some 100))
          (.ratchetOptimize (tableOf lobotomizedVk) (0#400) ()) = .refused .goodhartFeatureLoss := by
  have hc : theory.check lobotomizedVk floorVk () = true := by decide
  refine ⟨theory.sound _ _ () hc, theory.live _ _ () hc, hc, by decide, fun hp => ?_, fun c => ?_⟩
  · have h := hp .spendPartial (show Feature.spendPartial ∈ features oldVk by decide)
    exact absurd (show Feature.spendPartial ∈ features lobotomizedVk from h) (by decide)
  · exact ratchet_feature_loss_refused theory c _ _ _ () (Or.inr (by decide)) (by decide) hc
      (by decide)

/-- **No-op churn is refused.** With least drop `0` the ratchet is closed to strangers; with least
drop `100`, a ratchet back to the current code (measure `1000` against `1000`) is refused from
every caller; and with least drop `0` even the controller's no-op ratchet is refused, because the
drop is never less than one. -/
#tooth tooth_zero_drop_ratchet_grief_refused :
    (∀ t era, metaStep theory (AuthCtx.self stranger t era) (cls (some 0))
        (.ratchetOptimize (tableOf optVk) (0#400) ()) = .refused .unauthorizedCaller) ∧
    (∀ c : AuthCtx, metaStep theory c (cls (some 100))
        (.ratchetOptimize (tableOf oldVk) (0#400) ()) = .refused .measureNotReduced) ∧
    (∀ t era, metaStep theory (AuthCtx.self controller t era) (cls (some 0))
        (.ratchetOptimize (tableOf oldVk) (0#400) ()) = .refused .measureNotReduced) := by
  refine ⟨fun t era => ?_, fun c => ?_, fun t era => ?_⟩
  · exact ratchet_closed_refuses_stranger theory _ _ _ _ ()
      (stranger_not_controller _ t era 4) (by decide)
  · exact ratchet_without_drop_refused theory c _ _ _ () (Or.inr (by decide)) (by decide)
  · exact ratchet_without_drop_refused theory _ _ _ _ ()
      (Or.inl (AuthCtx.self_actsFor _ _ _ _)) (by decide)

end RatchetDemo

/-! ## Ordering domains: freshness and exit -/

/-- What a verifier concludes about a root. -/
inductive Freshness where
  | fresh
  /-- Accepted, `lagEras` eras behind: a warning the verifier must surface. -/
  | stale (lagEras : Nat)
  | expired
  deriving DecidableEq, Repr

/-- The judgement of a verifier at era `nowEra` holding a root of era `rootEra`. -/
def OrderingDomain.judge (d : OrderingDomain) (rootEra nowEra : UInt64) : Freshness :=
  match d with
  | .localPeer => .fresh
  | .checkpointSpine _ => if nowEra.toNat ≤ rootEra.toNat then .fresh else .expired
  | .federation _ grace =>
    if nowEra.toNat ≤ rootEra.toNat then .fresh
    else if nowEra.toNat - rootEra.toNat ≤ grace.toNat then .stale (nowEra.toNat - rootEra.toNat)
    else .expired

/-- **A federation's root is usable offline, within its grace, with a warning.** -/
theorem federation_stale_within_grace (rootId : Digest50) (grace rootEra nowEra : UInt64)
    (hlate : rootEra.toNat < nowEra.toNat) (hin : nowEra.toNat - rootEra.toNat ≤ grace.toNat) :
    (OrderingDomain.federation rootId grace).judge rootEra nowEra =
      .stale (nowEra.toNat - rootEra.toNat) := by
  have h1 : ¬ nowEra.toNat ≤ rootEra.toNat := by omega
  simp only [OrderingDomain.judge, h1, hin, ↓reduceIte]

/-- Past its grace a federation's root is refused. -/
theorem federation_expired_past_grace (rootId : Digest50) (grace rootEra nowEra : UInt64)
    (hout : grace.toNat < nowEra.toNat - rootEra.toNat) :
    (OrderingDomain.federation rootId grace).judge rootEra nowEra = .expired := by
  have h1 : ¬ nowEra.toNat ≤ rootEra.toNat := by omega
  have h2 : ¬ nowEra.toNat - rootEra.toNat ≤ grace.toNat := by omega
  simp only [OrderingDomain.judge, h1, h2, ↓reduceIte]

/-- A checkpoint chain accepts no stale root. -/
theorem spine_never_stale (domainId : Digest50) (rootEra nowEra : UInt64) (lag : Nat) :
    (OrderingDomain.checkpointSpine domainId).judge rootEra nowEra ≠ .stale lag := by
  simp only [OrderingDomain.judge]
  split <;> intro h <;> cases h

/-- **Advisory default domain updates keep class code, floor, and hooks intact.** -/
theorem setDefaultDomain_keeps_code (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (to : Option OrderingDomain) (ds : DeltaVec)
    (h : metaStep T c s (.setDefaultDomain to) = .accepted (s', ds)) :
    s'.vk = s.vk ∧ s'.floorSpec = s.floorSpec ∧ s'.upgradePolicy = s.upgradePolicy ∧
      s'.methodTable = s.methodTable ∧ s'.defaultDomain = to ∧
      s'.transferHook = s.transferHook ∧ s'.minConservationGrade = s.minConservationGrade := by
  obtain ⟨_, rfl, _⟩ := metaStep_setDefaultDomain_accepted h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Updating the advisory default domain keeps the layout and its epoch. -/
theorem setDefaultDomain_keeps_layout (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (to : Option OrderingDomain) (ds : DeltaVec)
    (h : metaStep T c s (.setDefaultDomain to) = .accepted (s', ds)) :
    s'.layout = s.layout ∧ s'.layoutEpoch = s.layoutEpoch := by
  obtain ⟨_, rfl, _⟩ := metaStep_setDefaultDomain_accepted h
  exact ⟨rfl, rfl⟩

/-- Derive an `IssuerHook` `HookRegistry` directly from a class map `BushelId → Option MetaState`. -/
def hookRegistryOfClasses (classes : BushelId → Option MetaState) : HookRegistry :=
  fun asset => (classes asset).bind MetaState.transferHook

/-- Pinning `transferHook = some hookDigest` on class `asset` immediately arms `hookRegistryOfClasses`. -/
theorem setTransferHook_arms_registry (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (hook : Digest50) (ds : DeltaVec)
    (h : metaStep T c s (.setTransferHook (some hook)) = .accepted (s', ds))
    (asset : AssetId) (classes : BushelId → Option MetaState) :
    hookRegistryOfClasses (fun b => if b = asset then some s' else classes b) asset = some hook := by
  obtain ⟨_, rfl, _⟩ := metaStep_setTransferHook_accepted h
  simp [hookRegistryOfClasses]

/-! ## Leaving a live anchor: freeze, finality receipt, activate -/

/-- What one anchor holds of an object. -/
inductive AnchorPhase where
  /-- The object is not anchored here. -/
  | idle
  /-- The anchor orders the object; `commit` is its current state commitment. -/
  | live (commit : Digest50)
  /-- The anchor has stopped ordering the object at `commit` and released it to `to`. -/
  | frozen (commit : Digest50) (to : OrderingDomain)
  deriving DecidableEq

/-- An anchor's record of an object: the migration epoch it last saw, and the phase. -/
structure AnchorSlot where
  epoch : Nat
  phase : AnchorPhase

/-- The records of one object on every anchor. -/
abbrev AnchorWorld := OrderingDomain → AnchorSlot

/-- What a frozen anchor issues: which anchor froze, for whom, at what commitment and epoch. -/
structure FinalityReceipt where
  source : OrderingDomain
  target : OrderingDomain
  commit : Digest50
  epoch : Nat
  deriving DecidableEq

namespace AnchorWorld

/-- Replace the record of one anchor. -/
def set (w : AnchorWorld) (d : OrderingDomain) (x : AnchorSlot) : AnchorWorld :=
  fun d' => if d' = d then x else w d'

@[simp] theorem set_same (w : AnchorWorld) (d : OrderingDomain) (x : AnchorSlot) :
    w.set d x d = x := by simp [set]

theorem set_other (w : AnchorWorld) {d d' : OrderingDomain} (x : AnchorSlot) (h : d' ≠ d) :
    w.set d x d' = w d' := by simp [set, h]

/-- The finality receipt of `src`, when `src` is frozen. -/
def finality (w : AnchorWorld) (src : OrderingDomain) : Option FinalityReceipt :=
  match (w src).phase with
  | .frozen c to => some ⟨src, to, c, (w src).epoch⟩
  | _ => none

theorem finality_some {w : AnchorWorld} {src : OrderingDomain} {r : FinalityReceipt}
    (h : w.finality src = some r) :
    (w src).phase = .frozen r.commit r.target ∧ r.source = src ∧ r.epoch = (w src).epoch := by
  unfold finality at h
  split at h
  · rename_i c to hp
    cases h
    exact ⟨hp, rfl, rfl⟩
  · cases h

end AnchorWorld

/-- What can be submitted to the anchors. -/
inductive MigEvent where
  /-- An ordinary transition on `dom`, consuming `nullifier` and creating `commitment`. -/
  | transition (dom : OrderingDomain) (nullifier commitment : Digest50)
  /-- Phase one: `src` stops ordering the object and releases it to `to`. -/
  | freezeOnSource (src to : OrderingDomain)
  /-- Phase two: the target of a finality receipt starts ordering the object. -/
  | activateOnTarget (r : FinalityReceipt)

/-- One event. `none` is a refusal. A transition needs a live slot at the commitment it
consumes. A freeze needs a live slot. An activation needs the receipt to be the finality receipt
of its source, and the target not to have seen the receipt's epoch. -/
def migStep (w : AnchorWorld) : MigEvent → Option AnchorWorld
  | .transition d n c =>
    if (w d).phase = .live n then some (w.set d ⟨(w d).epoch, .live c⟩) else none
  | .freezeOnSource src to =>
    match (w src).phase with
    | .live c => some (w.set src ⟨(w src).epoch, .frozen c to⟩)
    | _ => none
  | .activateOnTarget r =>
    if w.finality r.source = some r ∧ (w r.target).epoch ≤ r.epoch then
      some (w.set r.target ⟨r.epoch + 1, .live r.commit⟩)
    else none

theorem migStep_transition {w w' : AnchorWorld} {d : OrderingDomain} {n c : Digest50}
    (h : migStep w (.transition d n c) = some w') :
    (w d).phase = .live n ∧ w' = w.set d ⟨(w d).epoch, .live c⟩ := by
  simp only [migStep] at h
  split at h
  · rename_i hp
    exact ⟨hp, (Option.some.inj h).symm⟩
  · cases h

theorem migStep_freeze {w w' : AnchorWorld} {src to : OrderingDomain}
    (h : migStep w (.freezeOnSource src to) = some w') :
    ∃ c, (w src).phase = .live c ∧ w' = w.set src ⟨(w src).epoch, .frozen c to⟩ := by
  simp only [migStep] at h
  split at h
  · rename_i c hp
    exact ⟨c, hp, (Option.some.inj h).symm⟩
  · cases h

theorem migStep_activate {w w' : AnchorWorld} {r : FinalityReceipt}
    (h : migStep w (.activateOnTarget r) = some w') :
    (w r.source).phase = .frozen r.commit r.target ∧ r.epoch = (w r.source).epoch ∧
      (w r.target).epoch ≤ r.epoch ∧ w' = w.set r.target ⟨r.epoch + 1, .live r.commit⟩ := by
  simp only [migStep] at h
  split at h
  · rename_i hc
    obtain ⟨hp, _, he⟩ := AnchorWorld.finality_some hc.1
    exact ⟨hp, he, hc.2, (Option.some.inj h).symm⟩
  · cases h

/-- An anchor holds the object when it is live, or frozen with a receipt its target has not yet
used. -/
def Holder (w : AnchorWorld) (d : OrderingDomain) : Prop :=
  (∃ c, (w d).phase = .live c) ∨
    ∃ c to, (w d).phase = .frozen c to ∧ (w to).epoch ≤ (w d).epoch

/-- Exactly one anchor holds the object, and no anchor has seen a later epoch than the holder. -/
def MigInv (w : AnchorWorld) : Prop :=
  ∃ h, Holder w h ∧ (∀ d, Holder w d → d = h) ∧ ∀ d, (w d).epoch ≤ (w h).epoch

/-- A change of one slot that keeps every epoch, and keeps the slot a holder, moves no holder. -/
theorem holder_congr {w w' : AnchorWorld} {d : OrderingDomain}
    (hep : ∀ x, (w' x).epoch = (w x).epoch) (hph : ∀ x, x ≠ d → (w' x).phase = (w x).phase)
    (hd : Holder w d) (hd' : Holder w' d) (x : OrderingDomain) : Holder w' x ↔ Holder w x := by
  by_cases hx : x = d
  · subst hx
    exact ⟨fun _ => hd, fun _ => hd'⟩
  · unfold Holder
    rw [hph x hx, hep x]
    constructor
    · rintro (h | ⟨c, to, h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨c, to, h1, by rw [← hep to]; exact h2⟩
    · rintro (h | ⟨c, to, h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨c, to, h1, by rw [hep to]; exact h2⟩

theorem migInv_of_congr {w w' : AnchorWorld} {d : OrderingDomain} (hi : MigInv w)
    (hep : ∀ x, (w' x).epoch = (w x).epoch) (hph : ∀ x, x ≠ d → (w' x).phase = (w x).phase)
    (hd : Holder w d) (hd' : Holder w' d) : MigInv w' := by
  obtain ⟨h, hh, huniq, hbound⟩ := hi
  have hiff := holder_congr hep hph hd hd'
  refine ⟨h, (hiff h).mpr hh, fun x hx => huniq x ((hiff x).mp hx), fun x => ?_⟩
  rw [hep x, hep h]
  exact hbound x

/-- **Every event keeps exactly one holder.** -/
theorem migInv_step (w w' : AnchorWorld) (ev : MigEvent) (hi : MigInv w)
    (h : migStep w ev = some w') : MigInv w' := by
  cases ev with
  | transition d n c =>
    obtain ⟨hp, rfl⟩ := migStep_transition h
    have hep : ∀ x, ((w.set d ⟨(w d).epoch, .live c⟩) x).epoch = (w x).epoch := fun x => by
      by_cases hx : x = d
      · subst hx; simp
      · rw [AnchorWorld.set_other w _ hx]
    exact migInv_of_congr hi hep (fun x hx => by rw [AnchorWorld.set_other w _ hx])
      (.inl ⟨n, hp⟩) (.inl ⟨c, by simp⟩)
  | freezeOnSource src to =>
    obtain ⟨c, hp, rfl⟩ := migStep_freeze h
    have hep : ∀ x, ((w.set src ⟨(w src).epoch, .frozen c to⟩) x).epoch = (w x).epoch :=
      fun x => by
        by_cases hx : x = src
        · subst hx; simp
        · rw [AnchorWorld.set_other w _ hx]
    have hsrc : Holder w src := .inl ⟨c, hp⟩
    obtain ⟨hh, _, huniq, hbound⟩ := hi
    have hbound' : (w to).epoch ≤ (w src).epoch := by
      rw [huniq src hsrc]
      exact hbound to
    exact migInv_of_congr ⟨hh, ‹_›, huniq, hbound⟩ hep
      (fun x hx => by rw [AnchorWorld.set_other w _ hx]) hsrc
      (.inr ⟨c, to, by simp, by rw [hep to, hep src]; exact hbound'⟩)
  | activateOnTarget r =>
    obtain ⟨hp, he, hle, rfl⟩ := migStep_activate h
    obtain ⟨hh, _, huniq, hbound⟩ := hi
    have hsrc : Holder w r.source := .inr ⟨r.commit, r.target, hp, by rw [← he]; exact hle⟩
    have hb : ∀ d, (w d).epoch ≤ r.epoch := fun d => by
      rw [he, huniq r.source hsrc]
      exact hbound d
    refine ⟨r.target, .inl ⟨r.commit, by simp⟩, fun x hx => ?_, fun d => ?_⟩
    · by_cases hxt : x = r.target
      · exact hxt
      · exfalso
        unfold Holder at hx
        rw [AnchorWorld.set_other w _ hxt] at hx
        rcases hx with ⟨c', hc'⟩ | ⟨c', t', hc', hle'⟩
        · have hxs : x = r.source := (huniq x (.inl ⟨c', hc'⟩)).trans (huniq r.source hsrc).symm
          rw [hxs, hp] at hc'
          cases hc'
        · by_cases ht : t' = r.target
          · rw [ht, AnchorWorld.set_same] at hle'
            have := hb x
            simp only at hle'
            omega
          · rw [AnchorWorld.set_other w _ ht] at hle'
            have hxs : x = r.source :=
              (huniq x (.inr ⟨c', t', hc', hle'⟩)).trans (huniq r.source hsrc).symm
            rw [hxs, hp] at hc'
            cases hc'
            exact ht rfl
    · by_cases hd : d = r.target
      · rw [hd]
        exact Nat.le_refl _
      · rw [AnchorWorld.set_other w _ hd, AnchorWorld.set_same]
        have := hb d
        simp only
        omega

/-- With one holder, at most one anchor is live. -/
theorem migInv_one_live {w : AnchorWorld} (hi : MigInv w) {d₁ d₂ : OrderingDomain}
    {c₁ c₂ : Digest50} (h₁ : (w d₁).phase = .live c₁) (h₂ : (w d₂).phase = .live c₂) : d₁ = d₂ := by
  obtain ⟨h, _, huniq, _⟩ := hi
  exact (huniq d₁ (.inl ⟨c₁, h₁⟩)).trans (huniq d₂ (.inl ⟨c₂, h₂⟩)).symm

/-- The world after an event; a refused event changes nothing. -/
def migNext (w : AnchorWorld) (ev : MigEvent) : AnchorWorld := (migStep w ev).getD w

/-- The world after a list of events, each accepted or refused. -/
def migRun (w : AnchorWorld) (evs : List MigEvent) : AnchorWorld := evs.foldl migNext w

theorem migInv_next (w : AnchorWorld) (ev : MigEvent) (hi : MigInv w) : MigInv (migNext w ev) := by
  unfold migNext
  cases h : migStep w ev with
  | none => exact hi
  | some w' => exact migInv_step w w' ev hi h

theorem migInv_run : ∀ (evs : List MigEvent) (w : AnchorWorld), MigInv w → MigInv (migRun w evs)
  | [], _, hi => hi
  | ev :: evs, w, hi => migInv_run evs (migNext w ev) (migInv_next w ev hi)

/-- The object anchored on `d₀` alone, at commitment `c₀`. -/
def genesisWorld (d₀ : OrderingDomain) (c₀ : Digest50) : AnchorWorld :=
  fun d => if d = d₀ then ⟨0, .live c₀⟩ else ⟨0, .idle⟩

theorem genesis_migInv (d₀ : OrderingDomain) (c₀ : Digest50) : MigInv (genesisWorld d₀ c₀) := by
  refine ⟨d₀, .inl ⟨c₀, by simp [genesisWorld]⟩, fun d hd => ?_, fun d => ?_⟩
  · by_cases hdd : d = d₀
    · exact hdd
    · exfalso
      rcases hd with ⟨c, hc⟩ | ⟨c, to, hc, _⟩ <;> simp [genesisWorld, hdd] at hc
  · by_cases hdd : d = d₀ <;> simp [genesisWorld, hdd]

/-- **No dual-spend window across anchors.** Start from an object anchored on one domain and
submit any events to any anchors in any order: transitions, freezes, activations with any
receipts, accepted or refused. In the world reached, two transitions are never both acceptable
on two different anchors. There is no moment at which the object can be spent under both. -/
theorem no_dual_spend_window_across_anchors (d₀ : OrderingDomain) (c₀ : Digest50)
    (evs : List MigEvent) (d₁ d₂ : OrderingDomain) (n₁ n₂ c₁ c₂ : Digest50)
    (h₁ : (migStep (migRun (genesisWorld d₀ c₀) evs) (.transition d₁ n₁ c₁)).isSome = true)
    (h₂ : (migStep (migRun (genesisWorld d₀ c₀) evs) (.transition d₂ n₂ c₂)).isSome = true) :
    d₁ = d₂ := by
  have hi := migInv_run evs _ (genesis_migInv d₀ c₀)
  obtain ⟨w₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨w₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  exact migInv_one_live hi (migStep_transition e₁).1 (migStep_transition e₂).1

/-- A frozen anchor accepts no transition, from any commitment. -/
theorem frozen_source_refuses (w : AnchorWorld) (d to : OrderingDomain) (c n c' : Digest50)
    (h : (w d).phase = .frozen c to) : migStep w (.transition d n c') = none := by
  simp [migStep, h]

/-- A target activates only on the finality receipt of a source frozen for it. -/
theorem activate_needs_freeze (w w' : AnchorWorld) (r : FinalityReceipt)
    (h : migStep w (.activateOnTarget r) = some w') :
    (w r.source).phase = .frozen r.commit r.target :=
  (migStep_activate h).1

/-- A live source has no finality receipt, so nothing activates from it. -/
theorem activate_from_live_refused (w : AnchorWorld) (r : FinalityReceipt) (c : Digest50)
    (h : (w r.source).phase = .live c) : migStep w (.activateOnTarget r) = none := by
  cases hs : migStep w (.activateOnTarget r) with
  | none => rfl
  | some w' =>
    have := (migStep_activate hs).1
    rw [h] at this
    cases this

/-- **A receipt activates once.** After an activation the same receipt is refused. -/
theorem receipt_single_use (w w' : AnchorWorld) (r : FinalityReceipt)
    (h : migStep w (.activateOnTarget r) = some w') : migStep w' (.activateOnTarget r) = none := by
  obtain ⟨_, _, _, rfl⟩ := migStep_activate h
  cases hs : migStep (w.set r.target ⟨r.epoch + 1, .live r.commit⟩) (.activateOnTarget r) with
  | none => rfl
  | some w'' =>
    have hle := (migStep_activate hs).2.2.1
    rw [AnchorWorld.set_same] at hle
    simp only at hle
    omega

/-- **The two phases move the commitment.** From a live source, the freeze is accepted, the
frozen source has a finality receipt, the activation on that receipt is accepted, and afterwards
the target is live at the commitment the source was frozen at and no other anchor is live. -/
theorem two_phase_moves_commitment (w : AnchorWorld) (hi : MigInv w) (src to : OrderingDomain)
    (c : Digest50) (hlive : (w src).phase = .live c) :
    ∃ w₁ w₂ r, migStep w (.freezeOnSource src to) = some w₁ ∧ w₁.finality src = some r ∧
      migStep w₁ (.activateOnTarget r) = some w₂ ∧ (w₂ to).phase = .live c ∧
      ∀ d c', (w₂ d).phase = .live c' → d = to := by
  have hto : (w to).epoch ≤ (w src).epoch := by
    obtain ⟨h, _, huniq, hbound⟩ := hi
    rw [huniq src (.inl ⟨c, hlive⟩)]
    exact hbound to
  have hfreeze : migStep w (.freezeOnSource src to) =
      some (w.set src ⟨(w src).epoch, .frozen c to⟩) := by
    simp [migStep, hlive]
  have hfin : (w.set src ⟨(w src).epoch, .frozen c to⟩).finality src =
      some ⟨src, to, c, (w src).epoch⟩ := by
    simp [AnchorWorld.finality]
  have hto₁ : ((w.set src ⟨(w src).epoch, .frozen c to⟩) to).epoch ≤ (w src).epoch := by
    by_cases hts : to = src
    · rw [hts, AnchorWorld.set_same]
      exact Nat.le_refl _
    · rw [AnchorWorld.set_other w _ hts]
      exact hto
  have hact : migStep (w.set src ⟨(w src).epoch, .frozen c to⟩)
      (.activateOnTarget ⟨src, to, c, (w src).epoch⟩) =
      some ((w.set src ⟨(w src).epoch, .frozen c to⟩).set to ⟨(w src).epoch + 1, .live c⟩) := by
    simp only [migStep, hfin, hto₁, and_self, ↓reduceIte]
  have hi₂ := migInv_step _ _ _ (migInv_step _ _ _ hi hfreeze) hact
  have hlive₂ : (((w.set src ⟨(w src).epoch, .frozen c to⟩).set to
      ⟨(w src).epoch + 1, .live c⟩) to).phase = .live c := by simp
  exact ⟨_, _, _, hfreeze, hfin, hact, hlive₂, fun d c' hd => migInv_one_live hi₂ hd hlive₂⟩

/-- Per-cell anchor record: mutable ordering domain, migration epoch,
and anchor phase live strictly on an individual cell `CellId = (BushelId, ObjectName)`, never on
class-level `MetaState`. -/
structure CellAnchorRecord where
  cellId : CellId
  anchorDomain : OrderingDomain
  epoch : Nat
  phase : AnchorPhase
  deriving DecidableEq

/-- Multi-cell anchor map assigning each individual cell `CellId = (BushelId, ObjectName)` its
own independent `AnchorWorld`. -/
abbrev MultiCellAnchorWorld := CellId → AnchorWorld

namespace MultiCellAnchorWorld

/-- Update the `AnchorWorld` of one cell, leaving every sibling cell untouched. -/
def setCell (W : MultiCellAnchorWorld) (cell : CellId) (w : AnchorWorld) : MultiCellAnchorWorld :=
  fun cell' => if cell' = cell then w else W cell'

@[simp] theorem setCell_same (W : MultiCellAnchorWorld) (cell : CellId) (w : AnchorWorld) :
    W.setCell cell w cell = w := by simp [setCell]

theorem setCell_other (W : MultiCellAnchorWorld) {c₁ c₂ : CellId} (w : AnchorWorld) (h : c₂ ≠ c₁) :
    W.setCell c₁ w c₂ = W c₂ := by simp [setCell, h]

/-- Project a cell's live `CellAnchorRecord` at domain `d`. -/
def recordAt (W : MultiCellAnchorWorld) (cell : CellId) (d : OrderingDomain) : CellAnchorRecord :=
  ⟨cell, d, (W cell d).epoch, (W cell d).phase⟩

end MultiCellAnchorWorld

/-- Execute one migration or transition event strictly on a single cell `cell : CellId`. -/
def multiCellMigStep (W : MultiCellAnchorWorld) (cell : CellId) (ev : MigEvent) :
    Option MultiCellAnchorWorld :=
  (migStep (W cell) ev).map (W.setCell cell)

/-- Multi-cell migration invariant: every cell independently satisfies `MigInv`. -/
def MultiCellMigInv (W : MultiCellAnchorWorld) : Prop :=
  ∀ cell : CellId, MigInv (W cell)

/-- Each cell anchored on a domain of its own, at a commitment of its own. -/
theorem multiCell_genesis_inv (d₀ : CellId → OrderingDomain) (c₀ : CellId → Digest50) :
    MultiCellMigInv fun cell => genesisWorld (d₀ cell) (c₀ cell) :=
  fun cell => genesis_migInv (d₀ cell) (c₀ cell)

theorem multiCellMigStep_preserves_inv (W W' : MultiCellAnchorWorld) (cell : CellId) (ev : MigEvent)
    (hi : MultiCellMigInv W) (h : multiCellMigStep W cell ev = some W') :
    MultiCellMigInv W' := by
  unfold multiCellMigStep at h
  cases hm : migStep (W cell) ev with
  | none => simp [hm] at h
  | some w' =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    subst h
    intro c'
    by_cases he : c' = cell
    · subst he
      simp only [MultiCellAnchorWorld.setCell_same]
      exact migInv_step (W c') w' ev (hi c') hm
    · rw [MultiCellAnchorWorld.setCell_other W w' he]
      exact hi c'

/-- The anchors of all cells after a list of events, each at one cell and accepted or refused. -/
def multiCellMigRun (W : MultiCellAnchorWorld) (evs : List (CellId × MigEvent)) : MultiCellAnchorWorld :=
  evs.foldl (fun W e => (multiCellMigStep W e.1 e.2).getD W) W

theorem multiCellMigRun_inv : ∀ (evs : List (CellId × MigEvent)) (W : MultiCellAnchorWorld), MultiCellMigInv W →
    MultiCellMigInv (multiCellMigRun W evs)
  | [], _, hi => hi
  | (cell, ev) :: evs, W, hi => multiCellMigRun_inv evs _ (by
      show MultiCellMigInv ((multiCellMigStep W cell ev).getD W)
      cases h : multiCellMigStep W cell ev with
      | none => exact hi
      | some W' => exact multiCellMigStep_preserves_inv W W' cell ev hi h)

/-- **No cell is ever spendable on two anchors**, from the cells' first anchors on and through any events at any of them. -/
theorem multiCell_no_dual_spend (d₀ : CellId → OrderingDomain) (c₀ : CellId → Digest50) (evs : List (CellId × MigEvent)) (cell : CellId)
    {d₁ d₂ : OrderingDomain} {c₁ c₂ : Digest50}
    (h₁ : (multiCellMigRun (fun cell => genesisWorld (d₀ cell) (c₀ cell)) evs cell d₁).phase = .live c₁)
    (h₂ : (multiCellMigRun (fun cell => genesisWorld (d₀ cell) (c₀ cell)) evs cell d₂).phase = .live c₂) : d₁ = d₂ :=
  migInv_one_live (multiCellMigRun_inv evs _ (multiCell_genesis_inv d₀ c₀) cell) h₁ h₂

/-- Per-cell isolation:
Freezing cell `(b, i)` on `src` never freezes or modifies sibling cell `(b, j)` (`j ≠ i`) of the
exact same class `b` (or any cell of any other class). -/
theorem multiCell_freeze_preserves_siblings (W W' : MultiCellAnchorWorld)
    (b : BushelId) (i j : ObjectName) (hne : j ≠ i) (src to : OrderingDomain)
    (h : multiCellMigStep W (b, i) (.freezeOnSource src to) = some W') :
    W' (b, j) = W (b, j) := by
  unfold multiCellMigStep at h
  cases hm : migStep (W (b, i)) (.freezeOnSource src to) with
  | none => simp [hm] at h
  | some w' =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    subst h
    exact MultiCellAnchorWorld.setCell_other W w' (fun he => hne (Prod.mk.inj he).2)

/-- No ordering domain is inescapable (per-cell two-phase migration):
Any live cell `cell` anchored on `src` can migrate to any other `OrderingDomain` `to` in two
phases (`freezeOnSource → FinalityReceipt → activateOnTarget`) while leaving every sibling cell
`other ≠ cell` completely live and untouched on its own anchor. -/
theorem multiCell_migrate_two_phase (W : MultiCellAnchorWorld) (hi : MultiCellMigInv W)
    (cell : CellId) (src to : OrderingDomain) (c : Digest50)
    (hlive : (W cell src).phase = .live c) :
    ∃ W₁ W₂ r,
      multiCellMigStep W cell (.freezeOnSource src to) = some W₁ ∧
      (W₁ cell).finality src = some r ∧
      multiCellMigStep W₁ cell (.activateOnTarget r) = some W₂ ∧
      (W₂ cell to).phase = .live c ∧
      (∀ d c', (W₂ cell d).phase = .live c' → d = to) ∧
      (∀ other, other ≠ cell → W₁ other = W other ∧ W₂ other = W other) := by
  obtain ⟨w₁, w₂, r, h1, h2, h3, h4, h5⟩ := two_phase_moves_commitment (W cell) (hi cell) src to c hlive
  refine ⟨W.setCell cell w₁, (W.setCell cell w₁).setCell cell w₂, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [multiCellMigStep, h1]
  · simpa [MultiCellAnchorWorld.setCell_same] using h2
  · simp [multiCellMigStep, MultiCellAnchorWorld.setCell_same, h3]
  · simpa [MultiCellAnchorWorld.setCell_same] using h4
  · intro d c' hd
    exact h5 d c' (by simpa [MultiCellAnchorWorld.setCell_same] using hd)
  · intro other hne
    exact ⟨MultiCellAnchorWorld.setCell_other W w₁ hne,
      (MultiCellAnchorWorld.setCell_other (W.setCell cell w₁) w₂ hne).trans
        (MultiCellAnchorWorld.setCell_other W w₁ hne)⟩

/-- Negative tooth:
Freezing cell `(b, 1)` on `src` refuses transitions on `(b, 1)` YET sibling cell `(b, 2)` of the
same class `b` remains live and accepts its transition on `src` without blocking the class or asset. -/
#tooth tooth_freezing_one_cell_does_not_freeze_sibling_or_class :
    ∀ (b : BushelId) (src to : OrderingDomain) (c₁ c₂ c₂' : Digest50),
      let W₀ : MultiCellAnchorWorld := fun cell =>
        if cell = (b, 1#400) then genesisWorld src c₁ else genesisWorld src c₂
      ∃ W₁,
        multiCellMigStep W₀ (b, 1#400) (.freezeOnSource src to) = some W₁ ∧
        multiCellMigStep W₁ (b, 1#400) (.transition src c₁ c₂') = none ∧
        (multiCellMigStep W₁ (b, 2#400) (.transition src c₂ c₂')).isSome = true := by
  intro b src to c₁ c₂ c₂' W₀
  have hfr : migStep (W₀ (b, 1#400)) (.freezeOnSource src to) =
      some ((W₀ (b, 1#400)).set src ⟨0, .frozen c₁ to⟩) := by
    simp [migStep, W₀, genesisWorld]
  let W₁ := W₀.setCell (b, 1#400) ((W₀ (b, 1#400)).set src ⟨0, .frozen c₁ to⟩)
  refine ⟨W₁, by simp [multiCellMigStep, hfr, W₁], ?_, ?_⟩
  · have hph : (W₁ (b, 1#400) src).phase = .frozen c₁ to := by simp [W₁]
    simp [multiCellMigStep, frozen_source_refuses (W₁ (b, 1#400)) src to c₁ c₁ c₂' hph]
  · have hne : ((b, 2#400) : CellId) ≠ (b, 1#400) := fun h => absurd (Prod.mk.inj h).2 (by decide)
    have h2 : W₁ (b, 2#400) = genesisWorld src c₂ := by
      dsimp only [W₁]
      rw [MultiCellAnchorWorld.setCell_other W₀ _ hne]
      simp [W₀, hne]
    simp [multiCellMigStep, h2, migStep, genesisWorld]

/-- **One phase is not enough.** Let a target start ordering the object without the source
freezing: both anchors then accept a transition from the same commitment. -/
theorem one_phase_migration_double_spends (d₀ to : OrderingDomain) (hne : to ≠ d₀)
    (c₀ c₁ c₂ : Digest50) :
    let w := (genesisWorld d₀ c₀).set to ⟨1, .live c₀⟩
    (migStep w (.transition d₀ c₀ c₁)).isSome = true ∧
      (migStep w (.transition to c₀ c₂)).isSome = true := by
  intro w
  have h0 : (w d₀).phase = .live c₀ := by
    show (((genesisWorld d₀ c₀).set to ⟨1, .live c₀⟩) d₀).phase = _
    rw [AnchorWorld.set_other _ _ (Ne.symm hne)]
    simp [genesisWorld]
  have h1 : (w to).phase = .live c₀ := by
    show (((genesisWorld d₀ c₀).set to ⟨1, .live c₀⟩) to).phase = _
    simp
  simp [migStep, h0, h1]

end PanZk.Bushel

#assert_std_axioms
  PanZk.Bushel.metaStep_setDefaultDomain_accepted
  PanZk.Bushel.metaStep_setTransferHook_accepted
  PanZk.Bushel.metaStep_setMinConservationGrade_accepted
  PanZk.Bushel.setDefaultDomain_keeps_code
  PanZk.Bushel.setDefaultDomain_keeps_layout
  PanZk.Bushel.setTransferHook_arms_registry
  PanZk.Bushel.metaInv_reachable
  PanZk.Bushel.multiCellMigStep_preserves_inv
  PanZk.Bushel.multiCell_no_dual_spend
  PanZk.Bushel.multiCell_freeze_preserves_siblings
  PanZk.Bushel.multiCell_migrate_two_phase
  PanZk.Bushel.tooth_freezing_one_cell_does_not_freeze_sibling_or_class
  PanZk.Bushel.AuthPolicy.ratchetDrop_pos
  PanZk.Bushel.AuthPolicy.openRatchet_iff
  PanZk.Bushel.FloorTheory.checkRatchet_sound
  PanZk.Bushel.metaStep_upgrade_accepted
  PanZk.Bushel.metaStep_ratchet_accepted
  PanZk.Bushel.upgraded_epoch_monotone
  PanZk.Bushel.ratchet_keeps_commitments_readable
  PanZk.Bushel.layout_epoch_monotone
  PanZk.Bushel.metaInv_step
  PanZk.Bushel.meta_unauthorized_refused
  PanZk.Bushel.permissionless_only_ratchet
  PanZk.Bushel.meta_stranger_refused
  PanZk.Bushel.ratchet_closed_refuses_stranger
  PanZk.Bushel.tooth_tab_grant_cannot_upgrade_class
  PanZk.Bushel.tooth_tab_grant_cannot_upgrade_class_selfBound
  PanZk.Bushel.meta_floor_invariant
  PanZk.Bushel.upgrade_never_bricks
  PanZk.Bushel.unilateral_floor_exit_survives_any_upgrade
  PanZk.Bushel.metaStep_keeps_policy
  PanZk.Bushel.currentMeasure_tracks_vk
  PanZk.Bushel.currentMeasure_tracks_vk_run
  PanZk.Bushel.currentMeasure_reachable
  PanZk.Bushel.ratchet_strictly_decreases_measure
  PanZk.Bushel.ratchet_chain_finite_bounded_by_initial_measure
  PanZk.Bushel.ratchet_chain_length_le_initial_measure
  PanZk.Bushel.ratchet_preserves_floor_and_exit
  PanZk.Bushel.ratchet_preserves_old_behaviours
  PanZk.Bushel.ratchet_accepted_checkRatchet
  PanZk.Bushel.ratchet_without_drop_refused
  PanZk.Bushel.ratchet_feature_loss_refused
  PanZk.Bushel.RatchetDemo.stranger_not_controller
  PanZk.Bushel.RatchetDemo.stranger_optimization_accepted
  PanZk.Bushel.RatchetDemo.tooth_goodhart_feature_lobotomy_refused
  PanZk.Bushel.RatchetDemo.tooth_zero_drop_ratchet_grief_refused
