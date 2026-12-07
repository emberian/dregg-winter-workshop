import PanZk.Bushel.Modality

/-! # `PanZk.Bushel.Meta` — a bushel is an instance of `MetaBushel`

> "a bushel is more like a class than an object iykwim. (but in a weird metaprogrammable system
> where a class itself is an instance of something and that something is maybedistributed)"
> — Ember, 2026-12-07

A bushel is a class, and a class is an object. Its state is a `MetaState`: the digest `vk` of its
method table, the digest `floorSpec` of the specification its code may never fall below, who may
change it (`upgradePolicy`), where its history is anchored (`anchorDomain`), and the method table
itself. `MetaBushel` is the `BushelSpec` whose instances are these class objects, so a class is
changed by ordinary calls: `upgradeVk` and `migrate` are operations with an `AuthCtx`, typed
refusals and receipts like any other.

* **The fixed point.** The class object of bushel `id` is the instance `id` of `metaBushelId`
  (`classInstance`). `MetaBushel`'s own class object is the instance `metaBushelId` of
  `metaBushelId` (`meta_is_instance_of_itself`). Both are how the ids are assigned; the
  statements are definitional.
* **Why `asset_id` is the issuer's `bushelId`.** `AssetId` is `BushelId`. An accepted `upgradeVk`
  changes `MetaState.vk` and leaves the class object's `instanceId`, which is the bushel's id and
  the id of every asset it issues, where it was (`upgrade_keeps_identity`); every object that was
  an instance of the bushel still is (`upgrade_keeps_instances`). An id computed from `vk` could
  not do this: `vk_derived_id_forks`.
* **Upgrades are gated twice.** By authority: the caller must act for the policy's controller
  (`meta_unauthorized_refused`). By non-regression: the new code must come with a certificate the
  `FloorTheory` checks, and a checked certificate means every behaviour of the new code is one the
  floor permits (`upgrade_accepted_refines_floor`). So the code of every reachable class object
  refines its floor, and the floor never changes (`meta_floor_invariant`).
* **Ordering domains are plural and can be left.** `migrate` moves a class to another
  `OrderingDomain` on the controller's authority, from any domain to any domain
  (`no_domain_inescapable`), and changes neither identity nor code (`migrate_keeps_code`).
  `OrderingDomain.judge` is what a verifier holding a root of era `rootEra` concludes at its own
  era `nowEra`: a federation's root is accepted up to `staleGraceEras` eras late, with the lag
  reported as a warning (`federation_stale_within_grace`), and refused after that; a local log is
  never stale; a checkpoint chain has no grace.

What `FloorTheory` leaves abstract: what a behaviour is, and how a certificate is checked. The
theorems hold for every such theory; none is instantiated here. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- Who may change a class: the principal its meta-operations are done for. -/
structure AuthPolicy where
  controller : PrincipalId
  deriving DecidableEq, Repr

/-- The context acts for the policy's controller on operation `bit`. -/
def AuthPolicy.allows (pol : AuthPolicy) (c : AuthCtx) (bit : Nat) : Prop :=
  c.actsFor bit = pol.controller

instance (pol : AuthPolicy) (c : AuthCtx) (bit : Nat) : Decidable (pol.allows c bit) := by
  unfold AuthPolicy.allows; infer_instance

/-- One method of a class: its selector, the digest of its compiled circuit, and its classes. -/
structure MethodEntry where
  selector : BitVec 64
  circuit : Digest50
  confluent : Bool
  readsEra : Bool
  deriving DecidableEq

/-- The state of a class object. -/
structure MetaState where
  /-- The digest of the method table: the code the class runs now. -/
  vk : Digest50
  /-- The digest of the specification the code may never fall below. It never changes. -/
  floorSpec : Digest50
  upgradePolicy : AuthPolicy
  anchorDomain : OrderingDomain
  methodTable : List MethodEntry

/-- The id of `MetaBushel`, the bushel whose instances are bushels. -/
def metaBushelId : BushelId := 0#64

/-- What "code refines a floor" means, and how it is certified. -/
structure FloorTheory where
  Behaviour : Type
  /-- The behaviours a digest admits: of code, the ones it can show; of a floor, the ones it
  permits. -/
  admits : Digest50 → Behaviour → Prop
  Cert : Type
  check : (vk floor : Digest50) → Cert → Bool
  /-- A checked certificate is a refinement. -/
  sound : ∀ vk floor cert, check vk floor cert = true → ∀ b, admits vk b → admits floor b
  /-- The digest of a method table. -/
  tableDigest : List MethodEntry → Digest50

/-- `vk ≤ᶠ floor`: every behaviour of the code is one the floor permits. -/
def FloorTheory.Refines (T : FloorTheory) (vk floor : Digest50) : Prop :=
  ∀ b, T.admits vk b → T.admits floor b

/-- The operations on a class. -/
inductive MetaOp (T : FloorTheory) where
  /-- Replace the method table, with a certificate that the new code refines the floor. -/
  | upgradeVk (newTable : List MethodEntry) (cert : T.Cert)
  /-- Leave the current ordering domain for another. -/
  | migrate (to : OrderingDomain)

/-- Why a class refuses a meta-operation. -/
inductive MetaRefusal where
  | unauthorizedCaller
  /-- The certificate does not show that the new code refines the floor. -/
  | floorRegression
  deriving DecidableEq, Repr

/-- The bit of a meta-operation in the mask of a grant. -/
def metaBit {T : FloorTheory} : MetaOp T → Nat
  | .upgradeVk _ _ => 0
  | .migrate _ => 1

def metaStep (T : FloorTheory) (c : AuthCtx) (s : MetaState) :
    MetaOp T → StepOutcome MetaRefusal (MetaState × DeltaVec)
  | .upgradeVk newTable cert =>
    if s.upgradePolicy.allows c 0 then
      if T.check (T.tableDigest newTable) s.floorSpec cert = true then
        .accepted ({ s with vk := T.tableDigest newTable, methodTable := newTable }, [])
      else .refused .floorRegression
    else .refused .unauthorizedCaller
  | .migrate to =>
    if s.upgradePolicy.allows c 1 then .accepted ({ s with anchorDomain := to }, [])
    else .refused .unauthorizedCaller

theorem metaStep_upgrade_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {newTable : List MethodEntry} {cert : T.Cert} {ds : DeltaVec}
    (h : metaStep T c s (.upgradeVk newTable cert) = .accepted (s', ds)) :
    s.upgradePolicy.allows c 0 ∧ T.check (T.tableDigest newTable) s.floorSpec cert = true ∧
      s' = { s with vk := T.tableDigest newTable, methodTable := newTable } ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hc
      obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
      exact ⟨ha, hc, e1.symm, e2.symm⟩
    · cases h
  · cases h

theorem metaStep_migrate_accepted {T : FloorTheory} {c : AuthCtx} {s s' : MetaState}
    {to : OrderingDomain} {ds : DeltaVec}
    (h : metaStep T c s (.migrate to) = .accepted (s', ds)) :
    s.upgradePolicy.allows c 1 ∧ s' = { s with anchorDomain := to } ∧ ds = [] := by
  simp only [metaStep] at h
  split at h
  · rename_i ha
    obtain ⟨e1, e2⟩ := Prod.mk.inj (StepOutcome.accepted.inj h)
    exact ⟨ha, e1.symm, e2.symm⟩
  · cases h

/-- A genesis class descriptor: its code refines its floor and its `vk` is the digest of its
method table. -/
structure MetaGenesis (T : FloorTheory) where
  state : MetaState
  refines : T.Refines state.vk state.floorSpec
  digest : state.vk = T.tableDigest state.methodTable

/-- The floor is the genesis floor, the code refines it, and `vk` is the digest of the table. -/
def MetaInv (T : FloorTheory) (g : MetaGenesis T) (s : MetaState) : Prop :=
  s.floorSpec = g.state.floorSpec ∧ T.Refines s.vk s.floorSpec ∧
    s.vk = T.tableDigest s.methodTable

theorem metaInv_step (T : FloorTheory) (c : AuthCtx) (g : MetaGenesis T) (s : MetaState)
    (o : MetaOp T) (s' : MetaState) (ds : DeltaVec) (hi : MetaInv T g s)
    (h : metaStep T c s o = .accepted (s', ds)) : MetaInv T g s' := by
  obtain ⟨h1, h2, h3⟩ := hi
  cases o with
  | upgradeVk newTable cert =>
    obtain ⟨_, hc, rfl, _⟩ := metaStep_upgrade_accepted h
    exact ⟨h1, T.sound _ _ cert hc, rfl⟩
  | migrate to =>
    obtain ⟨_, rfl, _⟩ := metaStep_migrate_accepted h
    exact ⟨h1, h2, h3⟩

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
  inv_init := fun g => ⟨rfl, g.refines, g.digest⟩
  inv_step := fun c g s o s' ds hi h => metaInv_step T c g s o s' ds hi h

/-! ## Identity -/

/-- The class object of bushel `id`: the instance `id` of `MetaBushel`. -/
def classInstance (H : MetaState → Digest50) (id : BushelId) (ms : MetaState) : BushelInstance :=
  ⟨metaBushelId, id, H ms⟩

/-- `obj` is an instance of the class whose class object is `cls`. -/
def InstanceOf (obj cls : BushelInstance) : Prop :=
  cls.bushelId = metaBushelId ∧ obj.bushelId = cls.instanceId

/-- The class object of `MetaBushel` is an instance of the class it is the object of. -/
theorem meta_is_instance_of_itself (H : MetaState → Digest50) (ms : MetaState) :
    InstanceOf (classInstance H metaBushelId ms) (classInstance H metaBushelId ms) :=
  ⟨rfl, rfl⟩

/-- Every class object is an instance of `MetaBushel`. -/
theorem class_is_instance_of_meta (H : MetaState → Digest50) (id : BushelId) (ms mm : MetaState) :
    InstanceOf (classInstance H id ms) (classInstance H metaBushelId mm) :=
  ⟨rfl, rfl⟩

/-- The asset a bushel issues is named by the bushel's id. -/
def issuedAsset (cls : BushelInstance) : AssetId := cls.instanceId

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
    (newTable : List MethodEntry) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c ms (.upgradeVk newTable cert) = .accepted (ms', ds)) :
    ms'.vk = T.tableDigest newTable := by
  obtain ⟨_, _, rfl, _⟩ := metaStep_upgrade_accepted h
  rfl

/-- **An id computed from the code forks on upgrade.** If the id of a bushel were an injective
function of its `vk`, an accepted upgrade to different code would give the bushel, and every
asset it issues, a different id. -/
theorem vk_derived_id_forks (T : FloorTheory) (idOf : Digest50 → BushelId)
    (hinj : ∀ a b, idOf a = idOf b → a = b) (c : AuthCtx) (ms ms' : MetaState)
    (newTable : List MethodEntry) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c ms (.upgradeVk newTable cert) = .accepted (ms', ds))
    (hne : T.tableDigest newTable ≠ ms.vk) : idOf ms'.vk ≠ idOf ms.vk := by
  rw [upgrade_changes_vk T c ms ms' newTable cert ds h]
  exact fun e => hne (hinj _ _ e)

/-! ## The two gates -/

/-- **An unauthorized caller changes no class.** -/
theorem meta_unauthorized_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState) (o : MetaOp T)
    (h : ¬ s.upgradePolicy.allows c (metaBit o)) :
    metaStep T c s o = .refused .unauthorizedCaller := by
  cases o <;> simp only [metaBit] at h <;> simp only [metaStep, h, ↓reduceIte]

/-- A caller who is not the controller and holds no grant rooted at the controller is refused. -/
theorem meta_stranger_refused (T : FloorTheory) (c : AuthCtx) (s : MetaState) (o : MetaOp T)
    (hc : c.caller ≠ s.upgradePolicy.controller) (hr : c.grant.root ≠ s.upgradePolicy.controller) :
    metaStep T c s o = .refused .unauthorizedCaller :=
  meta_unauthorized_refused T c s o (c.actsFor_ne _ _ hc hr)

/-- **An accepted upgrade refines the floor.** -/
theorem upgrade_accepted_refines_floor (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (newTable : List MethodEntry) (cert : T.Cert) (ds : DeltaVec)
    (h : metaStep T c s (.upgradeVk newTable cert) = .accepted (s', ds)) :
    T.Refines s'.vk s.floorSpec := by
  obtain ⟨_, hc, rfl, _⟩ := metaStep_upgrade_accepted h
  exact T.sound _ _ cert hc

/-- An upgrade without a checked certificate is refused, whoever asks. -/
theorem upgrade_without_cert_not_accepted (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (newTable : List MethodEntry) (cert : T.Cert)
    (hbad : T.check (T.tableDigest newTable) s.floorSpec cert = false) :
    (metaStep T c s (.upgradeVk newTable cert)).toOption = none := by
  cases h : metaStep T c s (.upgradeVk newTable cert) with
  | refused r => rfl
  | accepted r =>
    have hc := (metaStep_upgrade_accepted (s' := r.1) (ds := r.2) h).2.1
    rw [hbad] at hc
    cases hc

/-- **The floor holds along every history.** In every state a class reaches from its genesis by
accepted meta-operations, the floor is the genesis floor and the code refines it. -/
theorem meta_floor_invariant (T : FloorTheory) (g : MetaGenesis T)
    (os : List (MetaBushel T).Call) (s' : MetaState) (ds : DeltaVec)
    (h : (MetaBushel T).run g ((MetaBushel T).init g) os = some (s', ds)) :
    s'.floorSpec = g.state.floorSpec ∧ T.Refines s'.vk g.state.floorSpec := by
  obtain ⟨h1, h2, _⟩ := (MetaBushel T).inv_reachable g os s' ds h
  exact ⟨h1, h1 ▸ h2⟩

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

/-- **No ordering domain is inescapable.** From any domain, a caller acting for the controller
moves the class to any other domain. -/
theorem no_domain_inescapable (T : FloorTheory) (c : AuthCtx) (s : MetaState)
    (to : OrderingDomain) (h : s.upgradePolicy.allows c 1) :
    metaStep T c s (.migrate to) = .accepted ({ s with anchorDomain := to }, []) := by
  simp only [metaStep, h, ↓reduceIte]

/-- A migration changes where a class is anchored and nothing else: not its code, its floor, its
policy or its methods. -/
theorem migrate_keeps_code (T : FloorTheory) (c : AuthCtx) (s s' : MetaState)
    (to : OrderingDomain) (ds : DeltaVec) (h : metaStep T c s (.migrate to) = .accepted (s', ds)) :
    s'.vk = s.vk ∧ s'.floorSpec = s.floorSpec ∧ s'.upgradePolicy = s.upgradePolicy ∧
      s'.methodTable = s.methodTable ∧ s'.anchorDomain = to := by
  obtain ⟨_, rfl, _⟩ := metaStep_migrate_accepted h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end PanZk.Bushel
