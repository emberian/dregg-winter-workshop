import Dsig.Digest50
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Authmesh

/-! # `PanZk.Bushel.Spec` — bushels: classes of durable objects with conservation ports

> "a bushel is more like a class than an object iykwim. (but in a weird metaprogrammable system
> where a class itself is an instance of something and that something is maybedistributed)"
> — Ember, 2026-12-07

> Refusals "WERE system interactions" — Ember, 2026-10-18

A `BushelSpec` is the Lean specification of a bushel, a *class*: a state type, parameters,
operations, a refusal type, and a transition
`step : AuthCtx → Params → State → Op → StepOutcome Refusal (State × DeltaVec)`, with an invariant
and its preservation proofs. An *object* is a `BushelInstance`: the id of its bushel, its own id,
and the commitment of its state. The bushel is itself an object, an instance of `MetaBushel`
(`PanZk.Bushel.Meta`).

* **Authority.** `step` takes the verified call context (`PanZk.Bushel.Authmesh`): the caller, the
  object the call is on and the grant that applies to it. The era an operation may compare
  against a deadline is `AuthCtx.verifiedEra` and no operation carries one.
* **Refusals.** A step is `accepted` with a new state and deltas, or `refused` with a typed
  reason. A refusal is a result, recorded like an acceptance (`PanZk.Bushel.Modality`), not the
  absence of one.
* **Ordering.** Every operation needs an order unless the bushel's `ConfluentClass` contains it,
  and a `ConfluentClass` cannot be built without the proof that its operations move no value,
  commute and are idempotent (`IConfluentStep`). The default class is empty.
* **Deadlines.** `EraClass` says which operations read the verified era, with the proof that the
  others do not depend on it. The default says every operation does.
* **Conservation.** Every accepted step emits signed asset deltas (`DeltaVec`). A joint of legs
  commits only when all legs are accepted and the deltas sum to zero per asset
  (`MixedJoint.Commits`); this is not a product of per-object properties
  (`conservation_not_behaviour_rectangular`).
* An asset is named by an `AssetId`, which is the `BushelId` of the bushel that issues it, never
  the code digest `vk : Digest50` of a leg, so replacing code leaves every balance equation
  unchanged (`MixedJoint.commits_mapVk`).
* A leg is public (`PubLeg`: spec, context, state and operation are in the statement) or private
  (`PrivLeg`: two state commitments and the deltas). `privLeg_binding` is the binding property of
  the commitments, stated with an explicit collision witness. A private leg of a bonded cohort
  (`LegBody.peer`) also carries a `CohortWitness`: the cohort and who signed the step.
* `settle_total` is the ledger form: crediting every leg's deltas to its owner changes the total
  holding of an asset by the joint's net delta.
* A bonded cohort whose member stops signing does not hold the others' cells: the last checkpoint
  every member signed, with its public leaf log, lets each member take its own cell to the anchor
  alone (`contestedPeerExit_unilateral_progress`).

`bushel Name where field := value …` is surface syntax for a `BushelSpec` definition. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- A 50-byte digest (content address of compiled code, or a state commitment),
re-exporting canonical `Dsig.Digest50`. -/
abbrev Digest50 := Dsig.Digest50

/-- An object: which bushel it is an instance of, which instance it is, and the commitment of
its state. -/
structure BushelInstance where
  bushelId : BushelId
  instanceId : InstanceId
  stateCommit : Digest50
  deriving DecidableEq

/-- The self-bound target identity of a `BushelInstance`. -/
def BushelInstance.target (inst : BushelInstance) : Target :=
  ⟨inst.bushelId, inst.instanceId⟩

/-- Canonical per-cell identifier `(BushelId, InstanceId)`. Mutable ordering custody and
two-phase anchor migration live strictly per `CellId`, never at class level. -/
abbrev CellId := BushelId × InstanceId

/-- Convert a `CellId` to a capability `Target`. -/
def CellId.toTarget (cell : CellId) : Target := ⟨cell.1, cell.2⟩

/-- Convert a capability `Target` to a `CellId`. -/
def Target.toCellId (t : Target) : CellId := (t.bushelId, t.instanceId)

/-- Where the ordered history of an object is anchored. There are several, and an object can
leave one for another (`PanZk.Bushel.Meta`). -/
inductive OrderingDomain where
  /-- The owner's own log. -/
  | localPeer
  /-- A federation with its own trust root. A root up to `staleGraceEras` eras old is still
  accepted, with a warning. -/
  | federation (rootId : Digest50) (staleGraceEras : UInt64)
  /-- A checkpoint chain. -/
  | checkpointSpine (domainId : Digest50)
  deriving DecidableEq

/-- How a claim about a step or conservation leg is certified (single-source taint lattice). -/
inductive CertGrade where
  /-- A zero-knowledge proof checked before the step takes effect. -/
  | immediateZk
  /-- A bonded optimistic claim, final after `windowSlots` unless refuted. -/
  | optimisticWindow (minBond windowSlots : Nat)
  deriving DecidableEq, Repr

namespace CertGrade

/-- The grade of something that depends on both: the weaker bond and the longer window. -/
def join : CertGrade → CertGrade → CertGrade
  | .immediateZk, g => g
  | g, .immediateZk => g
  | .optimisticWindow b1 w1, .optimisticWindow b2 w2 => .optimisticWindow (min b1 b2) (max w1 w2)

/-- A grade admits a value at risk when a refutation would pay at least that much. -/
def admits : CertGrade → Nat → Prop
  | .immediateZk, _ => True
  | .optimisticWindow b _, v => v ≤ b

/-- Number of slots before finality (`0` for `immediateZk`). -/
def finalAfter : CertGrade → Nat
  | .immediateZk => 0
  | .optimisticWindow _ w => w

theorem join_comm (a b : CertGrade) : join a b = join b a := by
  cases a <;> cases b <;> simp only [join, Nat.min_comm, Nat.max_comm]

theorem join_assoc (a b c : CertGrade) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp only [join, Nat.min_assoc, Nat.max_assoc]

/-- **Taint propagation.** A composite admits a value at risk exactly when every part does:
one under-bonded optimistic input taints everything computed from it, and no amount of
`immediateZk` on the other inputs removes the taint. -/
theorem join_admits_iff (a b : CertGrade) (v : Nat) :
    (join a b).admits v ↔ a.admits v ∧ b.admits v := by
  cases a <;> cases b <;> simp only [join, admits, true_and, and_true]
  omega

theorem join_finalAfter (a b : CertGrade) :
    (join a b).finalAfter = max a.finalAfter b.finalAfter := by
  cases a <;> cases b <;> simp [join, finalAfter]

end CertGrade

/-- The name of an asset: the id of the bushel that issues it. It is independent of any code
digest (re-exporting canonical `Dsig.AssetId`). -/
abbrev AssetId := Dsig.AssetId

/-- A signed change of one asset: `delta` is a two's-complement 64-bit integer, read with
`BitVec.toInt`. -/
structure AssetDelta where
  asset : AssetId
  delta : BitVec 64
  deriving DecidableEq, Repr

/-- The deltas one step emits. -/
abbrev DeltaVec := List AssetDelta

/-- The net signed change of asset `a` in a delta vector, as an integer (no wrap-around). -/
def DeltaVec.net : DeltaVec → AssetId → Int
  | [], _ => 0
  | d :: ds, a => (if d.asset = a then d.delta.toInt else 0) + DeltaVec.net ds a

@[simp] theorem DeltaVec.net_nil (a : AssetId) : DeltaVec.net [] a = 0 := rfl

@[simp] theorem DeltaVec.net_cons (d : AssetDelta) (ds : DeltaVec) (a : AssetId) :
    DeltaVec.net (d :: ds) a = (if d.asset = a then d.delta.toInt else 0) + DeltaVec.net ds a := rfl

theorem DeltaVec.net_append (xs ys : DeltaVec) (a : AssetId) :
    DeltaVec.net (xs ++ ys) a = DeltaVec.net xs a + DeltaVec.net ys a := by
  induction xs with
  | nil => simp
  | cons d ds ih => simp only [List.cons_append, DeltaVec.net_cons, ih]; omega

/-- An asset no delta mentions has net change zero. -/
theorem DeltaVec.net_eq_zero_of_not_mem (ds : DeltaVec) (a : AssetId)
    (h : ∀ d ∈ ds, d.asset ≠ a) : DeltaVec.net ds a = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : d.asset ≠ a := h d List.mem_cons_self
    simp only [DeltaVec.net_cons, hd, ↓reduceIte, Int.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Every asset has net change zero. -/
def Balanced (ds : DeltaVec) : Prop := ∀ a, DeltaVec.net ds a = 0

/-- The executable form of `Balanced`: it is enough to test the assets that occur. -/
def balancedB (ds : DeltaVec) : Bool := ds.all fun d => DeltaVec.net ds d.asset == 0

theorem balancedB_iff (ds : DeltaVec) : balancedB ds = true ↔ Balanced ds := by
  constructor
  · intro h a
    by_cases hm : ∃ d ∈ ds, d.asset = a
    · obtain ⟨d, hd, rfl⟩ := hm
      have := List.all_eq_true.mp h d hd
      simpa using this
    · exact DeltaVec.net_eq_zero_of_not_mem ds a fun d hd he => hm ⟨d, hd, he⟩
  · intro h
    exact List.all_eq_true.mpr fun d _ => by simp [h d.asset]

instance (ds : DeltaVec) : Decidable (Balanced ds) :=
  decidable_of_iff _ (balancedB_iff ds)

/-! ## Step outcomes -/

/-- The result of a step: accepted with a value, or refused for a reason. -/
inductive StepOutcome (R α : Type) where
  | accepted (val : α)
  | refused (reason : R)

namespace StepOutcome

variable {R α : Type}

/-- The accepted value, if any. -/
def toOption : StepOutcome R α → Option α
  | .accepted a => some a
  | .refused _ => none

/-- The reason of a refusal, if any. -/
def reason? : StepOutcome R α → Option R
  | .accepted _ => none
  | .refused r => some r

/-- An optional value as an outcome, refused for `why` when absent. -/
def ofOption (why : R) : Option α → StepOutcome R α
  | some a => .accepted a
  | none => .refused why

@[simp] theorem toOption_accepted (a : α) : (accepted a : StepOutcome R α).toOption = some a := rfl

@[simp] theorem toOption_refused (r : R) : (refused r : StepOutcome R α).toOption = none := rfl

@[simp] theorem toOption_ofOption (why : R) (x : Option α) : (ofOption why x).toOption = x := by
  cases x <;> rfl

theorem ofOption_eq_accepted {why : R} {x : Option α} {a : α} :
    ofOption why x = accepted a ↔ x = some a := by
  cases x <;> simp [ofOption]

theorem toOption_eq_some {x : StepOutcome R α} {a : α} : x.toOption = some a ↔ x = accepted a := by
  cases x <;> simp [toOption]

theorem toOption_eq_none {x : StepOutcome R α} : x.toOption = none ↔ ∃ r, x = refused r := by
  cases x <;> simp [toOption]

end StepOutcome

/-! ## Steps and their classes -/

/-- A transition of a bushel: the verified context, the parameters, the state and the operation
give an outcome. -/
abbrev StepFn (State Params Op Refusal : Type) :=
  AuthCtx → Params → State → Op → StepOutcome Refusal (State × DeltaVec)

section StepLaws

variable {State Params Op Refusal : Type}

/-- The state after a call; a refused call leaves the state as it was. -/
def stepNext (step : StepFn State Params Op Refusal) (p : Params) (x : AuthCtx × Op) (s : State) :
    State :=
  match step x.1 p s x.2 with
  | .accepted r => r.1
  | .refused _ => s

/-- The operations in `C` are coordination-free at parameters `p`: an accepted one emits no
deltas, any two calls commute, and a repeated call changes nothing. -/
structure IConfluentStep (step : StepFn State Params Op Refusal) (p : Params) (C : Op → Prop) :
    Prop where
  quiet : ∀ c s o s' ds, C o → step c p s o = .accepted (s', ds) → ds = []
  comm : ∀ s (a b : AuthCtx × Op), C a.2 → C b.2 →
    stepNext step p a (stepNext step p b s) = stepNext step p b (stepNext step p a s)
  idem : ∀ s (a : AuthCtx × Op), C a.2 →
    stepNext step p a (stepNext step p a s) = stepNext step p a s

/-- A set of operations together with the proof that they are coordination-free. An operation is
`@confluent` exactly when it is in the `ConfluentClass` of its bushel, so the mark cannot be put
on an operation without this proof. -/
structure ConfluentClass (step : StepFn State Params Op Refusal) where
  isConfluent : Op → Bool
  proof : ∀ p, IConfluentStep step p (fun o => isConfluent o = true)

/-- No operation is coordination-free. This is the default: every operation is ordered. -/
def emptyConfluent (step : StepFn State Params Op Refusal) : ConfluentClass step where
  isConfluent := fun _ => false
  proof := fun _ =>
    ⟨by intro c s o s' ds h; simp at h, by intro s a b h; simp at h, by intro s a h; simp at h⟩

/-- Which operations read the verified era, with the proof that the others give the same outcome
at every era: in any two contexts that differ at most in the era (`AuthCtx.SameAuthority`). -/
structure EraClass (step : StepFn State Params Op Refusal) where
  readsEra : Op → Bool
  indep : ∀ (c c' : AuthCtx) p s o, readsEra o = false → c.SameAuthority c' →
    step c p s o = step c' p s o

/-- Every operation reads the era. This is the default. -/
def allEra (step : StepFn State Params Op Refusal) : EraClass step where
  readsEra := fun _ => true
  indep := by intro c c' p s o h; simp at h

end StepLaws

/-- Whether an operation needs an order. It is derived from the bushel's `ConfluentClass`
(`BushelSpec.modality`). -/
inductive Modality where
  /-- Coordination-free: in the bushel's `ConfluentClass`. -/
  | confluent
  /-- Linear: each operation consumes the previous state commitment. -/
  | ordered
  deriving DecidableEq, Repr

/-- A bushel: state, parameters, operations, refusals, a transition emitting conservation deltas,
its coordination-free class, its era class, the bonded cohort of an instance, and an invariant
preserved by every accepted step. -/
structure BushelSpec where
  State : Type
  Params : Type
  Op : Type
  Refusal : Type
  init : Params → State
  step : StepFn State Params Op Refusal
  confluent : ConfluentClass step := emptyConfluent step
  era : EraClass step := allEra step
  /-- The principals an instance in this state is bonded to. A caller outside it is a stranger. -/
  cohort : Params → State → List PrincipalId := fun _ _ => []
  Inv : Params → State → Prop
  inv_init : ∀ p, Inv p (init p)
  inv_step : ∀ c p s o s' ds, Inv p s → step c p s o = .accepted (s', ds) → Inv p s'

namespace BushelSpec

variable (B : BushelSpec)

/-- A call: who makes it, with what authority and at what era, and the operation. -/
abbrev Call := AuthCtx × B.Op

/-- `confluent` for the operations of the bushel's `ConfluentClass`, `ordered` for all others. -/
def modality (o : B.Op) : Modality := if B.confluent.isConfluent o then .confluent else .ordered

/-- The accepted result of a step, if it was accepted. -/
def step? (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) : Option (B.State × DeltaVec) :=
  (B.step c p s o).toOption

theorem step?_eq_some {c : AuthCtx} {p : B.Params} {s : B.State} {o : B.Op}
    {r : B.State × DeltaVec} : B.step? c p s o = some r ↔ B.step c p s o = .accepted r :=
  StepOutcome.toOption_eq_some

theorem step?_eq_none {c : AuthCtx} {p : B.Params} {s : B.State} {o : B.Op} :
    B.step? c p s o = none ↔ ∃ r, B.step c p s o = .refused r :=
  StepOutcome.toOption_eq_none

theorem inv_step? (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) (s' : B.State)
    (ds : DeltaVec) (hi : B.Inv p s) (h : B.step? c p s o = some (s', ds)) : B.Inv p s' :=
  B.inv_step c p s o s' ds hi (B.step?_eq_some.mp h)

/-- **Self-bound object dispatch.** Executes `B.step?` on object `self` only when `c.target = self`;
a context whose `target` names any other object is refused before the step runs. -/
def stepOn (self : Target) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op) :
    Option (B.State × DeltaVec) :=
  if c.target = self then B.step? c p s o else none

theorem stepOn_refuses_spoofed_target (self : Target) (c : AuthCtx) (p : B.Params)
    (s : B.State) (o : B.Op) (hne : c.target ≠ self) :
    B.stepOn self c p s o = none := by
  simp [stepOn, hne]

theorem stepOn_eq_step?_of_eq (self : Target) (c : AuthCtx) (p : B.Params)
    (s : B.State) (o : B.Op) (heq : c.target = self) :
    B.stepOn self c p s o = B.step? c p s o := by
  simp [stepOn, heq]

theorem inv_stepOn (self : Target) (c : AuthCtx) (p : B.Params) (s : B.State) (o : B.Op)
    (s' : B.State) (ds : DeltaVec) (hi : B.Inv p s) (h : B.stepOn self c p s o = some (s', ds)) :
    B.Inv p s' := by
  unfold stepOn at h
  split at h
  · exact B.inv_step? c p s o s' ds hi h
  · cases h

/-- A sequence of calls, all of which must be accepted; the deltas are concatenated. -/
def run (p : B.Params) : B.State → List B.Call → Option (B.State × DeltaVec)
  | s, [] => some (s, [])
  | s, (c, o) :: os =>
    match B.step? c p s o with
    | none => none
    | some (s1, d1) =>
      match run p s1 os with
      | none => none
      | some (s2, d2) => some (s2, d1 ++ d2)

theorem inv_run (p : B.Params) : ∀ (os : List B.Call) (s s' : B.State) (ds : DeltaVec),
    B.Inv p s → B.run p s os = some (s', ds) → B.Inv p s'
  | [], s, s', ds, hi, h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hi
  | (c, o) :: os, s, s', ds, hi, h => by
    simp only [run] at h
    cases hs : B.step? c p s o with
    | none => simp [hs] at h
    | some r =>
      obtain ⟨s1, d1⟩ := r
      simp only [hs] at h
      cases hr : B.run p s1 os with
      | none => simp [hr] at h
      | some r2 =>
        obtain ⟨s2, d2⟩ := r2
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ inv_run p os s1 s2 d2 (B.inv_step? c p s o s1 d1 hi hs) hr

/-- Every state reachable from `init` satisfies the invariant. -/
theorem inv_reachable (p : B.Params) (os : List B.Call) (s' : B.State) (ds : DeltaVec)
    (h : B.run p (B.init p) os = some (s', ds)) : B.Inv p s' :=
  B.inv_run p os _ _ _ (B.inv_init p) h

end BushelSpec

/-! ## Surface syntax -/

/-- One field of a `bushel` declaration. -/
syntax bushelField := ident " := " term

/-- `bushel Name where f₁ := t₁ …` defines `Name : BushelSpec` with the given fields. -/
syntax (name := bushelDecl) "bushel " ident " where" sepByIndentSemicolon(bushelField) : command

macro_rules
  | `(bushel $n:ident where $[$ids:ident := $ts:term];*) =>
    `(@[reducible] def $n : PanZk.Bushel.BushelSpec := { $[$ids:ident := $ts:term],* })

/-! ## Multi-bushel joints -/

/-- A public leg: the bushel's call context, parameters, state and operation are part of the
joint statement. -/
structure PubLeg where
  B : BushelSpec
  c : AuthCtx
  p : B.Params
  s : B.State
  o : B.Op

/-- A private leg. The statement carries the commitment consumed, the commitment created and the
deltas; the state stays with its owner. -/
structure PrivLeg where
  before : Digest50
  after : Digest50
  deltas : DeltaVec

/-- The bonded cohort a private leg names, and the principals who signed the step. -/
structure CohortWitness where
  cohort : List PrincipalId
  cosigners : List PrincipalId

/-- Every member of a non-empty cohort signed. -/
def CohortWitness.unanimous (w : CohortWitness) : Bool :=
  !w.cohort.isEmpty && w.cohort.all fun m => w.cosigners.contains m

theorem CohortWitness.unanimous_mem {w : CohortWitness} (h : w.unanimous = true) :
    w.cohort ≠ [] ∧ ∀ m ∈ w.cohort, m ∈ w.cosigners := by
  simp only [CohortWitness.unanimous, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.contains_iff_mem] at h
  exact h

/-- What a leg is. -/
inductive LegBody where
  | pub (l : PubLeg)
  | priv (l : PrivLeg)
  /-- A private leg of a bonded cohort: the state stays with the cohort, and the statement
  carries the cohort and the signatures of the step. -/
  | peer (l : PrivLeg) (w : CohortWitness)

/-- One participant of a joint: who is credited, which code digest ran, and the leg itself. -/
structure Leg where
  owner : Nat
  vk : Digest50
  body : LegBody

/-- The deltas a leg contributes, when it is accepted. A public leg is accepted when its step is;
a private leg contributes its stated deltas. -/
def LegBody.deltas? : LegBody → Option DeltaVec
  | .pub l => (l.B.step? l.c l.p l.s l.o).map Prod.snd
  | .priv l => some l.deltas
  | .peer l _ => some l.deltas

/-- A joint of legs over several bushels. -/
abbrev MixedJoint := List Leg

/-- The deltas of all legs, or `none` when any leg is rejected. -/
def MixedJoint.deltas? : MixedJoint → Option DeltaVec
  | [] => some []
  | l :: ls =>
    match l.body.deltas?, MixedJoint.deltas? ls with
    | some d, some ds => some (d ++ ds)
    | _, _ => none

/-- A joint commits when every leg is accepted and the deltas balance per asset. -/
def MixedJoint.Commits (j : MixedJoint) : Prop :=
  ∃ ds, MixedJoint.deltas? j = some ds ∧ Balanced ds

/-- The executable form of `MixedJoint.Commits`. -/
def MixedJoint.commitsB (j : MixedJoint) : Bool :=
  match MixedJoint.deltas? j with
  | some ds => balancedB ds
  | none => false

theorem MixedJoint.commitsB_iff (j : MixedJoint) :
    MixedJoint.commitsB j = true ↔ MixedJoint.Commits j := by
  unfold MixedJoint.commitsB MixedJoint.Commits
  cases MixedJoint.deltas? j with
  | none => simp
  | some ds =>
    constructor
    · intro hb
      exact ⟨ds, rfl, (balancedB_iff ds).mp hb⟩
    · intro ⟨ds', e, hb⟩
      cases e
      exact (balancedB_iff _).mpr hb

theorem MixedJoint.deltas?_append (j₁ j₂ : MixedJoint) :
    MixedJoint.deltas? (j₁ ++ j₂) =
      match MixedJoint.deltas? j₁, MixedJoint.deltas? j₂ with
      | some a, some b => some (a ++ b)
      | _, _ => none := by
  induction j₁ with
  | nil => cases h : MixedJoint.deltas? j₂ <;> simp [MixedJoint.deltas?, h]
  | cons l ls ih =>
    simp only [List.cons_append, MixedJoint.deltas?, ih]
    cases l.body.deltas? <;> cases MixedJoint.deltas? ls <;> cases MixedJoint.deltas? j₂ <;>
      simp

theorem MixedJoint.deltas?_none_of_rejected (j : MixedJoint) (l : Leg) (hl : l ∈ j)
    (hrej : l.body.deltas? = none) : MixedJoint.deltas? j = none := by
  induction j with
  | nil => cases hl
  | cons x xs ih =>
    simp only [MixedJoint.deltas?]
    rcases List.mem_cons.mp hl with rfl | hmem
    · simp [hrej]
    · cases x.body.deltas? <;> simp [ih hmem]

/-- **Atomicity.** A joint with one rejected leg does not commit, whatever the other legs are. -/
theorem MixedJoint.not_commits_of_rejected (j : MixedJoint) (l : Leg) (hl : l ∈ j)
    (hrej : l.body.deltas? = none) : ¬ MixedJoint.Commits j := by
  intro ⟨ds, hds, _⟩
  rw [MixedJoint.deltas?_none_of_rejected j l hl hrej] at hds
  cases hds

/-- **Composition.** Two committed joints commit as one. -/
theorem MixedJoint.commits_append {j₁ j₂ : MixedJoint} (h₁ : MixedJoint.Commits j₁)
    (h₂ : MixedJoint.Commits j₂) : MixedJoint.Commits (j₁ ++ j₂) := by
  obtain ⟨d₁, e₁, b₁⟩ := h₁
  obtain ⟨d₂, e₂, b₂⟩ := h₂
  refine ⟨d₁ ++ d₂, by rw [MixedJoint.deltas?_append, e₁, e₂], fun a => ?_⟩
  rw [DeltaVec.net_append, b₁ a, b₂ a]
  rfl

/-- Replace the code digest of every leg. -/
def MixedJoint.mapVk (f : Digest50 → Digest50) (j : MixedJoint) : MixedJoint :=
  j.map fun l => { l with vk := f l.vk }

theorem MixedJoint.deltas?_mapVk (f : Digest50 → Digest50) (j : MixedJoint) :
    MixedJoint.deltas? (MixedJoint.mapVk f j) = MixedJoint.deltas? j := by
  induction j with
  | nil => rfl
  | cons l ls ih =>
    simp only [MixedJoint.mapVk, List.map_cons, MixedJoint.deltas?] at ih ⊢
    rw [ih]

/-- **Code upgrades do not fork an asset.** Whether a joint commits does not depend on the code
digests of its legs: assets are matched by `AssetId` alone. -/
theorem MixedJoint.commits_mapVk (f : Digest50 → Digest50) (j : MixedJoint) :
    MixedJoint.Commits (MixedJoint.mapVk f j) ↔ MixedJoint.Commits j := by
  unfold MixedJoint.Commits
  rw [MixedJoint.deltas?_mapVk]

/-- **Conservation is not a product of per-object properties.** No pair of predicates on the two
delta vectors of a two-leg joint characterises balance. -/
theorem conservation_not_behaviour_rectangular :
    ¬ ∃ P Q : DeltaVec → Prop, ∀ d₁ d₂ : DeltaVec, Balanced (d₁ ++ d₂) ↔ (P d₁ ∧ Q d₂) := by
  intro ⟨P, Q, h⟩
  have b1 : Balanced ([⟨0#64, 1#64⟩] ++ [⟨0#64, -1#64⟩]) := by decide
  have b2 : Balanced ([⟨0#64, 2#64⟩] ++ [⟨0#64, -2#64⟩]) := by decide
  have hP := ((h _ _).mp b1).1
  have hQ := ((h _ _).mp b2).2
  have bad : Balanced ([⟨0#64, 1#64⟩] ++ [⟨0#64, -2#64⟩]) := (h _ _).mpr ⟨hP, hQ⟩
  exact absurd bad (by decide)

/-! ## Private legs: commitment binding with an explicit collision witness -/

/-- `(c, s, o)` opens the private leg `l` of bushel `B` under the state commitment `H`: `s` has
the consumed commitment, the call is accepted with exactly the stated deltas, and the new state
has the created commitment. -/
def PrivLeg.Opens (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (c : AuthCtx) (s : B.State) (o : B.Op) : Prop :=
  H s = l.before ∧ ∃ s', B.step c p s o = .accepted (s', l.deltas) ∧ H s' = l.after

/-- The collision two different openings of one consumed commitment exhibit. -/
def PrivLeg.collision {B : BushelSpec} {H : B.State → Digest50} {l : PrivLeg}
    {s₁ s₂ : B.State} (h₁ : H s₁ = l.before) (h₂ : H s₂ = l.before) (hne : s₁ ≠ s₂) :
    Dsig.Digest50.Collision H :=
  ⟨s₁, s₂, hne, h₁.trans h₂.symm⟩

/-- **Binding.** Two openings of the same private leg start from the same state, or they exhibit
a collision of the commitment. -/
theorem privLeg_binding (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (c₁ c₂ : AuthCtx) (s₁ s₂ : B.State) (o₁ o₂ : B.Op)
    (h₁ : PrivLeg.Opens B H p l c₁ s₁ o₁) (h₂ : PrivLeg.Opens B H p l c₂ s₂ o₂) :
    s₁ = s₂ ∨ Nonempty (Dsig.Digest50.Collision H) := by
  by_cases he : s₁ = s₂
  · exact .inl he
  · exact .inr ⟨PrivLeg.collision h₁.1 h₂.1 he⟩

/-- An opened private leg preserves its bushel's invariant. -/
theorem privLeg_inv (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (c : AuthCtx) (s : B.State) (o : B.Op) (h : PrivLeg.Opens B H p l c s o) (hi : B.Inv p s) :
    ∃ s', B.step c p s o = .accepted (s', l.deltas) ∧ H s' = l.after ∧ B.Inv p s' := by
  obtain ⟨_, s', hs, ha⟩ := h
  exact ⟨s', hs, ha, B.inv_step c p s o s' l.deltas hi hs⟩

/-- `(c, s, o)` opens the bonded leg `(l, w)`: it opens `l`, and the cohort the witness names is
the cohort of the state consumed. -/
def PrivLeg.OpensBonded (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (w : CohortWitness) (c : AuthCtx) (s : B.State) (o : B.Op) : Prop :=
  PrivLeg.Opens B H p l c s o ∧ B.cohort p s = w.cohort

/-- **A unanimous bonded leg is signed by everyone the instance is bonded to.** The cohort is
read off the opened state, not off the statement. -/
theorem peerLeg_signed_by_cohort (B : BushelSpec) (H : B.State → Digest50) (p : B.Params)
    (l : PrivLeg) (w : CohortWitness) (c : AuthCtx) (s : B.State) (o : B.Op)
    (h : PrivLeg.OpensBonded B H p l w c s o) (hu : w.unanimous = true) :
    B.cohort p s ≠ [] ∧ ∀ m ∈ B.cohort p s, m ∈ w.cosigners := by
  rw [h.2]
  exact CohortWitness.unanimous_mem hu

/-! ## The ledger form of conservation -/

/-- Holdings of every owner in every asset. -/
abbrev Holdings := Nat → AssetId → Int

/-- Credit a delta vector to one owner. -/
def credit (h : Holdings) (owner : Nat) (ds : DeltaVec) : Holdings :=
  fun i a => if i = owner then h i a + DeltaVec.net ds a else h i a

/-- The total holding of asset `a` over owners `0 .. n - 1`. -/
def total (h : Holdings) (a : AssetId) : Nat → Int
  | 0 => 0
  | n + 1 => total h a n + h n a

theorem total_credit (h : Holdings) (owner : Nat) (ds : DeltaVec) (a : AssetId) :
    ∀ n, total (credit h owner ds) a n =
      total h a n + (if owner < n then DeltaVec.net ds a else 0)
  | 0 => by simp [total]
  | n + 1 => by
    simp only [total, total_credit h owner ds a n, credit]
    by_cases h1 : owner < n
    · have h2 : n ≠ owner := by omega
      have h3 : owner < n + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte] <;> omega
    · by_cases h2 : n = owner
      · subst h2
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte] <;> omega
      · have h3 : ¬ owner < n + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte] <;> omega

/-- Credit each `(owner, deltas)` entry in turn. -/
def settle (h : Holdings) : List (Nat × DeltaVec) → Holdings
  | [] => h
  | e :: es => settle (credit h e.1 e.2) es

/-- All deltas of a settlement list. -/
def allDeltas : List (Nat × DeltaVec) → DeltaVec
  | [] => []
  | e :: es => e.2 ++ allDeltas es

/-- Settling entries whose owners are all below `n` changes the total of `a` by the net delta. -/
theorem settle_total (a : AssetId) (n : Nat) :
    ∀ (es : List (Nat × DeltaVec)) (h : Holdings), (∀ e ∈ es, e.1 < n) →
      total (settle h es) a n = total h a n + DeltaVec.net (allDeltas es) a
  | [], h, _ => by simp [settle, allDeltas]
  | e :: es, h, hown => by
    have he : e.1 < n := hown e List.mem_cons_self
    rw [settle, settle_total a n es _ (fun x hx => hown x (List.mem_cons_of_mem _ hx)),
      total_credit, allDeltas, DeltaVec.net_append]
    simp only [he, ↓reduceIte]; omega

/-- **Ledger conservation.** A balanced settlement leaves the total of every asset unchanged. -/
theorem settle_conserves (a : AssetId) (n : Nat) (es : List (Nat × DeltaVec)) (h : Holdings)
    (hown : ∀ e ∈ es, e.1 < n) (hbal : Balanced (allDeltas es)) :
    total (settle h es) a n = total h a n := by
  rw [settle_total a n es h hown, hbal a]; omega

/-- The settlement entries of a joint whose legs are all accepted. -/
def MixedJoint.entries? : MixedJoint → Option (List (Nat × DeltaVec))
  | [] => some []
  | l :: ls =>
    match l.body.deltas?, MixedJoint.entries? ls with
    | some d, some es => some ((l.owner, d) :: es)
    | _, _ => none

theorem MixedJoint.allDeltas_entries (j : MixedJoint) :
    (MixedJoint.entries? j).map allDeltas = MixedJoint.deltas? j := by
  induction j with
  | nil => rfl
  | cons l ls ih =>
    simp only [MixedJoint.entries?, MixedJoint.deltas?]
    cases hl : l.body.deltas? with
    | none => rfl
    | some d =>
      cases he : MixedJoint.entries? ls with
      | none => rw [he] at ih; simp only [Option.map_none] at ih; simp [← ih]
      | some es => rw [he] at ih; simp only [Option.map_some] at ih; simp [← ih, allDeltas]

theorem MixedJoint.entries_owner (j : MixedJoint) (n : Nat) (hown : ∀ l ∈ j, l.owner < n) :
    ∀ es, MixedJoint.entries? j = some es → ∀ e ∈ es, e.1 < n := by
  induction j with
  | nil =>
    intro es h e he
    simp only [MixedJoint.entries?, Option.some.injEq] at h
    subst h; cases he
  | cons l ls ih =>
    intro es h e he
    simp only [MixedJoint.entries?] at h
    cases hl : l.body.deltas? with
    | none => simp [hl] at h
    | some d =>
      cases hes : MixedJoint.entries? ls with
      | none => simp [hl, hes] at h
      | some es' =>
        simp only [hl, hes, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp he with rfl | hm
        · exact hown l List.mem_cons_self
        · exact ih (fun x hx => hown x (List.mem_cons_of_mem _ hx)) es' hes e hm

/-- **A committed joint conserves every asset across all owners.** Public and private legs are
credited alike; a private leg contributes only its stated deltas. -/
theorem MixedJoint.commit_conserves (j : MixedJoint) (n : Nat) (hown : ∀ l ∈ j, l.owner < n)
    (hc : MixedJoint.Commits j) (h : Holdings) (a : AssetId) :
    ∃ es, MixedJoint.entries? j = some es ∧ total (settle h es) a n = total h a n := by
  obtain ⟨ds, hds, hbal⟩ := hc
  have hmap := MixedJoint.allDeltas_entries j
  cases he : MixedJoint.entries? j with
  | none => rw [he, hds] at hmap; cases hmap
  | some es =>
    rw [he, hds] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    exact ⟨es, rfl, settle_conserves a n es h (MixedJoint.entries_owner j n hown es he)
      (hmap ▸ hbal)⟩

/-! ## Contested-exit clock freeze (grief-repellent off-spine exit) -/

/-- Whether a grant is live at evaluation era `evalEra` (`evalEra ≤ g.expiryEra`). -/
def grantLiveAt (evalEra : BitVec 64) (g : AuthGrant) : Bool :=
  decide (evalEra.toNat ≤ g.expiryEra.toNat)

/-- Whether a third-party discharge token is live at `evalEra` (`evalEra ≤ d.expiryEra`). -/
def dischargeLiveAt (evalEra : BitVec 64) (d : DischargeToken) : Bool :=
  decide (evalEra.toNat ≤ d.expiryEra.toNat)

/-- Clock snapshot of an off-spine contested exit: `holdEra` is the anchor era at which the
off-spine hold (or contest) was initiated, and `finalizationEra` is the later anchor era when the
contested exit lands (`holdEra ≤ finalizationEra`). -/
structure ContestedExitClock where
  holdEra : BitVec 64
  finalizationEra : BitVec 64
  hMono : holdEra.toNat ≤ finalizationEra.toNat

/-- The frozen expiry-evaluation era of a contested exit: always `holdEra` (the hold/contest
initiation era), never `finalizationEra`. -/
def ContestedExitClock.freezeEra (clk : ContestedExitClock) : BitVec 64 :=
  clk.holdEra

/-- **Grief-repellent contested-exit clock freeze (`contestedExit_clockFreeze_griefRepellent`):**
For any non-era-reading off-spine operation (`B.era.readsEra o = false`) and any context `cHold`
authenticated at `clk.holdEra`:
1. Evaluating grant, companion, and discharge expiry against `clk.freezeEra = clk.holdEra` keeps
   all of them live even if a silent counterparty stalls past `cHold.grant.expiryEra` to
   `clk.finalizationEra`;
2. Evaluating against `clk.finalizationEra` would have bricked the honest exit
   (`grantLiveAt clk.finalizationEra cHold.grant = false`);
3. For any `cFinal` with the same authority (`cHold.SameAuthority cFinal`), `B.step` produces the
   exact same outcome at `clk.holdEra` and at `clk.finalizationEra`. -/
theorem contestedExit_clockFreeze_griefRepellent (B : BushelSpec) (clk : ContestedExitClock)
    (cHold : AuthCtx) (hHold : cHold.verifiedEra = clk.holdEra)
    (hStall : cHold.grant.expiryEra.toNat < clk.finalizationEra.toNat)
    (p : B.Params) (s : B.State) (o : B.Op) (hNoEra : B.era.readsEra o = false) :
    grantLiveAt clk.freezeEra cHold.grant = true ∧
      (∀ a, cHold.amplifier = some a → grantLiveAt clk.freezeEra a.companion = true) ∧
      (∀ d ∈ cHold.discharges, dischargeLiveAt clk.freezeEra d = true) ∧
      grantLiveAt clk.finalizationEra cHold.grant = false ∧
      ∀ cFinal : AuthCtx, cHold.SameAuthority cFinal → B.step cHold p s o = B.step cFinal p s o := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold grantLiveAt ContestedExitClock.freezeEra
    rw [← hHold]
    exact decide_eq_true cHold.live
  · intro a ha
    unfold grantLiveAt ContestedExitClock.freezeEra
    rw [← hHold]
    exact decide_eq_true (cHold.companion_ok a ha).2
  · intro d hd
    unfold dischargeLiveAt ContestedExitClock.freezeEra
    rw [← hHold]
    exact decide_eq_true (cHold.discharges_live d hd)
  · unfold grantLiveAt
    exact decide_eq_false (by omega)
  · intro cFinal hSame
    exact B.era.indep cHold cFinal p s o hNoEra hSame

/-- **Negative tooth (`tooth_preHold_expired_grant_still_refused`):**
Freezing the contested-exit clock at `holdEra` does NOT revive a grant that had already expired
before the hold began (`g.expiryEra < clk.holdEra`). -/
theorem tooth_preHold_expired_grant_still_refused (clk : ContestedExitClock) (g : AuthGrant)
    (hPreExpired : g.expiryEra.toNat < clk.holdEra.toNat) :
    grantLiveAt clk.freezeEra g = false := by
  unfold grantLiveAt ContestedExitClock.freezeEra
  exact decide_eq_false (by omega)

/-! ## Unilateral contested exit of one cell of a bonded cohort

A step of a `LegBody.peer` leg needs the signature of every member (`CohortWitness.unanimous`),
so one member that stops signing stops every later step (`silentPeer_blocks_unanimous`). What the
others still hold is the last checkpoint every member signed and the public log of salted leaves
written up to it. The anchor replays that log on its own copy of the leaf store, accepts it when
the result has the root the checkpoint commits to (`PeerExitModel.syncCheckpoint`), and after a
challenge window in which a later checkpoint replaces an earlier one
(`contestedPeerExit_stale_superseded`) pays each cell to its owner on the owner's opening alone
(`PeerExitModel.exitCell`). The call must act for the cell's owner on the cohort's object
(`AuthCtx.actsForSelf`, operation `peerExitBit`): the owner on its own authority, or a delegate
under a grant of the owner's that permits the exit, as for every other operation. Its context is
authenticated at the era the hold began, as for every contested exit. -/

/-- The public part of a cohort's shared object: the salted leaf digest of every cell. -/
abbrev LeafStore := Nat → Digest50

/-- One written cell as published: its index and its new salted leaf. -/
structure SaltedLeafDelta where
  index : Nat
  newLeaf : Digest50

/-- Write one published leaf. -/
def writeLeaf (L : LeafStore) (d : SaltedLeafDelta) : LeafStore :=
  fun j => if j = d.index then d.newLeaf else L j

/-- Replay a log of published leaves, oldest first (`syncLeafDigests`). -/
def syncLeaves (L : LeafStore) : List SaltedLeafDelta → LeafStore
  | [] => L
  | d :: ds => syncLeaves (writeLeaf L d) ds

/-- A checkpoint of a bonded cohort: its sequence number, the commitment of the leaf store, and
the cohort with the members who signed it. -/
structure CohortCheckpoint where
  seq : Nat
  root : Digest50
  witness : CohortWitness

/-- What the anchor holds of a cohort's object: its copy of the leaf store, the sequence number
of the checkpoint the copy is at, the anchor time a checkpoint was last shown (`none` while the
cohort runs undisturbed), the cells already paid out and the amount paid. -/
structure PeerAnchor where
  leaves : LeafStore
  seq : Nat
  syncedAt : Option Nat
  exited : List Nat
  paid : Nat

namespace PeerAnchor

/-- The anchor's copy once a checkpoint with sequence number `seq` and leaf store `leaves` is
shown at anchor time `now`. -/
def shown (a : PeerAnchor) (leaves : LeafStore) (seq now : Nat) : PeerAnchor :=
  { leaves := leaves, seq := seq, syncedAt := some now, exited := a.exited, paid := a.paid }

/-- The anchor's copy once `cell` is paid `amount`. -/
def paidOut (a : PeerAnchor) (cell amount : Nat) : PeerAnchor :=
  { leaves := a.leaves, seq := a.seq, syncedAt := a.syncedAt, exited := cell :: a.exited,
    paid := a.paid + amount }

/-- Whether `window` has passed at anchor time `now` since a checkpoint was shown. Before any
checkpoint is shown, no cell can be paid. -/
def windowPassed (a : PeerAnchor) (window now : Nat) : Bool :=
  match a.syncedAt with
  | some t => decide (t + window ≤ now)
  | none => false

end PeerAnchor

/-- The operation bit a grant must permit for its holder to exit a cell for the grant's root
(`panzk_zkvm::bushel_host::PEER_EXIT_BIT`). -/
def peerExitBit : Nat := 0

/-- What is fixed when a cohort's object is put under an anchor: the commitment of a leaf store,
the salted leaf and the value of an opening, the owner of each cell, the asset, the amount
escrowed, the length of the challenge window, and the object itself. -/
structure PeerExitModel (Opening : Type) where
  root : LeafStore → Digest50
  leafOf : Opening → Digest50
  valueOf : Opening → BitVec 64
  owner : Nat → PrincipalId
  asset : AssetId
  escrow : Nat
  window : Nat
  target : Target

namespace PeerExitModel

variable {Opening : Type}

/-- Show the anchor a checkpoint and the log that leads to it. Accepted when every member signed
the checkpoint, it is later than the one the anchor is at (or is that one, shown for the first
time), no cell has been paid, and replaying the log gives the root the checkpoint commits to. -/
def syncCheckpoint (M : PeerExitModel Opening) (now : Nat) (a : PeerAnchor) (cp : CohortCheckpoint)
    (log : List SaltedLeafDelta) : Option PeerAnchor :=
  if cp.witness.unanimous = true ∧ (a.seq < cp.seq ∨ (a.seq = cp.seq ∧ a.syncedAt = none)) ∧
      a.exited = [] ∧ M.root (syncLeaves a.leaves log) = cp.root then
    some (a.shown (syncLeaves a.leaves log) cp.seq now)
  else none

/-- Pay one cell out. Accepted when the challenge window has passed, the call's context was
authenticated at the frozen era (so its grant was live then), it acts for the cell's owner on the
object (`actsForSelf`, `peerExitBit`), the cell has not been paid, the opening has the cell's leaf
and the payout stays within the escrow. The delta is the amount leaving the object.
`panzk_zkvm::bushel_host::BushelHost::contested_peer_cell_exit` checks the same conditions. -/
def exitCell (M : PeerExitModel Opening) (clk : ContestedExitClock) (now : Nat) (a : PeerAnchor)
    (c : AuthCtx) (cell : Nat) (o : Opening) : Option (PeerAnchor × AssetDelta) :=
  if a.windowPassed M.window now = true ∧ c.verifiedEra = clk.freezeEra ∧
      M.owner cell = c.actsForSelf M.target peerExitBit ∧ cell ∉ a.exited ∧
      M.leafOf o = a.leaves cell ∧
      a.paid + (M.valueOf o).toNat ≤ M.escrow then
    some (a.paidOut cell (M.valueOf o).toNat, AssetDelta.mk M.asset (-(M.valueOf o)))
  else none

theorem syncCheckpoint_some {M : PeerExitModel Opening} {now : Nat} {a a₁ : PeerAnchor}
    {cp : CohortCheckpoint} {log : List SaltedLeafDelta}
    (h : M.syncCheckpoint now a cp log = some a₁) :
    (cp.witness.unanimous = true ∧ (a.seq < cp.seq ∨ (a.seq = cp.seq ∧ a.syncedAt = none)) ∧
        a.exited = [] ∧ M.root (syncLeaves a.leaves log) = cp.root) ∧
      a₁ = a.shown (syncLeaves a.leaves log) cp.seq now := by
  unfold syncCheckpoint at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc, rfl⟩
  · cases h

theorem exitCell_some {M : PeerExitModel Opening} {clk : ContestedExitClock} {now : Nat}
    {a : PeerAnchor} {c : AuthCtx} {cell : Nat} {o : Opening} {r : PeerAnchor × AssetDelta}
    (h : M.exitCell clk now a c cell o = some r) :
    (a.windowPassed M.window now = true ∧ c.verifiedEra = clk.freezeEra ∧
        M.owner cell = c.actsForSelf M.target peerExitBit ∧ cell ∉ a.exited ∧
        M.leafOf o = a.leaves cell ∧
        a.paid + (M.valueOf o).toNat ≤ M.escrow) ∧
      r = (a.paidOut cell (M.valueOf o).toNat, AssetDelta.mk M.asset (-(M.valueOf o))) := by
  unfold exitCell at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc, rfl⟩
  · cases h

/-- **The owner exits on its own authority.** A call the owner makes with its own grant acts for
the owner on every object, so `exitCell`'s authority condition holds for it. -/
theorem owner_self_acts (M : PeerExitModel Opening) (cell : Nat) (t : Target) (era : BitVec 64) :
    (AuthCtx.self (M.owner cell) t era).actsForSelf M.target peerExitBit = M.owner cell := by
  unfold AuthCtx.actsForSelf AuthCtx.actsForOn
  split
  · split <;> rfl
  · rfl

/-- **Only the owner or a holder of the owner's authority exits a cell.** A paid exit's caller is
the owner, or the root of its grant is. -/
theorem exitCell_acts_for_owner {M : PeerExitModel Opening} {clk : ContestedExitClock}
    {now : Nat} {a : PeerAnchor} {c : AuthCtx} {cell : Nat} {o : Opening}
    {r : PeerAnchor × AssetDelta} (h : M.exitCell clk now a c cell o = some r) :
    c.caller = M.owner cell ∨ c.grant.root = M.owner cell := by
  have hOwner := (exitCell_some h).1.2.2.1
  unfold AuthCtx.actsForSelf AuthCtx.actsForOn at hOwner
  split at hOwner
  · split at hOwner
    · exact .inr hOwner.symm
    · exact .inl hOwner.symm
  · exact .inl hOwner.symm

end PeerExitModel

/-- A member of the cohort that did not sign makes the witness of a step not unanimous: one
silent member stops every `LegBody.peer` step. -/
theorem silentPeer_blocks_unanimous (w : CohortWitness) (s : PrincipalId) (hs : s ∈ w.cohort)
    (hsilent : s ∉ w.cosigners) : w.unanimous = false := by
  cases h : w.unanimous with
  | false => rfl
  | true => exact absurd ((CohortWitness.unanimous_mem h).2 s hs) hsilent

/-- Before a checkpoint is shown the anchor pays no cell, whatever the grant and the opening:
a cohort that runs undisturbed is not exited behind its back at the state it was opened in. -/
theorem contestedPeerExit_needs_shown_checkpoint {Opening : Type} (M : PeerExitModel Opening)
    (clk : ContestedExitClock) (now : Nat) (a : PeerAnchor) (c : AuthCtx) (cell : Nat)
    (o : Opening) (hNone : a.syncedAt = none) : M.exitCell clk now a c cell o = none := by
  have hw : a.windowPassed M.window now = false := by
    simp [PeerAnchor.windowPassed, hNone]
  unfold PeerExitModel.exitCell
  exact ite_eq_right fun hc => by
    have h1 := hc.1
    rw [hw] at h1
    cases h1

/-- **Unilateral progress.** Let `cp` be the last checkpoint every member signed and `log` its
public leaf log from the anchor's copy. Let one member `silent` sign nothing afterwards, so that
no later step of the cohort is unanimous. Any call that acts for the owner of a cell, authenticated
at the era the hold began, that can open the cell's leaf still gets the checkpoint accepted and, at every anchor
time past the challenge window, its cell paid: no step asks for a signature made after the
checkpoint, and the grant is not judged at the era the exit lands, where it may have expired. -/
theorem contestedPeerExit_unilateral_progress {Opening : Type} (M : PeerExitModel Opening)
    (clk : ContestedExitClock) (now : Nat) (a : PeerAnchor) (cp : CohortCheckpoint)
    (log : List SaltedLeafDelta) (c : AuthCtx) (cell : Nat) (o : Opening)
    (hSigned : cp.witness.unanimous = true)
    (hNewer : a.seq < cp.seq ∨ (a.seq = cp.seq ∧ a.syncedAt = none))
    (hFresh : a.exited = [])
    (hLog : M.root (syncLeaves a.leaves log) = cp.root)
    (hOwner : M.owner cell = c.actsForSelf M.target peerExitBit)
    (hEra : c.verifiedEra = clk.freezeEra)
    (hOpen : M.leafOf o = syncLeaves a.leaves log cell)
    (hEscrow : a.paid + (M.valueOf o).toNat ≤ M.escrow)
    (silent : PrincipalId) (hIn : silent ∈ cp.witness.cohort)
    (after : CohortWitness) (hCohort : after.cohort = cp.witness.cohort)
    (hSilent : silent ∉ after.cosigners) :
    after.unanimous = false ∧
      (c.grant.expiryEra.toNat < clk.finalizationEra.toNat →
        grantLiveAt clk.finalizationEra c.grant = false) ∧
      M.syncCheckpoint now a cp log = some (a.shown (syncLeaves a.leaves log) cp.seq now) ∧
      ∀ later, now + M.window ≤ later →
        M.exitCell clk later (a.shown (syncLeaves a.leaves log) cp.seq now) c cell o =
          some ((a.shown (syncLeaves a.leaves log) cp.seq now).paidOut cell (M.valueOf o).toNat,
            AssetDelta.mk M.asset (-(M.valueOf o))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem : silent ∈ after.cohort := by rw [hCohort]; exact hIn
    exact silentPeer_blocks_unanimous after silent hmem hSilent
  · intro hStall
    unfold grantLiveAt
    exact decide_eq_false (by omega)
  · unfold PeerExitModel.syncCheckpoint
    exact ite_eq_left ⟨hSigned, hNewer, hFresh, hLog⟩
  · intro later hLater
    have hw : (a.shown (syncLeaves a.leaves log) cp.seq now).windowPassed M.window later = true := by
      first
        | exact decide_eq_true hLater
        | simp [PeerAnchor.windowPassed, PeerAnchor.shown, hLater]
    have hNot : cell ∉ a.exited := by simp [hFresh]
    unfold PeerExitModel.exitCell
    exact ite_eq_left ⟨hw, hEra, hOwner, hNot, hOpen, hEscrow⟩

/-- **A later checkpoint replaces an earlier one.** While no cell has been paid, whoever holds a
checkpoint every member signed with a higher sequence number gets it accepted over the one the
anchor is at, and the challenge window starts again from it: showing the anchor an old state
pays nobody what a later signed state took away. -/
theorem contestedPeerExit_stale_superseded {Opening : Type} (M : PeerExitModel Opening)
    (now now' : Nat) (a a₁ : PeerAnchor) (cp cp' : CohortCheckpoint)
    (log log' : List SaltedLeafDelta)
    (h : M.syncCheckpoint now a cp log = some a₁)
    (hSigned' : cp'.witness.unanimous = true) (hLater : cp.seq < cp'.seq)
    (hLog' : M.root (syncLeaves a₁.leaves log') = cp'.root) :
    M.syncCheckpoint now' a₁ cp' log' = some (a₁.shown (syncLeaves a₁.leaves log') cp'.seq now') := by
  obtain ⟨hc, rfl⟩ := PeerExitModel.syncCheckpoint_some h
  have hSeq : (a.shown (syncLeaves a.leaves log) cp.seq now).seq < cp'.seq := hLater
  have hFresh : (a.shown (syncLeaves a.leaves log) cp.seq now).exited = [] := hc.2.2.1
  unfold PeerExitModel.syncCheckpoint
  exact ite_eq_left ⟨hSigned', .inl hSeq, hFresh, hLog'⟩

/-- **The payout is the committed value.** Two openings the anchor would pay the same cell on
are the same opening, or they exhibit a collision of the salted leaf hash. -/
theorem contestedPeerExit_binding {Opening : Type} (M : PeerExitModel Opening)
    (clk₁ clk₂ : ContestedExitClock) (n₁ n₂ : Nat) (a : PeerAnchor) (g₁ g₂ : AuthCtx)
    (cell : Nat) (o₁ o₂ : Opening) (r₁ r₂ : PeerAnchor × AssetDelta)
    (h₁ : M.exitCell clk₁ n₁ a g₁ cell o₁ = some r₁)
    (h₂ : M.exitCell clk₂ n₂ a g₂ cell o₂ = some r₂) :
    o₁ = o₂ ∨ Nonempty (Dsig.Digest50.Collision M.leafOf) := by
  have e₁ : M.leafOf o₁ = a.leaves cell := (PeerExitModel.exitCell_some h₁).1.2.2.2.2.1
  have e₂ : M.leafOf o₂ = a.leaves cell := (PeerExitModel.exitCell_some h₂).1.2.2.2.2.1
  by_cases he : o₁ = o₂
  · exact .inl he
  · exact .inr ⟨⟨o₁, o₂, he, e₁.trans e₂.symm⟩⟩

/-- **A cell is paid once.** After a cell is paid, no call and no opening gets it paid again. -/
theorem contestedPeerExit_once {Opening : Type} (M : PeerExitModel Opening)
    (clk clk' : ContestedExitClock) (now now' : Nat) (a : PeerAnchor) (g g' : AuthCtx)
    (cell : Nat) (o o' : Opening) (r : PeerAnchor × AssetDelta)
    (h : M.exitCell clk now a g cell o = some r) :
    M.exitCell clk' now' r.1 g' cell o' = none := by
  obtain ⟨_, rfl⟩ := PeerExitModel.exitCell_some h
  have hmem : cell ∈ (a.paidOut cell (M.valueOf o).toNat).exited := by
    first
      | exact List.mem_cons_self
      | simp [PeerAnchor.paidOut]
  unfold PeerExitModel.exitCell
  exact ite_eq_right fun hc => hc.2.2.2.1 hmem

/-- **Exits do not wait on each other.** The payout of one cell changes no leaf, so an exit of
another cell that the anchor would have accepted before is accepted after, with the same delta,
as long as the escrow still covers it. -/
theorem contestedPeerExit_independent {Opening : Type} (M : PeerExitModel Opening)
    (clk clk' : ContestedExitClock) (now now' : Nat) (a : PeerAnchor) (g g' : AuthCtx)
    (cell cell' : Nat) (o o' : Opening) (r r' : PeerAnchor × AssetDelta)
    (h : M.exitCell clk now a g cell o = some r)
    (h' : M.exitCell clk' now' a g' cell' o' = some r') (hne : cell' ≠ cell)
    (hEscrow : r.1.paid + (M.valueOf o').toNat ≤ M.escrow) :
    M.exitCell clk' now' r.1 g' cell' o' =
      some (r.1.paidOut cell' (M.valueOf o').toNat, r'.2) := by
  obtain ⟨_, rfl⟩ := PeerExitModel.exitCell_some h
  obtain ⟨hc', rfl⟩ := PeerExitModel.exitCell_some h'
  have hWin : (a.paidOut cell (M.valueOf o).toNat).windowPassed M.window now' = true := hc'.1
  have hNot : cell' ∉ (a.paidOut cell (M.valueOf o).toNat).exited := by
    intro hm
    rcases List.mem_cons.mp hm with e | e
    · exact hne e
    · exact hc'.2.2.2.1 e
  have hLeaf : M.leafOf o' = (a.paidOut cell (M.valueOf o).toNat).leaves cell' := hc'.2.2.2.2.1
  unfold PeerExitModel.exitCell
  exact ite_eq_left ⟨hWin, hc'.2.1, hc'.2.2.1, hNot, hLeaf, hEscrow⟩

/-! ## Issuer Transfer Hooks (Token Hooks via `DRGLINK/BUS/v1`-linked `SVB6` residual membranes) -/

/-- A verified `DRGLINK/BUS/v1`-linked `SVB6` residual membrane discharge presented for an
`AssetId` whose issuer class pins `transferHook = some hookBookDigest`. -/
structure IssuerHookDischarge where
  asset : AssetId
  hookBookDigest : Digest50
  busSchema : BitVec 64
  portCommit : Digest50
  residualAccepted : Bool
  deriving DecidableEq

/-- Class-level lookup mapping an `AssetId` (`BushelId`) to its optional pinned `SVB6`
`transferHook` book digest (`MetaState.transferHook`). -/
abbrev HookRegistry := AssetId → Option Digest50

/-- Whether a delta vector moves any non-zero amount of asset `a` (even when legs sum to zero
in a balanced multi-party transfer or `CoReceipt`). -/
def DeltaVec.movesAsset (ds : DeltaVec) (a : AssetId) : Bool :=
  ds.any fun d => decide (d.asset = a) && decide (d.delta ≠ 0#64)

/-- Whether `discharges` satisfies the issuer's pinned `transferHook` (if any) for `asset`
bound to `expectedPort`. -/
def issuerHookSatisfiedB (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (asset : AssetId) : Bool :=
  match reg asset with
  | none => true
  | some hookBookDigest =>
    discharges.any fun h =>
      decide (h.asset = asset) &&
      decide (h.hookBookDigest = hookBookDigest) &&
      decide (h.portCommit = expectedPort) &&
      h.residualAccepted

/-- Propositional satisfaction of an `AssetId`'s pinned `transferHook`. -/
def IssuerHookSatisfied (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (asset : AssetId) : Prop :=
  ∀ hookBookDigest, reg asset = some hookBookDigest →
    ∃ h ∈ discharges,
      h.asset = asset ∧
      h.hookBookDigest = hookBookDigest ∧
      h.portCommit = expectedPort ∧
      h.residualAccepted = true

theorem issuerHookSatisfiedB_iff (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (asset : AssetId) :
    issuerHookSatisfiedB reg expectedPort discharges asset = true ↔
      IssuerHookSatisfied reg expectedPort discharges asset := by
  unfold issuerHookSatisfiedB IssuerHookSatisfied
  cases hreg : reg asset with
  | none => simp
  | some hookBookDigest =>
    simp only [Option.some.injEq, forall_eq', List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h, hm, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h, hm, h1, h2, h3, h4⟩
    · rintro ⟨h, hm, h1, h2, h3, h4⟩
      exact ⟨h, hm, ⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Executable hook-discharge gate over every non-zero delta of a `MixedJoint`. -/
def MixedJoint.hooksDischargedB (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (ds : DeltaVec) : Bool :=
  ds.all fun d =>
    if d.delta == 0#64 then true else issuerHookSatisfiedB reg expectedPort discharges d.asset

/-- A `MixedJoint` commits with issuer hooks when every leg is accepted, per-asset deltas
balance to zero, AND every non-zero delta for a hook-pinned `AssetId` carries a verified
`DRGLINK/BUS/v1`-linked `SVB6` residual membrane discharge of `hookBookDigest`. -/
def MixedJoint.CommitsWithHooks (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (j : MixedJoint) : Prop :=
  ∃ ds, MixedJoint.deltas? j = some ds ∧ Balanced ds ∧
    ∀ d ∈ ds, d.delta ≠ 0#64 → IssuerHookSatisfied reg expectedPort discharges d.asset

/-- Executable form of `MixedJoint.CommitsWithHooks`. -/
def MixedJoint.commitsWithHooksB (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (j : MixedJoint) : Bool :=
  match MixedJoint.deltas? j with
  | some ds => balancedB ds && MixedJoint.hooksDischargedB reg expectedPort discharges ds
  | none => false

theorem MixedJoint.commitsWithHooksB_iff (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (j : MixedJoint) :
    MixedJoint.commitsWithHooksB reg expectedPort discharges j = true ↔
      MixedJoint.CommitsWithHooks reg expectedPort discharges j := by
  unfold MixedJoint.commitsWithHooksB MixedJoint.CommitsWithHooks MixedJoint.hooksDischargedB
  cases hd : MixedJoint.deltas? j with
  | none => simp
  | some ds =>
    simp only [Bool.and_eq_true, balancedB_iff, List.all_eq_true]
    constructor
    · rintro ⟨hbal, hhooks⟩
      refine ⟨ds, rfl, hbal, fun d hm hnz => ?_⟩
      have h1 := hhooks d hm
      have hbeq : (d.delta == 0#64) = false := by
        cases hb : (d.delta == 0#64) with
        | false => rfl
        | true => exact absurd (eq_of_beq hb) hnz
      rw [hbeq] at h1
      exact (issuerHookSatisfiedB_iff reg expectedPort discharges d.asset).mp h1
    · rintro ⟨ds', he, hbal, hhooks⟩
      cases he
      refine ⟨hbal, fun d hm => ?_⟩
      by_cases hz : d.delta = 0#64
      · simp [hz]
      · have hbeq : (d.delta == 0#64) = false := by
          cases hb : (d.delta == 0#64) with
          | false => rfl
          | true => exact absurd (eq_of_beq hb) hz
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact (issuerHookSatisfiedB_iff reg expectedPort discharges d.asset).mpr (hhooks d hm hz)

/-- Every hook-verified joint still commits and conserves every asset. -/
theorem MixedJoint.commitsWithHooks_implies_commits (reg : HookRegistry) (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (j : MixedJoint)
    (h : MixedJoint.CommitsWithHooks reg expectedPort discharges j) :
    MixedJoint.Commits j := by
  obtain ⟨ds, hds, hbal, _⟩ := h
  exact ⟨ds, hds, hbal⟩

/-- When no asset pins a transfer hook, `CommitsWithHooks` coincides with `Commits`. -/
theorem MixedJoint.commitsWithHooks_of_no_hooks (expectedPort : Digest50)
    (discharges : List IssuerHookDischarge) (j : MixedJoint) :
    MixedJoint.CommitsWithHooks (fun _ => none) expectedPort discharges j ↔
      MixedJoint.Commits j := by
  constructor
  · exact MixedJoint.commitsWithHooks_implies_commits _ _ _ _
  · rintro ⟨ds, hds, hbal⟩
    exact ⟨ds, hds, hbal, fun _ _ _ _ hreg => by cases hreg⟩

/-- **Negative tooth (`tooth_missing_issuer_hook_rejected`):**
When an `AssetId` class pins `transferHook = some hookBookDigest`, a balanced two-leg
`MixedJoint` moving non-zero delta for that `AssetId` is STRICTLY REJECTED whenever:
1. No discharge is presented (`discharges = []`), OR
2. Every presented discharge names a wrong `hookBookDigest`, wrong `DRGLINK/BUS/v1` `portCommit`,
   or an unaccepted residual membrane (`residualAccepted = false`). -/
#tooth tooth_missing_issuer_hook_rejected :
    ∀ (asset : AssetId) (hookBookDigest expectedPort : Digest50)
      (reg : HookRegistry) (j : MixedJoint) (ds : DeltaVec) (d : AssetDelta),
      reg asset = some hookBookDigest →
      MixedJoint.deltas? j = some ds →
      d ∈ ds → d.asset = asset → d.delta ≠ 0#64 →
      (¬ MixedJoint.CommitsWithHooks reg expectedPort [] j ∧
       MixedJoint.commitsWithHooksB reg expectedPort [] j = false) ∧
      (∀ (discharges : List IssuerHookDischarge),
        (∀ h ∈ discharges,
          h.hookBookDigest ≠ hookBookDigest ∨ h.portCommit ≠ expectedPort ∨ h.residualAccepted = false) →
        ¬ MixedJoint.CommitsWithHooks reg expectedPort discharges j) := by
  intro asset hookBookDigest expectedPort reg j ds d hreg hds hmem hass hnz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ds', hds', _, hhooks⟩
    rw [hds] at hds'
    cases hds'
    have hsat := hhooks d hmem hnz
    rw [hass] at hsat
    obtain ⟨h, hm, _⟩ := hsat hookBookDigest hreg
    cases hm
  · cases hb : MixedJoint.commitsWithHooksB reg expectedPort [] j with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨ds', hds', _, hhooks⟩ :=
        (MixedJoint.commitsWithHooksB_iff reg expectedPort [] j).mp hb
      rw [hds] at hds'
      cases hds'
      have hsat := hhooks d hmem hnz
      rw [hass] at hsat
      obtain ⟨h, hm, _⟩ := hsat hookBookDigest hreg
      cases hm
  · intro discharges hbad ⟨ds', hds', _, hhooks⟩
    rw [hds] at hds'
    cases hds'
    have hsat := hhooks d hmem hnz
    rw [hass] at hsat
    obtain ⟨h, hm, _, hbk, hp, hacc⟩ := hsat hookBookDigest hreg
    rcases hbad h hm with hne | hne | hf
    · exact hne hbk
    · exact hne hp
    · rw [hf] at hacc; cases hacc

end PanZk.Bushel

#assert_std_axioms
  PanZk.Bushel.CertGrade.join_comm
  PanZk.Bushel.CertGrade.join_assoc
  PanZk.Bushel.CertGrade.join_admits_iff
  PanZk.Bushel.CertGrade.join_finalAfter
  PanZk.Bushel.issuerHookSatisfiedB_iff
  PanZk.Bushel.MixedJoint.commitsWithHooksB_iff
  PanZk.Bushel.MixedJoint.commitsWithHooks_implies_commits
  PanZk.Bushel.MixedJoint.commitsWithHooks_of_no_hooks
  PanZk.Bushel.tooth_missing_issuer_hook_rejected
