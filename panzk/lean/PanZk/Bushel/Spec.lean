/-! # `PanZk.Bushel.Spec` — durable, capability-scoped objects with conservation ports

A `BushelSpec` is a shallow Lean object specification: a state, parameters, operations, a partial
transition `step : Params → State → Op → Option (State × DeltaVec)`, and an invariant with its
preservation proofs. Every accepted step emits a vector of signed asset deltas (`DeltaVec`); these
are the bushel's *conservation ports*.

Value conservation is a property of several objects at once: a joint of legs commits only when all
legs step and the deltas of all legs sum to zero per asset (`MixedJoint.Commits`). It is not a
product of per-object properties (`conservation_not_behaviour_rectangular`), which is why it is
stated on the joint and not on a single object's step.

* An asset is named by an `AssetId`, never by the code digest `vk : Digest50` of the bushel that
  moves it, so replacing a bushel's code leaves every balance equation unchanged
  (`MixedJoint.commits_mapVk`).
* A leg is either public (`PubLeg`: spec, state and operation are in the statement) or private
  (`PrivLeg`: two state commitments and the delta vector; the state itself is not in the statement).
  `privLeg_binding` is the binding property of the commitments, stated with an explicit collision
  witness.
* `settle_total` is the ledger form: crediting every leg's deltas to its owner changes the total
  holding of an asset by the joint's net delta, so a committed joint leaves every total unchanged.

`bushel Name where field := value …` is surface syntax for a `BushelSpec` definition. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- A 50-byte digest (content address of compiled code, or a state commitment). -/
structure Digest50 where
  bytes : List UInt8
  size_eq : bytes.length = 50
  deriving DecidableEq

/-- The name of an asset. It is independent of any code digest. -/
abbrev AssetId := BitVec 64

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

/-- Whether an operation needs a global order. -/
inductive Modality where
  /-- Coordination-free: concurrent operations commute and are idempotent. -/
  | confluent
  /-- Linear: each operation consumes the previous state commitment. -/
  | ordered
  deriving DecidableEq, Repr

/-- A bushel: state, parameters, operations, a partial transition emitting conservation deltas,
and an invariant preserved by every accepted step. -/
structure BushelSpec where
  State : Type
  Params : Type
  Op : Type
  init : Params → State
  step : Params → State → Op → Option (State × DeltaVec)
  modality : Op → Modality
  Inv : Params → State → Prop
  inv_init : ∀ p, Inv p (init p)
  inv_step : ∀ p s o s' ds, Inv p s → step p s o = some (s', ds) → Inv p s'

namespace BushelSpec

variable (B : BushelSpec)

/-- A sequence of operations, all of which must be accepted; the deltas are concatenated. -/
def run (p : B.Params) : B.State → List B.Op → Option (B.State × DeltaVec)
  | s, [] => some (s, [])
  | s, o :: os =>
    match B.step p s o with
    | none => none
    | some (s1, d1) =>
      match run p s1 os with
      | none => none
      | some (s2, d2) => some (s2, d1 ++ d2)

theorem inv_run (p : B.Params) : ∀ (os : List B.Op) (s s' : B.State) (ds : DeltaVec),
    B.Inv p s → B.run p s os = some (s', ds) → B.Inv p s'
  | [], s, s', ds, hi, h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hi
  | o :: os, s, s', ds, hi, h => by
    simp only [run] at h
    cases hs : B.step p s o with
    | none => simp [hs] at h
    | some r =>
      obtain ⟨s1, d1⟩ := r
      simp only [hs] at h
      cases hr : B.run p s1 os with
      | none => simp [hr] at h
      | some r2 =>
        obtain ⟨s2, d2⟩ := r2
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ inv_run p os s1 s2 d2 (B.inv_step p s o s1 d1 hi hs) hr

/-- Every state reachable from `init` satisfies the invariant. -/
theorem inv_reachable (p : B.Params) (os : List B.Op) (s' : B.State) (ds : DeltaVec)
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

/-- A public leg: the bushel's parameters, state and operation are part of the joint statement. -/
structure PubLeg where
  B : BushelSpec
  p : B.Params
  s : B.State
  o : B.Op

/-- A private leg. The statement carries the commitment consumed, the commitment created and the
deltas; the state stays with its owner. -/
structure PrivLeg where
  before : Digest50
  after : Digest50
  deltas : DeltaVec

/-- What a leg is. -/
inductive LegBody where
  | pub (l : PubLeg)
  | priv (l : PrivLeg)

/-- One participant of a joint: who is credited, which code digest ran, whether the counterparty
is outside the owner's trust boundary, and the leg itself. -/
structure Leg where
  owner : Nat
  vk : Digest50
  stranger : Bool
  body : LegBody

/-- The deltas a leg contributes, when it is accepted. A public leg is accepted when its step is;
a private leg contributes its stated deltas. -/
def LegBody.deltas? : LegBody → Option DeltaVec
  | .pub l => (l.B.step l.p l.s l.o).map Prod.snd
  | .priv l => some l.deltas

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

/-- Two distinct inputs with the same digest. -/
structure HashCollisionWitness {α : Type} (H : α → Digest50) where
  x : α
  y : α
  ne : x ≠ y
  eq : H x = H y

/-- `(s, o)` opens the private leg `l` of bushel `B` under the state commitment `H`: `s` has the
consumed commitment, the step is accepted with exactly the stated deltas, and the new state has
the created commitment. -/
def PrivLeg.Opens (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (s : B.State) (o : B.Op) : Prop :=
  H s = l.before ∧ ∃ s', B.step p s o = some (s', l.deltas) ∧ H s' = l.after

/-- The collision two different openings of one consumed commitment exhibit. -/
def PrivLeg.collision {B : BushelSpec} {H : B.State → Digest50} {l : PrivLeg}
    {s₁ s₂ : B.State} (h₁ : H s₁ = l.before) (h₂ : H s₂ = l.before) (hne : s₁ ≠ s₂) :
    HashCollisionWitness H :=
  ⟨s₁, s₂, hne, h₁.trans h₂.symm⟩

/-- **Binding.** Two openings of the same private leg start from the same state, or they exhibit
a collision of the commitment. -/
theorem privLeg_binding (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (s₁ s₂ : B.State) (o₁ o₂ : B.Op)
    (h₁ : PrivLeg.Opens B H p l s₁ o₁) (h₂ : PrivLeg.Opens B H p l s₂ o₂) :
    s₁ = s₂ ∨ Nonempty (HashCollisionWitness H) := by
  by_cases he : s₁ = s₂
  · exact .inl he
  · exact .inr ⟨PrivLeg.collision h₁.1 h₂.1 he⟩

/-- An opened private leg preserves its bushel's invariant. -/
theorem privLeg_inv (B : BushelSpec) (H : B.State → Digest50) (p : B.Params) (l : PrivLeg)
    (s : B.State) (o : B.Op) (h : PrivLeg.Opens B H p l s o) (hi : B.Inv p s) :
    ∃ s', B.step p s o = some (s', l.deltas) ∧ H s' = l.after ∧ B.Inv p s' := by
  obtain ⟨_, s', hs, ha⟩ := h
  exact ⟨s', hs, ha, B.inv_step p s o s' l.deltas hi hs⟩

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

end PanZk.Bushel
