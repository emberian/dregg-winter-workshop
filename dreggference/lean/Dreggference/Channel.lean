-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# `DRGCHN01` channel & single-PDA `ModelManifest` invariants

A model of the account transitions in
`crates/dreggference-program/src/channel.rs`: settlement of co-signed states,
refund on deletion, the slot window that keeps a deleted channel's address
dead, once-per-statement slashing, single-PDA `ModelManifest` binding with an
explicit constructive collision extractor (`1..=512` matrices, depth `<= 9`),
and the `PTJ1` accumulator bound for each supported input width.

Deployed `Everyday80` and `Standard128` profile structs and protocol constants
are explicit arguments of the theorems and instantiated at the end.
-/

namespace Dreggference.Channel

open Dreggference.Tactics

set_option autoImplicit false

/-- A co-signed channel state, reduced to what settlement reads. -/
structure State where
  seq : Nat
  cumFee : Nat

/-- The settlement-relevant fields of the account, plus the total paid out. -/
structure Account where
  depositCap : Nat
  settledSeq : Nat
  settledCum : Nat
  paid : Nat

def opened (cap : Nat) : Account :=
  { depositCap := cap, settledSeq := 0, settledCum := 0, paid := 0 }

def admissible (a : Account) (s : State) : Prop :=
  a.settledSeq < s.seq ∧ a.settledCum ≤ s.cumFee ∧ s.cumFee ≤ a.depositCap

instance (a : Account) (s : State) : Decidable (admissible a s) := by
  unfold admissible; exact inferInstance

/-- `apply_state`: refuse, or pay the increase in cumulative fee. -/
def settle (a : Account) (s : State) : Option Account :=
  if admissible a s then
    some { a with
      settledSeq := s.seq
      settledCum := s.cumFee
      paid := a.paid + (s.cumFee - a.settledCum) }
  else none

/-- Offer states in any order; refused ones leave the account unchanged. -/
def run (a : Account) : List State → Account
  | [] => a
  | s :: rest => run ((settle a s).getD a) rest

structure Sound (a : Account) : Prop where
  paidIsSettled : a.paid = a.settledCum
  withinDeposit : a.settledCum ≤ a.depositCap

theorem opened_sound (cap : Nat) : Sound (opened cap) :=
  ⟨rfl, Nat.zero_le _⟩

theorem settle_sound {a b : Account} {s : State} (h : Sound a)
    (step : settle a s = some b) :
    Sound b ∧ b.depositCap = a.depositCap ∧ a.settledSeq < b.settledSeq
      ∧ a.paid ≤ b.paid := by
  unfold settle at step
  split at step
  next ok =>
    obtain ⟨hseq, hmono, hcap⟩ := ok
    injection step with step
    subst step
    have hp := h.paidIsSettled
    refine ⟨⟨?_, hcap⟩, rfl, hseq, ?_⟩
    · show a.paid + (s.cumFee - a.settledCum) = s.cumFee
      omega
    · show a.paid ≤ a.paid + (s.cumFee - a.settledCum)
      omega
  next => cases step

/-- Whatever is offered, in whatever order, the channel has paid exactly the
settled cumulative fee, never more than the deposit, and its sequence never
goes back. -/
theorem run_sound (states : List State) :
    ∀ {a : Account}, Sound a →
      Sound (run a states) ∧ (run a states).depositCap = a.depositCap
        ∧ a.settledSeq ≤ (run a states).settledSeq := by
  induction states with
  | nil => intro a h; exact ⟨h, rfl, Nat.le_refl _⟩
  | cons s rest ih =>
    intro a h
    unfold run
    cases step : settle a s with
    | none => exact ih h
    | some b =>
      obtain ⟨hb, hcap, hseq, _⟩ := settle_sound h step
      obtain ⟨hr, hrcap, hrseq⟩ := ih hb
      exact ⟨hr, hrcap.trans hcap, Nat.le_trans (Nat.le_of_lt hseq) hrseq⟩

theorem never_overpays (cap : Nat) (states : List State) :
    (run (opened cap) states).paid ≤ cap := by
  obtain ⟨h, hcap, _⟩ := run_sound states (opened_sound cap)
  have h1 := h.paidIsSettled
  have h2 := h.withinDeposit
  have h3 : (run (opened cap) states).depositCap = cap := hcap
  omega

/-- A state at or below the settled sequence is refused, whatever it claims. -/
theorem stale_refused (a : Account) (s : State) (stale : s.seq ≤ a.settledSeq) :
    settle a s = none := by
  unfold settle
  split
  next ok => exact absurd ok.1 (Nat.not_lt.mpr stale)
  next => rfl

/-- What deletion returns to the owner. -/
def refund (a : Account) : Nat := a.depositCap - a.paid

theorem close_conserves_deposit (cap : Nat) (states : List State) :
    (run (opened cap) states).paid + refund (run (opened cap) states) = cap := by
  have le := never_overpays cap states
  have hcap : (run (opened cap) states).depositCap = cap :=
    (run_sound states (opened_sound cap)).2.1
  unfold refund
  omega

/-! ## A deleted channel cannot be opened again -/

/-- `OPEN_CHANNEL` accepts a nonce slot within the last `window` slots. -/
def mayOpen (window nonceSlot now : Nat) : Prop :=
  nonceSlot ≤ now ∧ now - nonceSlot ≤ window

/-- Deletion waits until that window has passed. -/
def mayDelete (window nonceSlot now : Nat) : Prop := nonceSlot + window < now

theorem deleted_nonce_cannot_reopen {window nonceSlot deletedAt later : Nat}
    (gone : mayDelete window nonceSlot deletedAt) (after : deletedAt ≤ later) :
    ¬ mayOpen window nonceSlot later := by
  unfold mayDelete at gone
  unfold mayOpen
  omega

/-! ## One slash per statement -/

/-- The slashed markers: claiming a marked statement is refused. -/
def claim {S : Type} [DecidableEq S] (slashed : List S) (statement : S) :
    Option (List S) :=
  if statement ∈ slashed then none else some (statement :: slashed)

def claimAll {S : Type} [DecidableEq S] (slashed : List S) : List S → List S
  | [] => slashed
  | s :: rest => claimAll ((claim slashed s).getD slashed) rest

theorem claimAll_nodup {S : Type} [DecidableEq S] (offers : List S) :
    ∀ {slashed : List S}, slashed.Nodup → (claimAll slashed offers).Nodup := by
  induction offers with
  | nil => intro _ h; exact h
  | cons s rest ih =>
    intro slashed h
    unfold claimAll claim
    by_cases seen : s ∈ slashed
    · simpa [seen] using ih h
    · simpa [seen] using ih (List.nodup_cons.mpr ⟨seen, h⟩)

theorem second_claim_refused {S : Type} [DecidableEq S] (slashed next : List S)
    (statement : S) (first : claim slashed statement = some next) :
    claim next statement = none := by
  unfold claim at first ⊢
  split at first
  · cases first
  · injection first with first
    subst first
    simp

/-! ## The court's accumulator does not overflow -/

/-- A `K`-term dot product of `|row| ≤ rowBound` and `|weight| ≤ weightBound`
stays below `limit` whenever the worst case does. -/
theorem accumulator_bound {K rowBound weightBound limit : Nat}
    (terms : List Nat) (count : terms.length = K)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound)
    (fits : K * (rowBound * weightBound) < limit) :
    terms.sum < limit := by
  have bound : ∀ (l : List Nat), (∀ t ∈ l, t ≤ rowBound * weightBound) →
      l.sum ≤ l.length * (rowBound * weightBound) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have hxs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have := bound terms each
  rw [count] at this
  omega

/-! ## Deployed values -/

def deployedOpenWindow : Nat := 150
def courtWidths : List Nat := [5120, 6144, 10240, 17408]
/-- A signed 40-bit row entry. -/
def rowBound : Nat := 2 ^ 39
/-- A trit times a signed 8-bit column scale. -/
def weightBound : Nat := 2 ^ 7
def accumulatorLimit : Nat := 2 ^ 63

theorem deployed_widths_fit :
    ∀ K ∈ courtWidths, K * (rowBound * weightBound) < accumulatorLimit := by
  decide

theorem deployed_accumulator_never_overflows (K : Nat) (supported : K ∈ courtWidths)
    (terms : List Nat) (count : terms.length = K)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound) :
    terms.sum < accumulatorLimit :=
  accumulator_bound terms count each (deployed_widths_fit K supported)

theorem deployed_deleted_nonce_cannot_reopen (nonceSlot deletedAt later : Nat)
    (gone : mayDelete deployedOpenWindow nonceSlot deletedAt)
    (after : deletedAt ≤ later) :
    ¬ mayOpen deployedOpenWindow nonceSlot later :=
  deleted_nonce_cannot_reopen gone after

/-! ## Single-PDA `ModelManifest` Binding Soundness (Explicit Collision Extractor) -/

/-- Shipping post-quantum security & court profile parameters flowing into all manifest theorems. -/
structure SecurityProfile where
  ringN : Nat
  qBits : Nat
  zBits : Nat
  ell : Nat
  lweDimQ5 : Nat
  lweDimQ4 : Nat
  maxManifestMatrices : Nat
  maxManifestDepth : Nat
  courtWidths : List Nat
  deriving DecidableEq, Repr

/-- Default shipping profile: `Everyday80` (`>= 80`-bit quantum Core-SVP, `54.0 KiB` KSK upload). -/
def everyday80Profile : SecurityProfile :=
  { ringN := 2048
    qBits := 54
    zBits := 14
    ell := 4
    lweDimQ5 := 1536
    lweDimQ4 := 1216
    maxManifestMatrices := 512
    maxManifestDepth := 9
    courtWidths := courtWidths }

/-- Opt-in high-security profile: `Standard128` (`>= 128`-bit quantum Core-SVP, `108.0 KiB` KSK upload). -/
def standard128Profile : SecurityProfile :=
  { ringN := 4096
    qBits := 54
    zBits := 14
    ell := 4
    lweDimQ5 := 2560
    lweDimQ4 := 2560
    maxManifestMatrices := 512
    maxManifestDepth := 9
    courtWidths := courtWidths }

/-- One matrix committed in a multi-matrix `ModelManifest` (`ManifestEntry` in `dreggference-wire`). -/
structure ManifestEntry (D : Type) where
  matrixIdx : Nat
  dimK : Nat
  dimN : Nat
  matrixRoot : D
  deriving DecidableEq

/-- A manifest inclusion opening verified by `DISPUTE_CHANNEL_PROJECTION` when `num_layers > 1`. -/
structure ManifestOpening (D : Type) where
  entry : ManifestEntry D
  path : List D
  deriving DecidableEq

/-- Exact power-of-two tree depth predicate matching Rust `expected_manifest_depth(num_layers)`. -/
def manifestDepthValid (numLayers depth : Nat) : Prop :=
  1 < numLayers ∧ numLayers ≤ 2 ^ depth ∧ 2 ^ (depth - 1) < numLayers

theorem manifestDepthValid_unique {n d₁ d₂ : Nat}
    (h₁ : manifestDepthValid n d₁) (h₂ : manifestDepthValid n d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨hGt, hLe₁, hPrev₁⟩
  rcases h₂ with ⟨_, hLe₂, hPrev₂⟩
  have hPos₁ : 0 < d₁ := by
    by_cases h0 : d₁ = 0
    · subst h0; simp at hLe₁; omega
    · omega
  have hPos₂ : 0 < d₂ := by
    by_cases h0 : d₂ = 0
    · subst h0; simp at hLe₂; omega
    · omega
  by_cases hLt : d₁ < d₂
  · have hPow : 2 ^ d₁ ≤ 2 ^ (d₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_cases hGt' : d₂ < d₁
    · have hPow : 2 ^ d₂ ≤ 2 ^ (d₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega

/-- On-chain admissibility & Merkle inclusion predicate for a `ModelManifest` opening. -/
def manifestValid {D : Type} (profile : SecurityProfile)
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o : ManifestOpening D) : Prop :=
  1 < numLayers ∧
  numLayers ≤ profile.maxManifestMatrices ∧
  o.entry.matrixIdx < numLayers ∧
  manifestDepthValid numLayers o.path.length ∧
  o.path.length ≤ profile.maxManifestDepth ∧
  o.entry.dimK ∈ profile.courtWidths ∧
  merkleFold nodeHash (leafHash o.entry) o.entry.matrixIdx o.path = root

/-- Explicit witness returned by the constructive collision extractor (never a bare existential). -/
inductive CollisionWitness (D : Type) where
  | leaf (e₁ e₂ : ManifestEntry D)
  | node (l₁ r₁ l₂ r₂ : D)
  deriving DecidableEq

/-- Specification predicate certifying that a `CollisionWitness` is a genuine hash collision. -/
def IsValidCollision {D : Type} (leafHash : ManifestEntry D → D) (nodeHash : D → D → D) :
    CollisionWitness D → Prop
  | .leaf e₁ e₂ => e₁ ≠ e₂ ∧ leafHash e₁ = leafHash e₂
  | .node l₁ r₁ l₂ r₂ => (l₁ ≠ l₂ ∨ r₁ ≠ r₂) ∧ nodeHash l₁ r₁ = nodeHash l₂ r₂

/-- Constructive recursive extractor locating the exact colliding internal Merkle node. -/
def extractNodeCollision {D : Type} [DecidableEq D] (nodeHash : D → D → D) :
    List D → List D → D → D → Nat → Option (CollisionWitness D)
  | [], [], _, _, _ => none
  | s₁ :: r₁, s₂ :: r₂, a₁, a₂, idx =>
    let p₁ := if idx % 2 = 0 then nodeHash a₁ s₁ else nodeHash s₁ a₁
    let p₂ := if idx % 2 = 0 then nodeHash a₂ s₂ else nodeHash s₂ a₂
    if p₁ = p₂ then
      if idx % 2 = 0 then some (.node a₁ s₁ a₂ s₂) else some (.node s₁ a₁ s₂ a₂)
    else
      extractNodeCollision nodeHash r₁ r₂ p₁ p₂ (idx / 2)
  | _, _, _, _, _ => none

/-- Constructive extractor turning two distinct manifest openings at the same index into a concrete
    `leafHash` or `nodeHash` collision witness. -/
def extractManifestCollision {D : Type} [DecidableEq D]
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (o₁ o₂ : ManifestOpening D) : Option (CollisionWitness D) :=
  if o₁.entry = o₂.entry then none
  else if leafHash o₁.entry = leafHash o₂.entry then
    some (.leaf o₁.entry o₂.entry)
  else
    extractNodeCollision nodeHash o₁.path o₂.path
      (leafHash o₁.entry) (leafHash o₂.entry) o₁.entry.matrixIdx

theorem extractNodeCollision_sound {D : Type} [DecidableEq D]
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D) :
    ∀ (p₁ p₂ : List D) (a₁ a₂ : D) (idx : Nat),
      p₁.length = p₂.length →
      a₁ ≠ a₂ →
      merkleFold nodeHash a₁ idx p₁ = merkleFold nodeHash a₂ idx p₂ →
      match extractNodeCollision nodeHash p₁ p₂ a₁ a₂ idx with
      | some w => IsValidCollision leafHash nodeHash w
      | none => False
  | [], [], a₁, a₂, _, _, hNe, hFold => by
    simp only [merkleFold] at hFold
    exact hNe hFold
  | _ :: _, [], _, _, _, hLen, _, _ => by simp at hLen
  | [], _ :: _, _, _, _, hLen, _, _ => by simp at hLen
  | s₁ :: r₁, s₂ :: r₂, a₁, a₂, idx, hLen, hNe, hFold => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    dsimp only [merkleFold] at hFold
    unfold extractNodeCollision
    dsimp only
    by_cases hPar :
        (if idx % 2 = 0 then nodeHash a₁ s₁ else nodeHash s₁ a₁) =
        (if idx % 2 = 0 then nodeHash a₂ s₂ else nodeHash s₂ a₂)
    · rw [ite_eq_left hPar]
      by_cases hEven : idx % 2 = 0
      · rw [ite_eq_left hEven]
        rw [ite_eq_left hEven, ite_eq_left hEven] at hPar
        exact ⟨Or.inl hNe, hPar⟩
      · rw [ite_eq_right hEven]
        rw [ite_eq_right hEven, ite_eq_right hEven] at hPar
        exact ⟨Or.inr hNe, hPar⟩
    · rw [ite_eq_right hPar]
      exact extractNodeCollision_sound leafHash nodeHash r₁ r₂ _ _ (idx / 2) hLen hPar hFold

/-- Manifest-binding soundness via explicit witness extraction: any two valid openings at the same
    `matrixIdx` under one `ModelRecord` PDA root either agree on `(matrixIdx, dimK, dimN, matrixRoot)`
    or yield a concrete `CollisionWitness` certified by `IsValidCollision`. -/
theorem manifest_binding_extractor_sound {D : Type} [DecidableEq D]
    (profile : SecurityProfile)
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o₁ o₂ : ManifestOpening D)
    (h₁ : manifestValid profile leafHash nodeHash numLayers root o₁)
    (h₂ : manifestValid profile leafHash nodeHash numLayers root o₂)
    (hSameIdx : o₁.entry.matrixIdx = o₂.entry.matrixIdx)
    (hDiff : o₁.entry ≠ o₂.entry) :
    match extractManifestCollision leafHash nodeHash o₁ o₂ with
    | some w => IsValidCollision leafHash nodeHash w
    | none => False := by
  unfold extractManifestCollision
  rw [ite_eq_right hDiff]
  by_cases hLeafEq : leafHash o₁.entry = leafHash o₂.entry
  · rw [ite_eq_left hLeafEq]
    exact ⟨hDiff, hLeafEq⟩
  · rw [ite_eq_right hLeafEq]
    have hLen : o₁.path.length = o₂.path.length :=
      manifestDepthValid_unique h₁.2.2.2.1 h₂.2.2.2.1
    have hFold :
        merkleFold nodeHash (leafHash o₁.entry) o₁.entry.matrixIdx o₁.path =
        merkleFold nodeHash (leafHash o₂.entry) o₁.entry.matrixIdx o₂.path := by
      have f1 := h₁.2.2.2.2.2.2
      have f2 := h₂.2.2.2.2.2.2
      rw [← hSameIdx] at f2
      exact f1.trans f2.symm
    exact extractNodeCollision_sound leafHash nodeHash o₁.path o₂.path
      (leafHash o₁.entry) (leafHash o₂.entry) o₁.entry.matrixIdx hLen hLeafEq hFold

/-- Explicit collision-reduction for `Flat` receipt `aux_tag = auxHash matrixIdx`: disputing one
    signed receipt under two distinct manifest indices directly exhibits an `auxHash` collision. -/
def extractAuxTagCollision (idx₁ idx₂ : Nat) : Nat × Nat := (idx₁, idx₂)

theorem flat_receipt_binds_matrix_idx {D : Type}
    (auxHash : Nat → D) (auxTag : D) (idx₁ idx₂ : Nat)
    (h₁ : auxHash idx₁ = auxTag) (h₂ : auxHash idx₂ = auxTag) (hNe : idx₁ ≠ idx₂) :
    let w := extractAuxTagCollision idx₁ idx₂
    w.1 ≠ w.2 ∧ auxHash w.1 = auxHash w.2 :=
  ⟨hNe, h₁.trans h₂.symm⟩

/-- Every valid manifest opening under a profile whose `courtWidths = deployed courtWidths`
    guarantees zero `i64` accumulator overflow in `PTJ1`. -/
theorem manifest_opening_fits_accumulator {D : Type}
    (profile : SecurityProfile)
    (hWidths : profile.courtWidths = courtWidths)
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o : ManifestOpening D)
    (hValid : manifestValid profile leafHash nodeHash numLayers root o)
    (terms : List Nat) (count : terms.length = o.entry.dimK)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound) :
    terms.sum < accumulatorLimit := by
  have hIn : o.entry.dimK ∈ courtWidths := by
    rw [← hWidths]
    exact hValid.2.2.2.2.2.1
  exact deployed_accumulator_never_overflows o.entry.dimK hIn terms count each

/-- Deployed `Everyday80` single-PDA manifest binding soundness & `401`-matrix 27B LLM capacity (`9` siblings = `288 B`). -/
theorem everyday80_manifest_sound {D : Type} [DecidableEq D]
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o₁ o₂ : ManifestOpening D)
    (h₁ : manifestValid everyday80Profile leafHash nodeHash numLayers root o₁)
    (h₂ : manifestValid everyday80Profile leafHash nodeHash numLayers root o₂)
    (hSameIdx : o₁.entry.matrixIdx = o₂.entry.matrixIdx)
    (hDiff : o₁.entry ≠ o₂.entry) :
    (match extractManifestCollision leafHash nodeHash o₁ o₂ with
      | some w => IsValidCollision leafHash nodeHash w
      | none => False) ∧
    (401 ≤ everyday80Profile.maxManifestMatrices ∧ manifestDepthValid 401 9 ∧ 9 * 32 = 288) := by
  refine ⟨manifest_binding_extractor_sound everyday80Profile leafHash nodeHash numLayers root o₁ o₂ h₁ h₂ hSameIdx hDiff, ?_⟩
  unfold everyday80Profile manifestDepthValid
  dsimp only
  omega

/-- Deployed `Standard128` single-PDA manifest binding soundness & `401`-matrix 27B LLM capacity (`9` siblings = `288 B`). -/
theorem standard128_manifest_sound {D : Type} [DecidableEq D]
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o₁ o₂ : ManifestOpening D)
    (h₁ : manifestValid standard128Profile leafHash nodeHash numLayers root o₁)
    (h₂ : manifestValid standard128Profile leafHash nodeHash numLayers root o₂)
    (hSameIdx : o₁.entry.matrixIdx = o₂.entry.matrixIdx)
    (hDiff : o₁.entry ≠ o₂.entry) :
    (match extractManifestCollision leafHash nodeHash o₁ o₂ with
      | some w => IsValidCollision leafHash nodeHash w
      | none => False) ∧
    (401 ≤ standard128Profile.maxManifestMatrices ∧ manifestDepthValid 401 9 ∧ 9 * 32 = 288) := by
  refine ⟨manifest_binding_extractor_sound standard128Profile leafHash nodeHash numLayers root o₁ o₂ h₁ h₂ hSameIdx hDiff, ?_⟩
  unfold standard128Profile manifestDepthValid
  dsimp only
  omega

end Dreggference.Channel
