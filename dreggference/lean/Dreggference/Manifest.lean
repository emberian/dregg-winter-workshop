-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics

/-!
# Single-PDA `ModelManifest` binding, security profiles & court accumulator bound

A model of the manifest check in `crates/dreggference-wire/src/receipt.rs`
(`ManifestEntry`, `expected_manifest_depth`, `manifest_root_from_path`) as
`OPEN_BOND_DISPUTE` applies it to a model with `num_layers > 1`
(`crates/dreggference-program/src/bond_dispute.rs`):

1. Two valid openings at one `matrix_idx` under one `ModelRecord` root either
   name the same `(matrix_idx, dim_k, dim_n, matrix_ptq1_root)` or hand back an
   explicit leaf-hash or node-hash collision (`extractManifestCollision`,
   `manifest_binding_extractor_sound`), for `2..=512` matrices and depth `<= 9`.
2. The opened matrix has a width the `Dispute58` court judges
   (`dispute58_width`: a positive multiple of the `128`-weight tile, at most
   `255` tiles), and for every such width a dot product of signed 40-bit rows
   with trit-times-signed-8-bit weights stays inside `i64`
   (`accumulator_bound`, `manifest_opening_fits_accumulator`).

The `Everyday80` and `Standard128` profile structs and the protocol constants
are explicit arguments of the theorems and instantiated at the end.
-/

namespace Dreggference.Manifest

open Dreggference.Tactics

set_option autoImplicit false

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

/-- `dispute58_width`: the input widths `K` the `Dispute58` court judges. -/
def courtWidth (tile maxWidth k : Nat) : Prop :=
  0 < k ∧ k % tile = 0 ∧ k ≤ maxWidth

instance (tile maxWidth k : Nat) : Decidable (courtWidth tile maxWidth k) := by
  unfold courtWidth; exact inferInstance

/-- Every admitted width inherits the accumulator bound of the widest one. -/
theorem court_width_accumulator_bound {tile maxWidth rowBound weightBound limit K : Nat}
    (admitted : courtWidth tile maxWidth K)
    (widestFits : maxWidth * (rowBound * weightBound) < limit)
    (terms : List Nat) (count : terms.length = K)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound) :
    terms.sum < limit :=
  accumulator_bound terms count each
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ admitted.2.2) widestFits)

/-! ## Security profiles -/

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
  /-- `TILE`: weights per court tile. -/
  courtTile : Nat
  /-- `COL_DISPUTE_MAX_K`. -/
  maxCourtWidth : Nat
  deriving DecidableEq, Repr

/-! ## Single-PDA `ModelManifest` Binding Soundness (Explicit Collision Extractor) -/

/-- One matrix committed in a multi-matrix `ModelManifest` (`ManifestEntry` in `dreggference-wire`). -/
structure ManifestEntry (D : Type) where
  matrixIdx : Nat
  dimK : Nat
  dimN : Nat
  matrixRoot : D
  deriving DecidableEq

/-- A manifest inclusion opening (`ManifestProof`), verified by `OPEN_BOND_DISPUTE` when
    `num_layers > 1`. -/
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

/-- On-chain admissibility & Merkle inclusion predicate for a `ModelManifest` opening:
    `manifest_root_from_path` returning `root`, plus the `dispute58_width` check on `dim_k`. -/
def manifestValid {D : Type} (profile : SecurityProfile)
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o : ManifestOpening D) : Prop :=
  1 < numLayers ∧
  numLayers ≤ profile.maxManifestMatrices ∧
  o.entry.matrixIdx < numLayers ∧
  manifestDepthValid numLayers o.path.length ∧
  o.path.length ≤ profile.maxManifestDepth ∧
  courtWidth profile.courtTile profile.maxCourtWidth o.entry.dimK ∧
  merkleFold nodeHash (leafHash o.entry) o.entry.matrixIdx o.path = root

/-- Exponent of the next power of two. The wire implementation uses
`next_power_of_two().trailing_zeros()` on the admitted range (at most
512 matrices for both deployed profiles). -/
def expectedManifestDepth (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem expected_depth_valid {n : Nat} (multi : 1 < n) :
    manifestDepthValid n (expectedManifestDepth n) := by
  obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff (by omega : n - 1 ≠ 0)).mp rfl
  rw [expectedManifestDepth, ite_eq_right (by omega)]
  exact ⟨multi, by omega, by rw [Nat.add_sub_cancel]; omega⟩

/-- The multi-matrix court path. Return the reconstructed root only
after the index, depth and `dispute58_width` checks. -/
def courtManifestRoot {D : Type} (profile : SecurityProfile)
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (n : Nat) (o : ManifestOpening D) : Option D :=
  let k := o.entry.dimK
  if 1 < n ∧ n ≤ profile.maxManifestMatrices ∧ o.entry.matrixIdx < n ∧
      o.path.length = expectedManifestDepth n ∧ o.path.length ≤ profile.maxManifestDepth ∧
      0 < k ∧ k % profile.courtTile = 0 ∧ k ≤ profile.maxCourtWidth then
    some (merkleFold nodeHash (leafHash o.entry) o.entry.matrixIdx o.path)
  else none

theorem courtManifestRoot_exact {D : Type} {profile : SecurityProfile}
    {leafHash : ManifestEntry D → D} {nodeHash : D → D → D}
    {n : Nat} {root : D} {o : ManifestOpening D} :
    courtManifestRoot profile leafHash nodeHash n o = some root ↔
      manifestValid profile leafHash nodeHash n root o := by
  simp only [courtManifestRoot]
  constructor
  · intro ok
    split at ok
    · next checks =>
      obtain ⟨multi, limit, idx, depth, cap, width⟩ := checks
      exact ⟨multi, limit, idx, depth.symm ▸ expected_depth_valid multi, cap, width, Option.some.inj ok⟩
    · contradiction
  · rintro ⟨multi, limit, idx, depth, cap, width, rootEq⟩
    rw [ite_eq_left ⟨multi, limit, idx, manifestDepthValid_unique depth (expected_depth_valid multi),
      cap, width⟩, rootEq]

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

/-- A valid manifest opening names a width whose accumulator cannot overflow, whenever the
    profile's widest court width fits. -/
theorem manifest_opening_fits_accumulator {D : Type}
    {rowBound weightBound limit : Nat}
    (profile : SecurityProfile)
    (widestFits : profile.maxCourtWidth * (rowBound * weightBound) < limit)
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o : ManifestOpening D)
    (hValid : manifestValid profile leafHash nodeHash numLayers root o)
    (terms : List Nat) (count : terms.length = o.entry.dimK)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound) :
    terms.sum < limit :=
  court_width_accumulator_bound hValid.2.2.2.2.2.1 widestFits terms count each

/-! ## Deployed values -/

/-- `TILE`. -/
def deployedCourtTile : Nat := 128
/-- `COL_DISPUTE_MAX_K = 255 * TILE`. -/
def deployedMaxCourtWidth : Nat := 255 * deployedCourtTile
/-- Widths of the matrices of the shipped models. -/
def modelWidths : List Nat := [5120, 6144, 10240, 17408]
/-- A signed 40-bit row entry. -/
def rowBound : Nat := 2 ^ 39
/-- A trit times a signed 8-bit column scale. -/
def weightBound : Nat := 2 ^ 7
def accumulatorLimit : Nat := 2 ^ 63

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
    courtTile := deployedCourtTile
    maxCourtWidth := deployedMaxCourtWidth }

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
    courtTile := deployedCourtTile
    maxCourtWidth := deployedMaxCourtWidth }

theorem deployed_widest_fits :
    deployedMaxCourtWidth * (rowBound * weightBound) < accumulatorLimit := by
  decide

theorem deployed_model_widths_admitted :
    ∀ K ∈ modelWidths, courtWidth deployedCourtTile deployedMaxCourtWidth K := by
  decide

/-- Every width the deployed court admits keeps the dot product inside `i64`. -/
theorem deployed_accumulator_never_overflows (K : Nat)
    (admitted : courtWidth deployedCourtTile deployedMaxCourtWidth K)
    (terms : List Nat) (count : terms.length = K)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound) :
    terms.sum < accumulatorLimit :=
  court_width_accumulator_bound admitted deployed_widest_fits terms count each

/-- Deployed `Everyday80` manifest: binding soundness, `i64` accumulator safety of the opened
    width, and room for a `401`-matrix model at the full depth of `9` siblings. -/
theorem everyday80_manifest_sound {D : Type} [DecidableEq D]
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o₁ o₂ : ManifestOpening D)
    (h₁ : courtManifestRoot everyday80Profile leafHash nodeHash numLayers o₁ = some root)
    (h₂ : courtManifestRoot everyday80Profile leafHash nodeHash numLayers o₂ = some root)
    (hSameIdx : o₁.entry.matrixIdx = o₂.entry.matrixIdx)
    (hDiff : o₁.entry ≠ o₂.entry) :
    (match extractManifestCollision leafHash nodeHash o₁ o₂ with
      | some w => IsValidCollision leafHash nodeHash w
      | none => False) ∧
    (∀ terms : List Nat, terms.length = o₁.entry.dimK →
      (∀ t ∈ terms, t ≤ rowBound * weightBound) → terms.sum < accumulatorLimit) ∧
    (401 ≤ everyday80Profile.maxManifestMatrices ∧ manifestDepthValid 401 9) := by
  have h₁ := courtManifestRoot_exact.mp h₁
  have h₂ := courtManifestRoot_exact.mp h₂
  refine ⟨manifest_binding_extractor_sound everyday80Profile leafHash nodeHash numLayers root o₁ o₂ h₁ h₂ hSameIdx hDiff, ?_, ?_⟩
  · intro terms count each
    exact manifest_opening_fits_accumulator everyday80Profile deployed_widest_fits
      leafHash nodeHash numLayers root o₁ h₁ terms count each
  · exact ⟨by decide, expected_depth_valid (by decide : 1 < 401)⟩

/-- Deployed `Standard128` manifest: binding soundness, `i64` accumulator safety of the opened
    width, and room for a `401`-matrix model at the full depth of `9` siblings. -/
theorem standard128_manifest_sound {D : Type} [DecidableEq D]
    (leafHash : ManifestEntry D → D) (nodeHash : D → D → D)
    (numLayers : Nat) (root : D) (o₁ o₂ : ManifestOpening D)
    (h₁ : courtManifestRoot standard128Profile leafHash nodeHash numLayers o₁ = some root)
    (h₂ : courtManifestRoot standard128Profile leafHash nodeHash numLayers o₂ = some root)
    (hSameIdx : o₁.entry.matrixIdx = o₂.entry.matrixIdx)
    (hDiff : o₁.entry ≠ o₂.entry) :
    (match extractManifestCollision leafHash nodeHash o₁ o₂ with
      | some w => IsValidCollision leafHash nodeHash w
      | none => False) ∧
    (∀ terms : List Nat, terms.length = o₁.entry.dimK →
      (∀ t ∈ terms, t ≤ rowBound * weightBound) → terms.sum < accumulatorLimit) ∧
    (401 ≤ standard128Profile.maxManifestMatrices ∧ manifestDepthValid 401 9) := by
  have h₁ := courtManifestRoot_exact.mp h₁
  have h₂ := courtManifestRoot_exact.mp h₂
  refine ⟨manifest_binding_extractor_sound standard128Profile leafHash nodeHash numLayers root o₁ o₂ h₁ h₂ hSameIdx hDiff, ?_, ?_⟩
  · intro terms count each
    exact manifest_opening_fits_accumulator standard128Profile deployed_widest_fits
      leafHash nodeHash numLayers root o₁ h₁ terms count each
  · exact ⟨by decide, expected_depth_valid (by decide : 1 < 401)⟩

end Dreggference.Manifest
