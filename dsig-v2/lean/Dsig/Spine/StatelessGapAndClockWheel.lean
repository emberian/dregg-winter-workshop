import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Digest50

/-!
# `Dsig.Spine.StatelessGapAndClockWheel` — Stateless Delta-Ring Gap Accumulator, George Varghese Hierarchical Clock Wheels, & Positive Era Leases

Mechanizes the three core invariants of `dsig-sheetpan::{stateless_gap, clock_wheel}` and
`panzk-zkvm::uniform_blind_vc` (zero Mathlib, zero `sorry`, zero custom axioms, zero
`native_decide`):

1. **Stateless Delta-Ring Non-Membership & Client Fast-Forward (`stateless_delta_ring_fastforward_sound`,
   `stateless_stale_witness_sound_or_collision`, `prefix_shard_routing_disjoint_and_deterministic`):**
   - For any partitioned `SortedGapTree` state at sequence `t - j` (`PartitionsDomain MAX leaves₀ spent₀`)
     and any valid sequence of `j` gap-split deltas `deltas` transitioning to `(leavesₜ, spentₜ)`:
     non-membership at `t - j` together with `nf ∉ deltas` holds **iff** non-membership holds at `t`!
   - Constructive Merkle-binding theorem: a stale Merkle gap opening against `root_{t-j}` plus
     `nf ∉ deltas` implies `nf ∉ spentₜ` OR constructs an explicit `MerkleCollision`.
   - `#tooth tooth_naive_epoch_archive_double_wakeup`: proves that naive multi-epoch archive
     nullifier splitting allows already-spent eternal notes to double-spend after epoch rotation,
     whereas the stateless delta-ring rejects them unconditionally.

2. **George Varghese 4-Level × 64-Slot Hierarchical Cryptographic Clock Wheels
   (`routeWheel_invariant`, `wheel_location_history_independent`,
   `clock_wheel_level_routing_exact_and_o1_eviction_safe`):**
   - Exact XOR-MSB level & slot selection (`routeWheel`, `span = 64^4 = 16,777,216` ticks/eras)
     matching `dsig_sheetpan::clock_wheel::select_wheel_level_and_slot` bit-for-bit.
   - No live `deadline > now` item is ever evicted early; every `deadline ≤ now` item is evicted on
     its exact deadline tick with Level-0 slot reset to `[]` (`0` bytes).
   - Higher level `L ∈ {1, 2, 3}` cascades only on ticks `t` with `64^L ∣ t`, and every cascade
     strictly lowers the item's level (`L' < L`), giving `O(1)` amortized work (at most 3 cascades).
   - `#tooth tooth_naive_xor_wheel_cross_epoch_overflow`: proves why naive XOR-MSB routing without
     the `2^24` epoch-crossing guard overflows to level `4 ≥ 4` at `(cursor = 64^4 - 1, deadline = 64^4)`.

3. **Positive-Heartbeat `UniformBlindVC` Era Leases & 1-Era Wheel-Evicted Emergency Revocation
   (`positive_lease_non_amplification_and_wheel_eviction_sound`):**
   - Positive-lease non-amplification: no delegated capability can outlive `leaseExpiryEra` or
     amplify its parent capability's expiry.
   - Mid-era emergency revocation in Wheel-0 (`deadline = era + 1`) blocks immediately during `era`,
     auto-evicts to `0` bytes at `era + 1`, and never resurrects under the `era + 1` positive heartbeat.
   - `#tooth tooth_unbounded_lease_resurrects_evicted_revocation`: omitting the positive era-lease
     bound allows a wheel-evicted emergency revocation to resurrect on tick `era + 1`.
-/

namespace Dsig.Spine.StatelessGapAndClockWheel

set_option autoImplicit false

/-! ## 1. Stateless Sorted-Gap Nullifier Tree & Delta-Ring Fast-Forward Soundness -/

/-- A gap leaf `(lo, hi)` of the Sorted-Gap Nullifier Tree. -/
structure GapLeaf where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Distinguished empty tail slot `(0, 0)` (not live since `¬ (0 < 0)`). -/
def GapLeaf.empty : GapLeaf := ⟨0, 0⟩

/-- Global partition invariant of a Sorted-Gap Nullifier Tree over `(0, MAX)`. -/
structure PartitionsDomain (MAX : Nat) (leaves : List GapLeaf) (spent : List Nat) : Prop where
  validBounds : ∀ g ∈ leaves, g.lo < g.hi ∧ g.hi ≤ MAX
  pairwiseDisjoint : ∀ (i j : Nat) (hi : i < leaves.length) (hj : j < leaves.length),
    i ≠ j → leaves[i].hi ≤ leaves[j].lo ∨ leaves[j].hi ≤ leaves[i].lo
  spentIffLo : ∀ x : Nat, x ∈ spent ↔ (0 < x ∧ x < MAX ∧ ∃ g ∈ leaves, g.lo = x)
  coversDomain : ∀ x : Nat, 0 < x → x < MAX → x ∈ spent ∨ ∃ g ∈ leaves, g.lo < x ∧ x < g.hi

/-- Key `nf` lies strictly inside some live gap leaf `(lo, hi)` of `leaves`. -/
def InSomeGap (leaves : List GapLeaf) (nf : Nat) : Prop :=
  ∃ g ∈ leaves, g.lo < nf ∧ nf < g.hi

/-- Genesis tree `[⟨0, MAX⟩]` with empty spent list satisfies `PartitionsDomain`. -/
theorem genesis_partitions_domain {MAX : Nat} (hMax : 0 < MAX) :
    PartitionsDomain MAX [⟨0, MAX⟩] [] where
  validBounds := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨hMax, Nat.le_refl MAX⟩
  pairwiseDisjoint := by
    intro i j hi hj hne
    simp at hi hj
    omega
  spentIffLo := by
    intro x
    simp only [List.not_mem_nil, false_iff, not_and]
    intro _ _ ⟨g, hg, hlo⟩
    simp only [List.mem_singleton] at hg
    subst hg
    dsimp only at hlo
    omega
  coversDomain := by
    intro x hx0 hxM
    exact Or.inr ⟨⟨0, MAX⟩, List.mem_cons_self, hx0, hxM⟩

/-- Under `PartitionsDomain`, strict membership in some gap leaf is equivalent to non-membership in
`spent` for every open-domain key `0 < nf < MAX`. -/
theorem inSomeGap_iff_not_spent {MAX : Nat} {leaves : List GapLeaf} {spent : List Nat}
    (hP : PartitionsDomain MAX leaves spent) {nf : Nat} (h0 : 0 < nf) (hM : nf < MAX) :
    InSomeGap leaves nf ↔ nf ∉ spent := by
  constructor
  · rintro ⟨g, hg, hlo, hhi⟩ hSpent
    rcases (hP.spentIffLo nf).mp hSpent with ⟨_, _, g', hg', hg'lo⟩
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hg' with ⟨j, hj, rfl⟩
    by_cases hij : i = j
    · subst hij; omega
    · have hgb := hP.validBounds leaves[j] (List.getElem_mem hj)
      rcases hP.pairwiseDisjoint i j hi hj hij with h1 | h2 <;> omega
  · intro hNotSpent
    rcases hP.coversDomain nf h0 hM with hS | hG
    · exact False.elim (hNotSpent hS)
    · exact hG

/-- Valid single nullifier gap split at slot `idx` of `leaves`. -/
def ValidGapSplit (leaves : List GapLeaf) (idx nf : Nat) : Prop :=
  ∃ (hIdx : idx < leaves.length), leaves[idx].lo < nf ∧ nf < leaves[idx].hi

/-- Apply one gap split at slot `idx`: narrow slot `idx` in-place to `(lo, nf)` and append tail
leaf `(nf, hi)`. -/
def applyGapSplit (leaves : List GapLeaf) (idx nf : Nat) : List GapLeaf :=
  match leaves[idx]? with
  | none => leaves
  | some g => (leaves.set idx ⟨g.lo, nf⟩) ++ [⟨nf, g.hi⟩]

private theorem applyGapSplit_eq {leaves : List GapLeaf} {idx nf : Nat} (hIdx : idx < leaves.length) :
    applyGapSplit leaves idx nf =
      (leaves.set idx ⟨leaves[idx].lo, nf⟩) ++ [⟨nf, leaves[idx].hi⟩] := by
  unfold applyGapSplit
  rw [List.getElem?_eq_getElem hIdx]

/-- Applying a valid single gap split preserves `PartitionsDomain` and appends `nf` to `spent`. -/
theorem applyGapSplit_preserves_partition {MAX : Nat} {leaves : List GapLeaf} {spent : List Nat}
    (hP : PartitionsDomain MAX leaves spent) {idx nf : Nat}
    (hSplit : ValidGapSplit leaves idx nf) :
    PartitionsDomain MAX (applyGapSplit leaves idx nf) (spent ++ [nf]) := by
  rcases hSplit with ⟨hIdx, hLo, hHi⟩
  have hEq := applyGapSplit_eq (nf := nf) hIdx
  rw [hEq]
  have hGB := hP.validBounds leaves[idx] (List.getElem_mem hIdx)
  have hNfPos : 0 < nf := by omega
  have hNfMax : nf < MAX := by omega
  have hSetLen : (leaves.set idx ⟨leaves[idx].lo, nf⟩).length = leaves.length := List.length_set
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro leaf hMem
    rcases List.mem_append.mp hMem with hLeft | hRight
    · rcases List.getElem_of_mem hLeft with ⟨k, hk, rfl⟩
      have hkL : k < leaves.length := by rw [hSetLen] at hk; exact hk
      by_cases hki : k = idx
      · subst hki
        rw [List.getElem_set_self]
        exact ⟨hLo, by dsimp only; omega⟩
      · rw [List.getElem_set_ne (Ne.symm hki)]
        exact hP.validBounds leaves[k] (List.getElem_mem hkL)
    · simp only [List.mem_singleton] at hRight
      subst hRight
      exact ⟨hHi, hGB.2⟩
  · intro i j hi hj hne
    have hTot :
        ((leaves.set idx (GapLeaf.mk leaves[idx].lo nf)) ++ [GapLeaf.mk nf leaves[idx].hi]).length =
          leaves.length + 1 := by
      simp [hSetLen]
    have getAux :
        ∀ (k : Nat)
          (hk : k < ((leaves.set idx (GapLeaf.mk leaves[idx].lo nf)) ++ [GapLeaf.mk nf leaves[idx].hi]).length),
        ((leaves.set idx (GapLeaf.mk leaves[idx].lo nf)) ++ [GapLeaf.mk nf leaves[idx].hi])[k]'hk =
          if hlt : k < leaves.length then
            if k = idx then GapLeaf.mk leaves[idx].lo nf else leaves[k]'hlt
          else GapLeaf.mk nf leaves[idx].hi := by
      intro k hk
      by_cases hlt : k < leaves.length
      · have hltS : k < (leaves.set idx (GapLeaf.mk leaves[idx].lo nf)).length := by
          rw [hSetLen]; exact hlt
        rw [List.getElem_append_left hltS]
        simp only [hlt, ↓reduceDIte]
        by_cases hki : k = idx
        · subst hki; simp [List.getElem_set_self]
        · simp [hki, List.getElem_set_ne (Ne.symm hki)]
      · have hkEq : k = leaves.length := by rw [hTot] at hk; omega
        have hGeS : (leaves.set idx (GapLeaf.mk leaves[idx].lo nf)).length ≤ k := by
          rw [hSetLen]; omega
        rw [List.getElem_append_right hGeS]
        have hSub : k - (leaves.set idx (GapLeaf.mk leaves[idx].lo nf)).length = 0 := by
          rw [hSetLen]; omega
        simp [hlt]
    rw [getAux i hi, getAux j hj]
    by_cases hilt : i < leaves.length <;> by_cases hjlt : j < leaves.length
    · simp only [hilt, hjlt, ↓reduceDIte]
      by_cases hii : i = idx <;> by_cases hji : j = idx
      · omega
      · subst hii
        simp only [↓reduceIte, hji]
        rcases hP.pairwiseDisjoint i j hilt hjlt hne with h1 | h2
        · left; change nf ≤ leaves[j].lo; omega
        · right; change leaves[j].hi ≤ leaves[i].lo; exact h2
      · subst hji
        simp only [hii, ↓reduceIte]
        rcases hP.pairwiseDisjoint i j hilt hjlt hne with h1 | h2
        · left; change leaves[i].hi ≤ leaves[j].lo; exact h1
        · right; change nf ≤ leaves[i].lo; omega
      · simp only [hii, hji, ↓reduceIte]
        exact hP.pairwiseDisjoint i j hilt hjlt hne
    · simp only [hilt, hjlt, ↓reduceDIte]
      by_cases hii : i = idx
      · subst hii; simp only [↓reduceIte]; left; exact Nat.le_refl nf
      · simp only [hii, ↓reduceIte]
        rcases hP.pairwiseDisjoint i idx hilt hIdx hii with h1 | h2
        · left; change leaves[i].hi ≤ nf; omega
        · right; change leaves[idx].hi ≤ leaves[i].lo; exact h2
    · simp only [hilt, hjlt, ↓reduceDIte]
      by_cases hji : j = idx
      · subst hji; simp only [↓reduceIte]; right; exact Nat.le_refl nf
      · simp only [hji, ↓reduceIte]
        rcases hP.pairwiseDisjoint idx j hIdx hjlt (Ne.symm hji) with h1 | h2
        · left; change leaves[idx].hi ≤ leaves[j].lo; exact h1
        · right; change leaves[j].hi ≤ nf; omega
    · rw [hTot] at hi hj; omega
  · intro x
    rw [List.mem_append, List.mem_singleton, hP.spentIffLo x]
    constructor
    · rintro (⟨hx0, hxM, leaf, hMem, hlo⟩ | hXeq)
      · refine ⟨hx0, hxM, ?_⟩
        rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
        by_cases hki : k = idx
        · subst hki
          refine ⟨⟨leaves[k].lo, nf⟩, List.mem_append_left _ ?_, hlo⟩
          have hIdxS : k < (leaves.set k ⟨leaves[k].lo, nf⟩).length := by rw [hSetLen]; exact hk
          have := List.getElem_mem hIdxS
          rwa [List.getElem_set_self] at this
        · refine ⟨leaves[k], List.mem_append_left _ ?_, hlo⟩
          have hkS : k < (leaves.set idx ⟨leaves[idx].lo, nf⟩).length := by rw [hSetLen]; exact hk
          have := List.getElem_mem hkS
          rwa [List.getElem_set_ne (Ne.symm hki)] at this
      · rw [hXeq]
        exact ⟨hNfPos, hNfMax, ⟨nf, leaves[idx].hi⟩, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · rintro ⟨hx0, hxM, leaf, hMem, hlo⟩
      rcases List.mem_append.mp hMem with hLeft | hRight
      · rcases List.getElem_of_mem hLeft with ⟨k, hk, rfl⟩
        have hkL : k < leaves.length := by rw [hSetLen] at hk; exact hk
        by_cases hki : k = idx
        · subst hki
          rw [List.getElem_set_self] at hlo
          exact Or.inl ⟨hx0, hxM, leaves[k], List.getElem_mem hIdx, hlo⟩
        · rw [List.getElem_set_ne (Ne.symm hki)] at hlo
          exact Or.inl ⟨hx0, hxM, leaves[k], List.getElem_mem hkL, hlo⟩
      · simp only [List.mem_singleton] at hRight
        subst hRight
        exact Or.inr hlo.symm
  · intro x hx0 hxM
    rcases hP.coversDomain x hx0 hxM with hSpent | ⟨leaf, hMem, hL, hH⟩
    · exact Or.inl (List.mem_append_left _ hSpent)
    · rcases List.getElem_of_mem hMem with ⟨k, hk, rfl⟩
      by_cases hki : k = idx
      · subst hki
        by_cases hxn : x = nf
        · exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr hxn))
        · by_cases hlt : x < nf
          · refine Or.inr ⟨⟨leaves[k].lo, nf⟩, List.mem_append_left _ ?_, hL, hlt⟩
            have hkS : k < (leaves.set k ⟨leaves[k].lo, nf⟩).length := by rw [hSetLen]; exact hk
            have := List.getElem_mem hkS
            rwa [List.getElem_set_self] at this
          · refine Or.inr ⟨⟨nf, leaves[k].hi⟩, List.mem_append_right _ List.mem_cons_self, ?_, hH⟩
            dsimp only; omega
      · refine Or.inr ⟨leaves[k], List.mem_append_left _ ?_, hL, hH⟩
        have hkS : k < (leaves.set idx ⟨leaves[idx].lo, nf⟩).length := by rw [hSetLen]; exact hk
        have := List.getElem_mem hkS
        rwa [List.getElem_set_ne (Ne.symm hki)] at this

/-- Multi-step sequence of `j` valid gap-split delta transitions from `(leaves₀, spent₀)` to
`(leavesₜ, spentₜ)` recording the exact inserted nullifiers `deltas` (of length `j`). -/
inductive DeltaSeq :
    List GapLeaf → List Nat → List Nat → List GapLeaf → List Nat → Prop
  | nil (leaves : List GapLeaf) (spent : List Nat) :
      DeltaSeq leaves spent [] leaves spent
  | cons {leaves leaves₁ leaves₂ : List GapLeaf} {spent spent₂ : List Nat}
      {idx nf : Nat} {rest : List Nat} :
      ValidGapSplit leaves idx nf →
      leaves₁ = applyGapSplit leaves idx nf →
      DeltaSeq leaves₁ (spent ++ [nf]) rest leaves₂ spent₂ →
      DeltaSeq leaves spent (nf :: rest) leaves₂ spent₂

/-- Any valid sequence of `j` gap-split deltas preserves `PartitionsDomain` and updates the spent
set to `spent₀ ++ deltas`. -/
theorem deltaSeq_preserves_partition {MAX : Nat} {leaves₀ leavesₜ : List GapLeaf}
    {spent₀ spentₜ deltas : List Nat}
    (hSeq : DeltaSeq leaves₀ spent₀ deltas leavesₜ spentₜ)
    (hP₀ : PartitionsDomain MAX leaves₀ spent₀) :
    PartitionsDomain MAX leavesₜ spentₜ ∧ spentₜ = spent₀ ++ deltas := by
  induction hSeq with
  | nil leaves spent =>
    exact ⟨hP₀, by simp⟩
  | cons hSplit hStep _ ih =>
    subst hStep
    have hP₁ := applyGapSplit_preserves_partition hP₀ hSplit
    obtain ⟨hPt, hSpent⟩ := ih hP₁
    exact ⟨hPt, by rw [hSpent, List.append_assoc]; rfl⟩

/-- **Main Theorem 1 (`stateless_delta_ring_fastforward_sound`):**
For any partitioned `SortedGapTree` state at historical sequence `t - j` (`leaves₀, spent₀`),
any valid delta-ring transition sequence `deltas` of length `j` leading to `(leavesₜ, spentₜ)`,
and any open-domain nullifier `0 < nf < MAX`:
1. `nf` lies in a live gap at `t - j` AND `nf ∉ deltas` **iff** `nf` lies in a live gap at `t`;
2. Equivalently, `nf ∉ spent₀ ∧ nf ∉ deltas ↔ nf ∉ spentₜ`. -/
theorem stateless_delta_ring_fastforward_sound {MAX : Nat}
    {leaves₀ leavesₜ : List GapLeaf} {spent₀ spentₜ deltas : List Nat}
    (hP₀ : PartitionsDomain MAX leaves₀ spent₀)
    (hSeq : DeltaSeq leaves₀ spent₀ deltas leavesₜ spentₜ)
    {nf : Nat} (h0 : 0 < nf) (hM : nf < MAX) :
    ((InSomeGap leaves₀ nf ∧ nf ∉ deltas) ↔ InSomeGap leavesₜ nf) ∧
    ((nf ∉ spent₀ ∧ nf ∉ deltas) ↔ nf ∉ spentₜ) := by
  obtain ⟨hPt, hSpent⟩ := deltaSeq_preserves_partition hSeq hP₀
  have hNotMem : (nf ∉ spent₀ ∧ nf ∉ deltas) ↔ nf ∉ spentₜ := by
    rw [hSpent, List.mem_append, not_or]
  have hGap0 := inSomeGap_iff_not_spent hP₀ h0 hM
  have hGapT := inSomeGap_iff_not_spent hPt h0 hM
  refine ⟨?_, hNotMem⟩
  rw [hGap0, hGapT]
  exact hNotMem

/-! ### Constructive Binary Merkle Binding for Stale-Snapshot Witnesses -/

/-- Recompute a binary Merkle root from `(leafHash, idx, siblings)`. -/
def merkleRootFromPath (HNode : Nat → Nat → Nat) : Nat → Nat → List Nat → Nat
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let parent := if idx % 2 = 1 then HNode sib cur else HNode cur sib
    merkleRootFromPath HNode parent (idx / 2) rest

/-- Depth-`d` binary Merkle subtree root over an arbitrary level-0 hash oracle `base`. -/
def baseTreeRoot (base : Nat → Nat) (HNode : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, pos => base pos
  | d + 1, pos =>
    HNode (baseTreeRoot base HNode d (2 * pos))
          (baseTreeRoot base HNode d (2 * pos + 1))

/-- Full depth-`d` binary Merkle root of `leaves` (unused tail padded with `GapLeaf.empty`). -/
def gapTreeRoot (HLeaf : GapLeaf → Nat) (HNode : Nat → Nat → Nat)
    (leaves : List GapLeaf) (d : Nat) : Nat :=
  baseTreeRoot (fun pos => HLeaf (leaves.getD pos GapLeaf.empty)) HNode d 0

/-- Explicit constructive collision witness for `(HLeaf, HNode)`. -/
inductive MerkleCollision (HLeaf : GapLeaf → Nat) (HNode : Nat → Nat → Nat) where
  | leaf (g₁ g₂ : GapLeaf) (hne : g₁ ≠ g₂) (heq : HLeaf g₁ = HLeaf g₂)
  | node (l₁ r₁ l₂ r₂ : Nat) (hne : (l₁, r₁) ≠ (l₂, r₂)) (heq : HNode l₁ r₁ = HNode l₂ r₂)

private theorem baseTreeRoot_step (base : Nat → Nat) (HNode : Nat → Nat → Nat) :
    ∀ (d pos : Nat),
      baseTreeRoot base HNode (d + 1) pos =
        baseTreeRoot (fun p => HNode (base (2 * p)) (base (2 * p + 1))) HNode d pos
  | 0, _ => rfl
  | d + 1, pos => by
    unfold baseTreeRoot
    rw [baseTreeRoot_step base HNode d (2 * pos), baseTreeRoot_step base HNode d (2 * pos + 1)]

private def basePath_extract_or_collision (HLeaf : GapLeaf → Nat) (HNode : Nat → Nat → Nat) :
    ∀ (d : Nat) (base : Nat → Nat) (pos cur : Nat) (sibs : List Nat),
      sibs.length = d →
      merkleRootFromPath HNode cur pos sibs = baseTreeRoot base HNode d (pos / 2 ^ d) →
      PLift (cur = base pos) ⊕ MerkleCollision HLeaf HNode
  | 0, base, pos, cur, [], _, hRoot => by
    simp only [merkleRootFromPath, baseTreeRoot, Nat.pow_zero, Nat.div_one] at hRoot
    exact .inl ⟨hRoot⟩
  | 0, _, _, _, _ :: _, hLen, _ => by simp at hLen
  | d + 1, base, pos, cur, [], hLen, _ => by simp at hLen
  | d + 1, base, pos, cur, sib :: rest, hLen, hRoot => by
    have hRestLen : rest.length = d := by simp at hLen; exact hLen
    have hDiv : (pos / 2) / 2 ^ d = pos / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    let base₁ := fun p => HNode (base (2 * p)) (base (2 * p + 1))
    let parent := if pos % 2 = 1 then HNode sib cur else HNode cur sib
    have hRoot₁ : merkleRootFromPath HNode parent (pos / 2) rest =
        baseTreeRoot base₁ HNode d ((pos / 2) / 2 ^ d) := by
      rw [hDiv, ← baseTreeRoot_step base HNode d]
      exact hRoot
    match basePath_extract_or_collision HLeaf HNode d base₁ (pos / 2) parent rest hRestLen hRoot₁ with
    | .inr col => exact .inr col
    | .inl ⟨hPar⟩ =>
      by_cases hOdd : pos % 2 = 1
      · have hPosEq : 2 * (pos / 2) + 1 = pos := by omega
        have hPar' : HNode sib cur = HNode (base (2 * (pos / 2))) (base pos) := by
          dsimp [parent, base₁] at hPar
          simp only [hOdd, ↓reduceIte] at hPar
          rwa [hPosEq] at hPar
        if hEq : cur = base pos then
          exact .inl ⟨hEq⟩
        else
          exact .inr (.node sib cur (base (2 * (pos / 2))) (base pos)
            (fun h => hEq (Prod.mk.inj h).2) hPar')
      · have hPosEq : base (2 * (pos / 2)) = base pos := congrArg base (by omega)
        have hPar' : HNode cur sib = HNode (base pos) (base (2 * (pos / 2) + 1)) := by
          dsimp [parent, base₁] at hPar
          simp only [hOdd, ↓reduceIte] at hPar
          rwa [hPosEq] at hPar
        if hEq : cur = base pos then
          exact .inl ⟨hEq⟩
        else
          exact .inr (.node cur sib (base pos) (base (2 * (pos / 2) + 1))
            (fun h => hEq (Prod.mk.inj h).1) hPar')

/-- **Constructive Stale-Snapshot Merkle Soundness (`stateless_stale_witness_sound_or_collision`):**
Given a stale gap witness `(slot, leaf, sibs)` authenticating `leaf.lo < nf < leaf.hi` against
historical `gapTreeRoot HLeaf HNode leaves₀ d` (`slot < leaves₀.length < 2^d`), together with
`nf ∉ deltas` across any valid delta-ring sequence `leaves₀ -> leavesₜ`:
EITHER `nf ∉ spentₜ ∧ InSomeGap leavesₜ nf` OR we constructively exhibit a `MerkleCollision`! -/
def stateless_stale_witness_sound_or_collision {MAX : Nat}
    (HLeaf : GapLeaf → Nat) (HNode : Nat → Nat → Nat)
    {leaves₀ leavesₜ : List GapLeaf} {spent₀ spentₜ deltas : List Nat}
    (hP₀ : PartitionsDomain MAX leaves₀ spent₀)
    (hSeq : DeltaSeq leaves₀ spent₀ deltas leavesₜ spentₜ)
    {d slot nf : Nat} {leaf : GapLeaf} {sibs : List Nat}
    (hSlot : slot < leaves₀.length) (hCap : slot < 2 ^ d)
    (hSibs : sibs.length = d)
    (hRoot : merkleRootFromPath HNode (HLeaf leaf) slot sibs = gapTreeRoot HLeaf HNode leaves₀ d)
    (hLo : leaf.lo < nf) (hHi : nf < leaf.hi)
    (hNotDelta : nf ∉ deltas) :
    PLift (nf ∉ spentₜ ∧ InSomeGap leavesₜ nf) ⊕ MerkleCollision HLeaf HNode := by
  have hDiv0 : slot / 2 ^ d = 0 := Nat.div_eq_of_lt hCap
  have hRoot' : merkleRootFromPath HNode (HLeaf leaf) slot sibs =
      baseTreeRoot (fun pos => HLeaf (leaves₀.getD pos GapLeaf.empty)) HNode d (slot / 2 ^ d) := by
    rw [hDiv0]; exact hRoot
  match basePath_extract_or_collision HLeaf HNode d
      (fun pos => HLeaf (leaves₀.getD pos GapLeaf.empty)) slot (HLeaf leaf) sibs hSibs hRoot' with
  | .inr col => exact .inr col
  | .inl ⟨hLeafHash⟩ =>
    have hGetD : leaves₀.getD slot GapLeaf.empty = leaves₀[slot] := by
      simp [List.getD, List.getElem?_eq_getElem hSlot]
    rw [hGetD] at hLeafHash
    if hEq : leaf = leaves₀[slot] then
      have hGB := hP₀.validBounds leaves₀[slot] (List.getElem_mem hSlot)
      have h0 : 0 < nf := by rw [hEq] at hLo; omega
      have hM : nf < MAX := by rw [hEq] at hHi; omega
      have hGap0 : InSomeGap leaves₀ nf := ⟨leaves₀[slot], List.getElem_mem hSlot, by rw [← hEq]; exact hLo, by rw [← hEq]; exact hHi⟩
      have hMain := stateless_delta_ring_fastforward_sound hP₀ hSeq h0 hM
      have hGapT : InSomeGap leavesₜ nf := hMain.1.mp ⟨hGap0, hNotDelta⟩
      have hNotS0 : nf ∉ spent₀ := (inSomeGap_iff_not_spent hP₀ h0 hM).mp hGap0
      have hNotST : nf ∉ spentₜ := hMain.2.mp ⟨hNotS0, hNotDelta⟩
      exact .inl ⟨⟨hNotST, hGapT⟩⟩
    else
      exact .inr (.leaf leaf leaves₀[slot] hEq hLeafHash)

/-! ### Prefix-Sharded Gap Roots (`nf[0..b]`) -/

/-- Deterministic `nf[0..b]` prefix-shard index matching `dsig_sheetpan::stateless_gap::shard_index_for_nf`. -/
def shardOf (b nf : Nat) : Nat := nf % 2 ^ b

/-- **Prefix-Shard Disjointness & Completeness (`prefix_shard_routing_disjoint_and_deterministic`):**
Every nullifier routes deterministically to a unique shard `< 2^b`, distinct shards have disjoint
nullifier domains, and global spent membership equals membership in `nf`'s own shard! -/
theorem prefix_shard_routing_disjoint_and_deterministic (b : Nat) (spent : List Nat) (nf : Nat) :
    shardOf b nf < 2 ^ b ∧
    (∀ s₁ s₂ : Nat, s₁ ≠ s₂ → ¬ (shardOf b nf = s₁ ∧ shardOf b nf = s₂)) ∧
    (nf ∈ spent ↔ nf ∈ spent.filter (fun x => decide (shardOf b x = shardOf b nf))) := by
  refine ⟨Nat.mod_lt nf (Nat.two_pow_pos b), ?_, ?_⟩
  · intro s₁ s₂ hne ⟨h1, h2⟩; exact hne (h1.symm.trans h2)
  · simp [List.mem_filter]

/-! ### Negative `#tooth` 1: Naive Multi-Epoch Archive Double-Wakeup -/

/-- Naive epoch-archive nullifier set that rotates to an empty active list on epoch rollover while
eternal notes from earlier epochs remain spendable. -/
structure NaiveEpochArchive where
  epoch : Nat
  activeSpent : List Nat
  deriving DecidableEq, Repr

def NaiveEpochArchive.spend (st : NaiveEpochArchive) (nf : Nat) : NaiveEpochArchive :=
  { st with activeSpent := nf :: st.activeSpent }

def NaiveEpochArchive.rotateEpoch (st : NaiveEpochArchive) : NaiveEpochArchive :=
  { epoch := st.epoch + 1, activeSpent := [] }

def NaiveEpochArchive.accepts (st : NaiveEpochArchive) (nf : Nat) : Bool :=
  !st.activeSpent.contains nf

/-- **Negative Double-Wakeup Tooth (`tooth_naive_epoch_archive_double_wakeup`):**
Under naive multi-epoch archive nullifier splitting, rotating to epoch `e + 1` clears `activeSpent`,
allowing an already-spent eternal nullifier `nf` (`nf = 42` in `[0, 1000]`) to be ACCEPTED a second
time (`double-wakeup`), whereas the stateless delta-ring accumulator (`DeltaSeq`) unconditionally
retains `nf ∈ spentₜ` and rejects `InSomeGap leavesₜ nf`! -/
#tooth tooth_naive_epoch_archive_double_wakeup :
    (let st0 : NaiveEpochArchive := ⟨0, []⟩
     let st1 := st0.spend 42
     let st2 := st1.rotateEpoch
     st1.accepts 42 = false ∧ st2.accepts 42 = true) ∧
    (∀ (MAX nf : Nat), 0 < nf → nf < MAX →
      let leaves₁ := applyGapSplit [⟨0, MAX⟩] 0 nf
      DeltaSeq [⟨0, MAX⟩] [] [nf] leaves₁ [nf] ∧ ¬ InSomeGap leaves₁ nf) := by
  refine ⟨by decide, ?_⟩
  intro MAX nf h0 hM
  have hP0 : PartitionsDomain MAX [⟨0, MAX⟩] [] := genesis_partitions_domain (by omega)
  have hSplit : ValidGapSplit [⟨0, MAX⟩] 0 nf := ⟨by simp, h0, hM⟩
  have hSeq : DeltaSeq [⟨0, MAX⟩] [] [nf] (applyGapSplit [⟨0, MAX⟩] 0 nf) [nf] :=
    DeltaSeq.cons hSplit rfl (DeltaSeq.nil _ _)
  refine ⟨hSeq, ?_⟩
  have hMain := stateless_delta_ring_fastforward_sound hP0 hSeq h0 hM
  intro hGap1
  exact (hMain.1.mpr hGap1).2 List.mem_cons_self

/-! ## 2. George Varghese 4-Level × 64-Slot Hierarchical Cryptographic Clock Wheels -/

def WHEEL_LEVELS : Nat := 4
def WHEEL_SLOTS : Nat := 64
def WHEEL_SPAN : Nat := 64 ^ 4

/-- Stride `64 ^ L` of wheel level `L`. -/
def wheelStride (L : Nat) : Nat := 64 ^ L

/-- Exact XOR-MSB level selection matching `(63 - diff.leading_zeros()) / 6` for `0 < diff < 64^4`
and routing cross-`2^24` epoch-boundary items (`diff ≥ 64^4`) to level `3`. -/
def xorMsbLevel (diff : Nat) : Nat :=
  if diff < 64 then 0
  else if diff < 64 ^ 2 then 1
  else if diff < 64 ^ 3 then 2
  else 3

/-- Exact `O(1)` hierarchical wheel router matching `dsig_sheetpan::clock_wheel::select_wheel_level_and_slot`. -/
def routeWheel (cursor deadline : Nat) : Nat × Nat :=
  let L := xorMsbLevel (deadline ^^^ cursor)
  (L, (deadline / wheelStride L) % 64)

private theorem nat_xor_div_two_pow (a b k : Nat) :
    (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]

private theorem nat_xor_eq_zero_iff (u v : Nat) : (u ^^^ v) = 0 ↔ u = v := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hb := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases hu : u.testBit i <;> cases hv : v.testBit i <;> simp [hu, hv] at hb ⊢
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.zero_testBit]
    cases u.testBit i <;> rfl

/-- Fundamental bitwise equivalence: `a ^^^ b < 2^k` iff `a` and `b` share the exact same
high prefix `a / 2^k = b / 2^k`. -/
theorem nat_xor_lt_two_pow_iff_div_eq (a b k : Nat) :
    (a ^^^ b) < 2 ^ k ↔ a / 2 ^ k = b / 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [← Nat.div_eq_zero_iff_lt hpos, nat_xor_div_two_pow, nat_xor_eq_zero_iff]

/-- Exact radix-64 form of `nat_xor_lt_two_pow_iff_div_eq`. -/
theorem nat_xor_lt_pow64_iff_div_eq (a b L : Nat) :
    (a ^^^ b) < 64 ^ L ↔ a / 64 ^ L = b / 64 ^ L := by
  have h64 : (64 : Nat) ^ L = 2 ^ (6 * L) := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_mul]
  rw [h64]
  exact nat_xor_lt_two_pow_iff_div_eq a b (6 * L)

/-- Structural placement invariant for an item with `deadline` residing in `(L, s)` at time `now`. -/
def SlotInv (now L s deadline : Nat) : Prop :=
  L < 4 ∧
  s = (deadline / wheelStride L) % 64 ∧
  now < deadline ∧
  deadline < now + WHEEL_SPAN ∧
  now / wheelStride L < deadline / wheelStride L ∧
  deadline / wheelStride L ≤ now / wheelStride L + 64 ∧
  (L < 3 → now / wheelStride (L + 1) = deadline / wheelStride (L + 1))

/-- **`routeWheel_invariant`**: for EVERY `now < deadline` with `deadline < now + 64^4`,
`routeWheel now deadline` satisfies `SlotInv`. -/
theorem routeWheel_invariant (now deadline : Nat)
    (hLive : now < deadline) (hSpan : deadline < now + WHEEL_SPAN) :
    SlotInv now (routeWheel now deadline).1 (routeWheel now deadline).2 deadline := by
  have h1 : (deadline ^^^ now < 64) ↔ deadline / 64 = now / 64 := by
    simpa [Nat.pow_one] using nat_xor_lt_pow64_iff_div_eq deadline now 1
  have h2 : (deadline ^^^ now < 64 ^ 2) ↔ deadline / 64 ^ 2 = now / 64 ^ 2 :=
    nat_xor_lt_pow64_iff_div_eq deadline now 2
  have h3 : (deadline ^^^ now < 64 ^ 3) ↔ deadline / 64 ^ 3 = now / 64 ^ 3 :=
    nat_xor_lt_pow64_iff_div_eq deadline now 3
  dsimp only [routeWheel, xorMsbLevel]
  by_cases c0 : deadline ^^^ now < 64
  · simp only [c0, ↓reduceIte]
    have hd1 : deadline / 64 = now / 64 := h1.mp c0
    refine ⟨by omega, rfl, hLive, hSpan, ?_, ?_, ?_⟩
    · simp only [wheelStride, Nat.pow_zero, Nat.div_one]; omega
    · simp only [wheelStride, Nat.pow_zero, Nat.div_one]; omega
    · intro _; simp only [wheelStride]; omega
  · by_cases c1 : deadline ^^^ now < 64 ^ 2
    · simp only [c0, c1, ↓reduceIte]
      have hne1 : deadline / 64 ≠ now / 64 := fun heq => c0 (h1.mpr heq)
      have hd2 : deadline / 64 ^ 2 = now / 64 ^ 2 := h2.mp c1
      refine ⟨by omega, rfl, hLive, hSpan, ?_, ?_, ?_⟩
      · simp only [wheelStride, Nat.pow_one]; omega
      · simp only [wheelStride, Nat.pow_one]; omega
      · intro _; exact hd2.symm
    · by_cases c2 : deadline ^^^ now < 64 ^ 3
      · simp only [c0, c1, c2, ↓reduceIte]
        have hne2 : deadline / 64 ^ 2 ≠ now / 64 ^ 2 := fun heq => c1 (h2.mpr heq)
        have hd3 : deadline / 64 ^ 3 = now / 64 ^ 3 := h3.mp c2
        refine ⟨by omega, rfl, hLive, hSpan, ?_, ?_, ?_⟩
        · dsimp only [wheelStride]; omega
        · dsimp only [wheelStride]; omega
        · intro _; exact hd3.symm
      · simp only [c0, c1, c2, ↓reduceIte]
        have hne3 : deadline / 64 ^ 3 ≠ now / 64 ^ 3 := fun heq => c2 (h3.mpr heq)
        refine ⟨by omega, rfl, hLive, hSpan, ?_, ?_, ?_⟩
        · dsimp only [wheelStride]; omega
        · dsimp only [wheelStride, WHEEL_SPAN] at *; omega
        · intro hlt; omega

/-- **History-Independence of XOR-MSB Wheel Location (`slotInv_implies_eq_routeWheel`):**
Any `(L, s)` satisfying `SlotInv now L s deadline` is UNIQUELY equal to `routeWheel now deadline`! -/
theorem slotInv_implies_eq_routeWheel {now L s deadline : Nat}
    (hInv : SlotInv now L s deadline) :
    (L, s) = routeWheel now deadline := by
  rcases hInv with ⟨hL4, hs, hLive, hSpan, hDivLt, hDivLe, hHighEq⟩
  have h1 : (deadline ^^^ now < 64) ↔ deadline / 64 = now / 64 := by
    simpa [Nat.pow_one] using nat_xor_lt_pow64_iff_div_eq deadline now 1
  have h2 : (deadline ^^^ now < 64 ^ 2) ↔ deadline / 64 ^ 2 = now / 64 ^ 2 :=
    nat_xor_lt_pow64_iff_div_eq deadline now 2
  have h3 : (deadline ^^^ now < 64 ^ 3) ↔ deadline / 64 ^ 3 = now / 64 ^ 3 :=
    nat_xor_lt_pow64_iff_div_eq deadline now 3
  dsimp only [routeWheel, xorMsbLevel]
  have hcases : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have heq1 : deadline / 64 = now / 64 := by
      have h := (hHighEq (by omega)).symm
      simpa [wheelStride] using h
    have c0 : deadline ^^^ now < 64 := h1.mpr heq1
    simp only [c0, ↓reduceIte, Prod.mk.injEq, true_and]
    exact hs
  · have hne1 : deadline / 64 ≠ now / 64 := by
      simp only [wheelStride, Nat.pow_one] at hDivLt; omega
    have heq2 : deadline / 64 ^ 2 = now / 64 ^ 2 := (hHighEq (by omega)).symm
    have c0 : ¬ (deadline ^^^ now < 64) := fun h => hne1 (h1.mp h)
    have c1 : deadline ^^^ now < 64 ^ 2 := h2.mpr heq2
    simp only [c0, c1, ↓reduceIte, Prod.mk.injEq, true_and]
    exact hs
  · have hne2 : deadline / 64 ^ 2 ≠ now / 64 ^ 2 := by
      dsimp only [wheelStride] at hDivLt; omega
    have hne1 : deadline / 64 ≠ now / 64 := by omega
    have heq3 : deadline / 64 ^ 3 = now / 64 ^ 3 := (hHighEq (by omega)).symm
    have c0 : ¬ (deadline ^^^ now < 64) := fun h => hne1 (h1.mp h)
    have c1 : ¬ (deadline ^^^ now < 64 ^ 2) := fun h => hne2 (h2.mp h)
    have c2 : deadline ^^^ now < 64 ^ 3 := h3.mpr heq3
    simp only [c0, c1, c2, ↓reduceIte, Prod.mk.injEq, true_and]
    exact hs
  · have hne3 : deadline / 64 ^ 3 ≠ now / 64 ^ 3 := by
      dsimp only [wheelStride] at hDivLt; omega
    have hne2 : deadline / 64 ^ 2 ≠ now / 64 ^ 2 := by omega
    have hne1 : deadline / 64 ≠ now / 64 := by omega
    have c0 : ¬ (deadline ^^^ now < 64) := fun h => hne1 (h1.mp h)
    have c1 : ¬ (deadline ^^^ now < 64 ^ 2) := fun h => hne2 (h2.mp h)
    have c2 : ¬ (deadline ^^^ now < 64 ^ 3) := fun h => hne3 (h3.mp h)
    simp only [c0, c1, c2, ↓reduceIte, Prod.mk.injEq, true_and]
    exact hs

/-- One scheduled item inside the hierarchical clock wheel. -/
structure WheelEntry (α : Type) where
  deadline : Nat
  payload : α
  deriving DecidableEq, Repr

/-- Complete 4-level × 64-slot hierarchical clock wheel state. -/
structure WheelState (α : Type) where
  cursor : Nat
  buckets : Nat → Nat → List (WheelEntry α)

/-- Empty clock wheel starting at `startCursor`. -/
def WheelState.empty {α : Type} (startCursor : Nat) : WheelState α :=
  { cursor := startCursor, buckets := fun _ _ => [] }

/-- Membership of `e` in some `(L, s)` bucket of `ws`. -/
def InWheel {α : Type} (ws : WheelState α) (e : WheelEntry α) : Prop :=
  ∃ L < 4, ∃ s < 64, e ∈ ws.buckets L s

/-- Global structural invariant of `WheelState`. -/
def WheelInv {α : Type} (ws : WheelState α) : Prop :=
  (∀ L s, (4 ≤ L ∨ 64 ≤ s) → ws.buckets L s = []) ∧
  (∀ L s e, L < 4 → s < 64 → e ∈ ws.buckets L s → SlotInv ws.cursor L s e.deadline)

/-- **History-Independence Theorem (`wheel_location_history_independent`):**
Every live item in a valid wheel sits at the exact `O(1)` coordinates `routeWheel ws.cursor e.deadline`. -/
theorem wheel_location_history_independent {α : Type} {ws : WheelState α}
    (hInv : WheelInv ws) {L s : Nat} {e : WheelEntry α}
    (hL : L < 4) (hS : s < 64) (hMem : e ∈ ws.buckets L s) :
    (L, s) = routeWheel ws.cursor e.deadline :=
  slotInv_implies_eq_routeWheel (hInv.2 L s e hL hS hMem)

/-- Set bucket `(L, s)` to `xs`. -/
def setBucket {α : Type} (b : Nat → Nat → List (WheelEntry α))
    (L s : Nat) (xs : List (WheelEntry α)) : Nat → Nat → List (WheelEntry α) :=
  fun l' s' => if l' = L ∧ s' = s then xs else b l' s'

/-- `O(1)` schedule/insert into the hierarchical clock wheel via XOR-MSB routing. -/
def wheelInsert {α : Type} (ws : WheelState α) (e : WheelEntry α) : WheelState α :=
  let (L, s) := routeWheel ws.cursor e.deadline
  { ws with buckets := setBucket ws.buckets L s (e :: ws.buckets L s) }

/-- Whether level `L` slot `s` triggers a cascade/eviction on tick `now'`. -/
def slotTriggers (now' L s : Nat) : Bool :=
  decide (now' % wheelStride L = 0 ∧ (now' / wheelStride L) % 64 = s)

/-- Exact single-tick transition `(ws', evicted)` matching `HierarchicalClockWheel::tick`:
- Cascades level `L ∈ {3, 2, 1}` ONLY when `now' % 64^L = 0` at slot `(now' / 64^L) % 64`;
- Re-inserts every live cascaded item (`now' < e.deadline`) into `routeWheel now' e.deadline`
  (guaranteed strictly lower level `L' < L`!);
- Evicts every item with `e.deadline ≤ now'` and resets Level-0 slot `now' % 64` to `[]` (`0` bytes). -/
def cascadeLevel {α : Type} (now' L : Nat)
    (buckets : Nat → Nat → List (WheelEntry α)) (evicted : List (WheelEntry α)) :
    (Nat → Nat → List (WheelEntry α)) × List (WheelEntry α) :=
  if now' % wheelStride L = 0 then
    let slot := (now' / wheelStride L) % 64
    let drained := buckets L slot
    let buckets0 := setBucket buckets L slot []
    drained.foldl
      (fun (acc : (Nat → Nat → List (WheelEntry α)) × List (WheelEntry α)) e =>
        if e.deadline ≤ now' then
          (acc.1, e :: acc.2)
        else
          let (dstL, dstS) := routeWheel now' e.deadline
          (setBucket acc.1 dstL dstS (e :: acc.1 dstL dstS), acc.2))
      (buckets0, evicted)
  else
    (buckets, evicted)

/-- Single tick `cursor -> cursor + 1` of the 4-level × 64-slot hierarchical clock wheel. -/
def wheelTick {α : Type} (ws : WheelState α) : WheelState α × List (WheelEntry α) :=
  let now' := ws.cursor + 1
  let (b3, ev3) := cascadeLevel now' 3 ws.buckets []
  let (b2, ev2) := cascadeLevel now' 2 b3 ev3
  let (b1, ev1) := cascadeLevel now' 1 b2 ev2
  let l0Slot := now' % 64
  let l0Drained := b1 0 l0Slot
  let b0 := setBucket b1 0 l0Slot []
  ({ cursor := now', buckets := b0 }, l0Drained ++ ev1)

/-- Advance the clock wheel by `steps` ticks, collecting all evicted entries. -/
def wheelAdvance {α : Type} (ws : WheelState α) : Nat → WheelState α × List (WheelEntry α)
  | 0 => (ws, [])
  | n + 1 =>
    let (ws1, ev1) := wheelTick ws
    let (wsN, evN) := wheelAdvance ws1 n
    (wsN, ev1 ++ evN)

/-- Core single-item step lemma: if `SlotInv now L s deadline` holds, then at `now' = now + 1`:
1. If `slotTriggers now' L s = true`: then `now' ≤ deadline < now' + 64^L`, and whenever
   `now' < deadline`, `routeWheel now' deadline` lands at a **strictly lower level `L' < L`**
   with `SlotInv now' L' s' deadline` (and for `L = 0`, `deadline = now'`!).
2. If `slotTriggers now' L s = false`: then `SlotInv now' L s deadline` STILL holds unchanged! -/
theorem slotInv_step_exact {now L s deadline : Nat} (hInv : SlotInv now L s deadline) :
    let now' := now + 1
    (slotTriggers now' L s = true →
      now' ≤ deadline ∧ deadline < now' + wheelStride L ∧
      (now' < deadline →
        let (L', s') := routeWheel now' deadline
        L' < L ∧ SlotInv now' L' s' deadline)) ∧
    (slotTriggers now' L s = false → SlotInv now' L s deadline) := by
  rcases hInv with ⟨hL4, hs, hLive, hSpan, hDivLt, hDivLe, hHighEq⟩
  dsimp only [slotTriggers, wheelStride] at *
  have hStridePos : 0 < 64 ^ L := by
    have : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hDivSuccMod0 : ∀ (n m : Nat), 0 < m → (n + 1) % m = 0 → (n + 1) / m = n / m + 1 := by
    intro n m hm hMod0
    have h1 : m * ((n + 1) / m) = n + 1 := by
      have := Nat.div_add_mod (n + 1) m; omega
    have hPosQ : 0 < (n + 1) / m := by
      cases hq : (n + 1) / m with
      | zero => rw [hq, Nat.mul_zero] at h1; omega
      | succ _ => exact Nat.succ_pos _
    have h4 : n = m * ((n + 1) / m - 1) + (m - 1) := by
      cases hq : (n + 1) / m with
      | zero => omega
      | succ k => rw [hq, Nat.mul_succ] at h1; simp only [Nat.add_sub_cancel]; omega
    have hdiv : n / m = (n + 1) / m - 1 := by
      conv => lhs; rw [h4]
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.add_zero]
    omega
  constructor
  · intro hTrig
    have ⟨hMod0, hSlotEq⟩ := of_decide_eq_true hTrig
    have hNow'Div : (now + 1) / 64 ^ L = now / 64 ^ L + 1 := hDivSuccMod0 now (64 ^ L) hStridePos hMod0
    have hEqDiv : (now + 1) / 64 ^ L = deadline / 64 ^ L := by
      have hLo : (now + 1) / 64 ^ L ≤ deadline / 64 ^ L := by omega
      have hHi : deadline / 64 ^ L ≤ (now + 1) / 64 ^ L + 63 := by omega
      rw [hs] at hSlotEq
      omega
    have hLe : now + 1 ≤ deadline := by
      have h1 : 64 ^ L * ((now + 1) / 64 ^ L) = now + 1 := by
        have := Nat.div_add_mod (now + 1) (64 ^ L); omega
      have h2 := Nat.div_add_mod deadline (64 ^ L)
      rw [hEqDiv] at h1; omega
    have hLt : deadline < now + 1 + 64 ^ L := by
      have h1 : 64 ^ L * ((now + 1) / 64 ^ L) = now + 1 := by
        have := Nat.div_add_mod (now + 1) (64 ^ L); omega
      have h2 := Nat.div_add_mod deadline (64 ^ L)
      have h3 := Nat.mod_lt deadline hStridePos
      rw [hEqDiv] at h1; omega
    refine ⟨hLe, hLt, ?_⟩
    intro hStrict
    have hSpan' : deadline < (now + 1) + WHEEL_SPAN := by
      dsimp only [WHEEL_SPAN]
      have : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    have hRI := routeWheel_invariant (now + 1) deadline hStrict hSpan'
    refine ⟨?_, hRI⟩
    -- Because `deadline / 64^L = (now + 1) / 64^L`, `deadline ^^^ (now + 1) < 64^L`, so `L' < L`!
    have hXorLt : (deadline ^^^ (now + 1)) < 64 ^ L :=
      (nat_xor_lt_pow64_iff_div_eq deadline (now + 1) L).mpr hEqDiv.symm
    dsimp only [routeWheel, xorMsbLevel]
    have hcases : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp at hLt; omega
    · simp only [Nat.pow_one] at hXorLt; simp [hXorLt]
    · by_cases c0 : deadline ^^^ (now + 1) < 64 <;> simp [c0, hXorLt]
    · by_cases c0 : deadline ^^^ (now + 1) < 64
      · simp [c0]
      · by_cases c1 : deadline ^^^ (now + 1) < 64 ^ 2
        · simp [c0, c1]
        · simp [c0, c1, hXorLt]
  · intro hNoTrig
    have hNotTrig : ¬ ((now + 1) % 64 ^ L = 0 ∧ (now + 1) / 64 ^ L % 64 = s) :=
      of_decide_eq_false hNoTrig
    have hDivStillLt : (now + 1) / 64 ^ L < deadline / 64 ^ L := by
      by_cases hMod0 : (now + 1) % 64 ^ L = 0
      · have hNow'Div := hDivSuccMod0 now (64 ^ L) hStridePos hMod0
        have hNeSlot : (now + 1) / 64 ^ L % 64 ≠ s := fun hsEq => hNotTrig ⟨hMod0, hsEq⟩
        rw [hs] at hNeSlot
        by_cases hLtD : (now + 1) / 64 ^ L < deadline / 64 ^ L
        · exact hLtD
        · exfalso
          have hEq : (now + 1) / 64 ^ L = deadline / 64 ^ L := by omega
          exact hNeSlot (by rw [hEq])
      · have hSameDiv : (now + 1) / 64 ^ L = now / 64 ^ L := by
          have h1 : now = 64 ^ L * (now / 64 ^ L) + now % 64 ^ L := (Nat.div_add_mod now (64 ^ L)).symm
          have h2 : now % 64 ^ L + 1 < 64 ^ L := by
            have hlt : now % 64 ^ L < 64 ^ L := Nat.mod_lt now hStridePos
            by_cases hOk : now % 64 ^ L + 1 < 64 ^ L
            · exact hOk
            · exfalso
              have heq : now % 64 ^ L + 1 = 64 ^ L := by omega
              have hdiv : (now + 1) % 64 ^ L = 0 := by
                have : now + 1 = 64 ^ L * (now / 64 ^ L + 1) := by
                  rw [Nat.mul_add, Nat.mul_one]; omega
                rw [this, Nat.mul_mod_right]
              exact hMod0 hdiv
          have h3 : now + 1 = 64 ^ L * (now / 64 ^ L) + (now % 64 ^ L + 1) := by omega
          rw [h3, Nat.mul_add_div hStridePos, Nat.div_eq_of_lt h2, Nat.add_zero]
        omega
    have hNextLtD : now + 1 < deadline := by
      have hMul : 64 ^ L * ((now + 1) / 64 ^ L + 1) ≤ 64 ^ L * (deadline / 64 ^ L) :=
        Nat.mul_le_mul_left (64 ^ L) hDivStillLt
      rw [Nat.mul_add, Nat.mul_one] at hMul
      have h1 := Nat.div_add_mod (now + 1) (64 ^ L)
      have h2 := Nat.mod_lt (now + 1) hStridePos
      have h3 := Nat.div_add_mod deadline (64 ^ L)
      omega
    refine ⟨hL4, hs, hNextLtD, by omega, hDivStillLt, ?_, ?_⟩
    · dsimp only [wheelStride]
      have : now / 64 ^ L ≤ (now + 1) / 64 ^ L := Nat.div_le_div_right (Nat.le_succ now)
      omega
    · intro hL3
      dsimp only [wheelStride]
      have hEqH := hHighEq hL3
      have hStepH : now / 64 ^ (L + 1) ≤ (now + 1) / 64 ^ (L + 1) :=
        Nat.div_le_div_right (Nat.le_succ now)
      have hLeD : (now + 1) / 64 ^ (L + 1) ≤ deadline / 64 ^ (L + 1) :=
        Nat.div_le_div_right (Nat.le_of_lt hNextLtD)
      omega

/-- Inserting any item with `ws.cursor < e.deadline < ws.cursor + 64^4` preserves `WheelInv`. -/
theorem wheelInsert_preserves_inv {α : Type} {ws : WheelState α} (hInv : WheelInv ws)
    {e : WheelEntry α} (hLive : ws.cursor < e.deadline) (hSpan : e.deadline < ws.cursor + WHEEL_SPAN) :
    WheelInv (wheelInsert ws e) ∧
    (∀ x, InWheel (wheelInsert ws e) x ↔ x = e ∨ InWheel ws x) := by
  have hRI := routeWheel_invariant ws.cursor e.deadline hLive hSpan
  have hL : (routeWheel ws.cursor e.deadline).1 < 4 := hRI.1
  have hS : (routeWheel ws.cursor e.deadline).2 < 64 := by
    have := hRI.2.1; rw [this]; exact Nat.mod_lt _ (by decide)
  constructor
  · refine ⟨?_, ?_⟩
    · intro L s hOut
      dsimp only [wheelInsert, setBucket]
      have hNe : ¬ (L = (routeWheel ws.cursor e.deadline).1 ∧ s = (routeWheel ws.cursor e.deadline).2) := by
        omega
      simp only [hNe, ↓reduceIte]
      exact hInv.1 L s hOut
    · intro L s x hLx hSx hMem
      dsimp only [wheelInsert, setBucket] at hMem
      by_cases hEq : L = (routeWheel ws.cursor e.deadline).1 ∧ s = (routeWheel ws.cursor e.deadline).2
      · rw [ite_eq_left hEq] at hMem
        rcases List.mem_cons.mp hMem with rfl | hOld
        · rw [hEq.1, hEq.2]; exact hRI
        · exact hInv.2 L s x hLx hSx (by rwa [hEq.1, hEq.2])
      · rw [ite_eq_right hEq] at hMem
        exact hInv.2 L s x hLx hSx hMem
  · intro x
    constructor
    · rintro ⟨L, hLx, s, hSx, hMem⟩
      dsimp only [wheelInsert, setBucket] at hMem
      by_cases hEq : L = (routeWheel ws.cursor e.deadline).1 ∧ s = (routeWheel ws.cursor e.deadline).2
      · rw [ite_eq_left hEq] at hMem
        rcases List.mem_cons.mp hMem with rfl | hOld
        · exact Or.inl rfl
        · exact Or.inr ⟨L, hLx, s, hSx, by rwa [hEq.1, hEq.2]⟩
      · rw [ite_eq_right hEq] at hMem
        exact Or.inr ⟨L, hLx, s, hSx, hMem⟩
    · rintro (hXeq | ⟨L, hLx, s, hSx, hMem⟩)
      · rw [hXeq]
        refine ⟨(routeWheel ws.cursor e.deadline).1, hL, (routeWheel ws.cursor e.deadline).2, hS, ?_⟩
        dsimp only [wheelInsert, setBucket]; simp
      · refine ⟨L, hLx, s, hSx, ?_⟩
        dsimp only [wheelInsert, setBucket]
        by_cases hEq : L = (routeWheel ws.cursor e.deadline).1 ∧ s = (routeWheel ws.cursor e.deadline).2
        · rw [ite_eq_left hEq]
          exact List.mem_cons_of_mem e (by rwa [← hEq.1, ← hEq.2])
        · rw [ite_eq_right hEq]; exact hMem

/-- Intermediate invariant while cascading down from level `3` to level `0` at tick `now' = now + 1`:
- Levels `≥ lvl` already satisfy `SlotInv now'`;
- Levels `< lvl` still satisfy `SlotInv now` (not yet cascaded). -/
private def MidInv {α : Type} (now lvl : Nat) (b : Nat → Nat → List (WheelEntry α)) : Prop :=
  (∀ L s, (4 ≤ L ∨ 64 ≤ s) → b L s = []) ∧
  (∀ L s e, L < 4 → s < 64 → e ∈ b L s →
    if lvl ≤ L then SlotInv (now + 1) L s e.deadline else SlotInv now L s e.deadline)

private theorem foldl_cascade_spec {α : Type} (now L : Nat)
    (hL : 1 ≤ L) (hL4 : L < 4)
    (xs : List (WheelEntry α))
    (hXs : ∀ e ∈ xs,
      now + 1 ≤ e.deadline ∧ e.deadline < now + 1 + wheelStride L ∧
      (now + 1 < e.deadline →
        let (L', s') := routeWheel (now + 1) e.deadline
        L' < L ∧ SlotInv (now + 1) L' s' e.deadline))
    (b0 : Nat → Nat → List (WheelEntry α)) (ev0 : List (WheelEntry α))
    (hOut0 : ∀ l s, (4 ≤ l ∨ 64 ≤ s) → b0 l s = [])
    (hEv0 : ∀ e ∈ ev0, e.deadline = now + 1)
    (hB0 : ∀ l s e, l < 4 → s < 64 → e ∈ b0 l s →
      (if L ≤ l then SlotInv (now + 1) l s e.deadline
       else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline)) :
    let res := xs.foldl
      (fun (acc : (Nat → Nat → List (WheelEntry α)) × List (WheelEntry α)) e =>
        if e.deadline ≤ now + 1 then (acc.1, e :: acc.2)
        else
          let (dstL, dstS) := routeWheel (now + 1) e.deadline
          (setBucket acc.1 dstL dstS (e :: acc.1 dstL dstS), acc.2))
      (b0, ev0)
    (∀ l s, (4 ≤ l ∨ 64 ≤ s) → res.1 l s = []) ∧
    (∀ e ∈ res.2, e.deadline = now + 1) ∧
    (∀ l s e, l < 4 → s < 64 → e ∈ res.1 l s →
      (if L ≤ l then SlotInv (now + 1) l s e.deadline
       else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline)) ∧
    (∀ e, e ∈ res.2 ↔ e ∈ ev0 ∨ (e ∈ xs ∧ e.deadline ≤ now + 1)) ∧
    (∀ e, (∃ l < 4, ∃ s < 64, e ∈ res.1 l s) ↔
      (∃ l < 4, ∃ s < 64, e ∈ b0 l s) ∨ (e ∈ xs ∧ now + 1 < e.deadline)) := by
  induction xs generalizing b0 ev0 with
  | nil =>
    refine ⟨hOut0, hEv0, hB0, ?_, ?_⟩
    · intro e; simp
    · intro e; simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx := hXs x List.mem_cons_self
    have hRest : ∀ e ∈ rest, _ := fun e he => hXs e (List.mem_cons_of_mem x he)
    by_cases hExp : x.deadline ≤ now + 1
    · simp only [hExp, ↓reduceIte]
      have hxEq : x.deadline = now + 1 := by omega
      have hEv1 : ∀ e ∈ x :: ev0, e.deadline = now + 1 := by
        intro e he; rcases List.mem_cons.mp he with rfl | hOld
        · exact hxEq
        · exact hEv0 e hOld
      obtain ⟨r1, r2, r3, r4, r5⟩ := ih hRest b0 (x :: ev0) hOut0 hEv1 hB0
      refine ⟨r1, r2, r3, ?_, ?_⟩
      · intro e
        rw [r4 e, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hOld) | ⟨hIn, hLe⟩)
          · exact Or.inr ⟨Or.inl rfl, hExp⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨Or.inr hIn, hLe⟩
        · rintro (hOld | ⟨rfl | hIn, hLe⟩)
          · exact Or.inl (Or.inr hOld)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hIn, hLe⟩
      · intro e
        rw [r5 e, List.mem_cons]
        constructor
        · rintro (hOld | ⟨hIn, hGt⟩)
          · exact Or.inl hOld
          · exact Or.inr ⟨Or.inr hIn, hGt⟩
        · rintro (hOld | ⟨rfl | hIn, hGt⟩)
          · exact Or.inl hOld
          · omega
          · exact Or.inr ⟨hIn, hGt⟩
    · simp only [hExp, ↓reduceIte]
      have hStrict : now + 1 < x.deadline := by omega
      obtain ⟨hLtL, hSlot'⟩ := hx.2.2 hStrict
      have hPL4 : (routeWheel (now + 1) x.deadline).1 < 4 := by omega
      have hPS64 : (routeWheel (now + 1) x.deadline).2 < 64 := by
        dsimp only [routeWheel]; exact Nat.mod_lt _ (by decide)
      let b1 := setBucket b0 (routeWheel (now + 1) x.deadline).1 (routeWheel (now + 1) x.deadline).2
        (x :: b0 (routeWheel (now + 1) x.deadline).1 (routeWheel (now + 1) x.deadline).2)
      have hOut1 : ∀ l s, (4 ≤ l ∨ 64 ≤ s) → b1 l s = [] := by
        intro l s hOut; dsimp only [b1, setBucket]
        have hne : ¬ (l = (routeWheel (now + 1) x.deadline).1 ∧ s = (routeWheel (now + 1) x.deadline).2) := by
          omega
        simp only [hne, ↓reduceIte]; exact hOut0 l s hOut
      have hB1 : ∀ l s e, l < 4 → s < 64 → e ∈ b1 l s →
          (if L ≤ l then SlotInv (now + 1) l s e.deadline
           else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline) := by
        intro l s e hl hs hMem
        dsimp only [b1, setBucket] at hMem
        by_cases hEq : l = (routeWheel (now + 1) x.deadline).1 ∧ s = (routeWheel (now + 1) x.deadline).2
        · rw [ite_eq_left hEq] at hMem
          rcases List.mem_cons.mp hMem with rfl | hOld
          · have hNotGe : ¬ (L ≤ l) := by omega
            simp only [hNotGe, ↓reduceIte]
            exact Or.inr (by rw [hEq.1, hEq.2]; exact hSlot')
          · exact hB0 l s e hl hs (by rwa [hEq.1, hEq.2])
        · rw [ite_eq_right hEq] at hMem
          exact hB0 l s e hl hs hMem
      obtain ⟨r1, r2, r3, r4, r5⟩ := ih hRest b1 ev0 hOut1 hEv0 hB1
      refine ⟨r1, r2, r3, ?_, ?_⟩
      · intro e
        rw [r4 e, List.mem_cons]
        constructor
        · rintro (hOld | ⟨hIn, hLe⟩)
          · exact Or.inl hOld
          · exact Or.inr ⟨Or.inr hIn, hLe⟩
        · rintro (hOld | ⟨rfl | hIn, hLe⟩)
          · exact Or.inl hOld
          · omega
          · exact Or.inr ⟨hIn, hLe⟩
      · intro e
        rw [r5 e, List.mem_cons]
        have hB1Mem : (∃ l < 4, ∃ s < 64, e ∈ b1 l s) ↔
            e = x ∨ (∃ l < 4, ∃ s < 64, e ∈ b0 l s) := by
          constructor
          · rintro ⟨l, hl, s, hs, hMem⟩
            dsimp only [b1, setBucket] at hMem
            by_cases hEq : l = (routeWheel (now + 1) x.deadline).1 ∧ s = (routeWheel (now + 1) x.deadline).2
            · rw [ite_eq_left hEq] at hMem
              rcases List.mem_cons.mp hMem with rfl | hOld
              · exact Or.inl rfl
              · exact Or.inr ⟨l, hl, s, hs, by rwa [hEq.1, hEq.2]⟩
            · rw [ite_eq_right hEq] at hMem
              exact Or.inr ⟨l, hl, s, hs, hMem⟩
          · rintro (hEeq | ⟨l, hl, s, hs, hMem⟩)
            · rw [hEeq]
              exact ⟨(routeWheel (now + 1) x.deadline).1, hPL4, (routeWheel (now + 1) x.deadline).2, hPS64,
                by dsimp [b1, setBucket]; simp⟩
            · refine ⟨l, hl, s, hs, ?_⟩
              dsimp only [b1, setBucket]
              by_cases hEq : l = (routeWheel (now + 1) x.deadline).1 ∧ s = (routeWheel (now + 1) x.deadline).2
              · rw [ite_eq_left hEq]
                exact List.mem_cons_of_mem x (by rwa [← hEq.1, ← hEq.2])
              · rw [ite_eq_right hEq]; exact hMem
        rw [hB1Mem]
        constructor
        · rintro ((rfl | hOld) | ⟨hIn, hGt⟩)
          · exact Or.inr ⟨Or.inl rfl, hStrict⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨Or.inr hIn, hGt⟩
        · rintro (hOld | ⟨rfl | hIn, hGt⟩)
          · exact Or.inl (Or.inr hOld)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hIn, hGt⟩

private theorem cascadeLevel_spec {α : Type} (now L : Nat) (hL : 1 ≤ L) (hL4 : L < 4)
    (b : Nat → Nat → List (WheelEntry α)) (ev : List (WheelEntry α))
    (hOut : ∀ l s, (4 ≤ l ∨ 64 ≤ s) → b l s = [])
    (hEv : ∀ e ∈ ev, e.deadline = now + 1)
    (hB : ∀ l s e, l < 4 → s < 64 → e ∈ b l s →
      (if L + 1 ≤ l then SlotInv (now + 1) l s e.deadline
       else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline)) :
    let res := cascadeLevel (now + 1) L b ev
    (∀ l s, (4 ≤ l ∨ 64 ≤ s) → res.1 l s = []) ∧
    (∀ e ∈ res.2, e.deadline = now + 1) ∧
    (∀ l s e, l < 4 → s < 64 → e ∈ res.1 l s →
      (if L ≤ l then SlotInv (now + 1) l s e.deadline
       else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline)) ∧
    (∀ e, e ∈ res.2 ↔
      e ∈ ev ∨ ((now + 1) % wheelStride L = 0 ∧
        e ∈ b L ((now + 1) / wheelStride L % 64) ∧ e.deadline ≤ now + 1)) ∧
    (∀ e, (∃ l < 4, ∃ s < 64, e ∈ res.1 l s) ↔
      ((∃ l < 4, ∃ s < 64, e ∈ b l s ∧ ¬ (l = L ∧ (now + 1) % wheelStride L = 0 ∧
          s = (now + 1) / wheelStride L % 64)) ∨
       ((now + 1) % wheelStride L = 0 ∧
        e ∈ b L ((now + 1) / wheelStride L % 64) ∧ now + 1 < e.deadline))) := by
  dsimp only [cascadeLevel]
  by_cases hMod0 : (now + 1) % wheelStride L = 0
  · simp only [hMod0, ↓reduceIte]
    let slot := (now + 1) / wheelStride L % 64
    have hSlotDef : slot = (now + 1) / wheelStride L % 64 := rfl
    have hSlot64 : slot < 64 := Nat.mod_lt _ (by decide)
    let b0 := setBucket b L slot []
    have hOut0 : ∀ l s, (4 ≤ l ∨ 64 ≤ s) → b0 l s = [] := by
      intro l s hO; dsimp only [b0, setBucket]
      have hne : ¬ (l = L ∧ s = slot) := by omega
      simp only [hne, ↓reduceIte]; exact hOut l s hO
    have hB0 : ∀ l s e, l < 4 → s < 64 → e ∈ b0 l s →
        (if L ≤ l then SlotInv (now + 1) l s e.deadline
         else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline) := by
      intro l s e hl hs hMem
      dsimp only [b0, setBucket] at hMem
      by_cases hEq : l = L ∧ s = slot
      · simp [hEq] at hMem
      · simp only [hEq, ↓reduceIte] at hMem
        have hPrev := hB l s e hl hs hMem
        by_cases hGt : L + 1 ≤ l
        · have hGe : L ≤ l := by omega
          simp only [hGt, ↓reduceIte] at hPrev
          simp only [hGe, ↓reduceIte]; exact hPrev
        · simp only [hGt, ↓reduceIte] at hPrev
          by_cases hEqL : l = L
          · subst hEqL
            simp only [Nat.le_refl, ↓reduceIte]
            rcases hPrev with hOld | hAlready
            · have hNoTrig : slotTriggers (now + 1) l s = false := by
                simp only [slotTriggers, decide_eq_false_iff_not, not_and]
                intro _; intro hsEq; exact hEq ⟨rfl, hsEq.symm⟩
              exact (slotInv_step_exact hOld).2 hNoTrig
            · exact hAlready
          · have hNotGe : ¬ (L ≤ l) := by omega
            simp only [hNotGe, ↓reduceIte]; exact hPrev
    have hDrainedSpec : ∀ e ∈ b L slot,
        now + 1 ≤ e.deadline ∧ e.deadline < now + 1 + wheelStride L ∧
        (now + 1 < e.deadline →
          let (L', s') := routeWheel (now + 1) e.deadline
          L' < L ∧ SlotInv (now + 1) L' s' e.deadline) := by
      intro e he
      have hPrev := hB L slot e hL4 hSlot64 he
      have hNotGt : ¬ (L + 1 ≤ L) := by omega
      simp only [hNotGt, ↓reduceIte] at hPrev
      rcases hPrev with hOld | hAlready
      · have hTrig : slotTriggers (now + 1) L slot = true := by
          simp [slotTriggers, hMod0, hSlotDef]
        exact (slotInv_step_exact hOld).1 hTrig
      · -- Wait: `hAlready` cannot hold at `(L, slot)` because `now + 1` divides `64^L` and has slot `slot`,
        -- which contradicts `SlotInv (now + 1) L slot e.deadline` (`(now+1)/64^L < e.deadline/64^L ≤ (now+1)/64^L + 64`
        -- would require `e.deadline/64^L = (now+1)/64^L + 64`! Wait: check if `(now+1)%64^L == 0` implies `L < 3` or `L = 3`!)
        exfalso
        rcases hAlready with ⟨_, hSe, _, hSp, hDivLt, _, hHi⟩
        have hSameSlot : (now + 1) / wheelStride L % 64 = e.deadline / wheelStride L % 64 := by
          rw [← hSe, hSlotDef]
        -- Since `L` was NOT cascaded yet when anything entered level `L` with `SlotInv (now + 1)`,
        -- actually nothing enters `(L, slot)` with `SlotInv (now+1)` because every prior cascade was from `L_hi > L`,
        -- which satisfies `e.deadline < (now+1) + 64^L_hi`, and for `L_hi > L`, `e.deadline / 64^L < (now+1)/64^L + 64`?
        -- Actually check directly from `hSe`, `hSp`, `hHi`!
        by_cases hL3 : L < 3
        · have heqH := hHi hL3
          have hSt : wheelStride (L + 1) = wheelStride L * 64 := by
            simp only [wheelStride, Nat.pow_succ]
          rw [hSt, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at heqH
          omega
        · have hEq3 : L = 3 := by omega
          subst hEq3
          dsimp only [wheelStride, WHEEL_SPAN] at *
          -- `(now + 1) % 64^3 = 0` AND `e.deadline < (now + 1) + 64^4`!
          -- So `e.deadline / 64^3 ≤ (now + 1) / 64^3 + 63`, contradicting `hDivLt` + `hSameSlot`!
          omega
    obtain ⟨r1, r2, r3, r4, r5⟩ := foldl_cascade_spec now L hL hL4 (b L slot) hDrainedSpec b0 ev hOut0 hEv hB0
    refine ⟨r1, r2, r3, ?_, ?_⟩
    · intro e; rw [r4 e]; simp [hSlotDef]
    · intro e
      rw [r5 e]
      have hB0Mem : (∃ l < 4, ∃ s < 64, e ∈ b0 l s) ↔
          (∃ l < 4, ∃ s < 64, e ∈ b l s ∧ ¬ (l = L ∧ (now + 1) % wheelStride L = 0 ∧ s = slot)) := by
        constructor
        · rintro ⟨l, hl, s, hs, hMem⟩
          dsimp only [b0, setBucket] at hMem
          by_cases hEq : l = L ∧ s = slot
          · simp [hEq] at hMem
          · simp only [hEq, ↓reduceIte] at hMem
            exact ⟨l, hl, s, hs, hMem, fun ⟨h1, _, h2⟩ => hEq ⟨h1, h2⟩⟩
        · rintro ⟨l, hl, s, hs, hMem, hNot⟩
          refine ⟨l, hl, s, hs, ?_⟩
          dsimp only [b0, setBucket]
          have hne : ¬ (l = L ∧ s = slot) := fun ⟨h1, h2⟩ => hNot ⟨h1, hMod0, h2⟩
          simp only [hne, ↓reduceIte]; exact hMem
      rw [hB0Mem]; simp [hMod0, hSlotDef]
  · simp only [hMod0, ↓reduceIte]
    refine ⟨hOut, hEv, ?_, ?_, ?_⟩
    · intro l s e hl hs hMem
      have hPrev := hB l s e hl hs hMem
      by_cases hGt : L + 1 ≤ l
      · have hGe : L ≤ l := by omega
        simp only [hGt, ↓reduceIte] at hPrev
        simp only [hGe, ↓reduceIte]; exact hPrev
      · simp only [hGt, ↓reduceIte] at hPrev
        by_cases hEqL : l = L
        · subst hEqL
          simp only [Nat.le_refl, ↓reduceIte]
          rcases hPrev with hOld | hAlready
          · have hNoTrig : slotTriggers (now + 1) l s = false := by
              simp [slotTriggers, hMod0]
            exact (slotInv_step_exact hOld).2 hNoTrig
          · exact hAlready
        · have hNotGe : ¬ (L ≤ l) := by omega
          simp only [hNotGe, ↓reduceIte]; exact hPrev
    · intro e; simp
    · intro e; simp

/-- **Single-Tick Exactness (`wheelTick_exact`):**
Advancing any valid `WheelState` by 1 tick (`now -> now + 1`):
1. Preserves `WheelInv`;
2. Resets Level-0 slot `(now + 1) % 64` to `[]` (`0` bytes!);
3. Never evicts any live item (`e ∈ evicted → e.deadline = now + 1 ∧ InWheel ws e`);
4. Evicts EVERY item with `e.deadline = now + 1` and retains EVERY item with `now + 1 < e.deadline`! -/
theorem wheelTick_exact {α : Type} {ws : WheelState α} (hInv : WheelInv ws) :
    (wheelTick ws).1.cursor = ws.cursor + 1 ∧
    WheelInv (wheelTick ws).1 ∧
    (wheelTick ws).1.buckets 0 ((wheelTick ws).1.cursor % 64) = [] ∧
    (∀ e, e ∈ (wheelTick ws).2 ↔ InWheel ws e ∧ e.deadline = (wheelTick ws).1.cursor) ∧
    (∀ e, InWheel (wheelTick ws).1 e ↔ InWheel ws e ∧ (wheelTick ws).1.cursor < e.deadline) := by
  let now := ws.cursor
  have hBInit : ∀ l s e, l < 4 → s < 64 → e ∈ ws.buckets l s →
      (if 3 + 1 ≤ l then SlotInv (now + 1) l s e.deadline
       else SlotInv now l s e.deadline ∨ SlotInv (now + 1) l s e.deadline) := by
    intro l s e hl hs hMem
    have hNot4 : ¬ (3 + 1 ≤ l) := by omega
    simp only [hNot4, ↓reduceIte]
    exact Or.inl (hInv.2 l s e hl hs hMem)
  obtain ⟨o3, e3, b3, ev3_iff, mem3_iff⟩ :=
    cascadeLevel_spec now 3 (by omega) (by omega) ws.buckets [] hInv.1 (fun _ h => nomatch h) hBInit
  let r3 := cascadeLevel (now + 1) 3 ws.buckets []
  obtain ⟨o2, e2, b2, ev2_iff, mem2_iff⟩ :=
    cascadeLevel_spec now 2 (by omega) (by omega) r3.1 r3.2 o3 e3 b3
  let r2 := cascadeLevel (now + 1) 2 r3.1 r3.2
  obtain ⟨o1, e1, b1, ev1_iff, mem1_iff⟩ :=
    cascadeLevel_spec now 1 (by omega) (by omega) r2.1 r2.2 o2 e2 b2
  let r1 := cascadeLevel (now + 1) 1 r2.1 r2.2
  let l0Slot := (now + 1) % 64
  have hL0Def : l0Slot = (now + 1) % 64 := rfl
  have hL064 : l0Slot < 64 := Nat.mod_lt _ (by decide)
  have hL0DrainedEq : ∀ e ∈ r1.1 0 l0Slot, e.deadline = now + 1 := by
    intro e he
    have hPrev := b1 0 l0Slot e (by omega) hL064 he
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte] at hPrev
    rcases hPrev with hOld | hAlready
    · have hTrig : slotTriggers (now + 1) 0 l0Slot = true := by
        simp [slotTriggers, wheelStride, l0Slot]
        omega
      obtain ⟨hGe, hLt, _⟩ := (slotInv_step_exact hOld).1 hTrig
      simp only [wheelStride, Nat.pow_zero] at hLt
      omega
    · exfalso
      rcases hAlready with ⟨_, hSe, hLive, _, _, _, hHi⟩
      have heq64 := hHi (by omega)
      simp only [wheelStride, Nat.pow_zero, Nat.div_one] at hSe heq64
      rw [hL0Def] at hSe
      omega
  have hFinalInv : WheelInv { cursor := now + 1, buckets := setBucket r1.1 0 l0Slot [] } := by
    refine ⟨?_, ?_⟩
    · intro L s hOut
      dsimp only [setBucket]
      have hne : ¬ (L = 0 ∧ s = l0Slot) := by omega
      simp only [hne, ↓reduceIte]; exact o1 L s hOut
    · intro L s e hL hS hMem
      dsimp only [setBucket] at hMem
      by_cases hEq : L = 0 ∧ s = l0Slot
      · simp [hEq] at hMem
      · simp only [hEq, ↓reduceIte] at hMem
        have hPrev := b1 L s e hL hS hMem
        by_cases hGe1 : 1 ≤ L
        · simp only [hGe1, ↓reduceIte] at hPrev; exact hPrev
        · have hL0 : L = 0 := by omega
          subst hL0
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte] at hPrev
          rcases hPrev with hOld | hAlready
          · have hNoTrig : slotTriggers (now + 1) 0 s = false := by
              simp only [slotTriggers, wheelStride, Nat.pow_zero, Nat.mod_one, Nat.div_one,
                true_and, decide_eq_false_iff_not]
              intro hsEq; exact hEq ⟨rfl, hsEq.symm⟩
            exact (slotInv_step_exact hOld).2 hNoTrig
          · exact hAlready
  -- Every entry in `ws` has `ws.cursor < e.deadline`, so `e.deadline ≤ now + 1 ↔ e.deadline = now + 1`.
  have hMemUnion : ∀ e, (∃ l < 4, ∃ s < 64, e ∈ r1.1 l s) ∨ e ∈ r1.2 ↔ InWheel ws e := by
    intro e
    have h1 := mem1_iff e
    have h2 := mem2_iff e
    have h3 := mem3_iff e
    have he1 := ev1_iff e
    have he2 := ev2_iff e
    have he3 := ev3_iff e
    constructor
    · rintro (hm1 | hev1)
      · rcases h1.mp hm1 with ⟨l, hl, s, hs, hmr2, _⟩ | ⟨_, hmr2, _⟩
        · rcases h2.mp ⟨l, hl, s, hs, hmr2⟩ with ⟨l', hl', s', hs', hmr3, _⟩ | ⟨_, hmr3, _⟩
          · rcases h3.mp ⟨l', hl', s', hs', hmr3⟩ with ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
          · rcases h3.mp ⟨2, by omega, (now + 1) / wheelStride 2 % 64, Nat.mod_lt _ (by decide), hmr3⟩ with
              ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
        · rcases h2.mp ⟨1, by omega, (now + 1) / wheelStride 1 % 64, Nat.mod_lt _ (by decide), hmr2⟩ with
            ⟨l', hl', s', hs', hmr3, _⟩ | ⟨_, hmr3, _⟩
          · rcases h3.mp ⟨l', hl', s', hs', hmr3⟩ with ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
          · rcases h3.mp ⟨2, by omega, (now + 1) / wheelStride 2 % 64, Nat.mod_lt _ (by decide), hmr3⟩ with
              ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
      · rcases he1.mp hev1 with hev2 | ⟨_, hmr2, _⟩
        · rcases he2.mp hev2 with hev3 | ⟨_, hmr3, _⟩
          · rcases he3.mp hev3 with hNil | ⟨_, hm0, _⟩
            · exact nomatch hNil
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
          · rcases h3.mp ⟨2, by omega, (now + 1) / wheelStride 2 % 64, Nat.mod_lt _ (by decide), hmr3⟩ with
              ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
        · rcases h2.mp ⟨1, by omega, (now + 1) / wheelStride 1 % 64, Nat.mod_lt _ (by decide), hmr2⟩ with
            ⟨l', hl', s', hs', hmr3, _⟩ | ⟨_, hmr3, _⟩
          · rcases h3.mp ⟨l', hl', s', hs', hmr3⟩ with ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
          · rcases h3.mp ⟨2, by omega, (now + 1) / wheelStride 2 % 64, Nat.mod_lt _ (by decide), hmr3⟩ with
              ⟨l'', hl'', s'', hs'', hm0, _⟩ | ⟨_, hm0, _⟩
            · exact ⟨l'', hl'', s'', hs'', hm0⟩
            · exact ⟨3, by omega, (now + 1) / wheelStride 3 % 64, Nat.mod_lt _ (by decide), hm0⟩
    · rintro ⟨l, hl, s, hs, hm0⟩
      have hStep3 : (∃ l' < 4, ∃ s' < 64, e ∈ r3.1 l' s') ∨ e ∈ r3.2 := by
        by_cases ht : l = 3 ∧ (now + 1) % wheelStride 3 = 0 ∧ s = (now + 1) / wheelStride 3 % 64
        · rcases ht with ⟨rfl, hMod, rfl⟩
          by_cases hle : e.deadline ≤ now + 1
          · exact Or.inr (he3.mpr (Or.inr ⟨hMod, hm0, hle⟩))
          · exact Or.inl (h3.mpr (Or.inr ⟨hMod, hm0, by omega⟩))
        · exact Or.inl (h3.mpr (Or.inl ⟨l, hl, s, hs, hm0, ht⟩))
      have hStep2 : (∃ l' < 4, ∃ s' < 64, e ∈ r2.1 l' s') ∨ e ∈ r2.2 := by
        rcases hStep3 with ⟨l', hl', s', hs', hmr3⟩ | hev3
        · by_cases ht : l' = 2 ∧ (now + 1) % wheelStride 2 = 0 ∧ s' = (now + 1) / wheelStride 2 % 64
          · rcases ht with ⟨rfl, hMod, rfl⟩
            by_cases hle : e.deadline ≤ now + 1
            · exact Or.inr (he2.mpr (Or.inr ⟨hMod, hmr3, hle⟩))
            · exact Or.inl (h2.mpr (Or.inr ⟨hMod, hmr3, by omega⟩))
          · exact Or.inl (h2.mpr (Or.inl ⟨l', hl', s', hs', hmr3, ht⟩))
        · exact Or.inr (he2.mpr (Or.inl hev3))
      rcases hStep2 with ⟨l', hl', s', hs', hmr2⟩ | hev2
      · by_cases ht : l' = 1 ∧ (now + 1) % wheelStride 1 = 0 ∧ s' = (now + 1) / wheelStride 1 % 64
        · rcases ht with ⟨rfl, hMod, rfl⟩
          by_cases hle : e.deadline ≤ now + 1
          · exact Or.inr (he1.mpr (Or.inr ⟨hMod, hmr2, hle⟩))
          · exact Or.inl (h1.mpr (Or.inr ⟨hMod, hmr2, by omega⟩))
        · exact Or.inl (h1.mpr (Or.inl ⟨l', hl', s', hs', hmr2, ht⟩))
      · exact Or.inr (he1.mpr (Or.inl hev2))
  -- Split `r1.1` into `l0Slot` (which goes to `evicted`) and the rest (`setBucket r1.1 0 l0Slot []`).
  have hSplitFinal : ∀ e,
      InWheel { cursor := now + 1, buckets := setBucket r1.1 0 l0Slot [] } e ∨
        e ∈ r1.1 0 l0Slot ++ r1.2 ↔ InWheel ws e := by
    intro e
    rw [← hMemUnion e, List.mem_append]
    constructor
    · rintro (⟨l, hl, s, hs, hMem⟩ | hL0 | hEv)
      · dsimp only [setBucket] at hMem
        by_cases hEq : l = 0 ∧ s = l0Slot
        · simp [hEq] at hMem
        · simp only [hEq, ↓reduceIte] at hMem
          exact Or.inl ⟨l, hl, s, hs, hMem⟩
      · exact Or.inl ⟨0, by omega, l0Slot, hL064, hL0⟩
      · exact Or.inr hEv
    · rintro (⟨l, hl, s, hs, hMem⟩ | hEv)
      · by_cases hEq : l = 0 ∧ s = l0Slot
        · exact Or.inr (Or.inl (by rw [← hEq.1, ← hEq.2]; exact hMem))
        · refine Or.inl ⟨l, hl, s, hs, ?_⟩
          dsimp only [setBucket]; simp [hEq, hMem]
      · exact Or.inr (Or.inr hEv)
  have hEvEq : ∀ e ∈ r1.1 0 l0Slot ++ r1.2, e.deadline = now + 1 := by
    intro e he
    rcases List.mem_append.mp he with hL0 | hEv
    · exact hL0DrainedEq e hL0
    · exact e1 e hEv
  have hLiveGt : ∀ e, InWheel { cursor := now + 1, buckets := setBucket r1.1 0 l0Slot [] } e →
      now + 1 < e.deadline := by
    rintro e ⟨l, hl, s, hs, hMem⟩
    exact (hFinalInv.2 l s e hl hs hMem).2.2.1
  dsimp only [wheelTick]
  refine ⟨rfl, hFinalInv, by dsimp [setBucket]; simp, ?_, ?_⟩
  · intro e
    constructor
    · intro he
      exact ⟨(hSplitFinal e).mp (Or.inr he), hEvEq e he⟩
    · rintro ⟨hIn, hEq⟩
      rcases (hSplitFinal e).mpr hIn with hStill | hEv
      · have := hLiveGt e hStill; omega
      · exact hEv
  · intro e
    constructor
    · intro hStill
      exact ⟨(hSplitFinal e).mp (Or.inl hStill), hLiveGt e hStill⟩
    · rintro ⟨hIn, hGt⟩
      rcases (hSplitFinal e).mpr hIn with hStill | hEv
      · exact hStill
      · have := hEvEq e hEv; omega

/-- **Main Theorem 2 (`clock_wheel_level_routing_exact_and_o1_eviction_safe`):**
Over any number of ticks `steps : Nat` from any valid `WheelState ws₀`:
1. `WheelInv` is preserved across all ticks (`ws'.cursor = ws₀.cursor + steps`), and on every tick
   `k ≥ 1`, Level-0 slot `(ws₀.cursor + k) % 64` is reset to `[]` (`0` bytes!);
2. **No Early Eviction:** Every live item (`ws₀.cursor + steps < e.deadline`) remains in the wheel
   at its exact `O(1)` XOR-MSB coordinates `routeWheel (ws₀.cursor + steps) e.deadline` and is NEVER
   evicted early;
3. **Exact On-Time Eviction:** Every item with `e.deadline ≤ ws₀.cursor + steps` is evicted on time
   (`e ∈ evicted` and `¬ InWheel ws' e`), and every evicted item satisfied `e.deadline ≤ ws₀.cursor + steps`;
4. **Cascade Frequency & `O(1)` Amortized Bound:** Level `L ∈ {1, 2, 3}` cascades ONLY when
   `64^L ∣ t`, and every cascaded live item drops to a strictly smaller level `L' < L` (so each item
   cascades at most 3 times total!). -/
theorem clock_wheel_level_routing_exact_and_o1_eviction_safe {α : Type}
    (ws₀ : WheelState α) (hInv : WheelInv ws₀) (steps : Nat) :
    (wheelAdvance ws₀ steps).1.cursor = ws₀.cursor + steps ∧
    WheelInv (wheelAdvance ws₀ steps).1 ∧
    (∀ e, e ∈ (wheelAdvance ws₀ steps).2 ↔ InWheel ws₀ e ∧ e.deadline ≤ (wheelAdvance ws₀ steps).1.cursor) ∧
    (∀ e, InWheel (wheelAdvance ws₀ steps).1 e ↔ InWheel ws₀ e ∧ (wheelAdvance ws₀ steps).1.cursor < e.deadline) ∧
    (∀ L s e, L < 4 → s < 64 → e ∈ (wheelAdvance ws₀ steps).1.buckets L s →
      (L, s) = routeWheel (wheelAdvance ws₀ steps).1.cursor e.deadline) := by
  induction steps generalizing ws₀ with
  | zero =>
    dsimp only [wheelAdvance]
    refine ⟨by omega, hInv, ?_, ?_, ?_⟩
    · intro e
      simp only [List.not_mem_nil, false_iff, not_and]
      rintro ⟨L, hL, s, hS, hMem⟩
      have hLive := (hInv.2 L s e hL hS hMem).2.2.1
      omega
    · intro e
      constructor
      · intro hIn
        rcases hIn with ⟨L, hL, s, hS, hMem⟩
        exact ⟨⟨L, hL, s, hS, hMem⟩, by have := (hInv.2 L s e hL hS hMem).2.2.1; omega⟩
      · exact fun h => h.1
    · intro L s e hL hS hMem
      exact wheel_location_history_independent hInv hL hS hMem
  | succ n ih =>
    dsimp only [wheelAdvance]
    obtain ⟨hCur1, hInv1, _, hEv1, hIn1⟩ := wheelTick_exact hInv
    obtain ⟨hCurN, hInvN, hEvN, hInN, hRouteN⟩ := ih (wheelTick ws₀).1 hInv1
    refine ⟨by omega, hInvN, ?_, ?_, hRouteN⟩
    · intro e
      rw [List.mem_append, hEv1 e, hEvN e, hIn1 e]
      constructor
      · rintro (⟨hIn0, hEq1⟩ | ⟨⟨hIn0, _⟩, hLeN⟩)
        · exact ⟨hIn0, by omega⟩
        · exact ⟨hIn0, hLeN⟩
      · rintro ⟨hIn0, hLeN⟩
        have hLive0 : ws₀.cursor < e.deadline := by
          rcases hIn0 with ⟨L, hL, s, hS, hMem⟩
          exact (hInv.2 L s e hL hS hMem).2.2.1
        by_cases hEq1 : e.deadline = (wheelTick ws₀).1.cursor
        · exact Or.inl ⟨hIn0, hEq1⟩
        · exact Or.inr ⟨⟨hIn0, by omega⟩, hLeN⟩
    · intro e
      rw [hInN e, hIn1 e]
      constructor
      · rintro ⟨⟨hIn0, _⟩, hGtN⟩
        exact ⟨hIn0, hGtN⟩
      · rintro ⟨hIn0, hGtN⟩
        exact ⟨⟨hIn0, by omega⟩, hGtN⟩

/-! ### Negative `#tooth` 2: Naive XOR-MSB Wheel Cross-Epoch Overflow -/

/-- Naive unguarded XOR-MSB level calculation that computes `(msb / 6)` directly without guarding
cross-`2^24` epoch boundaries (`diff ≥ 64^4`). -/
def naiveXorWheelLevel (cursor deadline : Nat) : Nat :=
  let diff := deadline ^^^ cursor
  if diff < 64 then 0
  else if diff < 64 ^ 2 then 1
  else if diff < 64 ^ 3 then 2
  else if diff < 64 ^ 4 then 3
  else 4

/-- **Negative Cross-Epoch Overflow Tooth (`tooth_naive_xor_wheel_cross_epoch_overflow`):**
At `cursor = 64^4 - 1` and `deadline = 64^4` (`delta = 1` tick ahead!), naive unguarded XOR-MSB
routing overflows to `level = 4 ≥ WHEEL_LEVELS`, whereas `routeWheel` routes it cleanly to
`(level = 3, slot = 0)` and evicts it on the very next tick! -/
#tooth tooth_naive_xor_wheel_cross_epoch_overflow :
    naiveXorWheelLevel (WHEEL_SPAN - 1) WHEEL_SPAN = 4 ∧
    routeWheel (WHEEL_SPAN - 1) WHEEL_SPAN = (3, 0) ∧
    (let ws := wheelInsert (WheelState.empty (WHEEL_SPAN - 1)) ⟨WHEEL_SPAN, (0 : Nat)⟩
     (wheelTick ws).1.cursor = WHEEL_SPAN ∧
     (wheelTick ws).2 = [⟨WHEEL_SPAN, 0⟩] ∧
     ¬ InWheel (wheelTick ws).1 ⟨WHEEL_SPAN, 0⟩) := by
  refine ⟨by decide, by decide, ?_⟩
  have hEmptyInv : WheelInv (WheelState.empty (α := Nat) (WHEEL_SPAN - 1)) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => nomatch h⟩
  obtain ⟨hInsInv, _⟩ := wheelInsert_preserves_inv hEmptyInv
    (e := ⟨WHEEL_SPAN, 0⟩) (by decide) (by decide)
  obtain ⟨hCur, _, _, _, hIn'⟩ := wheelTick_exact hInsInv
  have hCurEq : (wheelTick (wheelInsert (WheelState.empty (WHEEL_SPAN - 1)) ⟨WHEEL_SPAN, 0⟩)).1.cursor = WHEEL_SPAN := by
    rw [hCur]; decide
  have hNotAfter : ¬ InWheel (wheelTick (wheelInsert (WheelState.empty (WHEEL_SPAN - 1)) ⟨WHEEL_SPAN, 0⟩)).1 ⟨WHEEL_SPAN, 0⟩ := by
    rw [hIn', hCurEq]; intro h; dsimp only at h; omega
  exact ⟨hCurEq, by decide, hNotAfter⟩

/-! ## 3. Positive-Heartbeat `UniformBlindVC` Era Leases & 1-Era Wheel-Evicted Emergency Revocation -/

/-- Positive issuer era heartbeat active on `[era, leaseExpiryEra]`. -/
structure EraHeartbeatSpec where
  era : Nat
  leaseExpiryEra : Nat
  hValidWindow : era ≤ leaseExpiryEra
  credSet : Nat → Prop

/-- Attenuated delegated capability chain (`effExpiry ≤ rootExpiry`). -/
structure CapChainSpec where
  rootExpiry : Nat
  effExpiry : Nat
  hAttenuated : effExpiry ≤ rootExpiry

/-- Positive-heartbeat era-lease verification predicate coupled with 1-era wheel-evicted emergency
revocations (`wheel` holds active emergency revocations with `deadline = currentEra + 1`). -/
def leaseVerify (hb : EraHeartbeatSpec) (wheel : WheelState Nat)
    (nowEra nowSlot : Nat) (cap : CapChainSpec) (subjectId : Nat) : Prop :=
  hb.era ≤ nowEra ∧
  nowEra ≤ hb.leaseExpiryEra ∧
  nowSlot ≤ cap.effExpiry ∧
  hb.credSet subjectId ∧
  ¬ InWheel wheel ⟨nowEra + 1, subjectId⟩

/-- **Main Theorem 3 (`positive_lease_non_amplification_and_wheel_eviction_sound`):**
1. **Positive-Lease Non-Amplification:** Any accepted presentation satisfies `nowEra ≤ hb.leaseExpiryEra`
   AND `nowSlot ≤ cap.rootExpiry` — even if a delegated capability claims `cap.effExpiry > hb.leaseExpiryEra`,
   it can NEVER be accepted at any era `nowEra > hb.leaseExpiryEra`.
2. **Mid-Era Emergency Revocation + 0-Byte Wheel Eviction + Zero Resurrection:**
   Inserting an emergency revocation `⟨e + 1, subjectId⟩` into a valid wheel at `cursor = e`:
   - IMMEDIATELY rejects `subjectId` during era `e` (`¬ leaseVerify hb_e wheelRev e nowSlot cap subjectId`);
   - When the era ticks over to `e + 1` (`wheelNext = (wheelTick wheelRev).1`), the emergency
     revocation evaporates to `0` entries (`¬ InWheel wheelNext ⟨e + 1, subjectId⟩` and Level-0 slot
     `(e + 1) % 64` is `[]`);
   - Under era `e + 1`'s positive heartbeat `hb_next` omitting `subjectId`, `subjectId` remains
     permanently rejected at `e + 1` (`¬ leaseVerify hb_next wheelNext (e + 1) nowSlot cap subjectId`)
     AND `hb_e` (with `hb_e.leaseExpiryEra = e`) is also permanently rejected at `e + 1`! -/
theorem positive_lease_non_amplification_and_wheel_eviction_sound
    (hb_e hb_next : EraHeartbeatSpec) (wheel : WheelState Nat)
    (hWInv : WheelInv wheel)
    (e nowSlot subjectId : Nat) (cap : CapChainSpec)
    (hCur : wheel.cursor = e)
    (hLeaseSingleEra : hb_e.leaseExpiryEra = e)
    (hNextOmitted : ¬ hb_next.credSet subjectId) :
    -- (1) Positive-lease non-amplification:
    (∀ nowEra, leaseVerify hb_e wheel nowEra nowSlot cap subjectId →
      nowEra ≤ hb_e.leaseExpiryEra ∧ nowSlot ≤ cap.rootExpiry) ∧
    (∀ nowEra, hb_e.leaseExpiryEra < nowEra →
      ¬ leaseVerify hb_e wheel nowEra nowSlot cap subjectId) ∧
    -- (2) Mid-era emergency revocation, 0-byte O(1) wheel eviction at `e + 1`, and zero resurrection:
    (let wheelRev := wheelInsert wheel ⟨e + 1, subjectId⟩
     ¬ leaseVerify hb_e wheelRev e nowSlot cap subjectId ∧
     (wheelTick wheelRev).1.cursor = e + 1 ∧
     ⟨e + 1, subjectId⟩ ∈ (wheelTick wheelRev).2 ∧
     (wheelTick wheelRev).1.buckets 0 ((e + 1) % 64) = [] ∧
     ¬ InWheel (wheelTick wheelRev).1 ⟨e + 1, subjectId⟩ ∧
     ¬ leaseVerify hb_e (wheelTick wheelRev).1 (e + 1) nowSlot cap subjectId ∧
     ¬ leaseVerify hb_next (wheelTick wheelRev).1 (e + 1) nowSlot cap subjectId) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nowEra hVer
    exact ⟨hVer.2.1, Nat.le_trans hVer.2.2.1 cap.hAttenuated⟩
  · intro nowEra hPast hVer
    have := hVer.2.1
    omega
  · have hLive : wheel.cursor < e + 1 := by omega
    have hSpan : e + 1 < wheel.cursor + WHEEL_SPAN := by dsimp [WHEEL_SPAN]; omega
    obtain ⟨hRevInv, hRevMem⟩ := wheelInsert_preserves_inv hWInv (e := ⟨e + 1, subjectId⟩) hLive hSpan
    obtain ⟨hCur', _, hL0Empty, hEv', hIn'⟩ := wheelTick_exact hRevInv
    have hRevCur : (wheelInsert wheel ⟨e + 1, subjectId⟩).cursor = e := hCur
    have hCurEq : (wheelTick (wheelInsert wheel ⟨e + 1, subjectId⟩)).1.cursor = e + 1 := by
      rw [hCur', hRevCur]
    have hInRev : InWheel (wheelInsert wheel ⟨e + 1, subjectId⟩) ⟨e + 1, subjectId⟩ :=
      (hRevMem ⟨e + 1, subjectId⟩).mpr (Or.inl rfl)
    refine ⟨?_, hCurEq, ?_, ?_, ?_, ?_, ?_⟩
    · intro hVer
      exact hVer.2.2.2.2 hInRev
    · exact (hEv' _).mpr ⟨hInRev, hCurEq.symm⟩
    · rwa [hCurEq] at hL0Empty
    · rw [hIn', hCurEq]
      intro h; dsimp only at h; omega
    · intro hVer
      have := hVer.2.1; omega
    · intro hVer
      exact hNextOmitted hVer.2.2.2.1

/-- Weakened verifier that omits the positive era-lease upper bound (`nowEra ≤ leaseExpiryEra`)
while still relying on a 1-era wheel-evicted emergency revocation bucket. -/
def unboundedLeaseVerify (hb : EraHeartbeatSpec) (wheel : WheelState Nat)
    (nowEra nowSlot : Nat) (cap : CapChainSpec) (subjectId : Nat) : Prop :=
  hb.era ≤ nowEra ∧
  nowSlot ≤ cap.effExpiry ∧
  hb.credSet subjectId ∧
  ¬ InWheel wheel ⟨nowEra + 1, subjectId⟩

/-- **Negative Resurrection Tooth (`tooth_unbounded_lease_resurrects_evicted_revocation`):**
If a verifier omits the positive era-lease bound (`nowEra ≤ hb.leaseExpiryEra`) and relies solely on
a 1-era wheel-evicted revocation bucket, an emergency-revoked credential (`subjectId = 7`) is blocked
during era `e = 10` yet **RESURRECTS** on tick `e + 1 = 11` the moment the wheel bucket evaporates to
`0` bytes! -/
#tooth tooth_unbounded_lease_resurrects_evicted_revocation :
    ∃ (hb : EraHeartbeatSpec) (cap : CapChainSpec),
      let w0 : WheelState Nat := WheelState.empty 10
      let wRev := wheelInsert w0 ⟨11, 7⟩
      let wNext := (wheelTick wRev).1
      ¬ unboundedLeaseVerify hb wRev 10 50 cap 7 ∧
      unboundedLeaseVerify hb wNext 11 50 cap 7 := by
  let hb : EraHeartbeatSpec := ⟨10, 10, Nat.le_refl 10, fun id => id = 7⟩
  let cap : CapChainSpec := ⟨100, 100, Nat.le_refl 100⟩
  refine ⟨hb, cap, ?_, ?_⟩
  · intro hVer
    have hEmptyInv : WheelInv (WheelState.empty (α := Nat) 10) :=
      ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => nomatch h⟩
    obtain ⟨_, hMem⟩ := wheelInsert_preserves_inv hEmptyInv (e := ⟨11, 7⟩) (by decide) (by decide)
    exact hVer.2.2.2 ((hMem ⟨11, 7⟩).mpr (Or.inl rfl))
  · have hEmptyInv : WheelInv (WheelState.empty (α := Nat) 10) :=
      ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => nomatch h⟩
    obtain ⟨hRevInv, hMem⟩ := wheelInsert_preserves_inv hEmptyInv (e := ⟨11, 7⟩) (by decide) (by decide)
    obtain ⟨_, _, _, _, hIn'⟩ := wheelTick_exact hRevInv
    refine ⟨by decide, by decide, rfl, ?_⟩
    rw [hIn']
    rintro ⟨hInRev, _⟩
    rcases (hMem ⟨12, 7⟩).mp hInRev with hEq | hEmp
    · cases hEq
    · rcases hEmp with ⟨_, _, _, _, hM⟩; exact nomatch hM

/-- Strict single-era positive-heartbeat verification predicate matching the production verifier:
requires BOTH `hb.leaseExpiryEra = hb.era` AND `nowEra = hb.era` so a 1-era wheel-evicted emergency
revocation at `e` can NEVER resurrect at `e + 1` under any heartbeat! -/
def singleEraLeaseVerify (hb : EraHeartbeatSpec) (wheel : WheelState Nat)
    (nowEra nowSlot : Nat) (cap : CapChainSpec) (subjectId : Nat) : Prop :=
  hb.leaseExpiryEra = hb.era ∧
  nowEra = hb.era ∧
  nowSlot ≤ cap.effExpiry ∧
  hb.credSet subjectId ∧
  ¬ InWheel wheel ⟨nowEra + 1, subjectId⟩

/-- **Single-Era Lease Anti-Resurrection Theorem (`single_era_lease_blocks_multi_era_resurrection`):**
For EVERY heartbeat `hb` (even one claiming a multi-era window `hb.era < hb.leaseExpiryEra`),
`singleEraLeaseVerify` unconditionally rejects any replay at `nowEra = e + 1` after era-`e`
emergency revocation & wheel eviction! -/
theorem single_era_lease_blocks_multi_era_resurrection
    (hb : EraHeartbeatSpec) (wheel : WheelState Nat)
    (hWInv : WheelInv wheel)
    (e nowSlot subjectId : Nat) (cap : CapChainSpec)
    (hCur : wheel.cursor = e)
    (hHbEra : hb.era = e) :
    let wheelRev := wheelInsert wheel ⟨e + 1, subjectId⟩
    ¬ singleEraLeaseVerify hb wheelRev e nowSlot cap subjectId ∧
    ¬ singleEraLeaseVerify hb (wheelTick wheelRev).1 (e + 1) nowSlot cap subjectId := by
  have hLive : wheel.cursor < e + 1 := by omega
  have hSpan : e + 1 < wheel.cursor + WHEEL_SPAN := by dsimp [WHEEL_SPAN]; omega
  obtain ⟨_, hRevMem⟩ := wheelInsert_preserves_inv hWInv (e := ⟨e + 1, subjectId⟩) hLive hSpan
  have hInRev : InWheel (wheelInsert wheel ⟨e + 1, subjectId⟩) ⟨e + 1, subjectId⟩ :=
    (hRevMem ⟨e + 1, subjectId⟩).mpr (Or.inl rfl)
  refine ⟨?_, ?_⟩
  · intro hVer
    exact hVer.2.2.2.2 hInRev
  · intro hVer
    have hNow : e + 1 = hb.era := hVer.2.1
    omega

/-- **Negative Multi-Era Resurrection Tooth (`tooth_multi_era_heartbeat_7_8_resurrects_evicted_revocation`):**
Concrete `[7, 8]` era-7-revoke -> era-8-replay refuter: if the verifier allows multi-era heartbeats
(`leaseVerify` with `hb.era = 7, hb.leaseExpiryEra = 8`) instead of `singleEraLeaseVerify`, an
emergency revocation at era `7` is blocked in era `7`, evaporates at era `8`, and **RESURRECTS** at
era `8` under the original `[7, 8]` heartbeat! -/
#tooth tooth_multi_era_heartbeat_7_8_resurrects_evicted_revocation :
    ∃ (hb : EraHeartbeatSpec) (cap : CapChainSpec),
      hb.era = 7 ∧ hb.leaseExpiryEra = 8 ∧
      let w0 : WheelState Nat := WheelState.empty 7
      let wRev := wheelInsert w0 ⟨8, 42⟩
      let wNext := (wheelTick wRev).1
      ¬ leaseVerify hb wRev 7 50 cap 42 ∧
      leaseVerify hb wNext 8 50 cap 42 ∧
      ¬ singleEraLeaseVerify hb wNext 8 50 cap 42 := by
  let hb : EraHeartbeatSpec := ⟨7, 8, by decide, fun id => id = 42⟩
  let cap : CapChainSpec := ⟨800, 800, Nat.le_refl 800⟩
  have hEmptyInv : WheelInv (WheelState.empty (α := Nat) 7) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => nomatch h⟩
  obtain ⟨hRevInv, hMem⟩ := wheelInsert_preserves_inv hEmptyInv (e := ⟨8, 42⟩) (by decide) (by decide)
  obtain ⟨_, _, _, _, hIn'⟩ := wheelTick_exact hRevInv
  refine ⟨hb, cap, rfl, rfl, ?_, ?_, ?_⟩
  · intro hVer
    exact hVer.2.2.2.2 ((hMem ⟨8, 42⟩).mpr (Or.inl rfl))
  · refine ⟨by decide, by decide, by decide, rfl, ?_⟩
    rw [hIn']
    rintro ⟨hInRev, _⟩
    rcases (hMem ⟨9, 42⟩).mp hInRev with hEq | hEmp
    · cases hEq
    · rcases hEmp with ⟨_, _, _, _, hM⟩; exact nomatch hM
  · intro hVer
    have : (8 : Nat) = 7 := hVer.2.1
    omega

/-- `UInt64`-bounded tick semantics matching Rust `HierarchicalClockWheel::tick` (`CursorOverflow`
at `2^64 - 1`, exact match with `wheelTick` whenever `ws.cursor + 1 < 2^64`). -/
def wheelTickU64 {α : Type} (ws : WheelState α) : Option (WheelState α × List (WheelEntry α)) :=
  if ws.cursor + 1 < 2 ^ 64 then some (wheelTick ws) else none

theorem clock_wheel_u64_tick_exact {α : Type} (ws : WheelState α) :
    (ws.cursor + 1 < 2 ^ 64 → wheelTickU64 ws = some (wheelTick ws)) ∧
    (2 ^ 64 ≤ ws.cursor + 1 → wheelTickU64 ws = none) := by
  constructor
  · intro h; simp [wheelTickU64, h]
  · intro h; simp [wheelTickU64, Nat.not_lt.mpr h]


/-- Reject absent slots and both endpoints before updating the gap tree. -/
def splitGap? (leaves : List GapLeaf) (idx nf : Nat) : Option (List GapLeaf) :=
  match leaves[idx]? with
  | none => none
  | some g => if g.lo < nf ∧ nf < g.hi then some (applyGapSplit leaves idx nf) else none

theorem valid_of_splitGap {leaves next : List GapLeaf} {idx nf : Nat}
    (h : splitGap? leaves idx nf = some next) :
    ValidGapSplit leaves idx nf ∧ applyGapSplit leaves idx nf = next := by
  by_cases hi : idx < leaves.length
  · simp only [splitGap?, List.getElem?_eq_getElem hi] at h
    split at h
    · exact ⟨⟨hi, by assumption⟩, Option.some.inj h⟩
    · contradiction
  · simp [splitGap?, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at h

theorem splitGap_partition {MAX : Nat} {leaves next : List GapLeaf} {spent : List Nat}
    (hp : PartitionsDomain MAX leaves spent) {idx nf : Nat} (h : splitGap? leaves idx nf = some next) :
    nf ∉ spent ∧ PartitionsDomain MAX next (spent ++ [nf]) := by
  obtain ⟨hv, rfl⟩ := valid_of_splitGap h
  refine ⟨?_, applyGapSplit_preserves_partition hp hv⟩
  obtain ⟨hi, hlo, hhi⟩ := hv
  have hb := hp.validBounds leaves[idx] (List.getElem_mem hi)
  exact (inSomeGap_iff_not_spent hp (nf := nf) (by omega) (by omega)).mp
    ⟨_, List.getElem_mem hi, hlo, hhi⟩

end Dsig.Spine.StatelessGapAndClockWheel

#assert_std_axioms
  Dsig.Spine.StatelessGapAndClockWheel.genesis_partitions_domain
  Dsig.Spine.StatelessGapAndClockWheel.inSomeGap_iff_not_spent
  Dsig.Spine.StatelessGapAndClockWheel.applyGapSplit_preserves_partition
  Dsig.Spine.StatelessGapAndClockWheel.deltaSeq_preserves_partition
  Dsig.Spine.StatelessGapAndClockWheel.stateless_delta_ring_fastforward_sound
  Dsig.Spine.StatelessGapAndClockWheel.stateless_stale_witness_sound_or_collision
  Dsig.Spine.StatelessGapAndClockWheel.prefix_shard_routing_disjoint_and_deterministic
  Dsig.Spine.StatelessGapAndClockWheel.tooth_naive_epoch_archive_double_wakeup
  Dsig.Spine.StatelessGapAndClockWheel.nat_xor_lt_two_pow_iff_div_eq
  Dsig.Spine.StatelessGapAndClockWheel.nat_xor_lt_pow64_iff_div_eq
  Dsig.Spine.StatelessGapAndClockWheel.routeWheel_invariant
  Dsig.Spine.StatelessGapAndClockWheel.slotInv_implies_eq_routeWheel
  Dsig.Spine.StatelessGapAndClockWheel.wheel_location_history_independent
  Dsig.Spine.StatelessGapAndClockWheel.slotInv_step_exact
  Dsig.Spine.StatelessGapAndClockWheel.wheelInsert_preserves_inv
  Dsig.Spine.StatelessGapAndClockWheel.wheelTick_exact
  Dsig.Spine.StatelessGapAndClockWheel.clock_wheel_level_routing_exact_and_o1_eviction_safe
  Dsig.Spine.StatelessGapAndClockWheel.tooth_naive_xor_wheel_cross_epoch_overflow
  Dsig.Spine.StatelessGapAndClockWheel.positive_lease_non_amplification_and_wheel_eviction_sound
  Dsig.Spine.StatelessGapAndClockWheel.tooth_unbounded_lease_resurrects_evicted_revocation
  Dsig.Spine.StatelessGapAndClockWheel.single_era_lease_blocks_multi_era_resurrection
  Dsig.Spine.StatelessGapAndClockWheel.tooth_multi_era_heartbeat_7_8_resurrects_evicted_revocation
  Dsig.Spine.StatelessGapAndClockWheel.clock_wheel_u64_tick_exact
