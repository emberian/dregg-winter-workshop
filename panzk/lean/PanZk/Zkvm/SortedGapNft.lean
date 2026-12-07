/-!
# `PanZk.Zkvm.SortedGapNft` — Run-Grouped Multi-Insert Sorted-Gap Nullifier Tree Soundness

When a block producer inserts `B` sorted nullifiers `nf₀ < nf₁ < ... < nf_{B-1}` into the global
Sorted-Gap Nullifier Tree (leaves `(lo, hi)` partitioning `(0, MAX)` with `MAX = 2^400 - 1` for
`Digest50` `TurboShake12`), `m ≥ 2` nullifiers in the same block can land inside the **same**
pre-state gap `(lo, hi)`.

This module formalizes and proves (with `0 sorry`, `0` custom axioms, `0 native_decide`):
1. `GapLeaf`, `PartitionsDomain`, `applyRun`, and `applyRunGroupedBatch` (in-place split of
   `(lo, hi)` to `(lo, nf₀)` + monotonic tail appends `(nf₀, nf₁), ..., (nf_{m-1}, hi)`).
2. `batch_insert_preserves_partition`: applying a valid run-grouped batch preserves
   `PartitionsDomain`, ensures every inserted nullifier is strictly fresh (`0 < nf < MAX`,
   `nf ∉ spent`), guarantees pairwise distinctness (`Nodup`), and updates the spent set to
   `spent ++ batchNullifiers runs`.
3. `batch_insert_sound_or_collision`: constructive `ValidFreshBatch ⊕ MerkleCollision` theorem
   over an arbitrary depth-`d` binary Merkle tree `(HLeaf, HNode)`, with direct corollaries
   `no_already_spent_without_collision` and `no_duplicate_nullifier_without_collision`.
4. Negative separation teeth:
   * `naive_1to1_fails_same_gap_completeness`: naive 1-to-1 independent leaf update fails
     completeness (sequential replay rejects) or corrupts `PartitionsDomain` (blind overwrite)
     when 2 honest txs fall in the same pre-state gap, whereas `applyRunGroupedBatch` succeeds.
   * `boundary_eq_allows_double_spend`: weakening `lo < nf` to `lo ≤ nf` permits re-spending an
     already-spent boundary nullifier `nf = 10 ∈ spent`, whereas strict `ChainInGap` rejects it
     across every leaf.
-/

namespace PanZk.Zkvm.SortedGapNft

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## 1. Domain, Gap Leaves, Strict Ordering, and Global Partition Invariant -/

/-- Concrete 400-bit maximum sentinel key `2^400 - 1` matching `Digest50`. -/
def MAX_400 : Nat := 2 ^ 400 - 1

/-- A leaf `(lo, hi)` of the Sorted-Gap Nullifier Tree. -/
structure GapLeaf where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Distinguished empty tail slot `(0, 0)` (never live, since `¬ (0 < 0)`). -/
def GapLeaf.empty : GapLeaf := ⟨0, 0⟩

/-- A leaf is live iff `lo < hi`. -/
def GapLeaf.isLive (g : GapLeaf) : Prop := g.lo < g.hi

/-- Strictly ascending list of natural numbers (`a₀ < a₁ < ... < a_{k-1}`). -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictSorted (b :: rest)

theorem strictSorted_lt_of_mem {a : Nat} :
    ∀ {xs : List Nat}, StrictSorted (a :: xs) → ∀ x ∈ xs, a < x
  | [], _, _, h => nomatch h
  | [b], h, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact h.1
  | b :: c :: rest, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · have hab : a < b := h.1
      have hbc : b < x := strictSorted_lt_of_mem h.2 x hmem
      omega

theorem strictSorted_nodup : ∀ {xs : List Nat}, StrictSorted xs → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | a :: b :: rest, h => by
    rw [List.nodup_cons]
    refine ⟨?_, strictSorted_nodup h.2⟩
    intro hmem
    have hlt := strictSorted_lt_of_mem h a hmem
    omega

theorem strictSorted_append :
    ∀ {xs ys : List Nat}, StrictSorted xs → StrictSorted ys →
      (∀ x ∈ xs, ∀ y ∈ ys, x < y) → StrictSorted (xs ++ ys)
  | [], _, _, hys, _ => hys
  | [a], [], _, _, _ => trivial
  | [a], b :: rest, _, hys, hlt => by
    exact ⟨hlt a List.mem_cons_self b List.mem_cons_self, hys⟩
  | a :: b :: rest, ys, hxs, hys, hlt => by
    refine ⟨hxs.1, strictSorted_append hxs.2 hys ?_⟩
    intro x hx y hy
    exact hlt x (List.mem_cons_of_mem _ hx) y hy

/-- Non-empty strictly ascending chain `lo < nf₀ < ... < nf_{m-1} < hi`. -/
def ChainInGap (lo hi : Nat) (nfs : List Nat) : Prop :=
  nfs ≠ [] ∧ StrictSorted nfs ∧ ∀ x ∈ nfs, lo < x ∧ x < hi

/-- Monotonic tail leaves appended when splitting `(lo, hi)` at non-empty `nfs = [nf₀, ..., nf_{m-1}]`:
    `[(nf₀, nf₁), ..., (nf_{m-2}, nf_{m-1}), (nf_{m-1}, hi)]`. -/
def splitGapTail (hi : Nat) : List Nat → List GapLeaf
  | [] => []
  | [a] => [⟨a, hi⟩]
  | a :: b :: rest => ⟨a, b⟩ :: splitGapTail hi (b :: rest)

theorem splitGapTail_length (hi : Nat) : ∀ nfs : List Nat, (splitGapTail hi nfs).length = nfs.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [splitGapTail, List.length_cons]
    exact congrArg Nat.succ (splitGapTail_length hi (b :: rest))

theorem splitGapTail_bounds {lo hi : Nat} :
    ∀ {nfs : List Nat}, StrictSorted nfs → (∀ x ∈ nfs, lo < x ∧ x < hi) →
      ∀ g ∈ splitGapTail hi nfs, lo < g.lo ∧ g.lo < g.hi ∧ g.hi ≤ hi
  | [], _, _, _, hg => nomatch hg
  | [a], _, hbd, g, hg => by
    simp only [splitGapTail, List.mem_singleton] at hg
    subst hg
    have ha := hbd a List.mem_cons_self
    exact ⟨ha.1, ha.2, Nat.le_refl hi⟩
  | a :: b :: rest, hss, hbd, g, hg => by
    simp only [splitGapTail, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · have ha := hbd a List.mem_cons_self
      have hb := hbd b (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨ha.1, hss.1, Nat.le_of_lt hb.2⟩
    · exact splitGapTail_bounds hss.2 (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) g hmem

theorem splitGapTail_lo_mem (hi : Nat) :
    ∀ (nfs : List Nat) (x : Nat), (∃ g ∈ splitGapTail hi nfs, g.lo = x) ↔ x ∈ nfs
  | [], x => by simp [splitGapTail]
  | [a], x => by
    constructor
    · rintro ⟨g, hg, hlo⟩
      simp only [splitGapTail, List.mem_singleton] at hg
      subst hg
      simp only [List.mem_singleton]
      exact hlo.symm
    · intro hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨⟨x, hi⟩, List.mem_cons_self, rfl⟩
  | a :: b :: rest, x => by
    constructor
    · rintro ⟨g, hg, hlo⟩
      rcases List.mem_cons.mp (by simpa [splitGapTail] using hg) with rfl | hmem
      · exact List.mem_cons.mpr (Or.inl hlo.symm)
      · exact List.mem_cons_of_mem a ((splitGapTail_lo_mem hi (b :: rest) x).mp ⟨g, hmem, hlo⟩)
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨⟨x, b⟩, by simp [splitGapTail], rfl⟩
      · rcases (splitGapTail_lo_mem hi (b :: rest) x).mpr hmem with ⟨g, hg, hlo⟩
        exact ⟨g, by simp [splitGapTail, hg], hlo⟩

theorem splitGapTail_ordered {lo hi : Nat} :
    ∀ {nfs : List Nat}, StrictSorted nfs → (∀ x ∈ nfs, lo < x ∧ x < hi) →
      ∀ (i j : Nat) (hi_i : i < (splitGapTail hi nfs).length) (hi_j : j < (splitGapTail hi nfs).length),
        i < j → (splitGapTail hi nfs)[i].hi ≤ (splitGapTail hi nfs)[j].lo
  | [], _, _, _, _, hi_i, _, _ => nomatch hi_i
  | [_], _, _, i, j, hi_i, hi_j, hij => by
    simp [splitGapTail] at hi_i hi_j
    omega
  | a :: b :: rest, hss, hbd, 0, j + 1, _, hi_j, _ => by
    have hj' : j < (splitGapTail hi (b :: rest)).length := by
      simp only [splitGapTail, List.length_cons] at hi_j
      omega
    have hmem : (splitGapTail hi (b :: rest))[j]'hj' ∈ splitGapTail hi (b :: rest) := List.getElem_mem hj'
    have hlo_mem : ((splitGapTail hi (b :: rest))[j]'hj').lo ∈ b :: rest :=
      (splitGapTail_lo_mem hi (b :: rest) _).mp ⟨_, hmem, rfl⟩
    simp only [splitGapTail, List.getElem_cons_zero, List.getElem_cons_succ]
    rcases List.mem_cons.mp hlo_mem with heq | htail
    · omega
    · exact Nat.le_of_lt (strictSorted_lt_of_mem hss.2 _ htail)
  | a :: b :: rest, hss, hbd, i + 1, j + 1, hi_i, hi_j, hij => by
    simp only [splitGapTail, List.getElem_cons_succ]
    exact splitGapTail_ordered hss.2 (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) i j
      (by simp [splitGapTail] at hi_i; omega) (by simp [splitGapTail] at hi_j; omega) (by omega)
  | _ :: _ :: _, _, _, _ + 1, 0, _, _, hij => nomatch hij
  | _ :: _ :: _, _, _, 0, 0, _, _, hij => nomatch hij

theorem splitGapTail_covers {hi : Nat} :
    ∀ (a : Nat) (rest : List Nat), StrictSorted (a :: rest) → (∀ x ∈ a :: rest, x < hi) →
      ∀ x : Nat, a ≤ x → x < hi →
        x ∈ (a :: rest) ∨ ∃ g ∈ splitGapTail hi (a :: rest), g.lo < x ∧ x < g.hi
  | a, [], _, _, x, hax, hxhi => by
    by_cases hxa : x = a
    · exact Or.inl (by simp [hxa])
    · exact Or.inr ⟨⟨a, hi⟩, List.mem_cons_self, by dsimp only; omega, hxhi⟩
  | a, b :: rest, hss, hbd, x, hax, hxhi => by
    by_cases hxa : x = a
    · exact Or.inl (by simp [hxa])
    · by_cases hxb : x < b
      · exact Or.inr ⟨⟨a, b⟩, List.mem_cons_self, by dsimp only; omega, hxb⟩
      · rcases splitGapTail_covers b rest hss.2 (fun z hz => hbd z (List.mem_cons_of_mem _ hz)) x (by omega) hxhi with
          hmem | ⟨g, hg, hlo, hhi⟩
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hlo, hhi⟩

/-- Global partition invariant of the Sorted-Gap Nullifier Tree over `(0, MAX)`. -/
structure PartitionsDomain (MAX : Nat) (leaves : List GapLeaf) (spent : List Nat) : Prop where
  /-- Every leaf is a live sub-interval `lo < hi ≤ MAX`. -/
  validBounds : ∀ g ∈ leaves, g.lo < g.hi ∧ g.hi ≤ MAX
  /-- Distinct leaf slots hold pairwise disjoint intervals (`hi_i ≤ lo_j ∨ hi_j ≤ lo_i`). -/
  pairwiseDisjoint : ∀ (i j : Nat) (hi : i < leaves.length) (hj : j < leaves.length),
    i ≠ j → leaves[i].hi ≤ leaves[j].lo ∨ leaves[j].hi ≤ leaves[i].lo
  /-- Spent nullifiers are the exact internal `lo` boundaries in `(0, MAX)`. -/
  spentIffLo : ∀ x : Nat, x ∈ spent ↔ (0 < x ∧ x < MAX ∧ ∃ g ∈ leaves, g.lo = x)
  /-- Every key `x ∈ (0, MAX)` is either already spent or strictly inside some gap leaf. -/
  coversDomain : ∀ x : Nat, 0 < x → x < MAX → x ∈ spent ∨ ∃ g ∈ leaves, g.lo < x ∧ x < g.hi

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
    intro hx0 _ ⟨g, hg, hlo⟩
    simp only [List.mem_singleton] at hg
    subst hg
    dsimp only at hlo
    omega
  coversDomain := by
    intro x hx0 hxM
    exact Or.inr ⟨⟨0, MAX⟩, List.mem_cons_self, hx0, hxM⟩

/-- Under `PartitionsDomain`, any `x` strictly inside any leaf `(lo, hi)` is NOT in `spent`. -/
theorem spent_not_in_any_gap {MAX : Nat} {leaves : List GapLeaf} {spent : List Nat}
    (hP : PartitionsDomain MAX leaves spent) {g : GapLeaf} (hg : g ∈ leaves)
    {x : Nat} (hlo : g.lo < x) (hhi : x < g.hi) : x ∉ spent := by
  intro hxSpent
  rcases (hP.spentIffLo x).mp hxSpent with ⟨_, _, g', hg', hg'lo⟩
  rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hg' with ⟨j, hj, rfl⟩
  by_cases hij : i = j
  · subst hij; omega
  · have hgb := hP.validBounds leaves[j] (List.getElem_mem hj)
    rcases hP.pairwiseDisjoint i j hi hj hij with h1 | h2 <;> omega

/-- Under `PartitionsDomain`, at most one leaf slot can contain a given `x`. -/
theorem unique_containing_gap {MAX : Nat} {leaves : List GapLeaf} {spent : List Nat}
    (hP : PartitionsDomain MAX leaves spent)
    {i j : Nat} (hi : i < leaves.length) (hj : j < leaves.length) {x : Nat}
    (h1 : leaves[i].lo < x ∧ x < leaves[i].hi)
    (h2 : leaves[j].lo < x ∧ x < leaves[j].hi) : i = j := by
  by_cases hij : i = j
  · exact hij
  · rcases hP.pairwiseDisjoint i j hi hj hij with hle | hle <;> omega

/-! ## 2. Run-Grouped Multi-Insert & `batch_insert_preserves_partition` -/

/-- One contiguous run of sorted nullifiers targeting a single gap slot. -/
structure GapRun where
  slot : Nat
  nfs : List Nat
  deriving DecidableEq, Repr

/-- Apply one run-grouped split to `leaves`: update `slot` in-place from `(lo, hi)` to `(lo, nf₀)`
    and append `(nf₀, nf₁), ..., (nf_{m-1}, hi)` at the monotonic tree tail. -/
def applyRun (leaves : List GapLeaf) (run : GapRun) : List GapLeaf :=
  match run.nfs with
  | [] => leaves
  | nf0 :: rest =>
    match leaves[run.slot]? with
    | none => leaves
    | some g => leaves.set run.slot ⟨g.lo, nf0⟩ ++ splitGapTail g.hi (nf0 :: rest)

/-- Apply a list of runs sequentially. -/
def applyRunGroupedBatch (leaves : List GapLeaf) : List GapRun → List GapLeaf
  | [] => leaves
  | r :: rs => applyRunGroupedBatch (applyRun leaves r) rs

/-- Flattened list of all nullifiers inserted by a run-grouped batch. -/
def batchNullifiers (runs : List GapRun) : List Nat :=
  runs.flatMap GapRun.nfs

/-- Local validity of a single run against the current `leaves` table. -/
def ValidRunOn (leaves : List GapLeaf) (run : GapRun) : Prop :=
  ∃ hs : run.slot < leaves.length, ChainInGap leaves[run.slot].lo leaves[run.slot].hi run.nfs

/-- Sequential validity of a run-grouped batch against `leaves`. -/
inductive ValidRunBatch : List GapLeaf → List GapRun → Prop where
  | nil (leaves : List GapLeaf) : ValidRunBatch leaves []
  | cons (leaves : List GapLeaf) (r : GapRun) (rs : List GapRun) :
      ValidRunOn leaves r → ValidRunBatch (applyRun leaves r) rs → ValidRunBatch leaves (r :: rs)

theorem applyRun_preserves_partition {MAX : Nat} {leaves : List GapLeaf} {spent : List Nat}
    {run : GapRun}
    (hP : PartitionsDomain MAX leaves spent)
    (hRun : ValidRunOn leaves run) :
    PartitionsDomain MAX (applyRun leaves run) (spent ++ run.nfs) ∧
    (∀ x ∈ run.nfs, 0 < x ∧ x < MAX ∧ x ∉ spent) ∧
    run.nfs.Nodup := by
  rcases hRun with ⟨hs, hNe, hSs, hBd⟩
  cases hnfs : run.nfs with
  | nil => exact absurd hnfs hNe
  | cons nf0 rest =>
    rw [hnfs] at hSs hBd
    let g := leaves[run.slot]
    have hgLo : g.lo = leaves[run.slot].lo := rfl
    have hgHi : g.hi = leaves[run.slot].hi := rfl
    have hgMem : g ∈ leaves := List.getElem_mem hs
    have hgBnd : g.lo < g.hi ∧ g.hi ≤ MAX := hP.validBounds g hgMem
    have hnf0 : g.lo < nf0 ∧ nf0 < g.hi := hBd nf0 List.mem_cons_self
    have hApplyEq :
        applyRun leaves run = leaves.set run.slot ⟨g.lo, nf0⟩ ++ splitGapTail g.hi (nf0 :: rest) := by
      simp [applyRun, hnfs, hs, g]
    have hTailBnd := splitGapTail_bounds (lo := g.lo) (hi := g.hi) hSs hBd
    have hTailOrd := splitGapTail_ordered (lo := g.lo) (hi := g.hi) hSs hBd
    have hFresh : ∀ x ∈ nf0 :: rest, 0 < x ∧ x < MAX ∧ x ∉ spent := by
      intro x hx
      have hxb : g.lo < x ∧ x < g.hi := hBd x hx
      exact ⟨by omega, by omega, spent_not_in_any_gap hP hgMem hxb.1 hxb.2⟩
    refine ⟨?_, hFresh, strictSorted_nodup hSs⟩
    rw [hApplyEq]
    let headL := leaves.set run.slot ⟨g.lo, nf0⟩
    let tailL := splitGapTail g.hi (nf0 :: rest)
    have hHeadLen : headL.length = leaves.length := List.length_set
    have hHeadGet : ∀ (k : Nat) (hk : k < headL.length),
        headL[k] = if k = run.slot then ⟨g.lo, nf0⟩ else leaves[k]'(by omega) := by
      intro k hk
      by_cases hks : k = run.slot
      · subst hks; simp [headL]
      · simp only [hks, ↓reduceIte, headL, List.getElem_set_ne (Ne.symm hks)]
    refine ⟨?validBounds, ?pairwiseDisjoint, ?spentIffLo, ?coversDomain⟩
    case validBounds =>
      intro leaf hleaf
      rcases List.mem_append.mp hleaf with hInHead | hInTail
      · rcases List.getElem_of_mem hInHead with ⟨k, hk, rfl⟩
        rw [hHeadGet k hk]
        by_cases hks : k = run.slot
        · simp only [hks, ↓reduceIte]; exact ⟨hnf0.1, by omega⟩
        · simp only [hks, ↓reduceIte]; exact hP.validBounds _ (List.getElem_mem _)
      · have tb := hTailBnd leaf hInTail
        exact ⟨tb.2.1, by omega⟩
    case pairwiseDisjoint =>
      intro i j hi hj hne
      have hiSum : i < headL.length + tailL.length := by simpa [headL, tailL, List.length_append] using hi
      have hjSum : j < headL.length + tailL.length := by simpa [headL, tailL, List.length_append] using hj
      by_cases hiH : i < headL.length
      · by_cases hjH : j < headL.length
        · rw [List.getElem_append_left hiH, List.getElem_append_left hjH,
            hHeadGet i hiH, hHeadGet j hjH]
          by_cases his : i = run.slot
          · have hjs : j ≠ run.slot := by omega
            simp only [his, hjs, ↓reduceIte]
            rcases hP.pairwiseDisjoint run.slot j hs (by omega) (by omega) with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · by_cases hjs : j = run.slot
            · simp only [his, hjs, ↓reduceIte]
              rcases hP.pairwiseDisjoint i run.slot (by omega) hs (by omega) with h1 | h2
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
            · simp only [his, hjs, ↓reduceIte]
              exact hP.pairwiseDisjoint i j (by omega) (by omega) hne
        · rw [List.getElem_append_left hiH, List.getElem_append_right (Nat.le_of_not_lt hjH),
            hHeadGet i hiH]
          have hjT : j - headL.length < tailL.length := by omega
          have hTMem : (splitGapTail g.hi (nf0 :: rest))[j - headL.length]'hjT ∈ splitGapTail g.hi (nf0 :: rest) :=
            List.getElem_mem hjT
          have hTLoMem : ((splitGapTail g.hi (nf0 :: rest))[j - headL.length]'hjT).lo ∈ nf0 :: rest :=
            (splitGapTail_lo_mem g.hi (nf0 :: rest) _).mp ⟨_, hTMem, rfl⟩
          have hTB := hTailBnd _ hTMem
          by_cases his : i = run.slot
          · simp only [his, ↓reduceIte]
            rcases List.mem_cons.mp hTLoMem with hEq | hMemRest
            · exact Or.inl (by omega)
            · have hlt := strictSorted_lt_of_mem hSs _ hMemRest
              exact Or.inl (by omega)
          · simp only [his, ↓reduceIte]
            rcases hP.pairwiseDisjoint i run.slot (by omega) hs his with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
      · by_cases hjH : j < headL.length
        · rw [List.getElem_append_right (Nat.le_of_not_lt hiH), List.getElem_append_left hjH,
            hHeadGet j hjH]
          have hiT : i - headL.length < tailL.length := by omega
          have hTMem : (splitGapTail g.hi (nf0 :: rest))[i - headL.length]'hiT ∈ splitGapTail g.hi (nf0 :: rest) :=
            List.getElem_mem hiT
          have hTLoMem : ((splitGapTail g.hi (nf0 :: rest))[i - headL.length]'hiT).lo ∈ nf0 :: rest :=
            (splitGapTail_lo_mem g.hi (nf0 :: rest) _).mp ⟨_, hTMem, rfl⟩
          have hTB := hTailBnd _ hTMem
          by_cases hjs : j = run.slot
          · simp only [hjs, ↓reduceIte]
            rcases List.mem_cons.mp hTLoMem with hEq | hMemRest
            · exact Or.inr (by omega)
            · have hlt := strictSorted_lt_of_mem hSs _ hMemRest
              exact Or.inr (by omega)
          · simp only [hjs, ↓reduceIte]
            rcases hP.pairwiseDisjoint run.slot j hs (by omega) (Ne.symm hjs) with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
        · rw [List.getElem_append_right (Nat.le_of_not_lt hiH),
            List.getElem_append_right (Nat.le_of_not_lt hjH)]
          have hi' : i - headL.length < tailL.length := by omega
          have hj' : j - headL.length < tailL.length := by omega
          by_cases hij : i - headL.length < j - headL.length
          · exact Or.inl (hTailOrd _ _ hi' hj' hij)
          · exact Or.inr (hTailOrd _ _ hj' hi' (by omega))
    case spentIffLo =>
      intro x
      rw [List.mem_append, hP.spentIffLo x]
      constructor
      · rintro (⟨hx0, hxM, leaf, hleaf, rfl⟩ | hxNfs)
        · refine ⟨hx0, hxM, ?_⟩
          rcases List.getElem_of_mem hleaf with ⟨k, hk, rfl⟩
          have hkH : k < headL.length := by omega
          by_cases hks : k = run.slot
          · have hEqSlot : headL[k]'hkH = ⟨g.lo, nf0⟩ := by rw [hHeadGet k hkH]; simp [hks]
            have hMemHead : (⟨g.lo, nf0⟩ : GapLeaf) ∈ headL := hEqSlot ▸ List.getElem_mem hkH
            have hLoEq : (⟨g.lo, nf0⟩ : GapLeaf).lo = leaves[k].lo := by
              subst hks; exact hgLo
            exact ⟨⟨g.lo, nf0⟩, List.mem_append_left _ hMemHead, hLoEq⟩
          · have hEqOther : headL[k]'hkH = leaves[k] := by rw [hHeadGet k hkH]; simp [hks]
            have hMemHead : leaves[k] ∈ headL := hEqOther ▸ List.getElem_mem hkH
            exact ⟨leaves[k], List.mem_append_left _ hMemHead, rfl⟩
        · have hxF := hFresh x hxNfs
          rcases (splitGapTail_lo_mem g.hi (nf0 :: rest) x).mpr hxNfs with ⟨leaf, hleaf, hlo⟩
          exact ⟨hxF.1, hxF.2.1, leaf, List.mem_append_right _ hleaf, hlo⟩
      · rintro ⟨hx0, hxM, leaf, hleaf, hlo⟩
        rcases List.mem_append.mp hleaf with hInHead | hInTail
        · left
          refine ⟨hx0, hxM, ?_⟩
          rcases List.getElem_of_mem hInHead with ⟨k, hk, rfl⟩
          have hkH : k < headL.length := by simpa [headL] using hk
          rw [hHeadGet k hkH] at hlo
          by_cases hks : k = run.slot
          · simp only [hks, ↓reduceIte] at hlo
            exact ⟨g, hgMem, hlo⟩
          · simp only [hks, ↓reduceIte] at hlo
            exact ⟨leaves[k]'(by omega), List.getElem_mem _, hlo⟩
        · right
          exact (splitGapTail_lo_mem g.hi (nf0 :: rest) x).mp ⟨leaf, hInTail, hlo⟩
    case coversDomain =>
      intro x hx0 hxM
      rcases hP.coversDomain x hx0 hxM with hxSpent | ⟨leaf, hleaf, hlo, hhi⟩
      · exact Or.inl (List.mem_append_left _ hxSpent)
      · rcases List.getElem_of_mem hleaf with ⟨k, hk, rfl⟩
        have hkH : k < headL.length := by omega
        by_cases hks : k = run.slot
        · have hEqSlot : headL[k]'hkH = ⟨g.lo, nf0⟩ := by rw [hHeadGet k hkH]; simp [hks]
          have hMemHead : (⟨g.lo, nf0⟩ : GapLeaf) ∈ headL := hEqSlot ▸ List.getElem_mem hkH
          subst hks
          have hlo' : g.lo < x := hlo
          have hhi' : x < g.hi := hhi
          by_cases hlt0 : x < nf0
          · exact Or.inr ⟨⟨g.lo, nf0⟩, List.mem_append_left _ hMemHead, hlo', hlt0⟩
          · rcases splitGapTail_covers nf0 rest hSs (fun z hz => (hBd z hz).2) x (by omega) hhi' with
              hxNfs | ⟨tl, htl, htlo, hthi⟩
            · exact Or.inl (List.mem_append_right _ hxNfs)
            · exact Or.inr ⟨tl, List.mem_append_right _ htl, htlo, hthi⟩
        · have hEqOther : headL[k]'hkH = leaves[k] := by rw [hHeadGet k hkH]; simp [hks]
          have hMemHead : leaves[k] ∈ headL := hEqOther ▸ List.getElem_mem hkH
          exact Or.inr ⟨leaves[k], List.mem_append_left _ hMemHead, hlo, hhi⟩

/-- **Main Partition Preservation Theorem (`batch_insert_preserves_partition`).**
Applying any valid run-grouped batch `runs` to a tree satisfying `PartitionsDomain MAX leaves spent`:
1. Preserves `PartitionsDomain MAX (applyRunGroupedBatch leaves runs) (spent ++ batchNullifiers runs)`.
2. Guarantees every inserted nullifier is strictly within `(0, MAX)` and was NOT previously in `spent`.
3. Guarantees all inserted nullifiers across the entire batch are pairwise distinct (`Nodup`). -/
theorem batch_insert_preserves_partition {MAX : Nat} {leaves : List GapLeaf} {spent : List Nat}
    {runs : List GapRun}
    (hP : PartitionsDomain MAX leaves spent)
    (hBatch : ValidRunBatch leaves runs) :
    PartitionsDomain MAX (applyRunGroupedBatch leaves runs) (spent ++ batchNullifiers runs) ∧
    (∀ x ∈ batchNullifiers runs, 0 < x ∧ x < MAX ∧ x ∉ spent) ∧
    (batchNullifiers runs).Nodup := by
  induction hBatch generalizing spent with
  | nil leaves =>
    simp [applyRunGroupedBatch, batchNullifiers]
    exact hP
  | cons leaves r rs hRun hRest ih =>
    rcases applyRun_preserves_partition hP hRun with ⟨hP1, hFresh1, hNodup1⟩
    rcases ih hP1 with ⟨hP2, hFresh2, hNodup2⟩
    simp only [applyRunGroupedBatch, batchNullifiers, List.flatMap_cons]
    rw [List.append_assoc] at hP2
    refine ⟨hP2, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hFresh1 x hx1
      · have hf := hFresh2 x hx2
        exact ⟨hf.1, hf.2.1, fun hs => hf.2.2 (List.mem_append_left _ hs)⟩
    · rw [List.nodup_append]
      refine ⟨hNodup1, hNodup2, ?_⟩
      intro a ha b hb heq
      subst heq
      exact (hFresh2 a hb).2.2 (List.mem_append_right _ ha)

/-! ## 3. Binary Merkle Tree & Constructive `batch_insert_sound_or_collision` -/

/-- Explicit constructive hash collision witness for `(HLeaf, HNode)`. -/
inductive MerkleCollision {Digest : Type}
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) : Type where
  | leafCollision (g₁ g₂ : GapLeaf) (hne : g₁ ≠ g₂) (heq : HLeaf g₁ = HLeaf g₂)
  | nodeCollision (l₁ r₁ l₂ r₂ : Digest) (hne : (l₁, r₁) ≠ (l₂, r₂))
      (heq : HNode l₁ r₁ = HNode l₂ r₂)

/-- Full binary tree of depth `d` storing `2^d` [`GapLeaf`] entries. -/
inductive MTree : Nat → Type where
  | leaf (g : GapLeaf) : MTree 0
  | node {d : Nat} (l r : MTree d) : MTree (d + 1)
  deriving DecidableEq, Repr

/-- Read slot `idx` from `MTree d` (`idx < 2^d`; top bit selects `l` vs `r`). -/
def MTree.get : {d : Nat} → MTree d → Nat → GapLeaf
  | 0, .leaf g, _ => g
  | d + 1, .node l r, idx =>
    if idx / 2 ^ d % 2 = 1 then r.get (idx % 2 ^ d) else l.get (idx % 2 ^ d)

/-- Update slot `idx` in `MTree d` (`idx < 2^d`). -/
def MTree.set : {d : Nat} → MTree d → Nat → GapLeaf → MTree d
  | 0, .leaf _, _, g' => .leaf g'
  | d + 1, .node l r, idx, g' =>
    if idx / 2 ^ d % 2 = 1 then .node l (r.set (idx % 2 ^ d) g')
    else .node (l.set (idx % 2 ^ d) g') r

/-- Merkle root of `MTree d` under `(HLeaf, HNode)`. -/
def MTree.root {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) :
    {d : Nat} → MTree d → Digest
  | 0, .leaf g => HLeaf g
  | _ + 1, .node l r => HNode (l.root HLeaf HNode) (r.root HLeaf HNode)

/-- Evaluate a Merkle authentication path (top-to-bottom sibling list of length `d`). -/
def merkleEvalPath {Digest : Type} (HNode : Digest → Digest → Digest) :
    (d : Nat) → Nat → Digest → List Digest → Digest
  | 0, _, leafH, _ => leafH
  | _ + 1, _, leafH, [] => leafH
  | d + 1, idx, leafH, sib :: rest =>
    let child := merkleEvalPath HNode d (idx % 2 ^ d) leafH rest
    if idx / 2 ^ d % 2 = 1 then HNode sib child else HNode child sib

private theorem nat_div_mod_eq {d a b : Nat} (ha : a < 2 ^ (d + 1)) (hb : b < 2 ^ (d + 1))
    (hdiv : a / 2 ^ d % 2 = b / 2 ^ d % 2) (hmod : a % 2 ^ d = b % 2 ^ d) : a = b := by
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
  have haq : a / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hbq : b / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hqeq : a / 2 ^ d = b / 2 ^ d := by
    have ha0 : a / 2 ^ d % 2 = a / 2 ^ d := Nat.mod_eq_of_lt haq
    have hb0 : b / 2 ^ d % 2 = b / 2 ^ d := Nat.mod_eq_of_lt hbq
    omega
  rw [← Nat.div_add_mod a (2 ^ d), ← Nat.div_add_mod b (2 ^ d), hqeq, hmod]

theorem mtree_get_set_self : ∀ {d : Nat} (t : MTree d) (idx : Nat) (g : GapLeaf),
    (t.set idx g).get idx = g
  | 0, .leaf _, _, _ => rfl
  | d + 1, .node l r, idx, g => by
    unfold MTree.set MTree.get
    by_cases hbit : idx / 2 ^ d % 2 = 1
    · simp only [hbit, ↓reduceIte]; exact mtree_get_set_self r (idx % 2 ^ d) g
    · simp only [hbit, ↓reduceIte]; exact mtree_get_set_self l (idx % 2 ^ d) g

theorem mtree_get_set_ne : ∀ {d : Nat} (t : MTree d) {i j : Nat} (g : GapLeaf),
    i < 2 ^ d → j < 2 ^ d → i ≠ j → (t.set i g).get j = t.get j
  | 0, .leaf _, i, j, _, hi, hj, hne => by simp at hi hj; omega
  | d + 1, .node l r, i, j, g, hi, hj, hne => by
    have h2d : 0 < 2 ^ d := Nat.pow_pos (by omega)
    unfold MTree.set MTree.get
    by_cases hbi : i / 2 ^ d % 2 = 1
    · simp only [hbi, ↓reduceIte]
      by_cases hbj : j / 2 ^ d % 2 = 1
      · simp only [hbj, ↓reduceIte]
        have hmodNe : i % 2 ^ d ≠ j % 2 ^ d := fun hmod =>
          hne (nat_div_mod_eq hi hj (by omega) hmod)
        exact mtree_get_set_ne r g (Nat.mod_lt _ h2d) (Nat.mod_lt _ h2d) hmodNe
      · simp only [hbj, ↓reduceIte]
    · simp only [hbi, ↓reduceIte]
      by_cases hbj : j / 2 ^ d % 2 = 1
      · simp only [hbj, ↓reduceIte]
      · simp only [hbj, ↓reduceIte]
        have hmodNe : i % 2 ^ d ≠ j % 2 ^ d := fun hmod =>
          hne (nat_div_mod_eq hi hj (by omega) hmod)
        exact mtree_get_set_ne l g (Nat.mod_lt _ h2d) (Nat.mod_lt _ h2d) hmodNe

/-- Constructive witness that a Merkle path faithfully opens and updates slot `idx`. -/
structure PathUpdateOk {Digest : Type} (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    {d : Nat} (t : MTree d) (idx : Nat) (g : GapLeaf) (sibs : List Digest) : Type where
  leafEq : t.get idx = g
  updRoot : ∀ g' : GapLeaf, merkleEvalPath HNode d idx (HLeaf g') sibs = (t.set idx g').root HLeaf HNode

/-- **Constructive Merkle Path & Update Soundness (`merkle_path_update_sound_or_collision`).**
If a depth-`d` path authenticates leaf `g` at `idx` against `t.root`, then constructively either
`PathUpdateOk` (`t.get idx = g` AND re-evaluating the same sibling path on ANY `g'` produces
`(t.set idx g').root`), OR we exhibit an explicit `MerkleCollision HLeaf HNode`. -/
def merkle_path_update_sound_or_collision {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest) :
    ∀ {d : Nat} (t : MTree d) (idx : Nat) (g : GapLeaf) (sibs : List Digest),
      sibs.length = d →
      merkleEvalPath HNode d idx (HLeaf g) sibs = t.root HLeaf HNode →
      PathUpdateOk HLeaf HNode t idx g sibs ⊕ MerkleCollision HLeaf HNode
  | 0, .leaf t0, _, g, _, _, hEq =>
    if h : t0 = g then
      Sum.inl ⟨h, fun _ => rfl⟩
    else
      Sum.inr (.leafCollision t0 g h hEq.symm)
  | d + 1, .node l r, idx, g, [], hLen, _ => by simp at hLen
  | d + 1, .node l r, idx, g, sib :: rest, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    let child := merkleEvalPath HNode d (idx % 2 ^ d) (HLeaf g) rest
    let lRoot := l.root HLeaf HNode
    let rRoot := r.root HLeaf HNode
    by_cases hbit : idx / 2 ^ d % 2 = 1
    · have hNodeEq : HNode sib child = HNode lRoot rRoot := by
        simpa [merkleEvalPath, MTree.root, hbit, child, lRoot, rRoot] using hEq
      by_cases hPair : (sib, child) = (lRoot, rRoot)
      · have hSib : sib = lRoot := congrArg Prod.fst hPair
        have hChild : child = rRoot := congrArg Prod.snd hPair
        match merkle_path_update_sound_or_collision HLeaf HNode r (idx % 2 ^ d) g rest hLen hChild with
        | Sum.inr col => exact Sum.inr col
        | Sum.inl ⟨hGet, hUpd⟩ =>
          refine Sum.inl ⟨?_, ?_⟩
          · simp [MTree.get, hbit, hGet]
          · intro g'
            simp [merkleEvalPath, MTree.set, MTree.root, hbit, hSib, lRoot, hUpd g']
      · exact Sum.inr (.nodeCollision sib child lRoot rRoot hPair hNodeEq)
    · have hNodeEq : HNode child sib = HNode lRoot rRoot := by
        simpa [merkleEvalPath, MTree.root, hbit, child, lRoot, rRoot] using hEq
      by_cases hPair : (child, sib) = (lRoot, rRoot)
      · have hChild : child = lRoot := congrArg Prod.fst hPair
        have hSib : sib = rRoot := congrArg Prod.snd hPair
        match merkle_path_update_sound_or_collision HLeaf HNode l (idx % 2 ^ d) g rest hLen hChild with
        | Sum.inr col => exact Sum.inr col
        | Sum.inl ⟨hGet, hUpd⟩ =>
          refine Sum.inl ⟨?_, ?_⟩
          · simp [MTree.get, hbit, hGet]
          · intro g'
            simp [merkleEvalPath, MTree.set, MTree.root, hbit, hSib, rRoot, hUpd g']
      · exact Sum.inr (.nodeCollision child sib lRoot rRoot hPair hNodeEq)

/-- Active live leaf list stored in slots `0 .. nextFree - 1` of `MTree d`. -/
def MTree.activeLeaves {d : Nat} (t : MTree d) (nextFree : Nat) : List GapLeaf :=
  (List.range nextFree).map t.get

/-- Every unused tail slot `idx ∈ [nextFree, 2^d)` holds `GapLeaf.empty`. -/
def TailEmpty {d : Nat} (t : MTree d) (nextFree : Nat) : Prop :=
  ∀ idx : Nat, nextFree ≤ idx → idx < 2 ^ d → t.get idx = GapLeaf.empty

private theorem activeLeaves_length {d : Nat} (t : MTree d) (n : Nat) :
    (t.activeLeaves n).length = n := by
  simp [MTree.activeLeaves]

private theorem activeLeaves_getElem {d : Nat} (t : MTree d) (n : Nat) (k : Nat)
    (hk : k < (t.activeLeaves n).length) : (t.activeLeaves n)[k] = t.get k := by
  simp [MTree.activeLeaves]

private theorem activeLeaves_set_in_place {d : Nat} (t : MTree d) {nextFree slot : Nat}
    (g : GapLeaf) (hNext : nextFree ≤ 2 ^ d) (hSlot : slot < nextFree) :
    (t.set slot g).activeLeaves nextFree = (t.activeLeaves nextFree).set slot g := by
  apply List.ext_getElem
  · simp [MTree.activeLeaves]
  · intro i hi1 hi2
    have hiN : i < nextFree := by simpa [MTree.activeLeaves] using hi1
    rw [activeLeaves_getElem]
    by_cases his : i = slot
    · subst his
      rw [mtree_get_set_self, List.getElem_set_self]
    · rw [mtree_get_set_ne t g (by omega) (by omega) (Ne.symm his),
        List.getElem_set_ne (Ne.symm his), activeLeaves_getElem]

private theorem tailEmpty_set_in_place {d : Nat} (t : MTree d) {nextFree slot : Nat}
    (g : GapLeaf) (hNext : nextFree ≤ 2 ^ d) (hSlot : slot < nextFree)
    (hTail : TailEmpty t nextFree) : TailEmpty (t.set slot g) nextFree := by
  intro idx hge hlt
  rw [mtree_get_set_ne t g (by omega) hlt (by omega)]
  exact hTail idx hge hlt

private theorem activeLeaves_set_append {d : Nat} (t : MTree d) {nextFree : Nat}
    (g : GapLeaf) (hNext : nextFree < 2 ^ d) :
    (t.set nextFree g).activeLeaves (nextFree + 1) = t.activeLeaves nextFree ++ [g] := by
  apply List.ext_getElem
  · simp [MTree.activeLeaves]
  · intro i hi1 hi2
    have hiN : i < nextFree + 1 := by simpa [MTree.activeLeaves] using hi1
    rw [activeLeaves_getElem]
    by_cases hlt : i < nextFree
    · rw [List.getElem_append_left (by rw [activeLeaves_length]; exact hlt),
        mtree_get_set_ne t g hNext (by omega) (by omega), activeLeaves_getElem]
    · have hiEq : i = nextFree := by omega
      subst hiEq
      rw [mtree_get_set_self, List.getElem_append_right (by rw [activeLeaves_length]; omega)]
      simp [activeLeaves_length]

private theorem tailEmpty_set_append {d : Nat} (t : MTree d) {nextFree : Nat}
    (g : GapLeaf) (hNext : nextFree < 2 ^ d)
    (hTail : TailEmpty t nextFree) : TailEmpty (t.set nextFree g) (nextFree + 1) := by
  intro idx hge hlt
  rw [mtree_get_set_ne t g hNext hlt (by omega)]
  exact hTail idx (by omega) hlt

/-! ### Executable Verifier `verifyBatchInsert` & Constructive Soundness Theorem -/

/-- Merkle-authenticated proof of one contiguous target-gap run. -/
structure RunProof (Digest : Type) where
  slot : Nat
  preLeaf : GapLeaf
  nfs : List Nat
  inPlaceSibs : List Digest
  appendSibs : List (List Digest)
  deriving DecidableEq, Repr

/-- Decidable check that `lo < nf₀ < ... < nf_{m-1} < hi` for a non-empty list `nfs`. -/
def checkChainStrict (lo hi : Nat) : List Nat → Bool
  | [] => false
  | [a] => decide (lo < a ∧ a < hi)
  | a :: b :: rest => decide (lo < a) && checkChainStrict a hi (b :: rest)

theorem checkChainStrict_sound {lo hi : Nat} :
    ∀ {nfs : List Nat}, checkChainStrict lo hi nfs = true → ChainInGap lo hi nfs
  | [], h => by simp [checkChainStrict] at h
  | [a], h => by
    simp [checkChainStrict] at h
    exact ⟨List.cons_ne_nil _ _, trivial, fun x hx => by simp at hx; subst hx; exact h⟩
  | a :: b :: rest, h => by
    simp only [checkChainStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases checkChainStrict_sound h.2 with ⟨_, hSs, hBd⟩
    have hb := hBd b List.mem_cons_self
    refine ⟨List.cons_ne_nil _ _, ⟨hb.1, hSs⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨h.1, by omega⟩
    · have hxb := hBd x hmem
      exact ⟨by omega, hxb.2⟩

/-- Verify monotonic tail appends for one run, advancing `(curRoot, curNext)`. -/
def verifyTailAppends {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (d : Nat) : Digest → Nat → List GapLeaf → List (List Digest) → Option (Digest × Nat)
  | curRoot, curNext, [], [] => some (curRoot, curNext)
  | curRoot, curNext, newLeaf :: restLeaves, sibs :: restSibs =>
    if curNext < 2 ^ d && sibs.length == d &&
        merkleEvalPath HNode d curNext (HLeaf GapLeaf.empty) sibs == curRoot then
      let nextRoot := merkleEvalPath HNode d curNext (HLeaf newLeaf) sibs
      verifyTailAppends HLeaf HNode d nextRoot (curNext + 1) restLeaves restSibs
    else
      none
  | _, _, _, _ => none

/-- Verify a sequence of run proofs against `(curRoot, curNext, prevHi)`. -/
def verifyRunsAux {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d preNextFree : Nat) :
    Digest → Nat → Nat → List (RunProof Digest) → Option (Digest × Nat)
  | curRoot, curNext, _, [] => some (curRoot, curNext)
  | curRoot, curNext, prevHi, rp :: rest =>
    match rp.nfs with
    | [] => none
    | nf0 :: tailNfs =>
      if rp.slot < preNextFree &&
          prevHi ≤ rp.preLeaf.lo &&
          rp.preLeaf.hi ≤ MAX &&
          checkChainStrict rp.preLeaf.lo rp.preLeaf.hi (nf0 :: tailNfs) &&
          rp.inPlaceSibs.length == d &&
          merkleEvalPath HNode d rp.slot (HLeaf rp.preLeaf) rp.inPlaceSibs == curRoot then
        let midRoot :=
          merkleEvalPath HNode d rp.slot (HLeaf ⟨rp.preLeaf.lo, nf0⟩) rp.inPlaceSibs
        match verifyTailAppends HLeaf HNode d midRoot curNext
            (splitGapTail rp.preLeaf.hi (nf0 :: tailNfs)) rp.appendSibs with
        | none => none
        | some (nextRoot, nextIdx) =>
          verifyRunsAux HLeaf HNode MAX d preNextFree nextRoot nextIdx rp.preLeaf.hi rest
      else
        none

/-- Executable verifier for a run-grouped batch nullifier insertion. -/
def verifyBatchInsert {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d : Nat) (preRoot postRoot : Digest) (preNextFree postNextFree : Nat)
    (batchNfs : List Nat) (runs : List (RunProof Digest)) : Bool :=
  !runs.isEmpty &&
  decide (runs.flatMap RunProof.nfs = batchNfs) &&
  decide (postNextFree = preNextFree + batchNfs.length) &&
  decide (postNextFree ≤ 2 ^ d) &&
  match verifyRunsAux HLeaf HNode MAX d preNextFree preRoot preNextFree 0 runs with
  | some (r, idx) => decide (r = postRoot ∧ idx = postNextFree)
  | none => false

/-- Constructive soundness witness when no Merkle hash collision occurs. -/
structure ValidFreshBatch {Digest : Type}
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d : Nat) (spent batchNfs : List Nat) (postRoot : Digest) (postNextFree : Nat) : Type where
  postTree : MTree d
  nonempty : batchNfs ≠ []
  strictSorted : StrictSorted batchNfs
  nodup : batchNfs.Nodup
  freshAndBounded : ∀ nf ∈ batchNfs, 0 < nf ∧ nf < MAX ∧ nf ∉ spent
  postRootEq : postTree.root HLeaf HNode = postRoot
  postBound : postNextFree ≤ 2 ^ d
  postPartition : PartitionsDomain MAX (postTree.activeLeaves postNextFree) (spent ++ batchNfs)
  postTailEmpty : TailEmpty postTree postNextFree

private structure TailAppendOk {Digest : Type}
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (d : Nat) (t : MTree d) (curNext : Nat) (newLeaves : List GapLeaf)
    (endRoot : Digest) (endNext : Nat) : Type where
  postTree : MTree d
  endNextEq : endNext = curNext + newLeaves.length
  endBound : endNext ≤ 2 ^ d
  endRootEq : postTree.root HLeaf HNode = endRoot
  activeEq : postTree.activeLeaves endNext = t.activeLeaves curNext ++ newLeaves
  tailEmpty : TailEmpty postTree endNext

private structure RunsAuxOk {Digest : Type}
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d : Nat) (spent : List Nat) (curNext prevHi : Nat)
    (runs : List (RunProof Digest)) (endRoot : Digest) (endNext : Nat) : Type where
  postTree : MTree d
  strictSorted : StrictSorted (runs.flatMap RunProof.nfs)
  freshAbove : ∀ x ∈ runs.flatMap RunProof.nfs, prevHi < x ∧ 0 < x ∧ x < MAX ∧ x ∉ spent
  endNextEq : endNext = curNext + (runs.flatMap RunProof.nfs).length
  endBound : endNext ≤ 2 ^ d
  endRootEq : postTree.root HLeaf HNode = endRoot
  postPartition : PartitionsDomain MAX (postTree.activeLeaves endNext) (spent ++ runs.flatMap RunProof.nfs)
  tailEmpty : TailEmpty postTree endNext

private def verifyTailAppends_sound_or_collision {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (d : Nat) :
    ∀ (t : MTree d) (curNext : Nat) (newLeaves : List GapLeaf) (sibsList : List (List Digest))
      (endRoot : Digest) (endNext : Nat),
      curNext ≤ 2 ^ d →
      TailEmpty t curNext →
      verifyTailAppends HLeaf HNode d (t.root HLeaf HNode) curNext newLeaves sibsList =
        some (endRoot, endNext) →
      TailAppendOk HLeaf HNode d t curNext newLeaves endRoot endNext ⊕
        MerkleCollision HLeaf HNode
  | t, curNext, [], [], endRoot, endNext, hCur, hTail, hVer => by
    simp only [verifyTailAppends, Option.some.injEq, Prod.mk.injEq] at hVer
    rcases hVer with ⟨rfl, rfl⟩
    exact Sum.inl ⟨t, by simp, hCur, rfl, by simp, hTail⟩
  | _, _, [], _ :: _, _, _, _, _, hVer => by simp [verifyTailAppends] at hVer
  | _, _, _ :: _, [], _, _, _, _, hVer => by simp [verifyTailAppends] at hVer
  | t, curNext, g :: restLeaves, sibs :: restSibs, endRoot, endNext, _hCur, hTail, hVer => by
    unfold verifyTailAppends at hVer
    by_cases hCond : (curNext < 2 ^ d && sibs.length == d &&
        merkleEvalPath HNode d curNext (HLeaf GapLeaf.empty) sibs == t.root HLeaf HNode) = true
    · simp only [hCond, ↓reduceIte] at hVer
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hLt, hLen⟩, hPath⟩
      match merkle_path_update_sound_or_collision HLeaf HNode t curNext GapLeaf.empty sibs hLen hPath with
      | Sum.inr col => exact Sum.inr col
      | Sum.inl ⟨_, hUpd⟩ =>
        let t1 := t.set curNext g
        have hRoot1 : merkleEvalPath HNode d curNext (HLeaf g) sibs = t1.root HLeaf HNode := hUpd g
        rw [hRoot1] at hVer
        have hTail1 : TailEmpty t1 (curNext + 1) := tailEmpty_set_append t g hLt hTail
        match verifyTailAppends_sound_or_collision HLeaf HNode d t1 (curNext + 1)
            restLeaves restSibs endRoot endNext (by omega) hTail1 hVer with
        | Sum.inr col => exact Sum.inr col
        | Sum.inl ⟨t', hEndIdx, hEndBd, hEndRoot, hActive, hTailEnd⟩ =>
          refine Sum.inl ⟨t', by simp; omega, hEndBd, hEndRoot, ?_, hTailEnd⟩
          rw [hActive, activeLeaves_set_append t g hLt, List.append_assoc]
          rfl
    · simp only [Bool.not_eq_true] at hCond
      simp [hCond] at hVer

private def verifyRunsAux_sound_or_collision {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d preNextFree : Nat) :
    ∀ (t : MTree d) (spent : List Nat) (curNext prevHi : Nat)
      (runs : List (RunProof Digest)) (endRoot : Digest) (endNext : Nat),
      preNextFree ≤ curNext →
      curNext ≤ 2 ^ d →
      PartitionsDomain MAX (t.activeLeaves curNext) spent →
      TailEmpty t curNext →
      verifyRunsAux HLeaf HNode MAX d preNextFree (t.root HLeaf HNode) curNext prevHi runs =
        some (endRoot, endNext) →
      RunsAuxOk HLeaf HNode MAX d spent curNext prevHi runs endRoot endNext ⊕
        MerkleCollision HLeaf HNode
  | t, spent, curNext, _, [], endRoot, endNext, _, hCurBd, hPart, hTail, hVer => by
    simp only [verifyRunsAux, Option.some.injEq, Prod.mk.injEq] at hVer
    rcases hVer with ⟨rfl, rfl⟩
    exact Sum.inl
      { postTree := t
        strictSorted := trivial
        freshAbove := fun _ h => nomatch h
        endNextEq := by simp
        endBound := hCurBd
        endRootEq := rfl
        postPartition := by simpa using hPart
        tailEmpty := hTail }
  | t, spent, curNext, prevHi, rp :: rest, endRoot, endNext, hPreLe, hCurBd, hPart, hTail, hVer => by
    unfold verifyRunsAux at hVer
    cases hNfs : rp.nfs with
    | nil => simp [hNfs] at hVer
    | cons nf0 tailNfs =>
      simp only [hNfs] at hVer
      by_cases hCond :
          (rp.slot < preNextFree && prevHi ≤ rp.preLeaf.lo && rp.preLeaf.hi ≤ MAX &&
           checkChainStrict rp.preLeaf.lo rp.preLeaf.hi (nf0 :: tailNfs) &&
           rp.inPlaceSibs.length == d &&
           merkleEvalPath HNode d rp.slot (HLeaf rp.preLeaf) rp.inPlaceSibs ==
             t.root HLeaf HNode) = true
      · simp only [hCond, ↓reduceIte] at hVer
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨hSlotLt, hPrevLe⟩, hHiLe⟩, hChainB⟩, hSibLen⟩, hPath⟩
        have hChain : ChainInGap rp.preLeaf.lo rp.preLeaf.hi (nf0 :: tailNfs) :=
          checkChainStrict_sound hChainB
        match merkle_path_update_sound_or_collision HLeaf HNode t rp.slot rp.preLeaf
            rp.inPlaceSibs hSibLen hPath with
        | Sum.inr col => exact Sum.inr col
        | Sum.inl ⟨hGetSlot, hUpdSlot⟩ =>
          let tMid := t.set rp.slot ⟨rp.preLeaf.lo, nf0⟩
          have hMidRoot :
              merkleEvalPath HNode d rp.slot (HLeaf ⟨rp.preLeaf.lo, nf0⟩) rp.inPlaceSibs =
                tMid.root HLeaf HNode := hUpdSlot ⟨rp.preLeaf.lo, nf0⟩
          rw [hMidRoot] at hVer
          cases hApp : verifyTailAppends HLeaf HNode d (tMid.root HLeaf HNode) curNext
              (splitGapTail rp.preLeaf.hi (nf0 :: tailNfs)) rp.appendSibs with
          | none => simp [hApp] at hVer
          | some pair =>
            rcases pair with ⟨nextRoot, nextIdx⟩
            simp only [hApp] at hVer
            have hTailMid : TailEmpty tMid curNext :=
              tailEmpty_set_in_place t ⟨rp.preLeaf.lo, nf0⟩ hCurBd (by omega) hTail
            match verifyTailAppends_sound_or_collision HLeaf HNode d tMid curNext
                (splitGapTail rp.preLeaf.hi (nf0 :: tailNfs)) rp.appendSibs
                nextRoot nextIdx hCurBd hTailMid hApp with
            | Sum.inr col => exact Sum.inr col
            | Sum.inl ⟨t1, hNextIdx, hNextBd, hRoot1, hActive1, hTail1⟩ =>
              have hSlotActive : rp.slot < (t.activeLeaves curNext).length := by
                rw [activeLeaves_length]; omega
              have hLeafEq : (t.activeLeaves curNext)[rp.slot] = rp.preLeaf := by
                rw [activeLeaves_getElem, hGetSlot]
              let run1 : GapRun := ⟨rp.slot, nf0 :: tailNfs⟩
              have hValidRun1 : ValidRunOn (t.activeLeaves curNext) run1 :=
                ⟨hSlotActive, by simpa [run1, hLeafEq] using hChain⟩
              have hActiveEqApply :
                  t1.activeLeaves nextIdx = applyRun (t.activeLeaves curNext) run1 := by
                rw [hActive1, activeLeaves_set_in_place t ⟨rp.preLeaf.lo, nf0⟩ hCurBd (by omega)]
                simp [applyRun, run1, hSlotActive, hLeafEq]
              rcases applyRun_preserves_partition hPart hValidRun1 with ⟨hPart1, hFresh1, _⟩
              rw [← hActiveEqApply] at hPart1
              rw [← hRoot1] at hVer
              have hPreLe1 : preNextFree ≤ nextIdx := by omega
              match verifyRunsAux_sound_or_collision HLeaf HNode MAX d preNextFree t1
                  (spent ++ nf0 :: tailNfs) nextIdx rp.preLeaf.hi rest endRoot endNext
                  hPreLe1 hNextBd hPart1 hTail1 hVer with
              | Sum.inr col => exact Sum.inr col
              | Sum.inl ⟨t', hSsRest, hFreshRest, hEndIdx, hEndBd, hEndRoot, hPartEnd, hTailEnd⟩ =>
                refine Sum.inl ⟨t', ?_, ?_, ?_, hEndBd, hEndRoot, ?_, hTailEnd⟩
                · simp only [List.flatMap_cons, hNfs]
                  refine strictSorted_append hChain.2.1 hSsRest ?_
                  intro x hx y hy
                  have hxb := hChain.2.2 x hx
                  have hyb := (hFreshRest y hy).1
                  omega
                · intro x hx
                  simp only [List.flatMap_cons, hNfs, List.mem_append] at hx
                  rcases hx with hx1 | hx2
                  · have hxb := hChain.2.2 x hx1
                    have hfr := hFresh1 x hx1
                    exact ⟨by omega, hfr.1, hfr.2.1, hfr.2.2⟩
                  · have hfr := hFreshRest x hx2
                    have hNf0B := hChain.2.2 nf0 List.mem_cons_self
                    exact ⟨by omega, hfr.2.1, hfr.2.2.1, fun hs => hfr.2.2.2 (List.mem_append_left _ hs)⟩
                · simp only [List.flatMap_cons, hNfs, List.length_append]
                  have hTLen := splitGapTail_length rp.preLeaf.hi (nf0 :: tailNfs)
                  omega
                · simp only [List.flatMap_cons, hNfs]
                  rwa [← List.append_assoc]
      · simp only [Bool.not_eq_true] at hCond
        simp [hCond] at hVer

/-- **Constructive Soundness Theorem (`batch_insert_sound_or_collision`).**
Given a valid pre-state Merkle tree `T` satisfying `PartitionsDomain` and `TailEmpty`, if
`verifyBatchInsert` accepts a batch `batchNfs` with run proofs `runs`, then constructively either:
* `ValidFreshBatch`: `batchNfs` is non-empty, strictly sorted (`Nodup`, zero duplicates), every
  `nf ∈ batchNfs` is strictly bounded and NOT previously spent, and `postRoot` commits to a post-state
  tree satisfying `PartitionsDomain` on `spent ++ batchNfs` with empty tail; **OR**
* `MerkleCollision HLeaf HNode`: an explicit constructive leaf or internal-node hash collision. -/
def batch_insert_sound_or_collision {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d : Nat) (T : MTree d) (spent : List Nat)
    (preNextFree postNextFree : Nat) (postRoot : Digest)
    (batchNfs : List Nat) (runs : List (RunProof Digest))
    (hPreBound : preNextFree ≤ 2 ^ d)
    (hPrePart : PartitionsDomain MAX (T.activeLeaves preNextFree) spent)
    (hPreTail : TailEmpty T preNextFree)
    (hVerify : verifyBatchInsert HLeaf HNode MAX d (T.root HLeaf HNode) postRoot
                 preNextFree postNextFree batchNfs runs = true) :
    ValidFreshBatch HLeaf HNode MAX d spent batchNfs postRoot postNextFree ⊕
      MerkleCollision HLeaf HNode := by
  unfold verifyBatchInsert at hVerify
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at hVerify
  rcases hVerify with ⟨⟨⟨⟨hRunsNe, hFlat⟩, hNextEq⟩, _hPostBd⟩, hMatch⟩
  cases hAux : verifyRunsAux HLeaf HNode MAX d preNextFree (T.root HLeaf HNode) preNextFree 0 runs with
  | none => simp [hAux] at hMatch
  | some pair =>
    rcases pair with ⟨endRoot, endNext⟩
    simp only [hAux, decide_eq_true_eq] at hMatch
    rcases hMatch with ⟨rfl, rfl⟩
    match verifyRunsAux_sound_or_collision HLeaf HNode MAX d preNextFree T spent
        preNextFree 0 runs endRoot endNext (Nat.le_refl _) hPreBound hPrePart hPreTail hAux with
    | Sum.inr col => exact Sum.inr col
    | Sum.inl ⟨t', hSs, hFresh, _hIdxEq, hEndBd, hEndRoot, hEndPart, hEndTail⟩ =>
      have hBatchNe : batchNfs ≠ [] := by
        cases hR : runs with
        | nil => exact absurd hR hRunsNe
        | cons rp rs =>
          rw [hR] at hAux hFlat
          cases hN : rp.nfs with
          | nil => simp [verifyRunsAux, hN] at hAux
          | cons a as =>
            simp only [List.flatMap_cons, hN, List.cons_append] at hFlat
            rw [← hFlat]
            exact List.cons_ne_nil _ _
      rw [hFlat] at hSs hFresh hEndPart
      exact Sum.inl
        { postTree := t'
          nonempty := hBatchNe
          strictSorted := hSs
          nodup := strictSorted_nodup hSs
          freshAndBounded := fun nf hnf =>
            let h := hFresh nf hnf
            ⟨h.2.1, h.2.2.1, h.2.2.2⟩
          postRootEq := hEndRoot
          postBound := hEndBd
          postPartition := hEndPart
          postTailEmpty := hEndTail }

/-- Corollary: no already-spent nullifier can pass `verifyBatchInsert` without exhibiting a
    constructive `MerkleCollision HLeaf HNode`. -/
def no_already_spent_without_collision {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d : Nat) (T : MTree d) (spent : List Nat)
    (preNextFree postNextFree : Nat) (postRoot : Digest)
    (batchNfs : List Nat) (runs : List (RunProof Digest))
    (hPreBound : preNextFree ≤ 2 ^ d)
    (hPrePart : PartitionsDomain MAX (T.activeLeaves preNextFree) spent)
    (hPreTail : TailEmpty T preNextFree)
    (hVerify : verifyBatchInsert HLeaf HNode MAX d (T.root HLeaf HNode) postRoot
                 preNextFree postNextFree batchNfs runs = true)
    (nf : Nat) (hInBatch : nf ∈ batchNfs) (hAlreadySpent : nf ∈ spent) :
    MerkleCollision HLeaf HNode :=
  match batch_insert_sound_or_collision HLeaf HNode MAX d T spent preNextFree postNextFree
      postRoot batchNfs runs hPreBound hPrePart hPreTail hVerify with
  | Sum.inr col => col
  | Sum.inl hValid => False.elim ((hValid.freshAndBounded nf hInBatch).2.2 hAlreadySpent)

/-- Corollary: no duplicate nullifier in-block (`¬ batchNfs.Nodup`) can pass `verifyBatchInsert`
    without exhibiting a constructive `MerkleCollision HLeaf HNode`. -/
def no_duplicate_nullifier_without_collision {Digest : Type} [DecidableEq Digest]
    (HLeaf : GapLeaf → Digest) (HNode : Digest → Digest → Digest)
    (MAX d : Nat) (T : MTree d) (spent : List Nat)
    (preNextFree postNextFree : Nat) (postRoot : Digest)
    (batchNfs : List Nat) (runs : List (RunProof Digest))
    (hPreBound : preNextFree ≤ 2 ^ d)
    (hPrePart : PartitionsDomain MAX (T.activeLeaves preNextFree) spent)
    (hPreTail : TailEmpty T preNextFree)
    (hVerify : verifyBatchInsert HLeaf HNode MAX d (T.root HLeaf HNode) postRoot
                 preNextFree postNextFree batchNfs runs = true)
    (hDup : ¬ batchNfs.Nodup) :
    MerkleCollision HLeaf HNode :=
  match batch_insert_sound_or_collision HLeaf HNode MAX d T spent preNextFree postNextFree
      postRoot batchNfs runs hPreBound hPrePart hPreTail hVerify with
  | Sum.inr col => col
  | Sum.inl hValid => False.elim (hDup hValid.nodup)

/-! ## 4. Negative Separation Teeth -/

/-- One independent pre-state 1-to-1 leaf split descriptor `(slot, preLeaf, nf)`. -/
structure NaiveSingleUpdate where
  slot : Nat
  preLeaf : GapLeaf
  nf : Nat
  deriving DecidableEq, Repr

/-- Sequential replay of independent pre-state 1-to-1 updates: checks `leaves[slot]? = some preLeaf`
    before overwriting `slot` with `(preLeaf.lo, nf)` and appending `(nf, preLeaf.hi)`. -/
def naiveSeqReplay (leaves : List GapLeaf) : List NaiveSingleUpdate → Option (List GapLeaf)
  | [] => some leaves
  | u :: rest =>
    match leaves[u.slot]? with
    | some g =>
      if g == u.preLeaf && decide (g.lo < u.nf ∧ u.nf < g.hi) then
        naiveSeqReplay (leaves.set u.slot ⟨g.lo, u.nf⟩ ++ [⟨u.nf, g.hi⟩]) rest
      else
        none
    | none => none

/-- Blind 1-to-1 parallel overwrite (omitting re-check of `leaves[slot]? = some preLeaf`). -/
def naiveBlindOverwrite (leaves : List GapLeaf) : List NaiveSingleUpdate → List GapLeaf
  | [] => leaves
  | u :: rest =>
    naiveBlindOverwrite (leaves.set u.slot ⟨u.preLeaf.lo, u.nf⟩ ++ [⟨u.nf, u.preLeaf.hi⟩]) rest

/-- **Negative Separation Tooth 1 (`naive_1to1_fails_same_gap_completeness`).**
On genesis state `MAX = 100`, `leaves = [⟨0, 100⟩]`, `spent = []`, consider two honest fresh sorted
transactions `nf₁ = 10`, `nf₂ = 20` landing inside the SAME pre-state gap `(0, 100)`:
1. Naive sequential replay of independent pre-state 1-to-1 witnesses **fails completeness** (`none`),
   because tx 1 mutates slot `0` from `(0, 100)` to `(0, 10)` so tx 2's pre-state gap witness fails.
2. Blind 1-to-1 overwrite without re-checking produces overlapping leaves
   `[⟨0, 20⟩, ⟨10, 100⟩, ⟨20, 100⟩]`, **violating `PartitionsDomain 100 _ [10, 20]`**!
3. Run-grouped batch insertion (`applyRunGroupedBatch`) on the exact same `[10, 20]` **succeeds**
   and preserves `PartitionsDomain 100 _ [10, 20]`! -/
theorem naive_1to1_fails_same_gap_completeness :
    let leaves₀ : List GapLeaf := [⟨0, 100⟩]
    let u₁ : NaiveSingleUpdate := ⟨0, ⟨0, 100⟩, 10⟩
    let u₂ : NaiveSingleUpdate := ⟨0, ⟨0, 100⟩, 20⟩
    naiveSeqReplay leaves₀ [u₁, u₂] = none ∧
    ¬ PartitionsDomain 100 (naiveBlindOverwrite leaves₀ [u₁, u₂]) [10, 20] ∧
    PartitionsDomain 100 (applyRunGroupedBatch leaves₀ [⟨0, [10, 20]⟩]) [10, 20] := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro hP
    have hDisj := hP.pairwiseDisjoint 0 1 (by decide) (by decide) (by decide)
    change (20 : Nat) ≤ 10 ∨ 100 ≤ 0 at hDisj
    omega
  · have hGen : PartitionsDomain 100 [⟨0, 100⟩] [] := genesis_partitions_domain (by omega)
    have hRun : ValidRunOn [⟨0, 100⟩] ⟨0, [10, 20]⟩ := by
      refine ⟨by decide, List.cons_ne_nil _ _, ⟨by omega, trivial⟩, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    have hRes := (batch_insert_preserves_partition hGen (ValidRunBatch.cons _ _ _ hRun (ValidRunBatch.nil _))).1
    simpa [batchNullifiers] using hRes

/-- Weakened gap membership check omitting `nf ≠ lo` (`lo ≤ x` instead of `lo < x`). -/
def weakChainInGap (lo hi : Nat) (nfs : List Nat) : Prop :=
  nfs ≠ [] ∧ StrictSorted nfs ∧ ∀ x ∈ nfs, lo ≤ x ∧ x < hi

/-- **Negative Separation Tooth 2 (`boundary_eq_allows_double_spend`).**
On a valid post-state where `nf = 10` is ALREADY SPENT (`leaves = [⟨0, 10⟩, ⟨10, 100⟩]`,
`spent = [10]`):
1. `PartitionsDomain 100 leaves spent` holds and `10 ∈ spent`.
2. Weakening strict `lo < nf` to `lo ≤ nf` (`weakChainInGap`) **accepts** re-spending `nf = 10`
   against leaf `⟨10, 100⟩ ∈ leaves`, and applying that split produces a degenerate leaf `⟨10, 10⟩`
   that **violates `PartitionsDomain`**.
3. Strict `ChainInGap g.lo g.hi [10]` **rejects** `nf = 10` against EVERY leaf `g ∈ leaves`! -/
theorem boundary_eq_allows_double_spend :
    let leaves : List GapLeaf := [⟨0, 10⟩, ⟨10, 100⟩]
    let spent : List Nat := [10]
    PartitionsDomain 100 leaves spent ∧
    (10 ∈ spent) ∧
    weakChainInGap 10 100 [10] ∧
    ¬ PartitionsDomain 100 (applyRun leaves ⟨1, [10]⟩) (spent ++ [10]) ∧
    (∀ g ∈ leaves, ¬ ChainInGap g.lo g.hi [10]) := by
  have hPart : PartitionsDomain 100 [⟨0, 10⟩, ⟨10, 100⟩] [10] := by
    have hGen : PartitionsDomain 100 [⟨0, 100⟩] [] := genesis_partitions_domain (by omega)
    have hRun : ValidRunOn [⟨0, 100⟩] ⟨0, [10]⟩ :=
      ⟨by decide, List.cons_ne_nil _ _, trivial, fun x hx => by simp at hx; subst hx; decide⟩
    have hRes := (applyRun_preserves_partition hGen hRun).1
    simpa [applyRun, splitGapTail] using hRes
  refine ⟨hPart, List.mem_cons_self, ?_, ?_, ?_⟩
  · refine ⟨List.cons_ne_nil _ _, trivial, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    subst hx
    omega
  · intro hBad
    have hMem : (⟨10, 10⟩ : GapLeaf) ∈ applyRun [⟨0, 10⟩, ⟨10, 100⟩] ⟨1, [10]⟩ := by
      simp [applyRun, splitGapTail]
    have hLt := (hBad.validBounds ⟨10, 10⟩ hMem).1
    dsimp only at hLt
    omega
  · intro g hg hChain
    have h10 := hChain.2.2 10 List.mem_cons_self
    exact spent_not_in_any_gap hPart hg h10.1 h10.2 List.mem_cons_self

end PanZk.Zkvm.SortedGapNft
