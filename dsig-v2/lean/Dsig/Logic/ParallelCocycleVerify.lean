import Dsig.Logic.SimplicialNerveCocycle
import Dsig.Logic.ParitySinglePerm
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Logic.ParallelCocycleVerify` — `O(log n)` Parallel-Depth Sparse-Table Parity Verification

Exploits the simplicial-nerve tropical 2-cocycle (`SimplicialNerveCocycle.tropical_2_cocycle`)
to replace the sequential monotone-stack sweep in `ParitySinglePerm.checkParitySinglePerm`
with a word-RAM PRAM `O(log n)` parallel-depth, `O(1)` per-edge-query sparse-table verifier
`checkParityParallelRmq` (`O(n log n + m)` work).

## Complexity Model Note
- **Word-RAM CRCW PRAM**: `Nat.log2 n` parallel doubling rounds (`buildSparseMaxTracked`),
  concurrent balanced binary tree sum (`parEvenCount`, depth `≤ Nat.log2 n + 1`), and
  parallel `O(1)` 2-lookup edge verification give PRAM barrier depth `≤ Nat.log2 n + 3`
  (explicit balanced fan-in-2 vertex AND-reduction adds `≤ Nat.log2 n + 1`, giving
  `≤ 2 * Nat.log2 n + 4` tree-reduced barrier depth).
- **Boolean circuit depth**: for `b`-bit priorities (`b = Θ(log n)` when `d = n`), `Nat.log2 n`
  sequential `b`-bit `Nat.max` stages have fan-in-2 Boolean depth `Θ(log n · log log n) ⊆ NC²`
  (and `NC¹` for fixed constant-width priority sets `b = O(1)`).

## Main Results
1. **Simplicial-nerve overlap & adjacent-split laws** (`tropical_overlap_cocycle`,
   `tropical_adjacent_split`): derived directly from `tropical_2_cocycle` via idempotence
   of `Nat.max`.
2. **Sparse max table** (`SparseMaxTable`, `buildSparseMax`, `queryMax`):
   - `buildSparseMax` executes `Nat.log2 n` parallel doubling maps (`nextLevel`), producing
     `Nat.log2 n + 1` rows of length `n`.
   - `queryMax` answers any interval-maximum query `[lo, hi]` in `O(1)` (exactly `2` table
     lookups), proved identical to `spanMax` (`queryMax_eq_spanMax`).
3. **Exact Boolean equivalence & parallel depth** (`checkParityParallelRmq_eq`,
   `checkParityParallelRmqDepth_spec`, `checkParityTreeReducedDepth_spec`):
   - `∀ G C, checkParityParallelRmq G C = checkParitySinglePerm G C` unconditionally.
   - Explicit word-PRAM barrier depth `≤ Nat.log2 G.numVerts + 3`, and explicit balanced
     binary AND-reduction over all vertices (`reduceAndTree`) gives tree-reduced depth
     `≤ 2 * Nat.log2 G.numVerts + 4`.
4. **Necessity refutations (`#tooth`)**:
   - Under-covering `[lo, hi]` with level `d - 1` misses an interior odd priority peak
     (`sparse_table_under_covered`).
   - Querying `[C.r v, C.r w]` instead of `[C.r w, C.r v]` on a back-edge collapses via
     `Nat` subtraction and misses an interior odd blocker (`wrong_query_direction`).
-/

namespace Dsig.Logic.ParallelCocycleVerify
open Dsig.Logic.SimplicialNerveCocycle Dsig.Logic.ParitySinglePerm
set_option autoImplicit false

/-! ## 1. Elementary `Nat.log2` and `Array` helpers -/

theorem pow_log2_le (n : Nat) (hn : 0 < n) : 2 ^ Nat.log2 n ≤ n := by
  exact (Nat.le_log2 (Nat.ne_of_gt hn)).mp (Nat.le_refl _)

theorem lt_pow_succ_log2 (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases h : n = 0
  · subst h; simp
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (pow_log2_le a (by omega)) hab)

/-! ## 2. Simplicial-Nerve Tropical Overlap & Adjacent-Split Cocycle Laws -/

/-- Canonical 1-simplex `[a, b]` in the nerve of `Fin n`. -/
def mkEdge {n : Nat} (a b : Nat) (hab : a ≤ b) (hb : b < n) : Simplex n 1 where
  v := fun k => if k.val = 0 then ⟨a, Nat.lt_of_le_of_lt hab hb⟩ else ⟨b, hb⟩
  mono := fun i j hij => by
    simp only [Fin.le_def] at hij ⊢
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj] <;> omega

/-- Canonical 2-simplex `[a, b, c]` in the nerve of `Fin n`. -/
def mkTri {n : Nat} (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) : Simplex n 2 where
  v := fun k =>
    if k.val = 0 then ⟨a, by omega⟩
    else if k.val = 1 then ⟨b, by omega⟩
    else ⟨c, hc⟩
  mono := fun i j hij => by
    simp only [Fin.le_def] at hij ⊢
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
    simp [hi0, hi1, hj0, hj1] <;> omega

private theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  cases k with
  | mk v hv =>
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem face0_mkTri {n a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) :
    face 0 (mkTri a b c hab hbc hc) = mkEdge b c hbc hc := by
  apply Simplex.ext; funext k
  rcases fin2_cases k with rfl | rfl <;> rfl

private theorem face1_mkTri {n a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) :
    face 1 (mkTri a b c hab hbc hc) = mkEdge a c (Nat.le_trans hab hbc) hc := by
  apply Simplex.ext; funext k
  rcases fin2_cases k with rfl | rfl <;> rfl

private theorem face2_mkTri {n a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) :
    face 2 (mkTri a b c hab hbc hc) = mkEdge a b hab (Nat.lt_of_le_of_lt hbc hc) := by
  apply Simplex.ext; funext k
  rcases fin2_cases k with rfl | rfl <;> rfl

/-- A degenerate 1-simplex `[a, a]` evaluates `spanMax` to `f ⟨a, ha⟩`. -/
theorem spanMax_diag {n : Nat} (f : Fin n → Nat) (a : Nat) (ha : a < n) :
    spanMax f (mkEdge a a (Nat.le_refl a) ha) = f ⟨a, ha⟩ := by
  unfold spanMax argMax
  simp [mkEdge, peak, val, ha]

private theorem max_eq_of_le_iff {x y : Nat} (h : ∀ p, x ≤ p ↔ y ≤ p) : x = y :=
  Nat.le_antisymm ((h y).mpr (Nat.le_refl y)) ((h x).mp (Nat.le_refl x))

/-- **Overlapping-Interval Tropical Cocycle Law (`tropical_overlap_cocycle`)**:
For any overlapping cover `a ≤ c ≤ b ≤ d < n` of `[a, d]` by `[a, b]` and `[c, d]`,
applying `SimplicialNerveCocycle.tropical_2_cocycle` three times together with idempotence
of `Nat.max` yields `spanMax f [a, d] = max (spanMax f [a, b]) (spanMax f [c, d])`. -/
theorem tropical_overlap_cocycle {n : Nat} (f : Fin n → Nat) {a b c d : Nat}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hd : d < n) :
    spanMax f (mkEdge a d (by omega) hd) =
    Nat.max (spanMax f (mkEdge a b (by omega) (by omega)))
            (spanMax f (mkEdge c d (by omega) hd)) := by
  have h1 := tropical_2_cocycle f (mkTri a b d (by omega) hbd hd)
  rw [face1_mkTri, face2_mkTri, face0_mkTri] at h1
  have h2 := tropical_2_cocycle f (mkTri a c b hac hcb (by omega))
  rw [face1_mkTri, face2_mkTri, face0_mkTri] at h2
  have h3 := tropical_2_cocycle f (mkTri c b d hcb hbd hd)
  rw [face1_mkTri, face2_mkTri, face0_mkTri] at h3
  apply max_eq_of_le_iff; intro p
  rw [h1, h3, h2]
  simp only [Nat.max_le]
  exact ⟨fun ⟨⟨u, v⟩, w⟩ => ⟨⟨u, v⟩, v, w⟩, fun ⟨⟨u, v⟩, _, w⟩ => ⟨⟨u, v⟩, w⟩⟩

/-- Adjacent unit-step 1-simplex `[b, b + 1]` evaluates to `max (f b) (f (b + 1))`. -/
private theorem spanMax_step {n : Nat} (f : Fin n → Nat) {b : Nat} (hb : b + 1 < n) :
    spanMax f (mkEdge b (b + 1) (Nat.le_succ b) hb) =
    Nat.max (f ⟨b, by omega⟩) (f ⟨b + 1, hb⟩) := by
  apply max_eq_of_le_iff; intro p
  rw [spanMax_le, Nat.max_le]
  constructor
  · intro h
    have h0 := h b (by simp [mkEdge]) (by simp [mkEdge])
    have h1 := h (b + 1) (by simp [mkEdge]) (by simp [mkEdge])
    simp only [val, Array.getElem?_ofFn, show b < n by omega, hb, ↓reduceDIte, Option.getD_some] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ k hk0 hk1
    simp [mkEdge] at hk0 hk1
    have hcases : k = b ∨ k = b + 1 := by omega
    rcases hcases with rfl | rfl
    · simpa [val, Array.getElem?_ofFn, show k < n by omega] using h0
    · simpa [val, Array.getElem?_ofFn, hb] using h1

/-- **Adjacent-Interval Tropical Split Law (`tropical_adjacent_split`)**:
For any disjoint adjacent split `[a, b]` and `[b + 1, d]` of `[a, d]`,
`spanMax f [a, d] = max (spanMax f [a, b]) (spanMax f [b + 1, d])`. -/
theorem tropical_adjacent_split {n : Nat} (f : Fin n → Nat) {a b d : Nat}
    (hab : a ≤ b) (hbd : b + 1 ≤ d) (hd : d < n) :
    spanMax f (mkEdge a d (by omega) hd) =
    Nat.max (spanMax f (mkEdge a b hab (by omega)))
            (spanMax f (mkEdge (b + 1) d hbd hd)) := by
  have h1 := tropical_2_cocycle f (mkTri a (b + 1) d (by omega) hbd hd)
  rw [face1_mkTri, face2_mkTri, face0_mkTri] at h1
  have h2 := tropical_2_cocycle f (mkTri a b (b + 1) hab (Nat.le_succ b) (by omega))
  rw [face1_mkTri, face2_mkTri, face0_mkTri] at h2
  have h3 := tropical_2_cocycle f (mkTri a b b hab (Nat.le_refl b) (by omega))
  rw [face1_mkTri, face2_mkTri, face0_mkTri, spanMax_diag] at h3
  have h4 := tropical_2_cocycle f (mkTri (b + 1) (b + 1) d (Nat.le_refl _) hbd hd)
  rw [face1_mkTri, face2_mkTri, face0_mkTri, spanMax_diag] at h4
  have hstep := spanMax_step f (b := b) (by omega)
  apply max_eq_of_le_iff; intro p
  rw [h1, h2, hstep]
  have h3p : spanMax f (mkEdge a b hab (by omega)) ≤ p → f ⟨b, by omega⟩ ≤ p := by
    rw [h3, Nat.max_le]; exact And.right
  have h4p : spanMax f (mkEdge (b + 1) d hbd hd) ≤ p → f ⟨b + 1, by omega⟩ ≤ p := by
    rw [h4, Nat.max_le]; exact And.left
  simp only [Nat.max_le]
  exact ⟨fun ⟨⟨u, _, _⟩, v⟩ => ⟨u, v⟩, fun ⟨u, v⟩ => ⟨⟨u, h3p u, h4p v⟩, v⟩⟩

/-! ## 3. `O(log n)` Parallel-Depth Sparse Max Table -/

/-- A sparse RMQ table over an array of length `size`: `levels[d][i]` holds the maximum
over `[i, i + 2^d - 1]` whenever `i + 2^d ≤ size`. -/
structure SparseMaxTable where
  size : Nat
  levels : Array (Array Nat)

/-- One parallel doubling pass reading only the previous level `prev` at offsets `i` and
`i + step` (parallel depth `1`). -/
def nextLevel (prev : Array Nat) (step : Nat) : Array Nat :=
  Array.ofFn fun i : Fin prev.size =>
    if h : i.val + step < prev.size then
      Nat.max prev[i.val] prev[i.val + step]
    else
      prev[i.val]

theorem nextLevel_size (prev : Array Nat) (step : Nat) :
    (nextLevel prev step).size = prev.size := Array.size_ofFn

/-- Pure recursive specification of level `k` of the sparse table for `A`. -/
def levelRow (A : Array Nat) : Nat → Array Nat
  | 0 => A
  | k + 1 => nextLevel (levelRow A k) (2 ^ k)

theorem levelRow_size (A : Array Nat) (k : Nat) : (levelRow A k).size = A.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelRow, nextLevel_size, ih]

private def buildLevelsLoop (cur : Array Nat) (step rem depth : Nat)
    (acc : Array (Array Nat)) : Array (Array Nat) × Nat :=
  match rem with
  | 0 => (acc, depth)
  | r + 1 =>
    let nxt := nextLevel cur step
    buildLevelsLoop nxt (step + step) r (depth + 1) (acc.push nxt)

/-- Build the sparse max table together with the exact count of parallel doubling rounds. -/
def buildSparseMaxTracked (A : Array Nat) : SparseMaxTable × Nat :=
  let (ls, depth) := buildLevelsLoop A 1 (Nat.log2 A.size) 0 #[A]
  (⟨A.size, ls⟩, depth)

/-- Build the sparse max table for `A`. -/
def buildSparseMax (A : Array Nat) : SparseMaxTable := (buildSparseMaxTracked A).1

private theorem buildLevelsLoop_spec (A : Array Nat) (lvl rem depth : Nat)
    (acc : Array (Array Nat))
    (hsz : acc.size = lvl + 1)
    (hacc : ∀ j, j ≤ lvl → acc[j]? = some (levelRow A j)) :
    let res := buildLevelsLoop (levelRow A lvl) (2 ^ lvl) rem depth acc
    res.1.size = lvl + 1 + rem ∧
    res.2 = depth + rem ∧
    ∀ j, j ≤ lvl + rem → res.1[j]? = some (levelRow A j) := by
  induction rem generalizing lvl depth acc with
  | zero =>
    simp only [buildLevelsLoop, Nat.add_zero]
    exact ⟨hsz, trivial, hacc⟩
  | succ r ih =>
    have hpow : 2 ^ lvl + 2 ^ lvl = 2 ^ (lvl + 1) := by
      rw [Nat.pow_succ]; omega
    have hnxt : nextLevel (levelRow A lvl) (2 ^ lvl) = levelRow A (lvl + 1) := rfl
    have hsz' : (acc.push (levelRow A (lvl + 1))).size = (lvl + 1) + 1 := by
      rw [Array.size_push, hsz]
    have hacc' : ∀ j, j ≤ lvl + 1 → (acc.push (levelRow A (lvl + 1)))[j]? = some (levelRow A j) := by
      intro j hj
      by_cases hlt : j < acc.size
      · rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hlt)]
        exact hacc j (by omega)
      · have heq : j = acc.size := by omega
        rw [heq, Array.getElem?_push_size, show acc.size = lvl + 1 from hsz]
    have hrec := ih (lvl + 1) (depth + 1) (acc.push (levelRow A (lvl + 1))) hsz' hacc'
    simp only [buildLevelsLoop, hnxt, hpow]
    refine ⟨by omega, by omega, fun j hj => hrec.2.2 j (by omega)⟩

theorem buildSparseMaxTracked_spec (A : Array Nat) :
    (buildSparseMaxTracked A).1.size = A.size ∧
    (buildSparseMaxTracked A).1.levels.size = Nat.log2 A.size + 1 ∧
    (buildSparseMaxTracked A).2 = Nat.log2 A.size ∧
    ∀ k, k ≤ Nat.log2 A.size → (buildSparseMaxTracked A).1.levels[k]? = some (levelRow A k) := by
  have hinit : ∀ j, j ≤ 0 → (#[A])[j]? = some (levelRow A j) := by
    intro j hj
    have : j = 0 := by omega
    subst this; rfl
  have h := buildLevelsLoop_spec A 0 (Nat.log2 A.size) 0 #[A] rfl hinit
  simp only [levelRow, Nat.pow_zero, Nat.zero_add] at h
  dsimp only [buildSparseMaxTracked]
  exact ⟨rfl, by omega, h.2.1, h.2.2⟩

theorem buildSparseMax_levels_size (A : Array Nat) :
    (buildSparseMax A).levels.size = Nat.log2 A.size + 1 :=
  (buildSparseMaxTracked_spec A).2.1

theorem buildSparseMax_get_level (A : Array Nat) {k : Nat} (hk : k ≤ Nat.log2 A.size) :
    (buildSparseMax A).levels[k]? = some (levelRow A k) :=
  (buildSparseMaxTracked_spec A).2.2.2 k hk

/-- Every in-bounds entry `(levelRow A k)[i]` equals the exact simplicial-nerve `spanMax`
of the dyadic interval `[i, i + 2^k - 1]`. -/
theorem levelRow_eq_spanMax (A : Array Nat) (k : Nat) :
    ∀ i (hi : i + 2 ^ k ≤ A.size),
      val (levelRow A k) i =
      spanMax (fun j : Fin A.size => A[j.val])
        (mkEdge i (i + 2 ^ k - 1) (by have := Nat.one_le_two_pow (n := k); omega)
          (by have := Nat.one_le_two_pow (n := k); omega)) := by
  induction k with
  | zero =>
    intro i hi
    have hlt : i < A.size := by simp at hi; omega
    have heq : i + 2 ^ 0 - 1 = i := by simp
    simp only [levelRow, val, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simpa [heq] using (spanMax_diag (fun j : Fin A.size => A[j.val]) i hlt).symm
  | succ k ih =>
    intro i hi
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsz : (levelRow A k).size = A.size := levelRow_size A k
    have hi1 : i + 2 ^ k ≤ A.size := by omega
    have hi2 : (i + 2 ^ k) + 2 ^ k ≤ A.size := by omega
    have hlt1 : i < (levelRow A k).size := by omega
    have hlt2 : i + 2 ^ k < (levelRow A k).size := by omega
    have hstep : val (levelRow A (k + 1)) i =
        Nat.max (val (levelRow A k) i) (val (levelRow A k) (i + 2 ^ k)) := by
      simp only [levelRow, nextLevel, val, Array.getElem?_ofFn, hlt1, hlt2, ↓reduceDIte,
        Option.getD_some, Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2]
    rw [hstep, ih i hi1, ih (i + 2 ^ k) hi2]
    have hsplit := tropical_adjacent_split (fun j : Fin A.size => A[j.val])
      (a := i) (b := i + 2 ^ k - 1) (d := i + 2 ^ (k + 1) - 1)
      (by omega) (by omega) (by omega)
    have hmid : i + 2 ^ k - 1 + 1 = i + 2 ^ k := by omega
    have hend : i + 2 ^ k + 2 ^ k - 1 = i + 2 ^ (k + 1) - 1 := by omega
    rw [hsplit]
    congr 1
    apply congrArg (spanMax _)
    apply Simplex.ext; funext x
    rcases fin2_cases x with rfl | rfl
    · apply Fin.ext; simp [mkEdge, hmid]
    · apply Fin.ext; simp [mkEdge, hend]

/-- `O(1)` interval-maximum query over `[lo, hi]` performing two data-row reads (after level-row
selection) under a unit-cost word-RAM model, returning `(maxVal, dataRowReads)`. -/
def queryMaxCounted (tbl : SparseMaxTable) (lo hi : Nat) : Nat × Nat :=
  let d := Nat.log2 (hi - lo + 1)
  let row := tbl.levels[d]?.getD #[]
  (Nat.max (val row lo) (val row (hi + 1 - 2 ^ d)), 2)

/-- `O(1)` 2-lookup interval-maximum query over `[lo, hi]`. -/
def queryMax (tbl : SparseMaxTable) (lo hi : Nat) : Nat :=
  (queryMaxCounted tbl lo hi).1

theorem queryMaxCounted_lookups (tbl : SparseMaxTable) (lo hi : Nat) :
    (queryMaxCounted tbl lo hi).1 = queryMax tbl lo hi ∧
    (queryMaxCounted tbl lo hi).2 = 2 := ⟨rfl, rfl⟩

/-- **Exact Sparse-Table RMQ = Simplicial-Nerve `spanMax` Theorem (`queryMax_eq_spanMax`)**:
For every nonempty interval `lo ≤ hi < A.size`, the `O(1)` 2-lookup query `queryMax (buildSparseMax A) lo hi`
equals `SimplicialNerveCocycle.spanMax` on the 1-simplex `[lo, hi]`. -/
theorem queryMax_eq_spanMax (A : Array Nat) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < A.size) :
    queryMax (buildSparseMax A) lo hi =
    spanMax (fun j : Fin A.size => A[j.val]) (mkEdge lo hi hlo hhi) := by
  let len := hi - lo + 1
  let d := Nat.log2 len
  have hlen_pos : 0 < len := by omega
  have hlen_le : len ≤ A.size := by omega
  have hd_le : d ≤ Nat.log2 A.size := log2_mono hlen_le
  have hpow_le : 2 ^ d ≤ len := pow_log2_le len hlen_pos
  have hlt_pow : len < 2 ^ (d + 1) := lt_pow_succ_log2 len
  have hpow_dbl : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hrow : (buildSparseMax A).levels[d]?.getD #[] = levelRow A d := by
    rw [buildSparseMax_get_level A hd_le]; rfl
  have hleft : lo + 2 ^ d ≤ A.size := by omega
  have hc_ge : lo ≤ hi + 1 - 2 ^ d := by omega
  have hright : (hi + 1 - 2 ^ d) + 2 ^ d ≤ A.size := by omega
  have hcover : hi + 1 - 2 ^ d ≤ lo + 2 ^ d - 1 := by omega
  have hend_le : lo + 2 ^ d - 1 ≤ hi := by omega
  have hright_end : (hi + 1 - 2 ^ d) + 2 ^ d - 1 = hi := by omega
  unfold queryMax queryMaxCounted
  dsimp only
  change Nat.max (val ((buildSparseMax A).levels[d]?.getD #[]) lo)
                 (val ((buildSparseMax A).levels[d]?.getD #[]) (hi + 1 - 2 ^ d)) = _
  rw [hrow, levelRow_eq_spanMax A d lo hleft, levelRow_eq_spanMax A d (hi + 1 - 2 ^ d) hright]
  have hov := tropical_overlap_cocycle (fun j : Fin A.size => A[j.val])
    (a := lo) (b := lo + 2 ^ d - 1) (c := hi + 1 - 2 ^ d) (d := hi)
    hc_ge hcover hend_le hhi
  rw [hov]
  congr 1
  apply congrArg (spanMax _)
  apply Simplex.ext; funext x
  rcases fin2_cases x with rfl | rfl
  · apply Fin.ext; simp [mkEdge]
  · apply Fin.ext; simp [mkEdge, hright_end]

/-- Equivalence between `queryMax` and universal interval dominance on `A`. -/
theorem queryMax_le_iff (A : Array Nat) {lo hi p : Nat} (hlo : lo ≤ hi) (hhi : hi < A.size) :
    queryMax (buildSparseMax A) lo hi ≤ p ↔
    ∀ k, lo ≤ k → k ≤ hi → val A k ≤ p := by
  rw [queryMax_eq_spanMax A lo hi hlo hhi, spanMax_le]
  have harr : Array.ofFn (fun j : Fin A.size => A[j.val]) = A := by
    apply Array.ext Array.size_ofFn
    intro i hi₁ hi₂
    simp
  rw [harr]
  constructor
  · intro h k hk1 hk2
    exact h k (by simpa [mkEdge] using hk1) (by simpa [mkEdge] using hk2)
  · intro h k hk1 hk2
    exact h k (by simpa [mkEdge] using hk1) (by simpa [mkEdge] using hk2)

/-! ## 4. `NC¹` / PRAM Sparse-Table Parallel Parity Verifier -/

/-- Edge legality check replacing the sequential left-bound array lookup with an `O(1)`
sparse-table RMQ `queryMax tbl (C.r w) (C.r v) ≤ G.pr v` on every back-edge `C.r w ≤ C.r v`. -/
abbrev LegalRmq (G : ParityGame) (C : SinglePermCert) (tbl : SparseMaxTable) (v w : Nat) :=
  C.w w = C.w v ∧ (C.r v < C.r w ∨ side (G.pr v) = C.w v ∧ queryMax tbl (C.r w) (C.r v) ≤ G.pr v)

/-- Local vertex check using `LegalRmq`. -/
abbrev LocalRmq (G : ParityGame) (C : SinglePermCert) (inv : Array Nat) (tbl : SparseMaxTable)
    (cut v : Nat) :=
  C.r v < G.numVerts ∧ val inv (C.r v) = v ∧
  C.w v = decide (cut ≤ C.r v) ∧ C.move v < G.numVerts ∧
  (if G.own v = C.w v then C.move v ∈ G.adj v ∧ LegalRmq G C tbl v (C.move v)
   else ∀ w ∈ G.adj v, LegalRmq G C tbl v w)

/-- Parallel RMQ parity certificate verifier (`O(log n)` parallel depth, `O(1)` per edge). -/
def checkParityParallelRmq (G : ParityGame) (C : SinglePermCert) : Bool :=
  if G.WF ∧ Sized G C then
    let inv := inverse G C
    let A := Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)
    let tbl := buildSparseMax A
    let cut := evenCount G C
    G.verts.all fun v => decide (LocalRmq G C inv tbl cut v)
  else false

private theorem legalRmq_iff_legal (G : ParityGame) (C : SinglePermCert) (v w : Nat)
    (hr : C.r v < G.numVerts) (hinv : val (inverse G C) (C.r v) = v) :
    LegalRmq G C (buildSparseMax (priorities G C)) v w ↔
    Legal G C (bounds G C) v w := by
  have hAsize : (priorities G C).size = G.numVerts := priorities_size
  have hpr : val (priorities G C) (C.r v) = G.pr v := readPr hr hinv
  have hlb : LeftBound (priorities G C) (C.r v) (val (bounds G C) (C.r v)) :=
    (stack_spec (priorities G C)).2 (C.r v) (by rw [hAsize]; exact hr)
  constructor <;> rintro ⟨hw, hstep⟩ <;> refine ⟨hw, ?_⟩
  · rcases hstep with hlt | ⟨hs, hq⟩
    · exact Or.inl hlt
    · by_cases hlt' : C.r v < C.r w
      · exact Or.inl hlt'
      · have hle : C.r w ≤ C.r v := Nat.le_of_not_lt hlt'
        refine Or.inr ⟨hs, (hlb.iff hle).mpr ?_⟩
        rw [hpr]
        exact (queryMax_le_iff (priorities G C) hle (by rw [hAsize]; exact hr)).mp hq
  · rcases hstep with hlt | ⟨hs, hb⟩
    · exact Or.inl hlt
    · by_cases hlt' : C.r v < C.r w
      · exact Or.inl hlt'
      · have hle : C.r w ≤ C.r v := Nat.le_of_not_lt hlt'
        refine Or.inr ⟨hs, (queryMax_le_iff (priorities G C) hle (by rw [hAsize]; exact hr)).mpr ?_⟩
        rw [← hpr]
        exact (hlb.iff hle).mp hb

private theorem localRmq_iff_local (G : ParityGame) (C : SinglePermCert) (cut v : Nat) :
    LocalRmq G C (inverse G C) (buildSparseMax (priorities G C)) cut v ↔
    Local G C (inverse G C) (bounds G C) cut v := by
  constructor <;> rintro ⟨hr, hinv, hw, hmv, hedge⟩ <;> refine ⟨hr, hinv, hw, hmv, ?_⟩
  · split at hedge <;> rename_i ho
    · rw [ite_eq_left ho]
      exact ⟨hedge.1, (legalRmq_iff_legal G C v (C.move v) hr hinv).mp hedge.2⟩
    · rw [ite_eq_right ho]
      exact fun w hw' => (legalRmq_iff_legal G C v w hr hinv).mp (hedge w hw')
  · split at hedge <;> rename_i ho
    · rw [ite_eq_left ho]
      exact ⟨hedge.1, (legalRmq_iff_legal G C v (C.move v) hr hinv).mpr hedge.2⟩
    · rw [ite_eq_right ho]
      exact fun w hw' => (legalRmq_iff_legal G C v w hr hinv).mpr (hedge w hw')

/-- **Exact Boolean Equivalence Theorem (`checkParityParallelRmq_eq`)**:
For every parity game `G` and every candidate certificate `C` (valid or malformed),
the `O(log n)`-depth sparse-table verifier `checkParityParallelRmq` returns the exact
same Boolean verdict as the sequential monotone-stack verifier `checkParitySinglePerm`. -/
theorem checkParityParallelRmq_eq (G : ParityGame) (C : SinglePermCert) :
    checkParityParallelRmq G C = checkParitySinglePerm G C := by
  unfold checkParityParallelRmq checkParitySinglePerm
  split
  · apply List.all_congr rfl
    intro v
    exact decide_eq_decide.mpr (localRmq_iff_local G C (evenCount G C) v)
  · rfl

/-! ## 5. Explicit Parallel Depth Model (Word-PRAM Barrier Depth & Fan-In-2 Tree Depth) -/

/-- One parallel pairwise addition pass halving a list of counts (depth `1`). -/
def pairAdd : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: pairAdd rest

private theorem pairAdd_sum (xs : List Nat) : (pairAdd xs).sum = xs.sum := by
  induction xs using pairAdd.induct with
  | case1 => simp [pairAdd]
  | case2 x => simp [pairAdd]
  | case3 x y rest ih => simp [pairAdd, ih, Nat.add_assoc]

private theorem pairAdd_length (xs : List Nat) : (pairAdd xs).length = (xs.length + 1) / 2 := by
  induction xs using pairAdd.induct with
  | case1 => simp [pairAdd]
  | case2 x => simp [pairAdd]
  | case3 x y rest ih =>
    simp only [pairAdd, List.length_cons, ih]
    omega

/-- Balanced binary reduction tree computing `(xs.sum, treeDepth)` in `≤ Nat.log2 xs.length + 1`
parallel rounds. -/
def reduceSumTree : List Nat → Nat × Nat
  | [] => (0, 0)
  | [x] => (x, 0)
  | x :: y :: rest =>
    have hlt : (pairAdd (x :: y :: rest)).length < (x :: y :: rest).length := by
      rw [pairAdd_length]; simp only [List.length_cons]; omega
    let (s, d) := reduceSumTree (pairAdd (x :: y :: rest))
    (s, d + 1)
termination_by xs => xs.length

private theorem reduceSumTree_sum (xs : List Nat) : (reduceSumTree xs).1 = xs.sum := by
  have h : ∀ n (l : List Nat), l.length = n → (reduceSumTree l).1 = l.sum := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl
      cases l with
      | nil => simp [reduceSumTree]
      | cons x xs =>
        cases xs with
        | nil => simp [reduceSumTree]
        | cons y rest =>
          have hlt : (pairAdd (x :: y :: rest)).length < n := by
            rw [pairAdd_length, ← hl]; simp only [List.length_cons]; omega
          unfold reduceSumTree
          dsimp only
          rw [ih _ hlt _ rfl, pairAdd_sum]
  exact h xs.length xs rfl

private theorem reduceSumTree_depth_le_pow : ∀ (k : Nat) (xs : List Nat),
    xs.length ≤ 2 ^ k → (reduceSumTree xs).2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [reduceSumTree]
    | cons x xs =>
      cases xs with
      | nil => simp [reduceSumTree]
      | cons y rest => simp at hlen
  | succ k ih =>
    intro xs hlen
    cases xs with
    | nil => simp [reduceSumTree]
    | cons x xs =>
      cases xs with
      | nil => simp [reduceSumTree]
      | cons y rest =>
        have hlen' : (pairAdd (x :: y :: rest)).length ≤ 2 ^ k := by
          rw [pairAdd_length]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
          omega
        unfold reduceSumTree
        dsimp only
        have hrec := ih (pairAdd (x :: y :: rest)) hlen'
        omega

theorem reduceSumTree_depth_le (xs : List Nat) :
    (reduceSumTree xs).2 ≤ Nat.log2 xs.length + 1 :=
  reduceSumTree_depth_le_pow (Nat.log2 xs.length + 1) xs (Nat.le_of_lt (lt_pow_succ_log2 xs.length))

/-- Parallel binary-tree count of Even-winning vertices (`C.w v = false`). -/
def parEvenCount (G : ParityGame) (C : SinglePermCert) : Nat × Nat :=
  reduceSumTree (G.verts.map fun v => if !(C.w v) then 1 else 0)

private theorem sum_indicator_eq_filter_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.map fun x => if p x then 1 else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih] <;> omega

theorem parEvenCount_spec (G : ParityGame) (C : SinglePermCert) :
    (parEvenCount G C).1 = evenCount G C ∧
    (parEvenCount G C).2 ≤ Nat.log2 G.numVerts + 1 := by
  unfold parEvenCount evenCount
  refine ⟨(reduceSumTree_sum _).trans (sum_indicator_eq_filter_length (fun v => !(C.w v)) G.verts), ?_⟩
  have hlen : (G.verts.map fun v => if !(C.w v) then 1 else 0).length = G.numVerts := by
    simp [ParityGame.verts]
  have hdep := reduceSumTree_depth_le (G.verts.map fun v => if !(C.w v) then 1 else 0)
  rw [hlen] at hdep
  exact hdep

/-- One parallel pairwise conjunction pass halving a list of verdicts (depth `1`). -/
def pairAnd : List Bool → List Bool
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x && y) :: pairAnd rest

private theorem pairAnd_all (bs : List Bool) : (pairAnd bs).all id = bs.all id := by
  induction bs using pairAnd.induct with
  | case1 => simp [pairAnd]
  | case2 x => simp [pairAnd]
  | case3 x y rest ih => simp [pairAnd, ih, Bool.and_assoc]

private theorem pairAnd_length (bs : List Bool) : (pairAnd bs).length = (bs.length + 1) / 2 := by
  induction bs using pairAnd.induct with
  | case1 => simp [pairAnd]
  | case2 x => simp [pairAnd]
  | case3 x y rest ih =>
    simp only [pairAnd, List.length_cons, ih]
    omega

/-- Balanced binary-tree parallel AND-reduction returning `(conjunction, treeDepth)` in
`≤ Nat.log2 bs.length + 1` parallel rounds. -/
def reduceAndTree : List Bool → Bool × Nat
  | [] => (true, 0)
  | [b] => (b, 0)
  | a :: b :: rest =>
    have hlt : (pairAnd (a :: b :: rest)).length < (a :: b :: rest).length := by
      rw [pairAnd_length]; simp only [List.length_cons]; omega
    let (v, d) := reduceAndTree (pairAnd (a :: b :: rest))
    (v, d + 1)
termination_by bs => bs.length

private theorem reduceAndTree_all (bs : List Bool) :
    (reduceAndTree bs).1 = bs.all id := by
  have h : ∀ n (l : List Bool), l.length = n → (reduceAndTree l).1 = l.all id := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl
      cases l with
      | nil => simp [reduceAndTree]
      | cons a xs =>
        cases xs with
        | nil => simp [reduceAndTree]
        | cons b rest =>
          have hlt : (pairAnd (a :: b :: rest)).length < n := by
            rw [pairAnd_length, ← hl]; simp only [List.length_cons]; omega
          unfold reduceAndTree
          dsimp only
          rw [ih _ hlt _ rfl, pairAnd_all]
  exact h bs.length bs rfl

private theorem reduceAndTree_depth_le_pow : ∀ (k : Nat) (bs : List Bool),
    bs.length ≤ 2 ^ k → (reduceAndTree bs).2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro bs hlen
    cases bs with
    | nil => simp [reduceAndTree]
    | cons a xs =>
      cases xs with
      | nil => simp [reduceAndTree]
      | cons b rest => simp at hlen
  | succ k ih =>
    intro bs hlen
    cases bs with
    | nil => simp [reduceAndTree]
    | cons a xs =>
      cases xs with
      | nil => simp [reduceAndTree]
      | cons b rest =>
        have hlen' : (pairAnd (a :: b :: rest)).length ≤ 2 ^ k := by
          rw [pairAnd_length]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
          omega
        unfold reduceAndTree
        dsimp only
        have hrec := ih (pairAnd (a :: b :: rest)) hlen'
        omega

theorem reduceAndTree_depth_le (bs : List Bool) :
    (reduceAndTree bs).2 ≤ Nat.log2 bs.length + 1 :=
  reduceAndTree_depth_le_pow (Nat.log2 bs.length + 1) bs (Nat.le_of_lt (lt_pow_succ_log2 bs.length))

/-- Depth-tracked word-RAM CRCW PRAM RMQ verifier:
- Branch A (RMQ table): `1` scatter barrier (`inv`) + `1` gather barrier (`A`) + `Nat.log2 n`
  parallel doubling maps (`buildSparseMaxTracked`).
- Branch B (`evenCount` cut, concurrent with Branch A): balanced binary reduction tree
  `parEvenCount` of depth `≤ Nat.log2 n + 1`.
- Join (`max`): `1` final parallel edge/vertex verification barrier where every back-edge
  performs `2` (`O(1)`) RMQ lookups.
Total word-PRAM barrier depth is `≤ Nat.log2 G.numVerts + 3`. -/
def checkParityParallelRmqDepth (G : ParityGame) (C : SinglePermCert) : Bool × Nat :=
  if G.WF ∧ Sized G C then
    let inv := inverse G C
    let A := Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)
    let (tbl, rmqDepth) := buildSparseMaxTracked A
    let (cut, cutDepth) := parEvenCount G C
    let prepDepth := Nat.max (2 + rmqDepth) cutDepth
    let ok := G.verts.all fun v => decide (LocalRmq G C inv tbl cut v)
    (ok, prepDepth + 1)
  else
    (false, 1)

/-- **Word-PRAM Parallel Depth & Exactness Theorem (`checkParityParallelRmqDepth_spec`)**:
`checkParityParallelRmqDepth` returns the exact verdict of `checkParitySinglePerm` in
word-PRAM barrier depth `≤ Nat.log2 G.numVerts + 3`. -/
theorem checkParityParallelRmqDepth_spec (G : ParityGame) (C : SinglePermCert) :
    (checkParityParallelRmqDepth G C).1 = checkParitySinglePerm G C ∧
    (checkParityParallelRmqDepth G C).2 ≤ Nat.log2 G.numVerts + 3 := by
  rw [← checkParityParallelRmq_eq]
  unfold checkParityParallelRmqDepth checkParityParallelRmq
  split
  · have hrmq := buildSparseMaxTracked_spec (priorities G C)
    have hAsize : (priorities G C).size = G.numVerts := priorities_size
    have hcut := parEvenCount_spec G C
    refine ⟨?_, ?_⟩
    · change (G.verts.all fun v => decide (LocalRmq G C (inverse G C)
        (buildSparseMax (priorities G C)) (parEvenCount G C).1 v)) = _
      rw [hcut.1]; rfl
    · change Nat.max (2 + (buildSparseMaxTracked (priorities G C)).2) (parEvenCount G C).2 + 1 ≤ _
      have hd1 : (buildSparseMaxTracked (priorities G C)).2 = Nat.log2 G.numVerts := by
        rw [hrmq.2.2.1, hAsize]
      have hd2 : (parEvenCount G C).2 ≤ Nat.log2 G.numVerts + 1 := hcut.2
      rw [hd1]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨by omega, by omega⟩)
  · exact ⟨rfl, by omega⟩

/-- Parallel RMQ verifier with an explicit balanced binary AND-reduction tree (`reduceAndTree`)
combining the `n` per-vertex `LocalRmq` verdicts (instead of unbounded-fan-in conjunction):
total tracked depth is `≤ 2 * Nat.log2 G.numVerts + 4`. -/
def checkParityTreeReducedDepth (G : ParityGame) (C : SinglePermCert) : Bool × Nat :=
  if G.WF ∧ Sized G C then
    let inv := inverse G C
    let A := Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)
    let (tbl, rmqDepth) := buildSparseMaxTracked A
    let (cut, cutDepth) := parEvenCount G C
    let prepDepth := Nat.max (2 + rmqDepth) cutDepth
    let verdicts := G.verts.map fun v => decide (LocalRmq G C inv tbl cut v)
    let (ok, andDepth) := reduceAndTree verdicts
    (ok, prepDepth + 1 + andDepth)
  else
    (false, 1)

theorem checkParityTreeReducedDepth_spec (G : ParityGame) (C : SinglePermCert) :
    (checkParityTreeReducedDepth G C).1 = checkParitySinglePerm G C ∧
    (checkParityTreeReducedDepth G C).2 ≤ 2 * Nat.log2 G.numVerts + 4 := by
  rw [← checkParityParallelRmq_eq]
  unfold checkParityTreeReducedDepth checkParityParallelRmq
  split
  · have hrmq := buildSparseMaxTracked_spec (priorities G C)
    have hAsize : (priorities G C).size = G.numVerts := priorities_size
    have hcut := parEvenCount_spec G C
    let verdicts := G.verts.map fun v =>
      decide (LocalRmq G C (inverse G C) (buildSparseMax (priorities G C)) (parEvenCount G C).1 v)
    have hall := reduceAndTree_all verdicts
    have hdep := reduceAndTree_depth_le verdicts
    have hvlen : verdicts.length = G.numVerts := by simp [verdicts, ParityGame.verts]
    rw [hvlen] at hdep
    refine ⟨?_, ?_⟩
    · change (reduceAndTree verdicts).1 = _
      rw [hall]
      simp only [verdicts, List.all_map, Function.comp_def, id_eq, hcut.1]
      rfl
    · change Nat.max (2 + (buildSparseMaxTracked (priorities G C)).2) (parEvenCount G C).2 + 1 +
          (reduceAndTree verdicts).2 ≤ _
      have hd1 : (buildSparseMaxTracked (priorities G C)).2 = Nat.log2 G.numVerts := by
        rw [hrmq.2.2.1, hAsize]
      have hd2 : (parEvenCount G C).2 ≤ Nat.log2 G.numVerts + 1 := hcut.2
      rw [hd1]
      have hmax : Nat.max (2 + Nat.log2 G.numVerts) (parEvenCount G C).2 ≤ Nat.log2 G.numVerts + 2 :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
  · exact ⟨rfl, by omega⟩

/-! ## 6. Concrete Witness & `#tooth` Necessity Refutations -/

/-- Concrete verification on `deepLadder 4` (`n = 8`): both verifiers accept, the sparse
table has `Nat.log2 8 + 1 = 4` levels, and PRAM barrier depth is `≤ Nat.log2 8 + 3 = 6`. -/
theorem exLadder4_parallel_verified :
    let G := deepLadder 4
    let C := solveParityCertifying G
    checkParityParallelRmq G C = true ∧
    (checkParityParallelRmqDepth G C).1 = true ∧
    (checkParityParallelRmqDepth G C).2 ≤ 6 ∧
    (buildSparseMax (priorities G C)).levels.size = 4 := by
  intro G C
  have hok : checkParitySinglePerm G C = true := solveParityCertifying_complete (deepLadder_wf 4)
  have heq := checkParityParallelRmq_eq G C
  have hdp := checkParityParallelRmqDepth_spec G C
  have hsz := buildSparseMax_levels_size (priorities G C)
  have hpr : (priorities G C).size = 8 := priorities_size
  have hlog : Nat.log2 8 = 3 := by decide
  refine ⟨heq.trans hok, hdp.1.trans hok, ?_, ?_⟩
  · have : G.numVerts = 8 := rfl
    rw [this, hlog] at hdp; omega
  · rw [hpr, hlog] at hsz; exact hsz

/-- Broken RMQ query using level `d - 1` instead of `d = Nat.log2 (hi - lo + 1)`: leaves an
uncovered gap in the middle of `[lo, hi]`. -/
def brokenUnderCoverQuery (tbl : SparseMaxTable) (lo hi : Nat) : Nat :=
  let d := Nat.log2 (hi - lo + 1) - 1
  let row := tbl.levels[d]?.getD #[]
  Nat.max (val row lo) (val row (hi + 1 - 2 ^ d))

/-- **Necessity of Full Dyadic Cover (`#tooth`)**:
On a 3-vertex cycle `0 → 1 → 2 → 0` with priorities `[2, 3, 2]` (odd maximum `3` in the
middle), querying level `d - 1 = 0` covers only endpoints `{0}` and `{2}` and misses the
odd blocker `3` at index `1`, falsely returning `2 ≤ 2` while `checkParityParallelRmq`
rightly rejects the invalid Even certificate! -/
#tooth sparse_table_under_covered :
    let G : ParityGame := ⟨3, #[false, false, false], #[2, 3, 2], #[0, 1, 2, 3], #[1, 2, 0]⟩
    let C : SinglePermCert := ⟨#[false, false, false], #[1, 2, 0], #[0, 1, 2]⟩
    let tbl := buildSparseMax (priorities G C)
    G.WF ∧
    brokenUnderCoverQuery tbl (C.r 0) (C.r 2) ≤ G.pr 2 ∧
    queryMax tbl (C.r 0) (C.r 2) = 3 ∧
    checkParityParallelRmq G C = false := by
  decide

/-- **Necessity of Back-Edge Query Orientation (`#tooth`)**:
On the 3-vertex cycle `0 → 1 → 2 → 0` with priorities `[2, 3, 2]`, reversing the RMQ arguments to
`queryMax tbl (C.r v) (C.r w)` on back-edge `2 → 0` (`C.r 0 = 0 < 2 = C.r 2`) suffers `Nat`
truncation `0 - 2 + 1 = 1` (`d = 0`), reading only the endpoints `A[2] = 2` and `A[0] = 2`
while missing the interior odd priority `3` at rank `1`, whereas `checkParityParallelRmq`
queries `[C.r 0, C.r 2]` (`= 3`) and rejects! -/
#tooth wrong_query_direction :
    let G : ParityGame := ⟨3, #[false, false, false], #[2, 3, 2], #[0, 1, 2, 3], #[1, 2, 0]⟩
    let C : SinglePermCert := ⟨#[false, false, false], #[1, 2, 0], #[0, 1, 2]⟩
    let tbl := buildSparseMax (priorities G C)
    G.WF ∧
    queryMax tbl (C.r 2) (C.r 0) ≤ G.pr 2 ∧
    queryMax tbl (C.r 0) (C.r 2) = 3 ∧
    checkParityParallelRmq G C = false := by
  decide

#assert_std_axioms
  pow_log2_le lt_pow_succ_log2 log2_mono
  spanMax_diag tropical_overlap_cocycle tropical_adjacent_split
  nextLevel_size levelRow_size buildSparseMaxTracked_spec
  buildSparseMax_levels_size buildSparseMax_get_level levelRow_eq_spanMax
  queryMaxCounted_lookups queryMax_eq_spanMax queryMax_le_iff
  checkParityParallelRmq_eq reduceSumTree_depth_le parEvenCount_spec
  reduceAndTree_depth_le checkParityParallelRmqDepth_spec checkParityTreeReducedDepth_spec
  exLadder4_parallel_verified sparse_table_under_covered wrong_query_direction

end Dsig.Logic.ParallelCocycleVerify
