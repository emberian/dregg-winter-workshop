import Dsig.Crypto.CosetZkBaseFold
import Dsig.Crypto.OpeningPads

/-!
# `Dsig.Crypto.RowRank`

The rank check of the uniform opening's pencil, as the prover runs it, and what it gives.
`UniformPlan::family` (`crates/dsig-binfield/src/pcs_uniform.rs`) lays the uniform rows' weights
out as the matrix `UniformPlan::pencil_flat(weights, n0)` and refuses the coins unless
`FlatMatrix::eliminate` finds one pivot per row.

## What is proved

* `eliminate` transcribes `FlatMatrix::eliminate`: column by column, stop once every row has a
  pivot, take the first row at or below the next pivot row with a nonzero entry, swap it up, scale
  it and clear the column in every other row, each on the columns from the current one on.
* `solvable_of_eliminate`: over a field of characteristic 2, if `eliminate` finds a pivot in every
  row, every right-hand side has a solution supported on the matrix's columns. The proof carries
  the invariants of the elimination (`Inv`): the pivot columns found so far are unit columns, the
  rows below the pivots are zero on the columns already passed, so each step's restriction to the
  columns from the current one on is a full row operation, whose solutions give solutions of the
  matrix before it.
* `pencilMat` transcribes `pencil_flat`; `reaches_of_rank`: one pivot per row of
  `pencilMat J n w0 w1` gives `OpeningMask.Reaches` for the pencil `e ↦ Σ_v w_v e_v` at the bound
  `n`. That is the `hreach` of `OpeningShipped.gf64_shipped_maskedKer`, with `n = 1`.
* Over `GF(4)`: `#guard`s of the pivot count on small matrices of full and short rank, and an
  instance of ten uniform rows whose pencil has a pivot in every row, so the hypothesis of
  `reaches_of_rank` is met and `Reaches` follows.
-/

namespace Dsig.Crypto.RowRank

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_congr psum_mul_left psum_add psum_single)
open Dsig.Crypto.PadsInterpolation (psum_zero')
open Dsig.Crypto.CosetZkBaseFold (psum_split)
open Dsig.Crypto.OpeningMask (Reaches Solves conv zero add)

section Elim

variable {F : Type} [Field F] [DecidableEq F]

set_option linter.unusedSectionVars false

/-- The first row among `r, r + 1, .., r + k - 1` whose entry in column `c` is not zero
(`(r..rows).find(|&i| M[i][c] != 0)` in `FlatMatrix::eliminate`). -/
def findPivot (M : Nat → Nat → F) (c : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | r, k + 1 => if M r c ≠ 0 then some r else findPivot M c (r + 1) k

/-- `swap_rows_from(a, b, c)`: rows `a` and `b` exchanged on the columns from `c` on. -/
def swapFrom (M : Nat → Nat → F) (a b c : Nat) : Nat → Nat → F := fun i j =>
  if c ≤ j then (if i = a then M b j else if i = b then M a j else M i j) else M i j

/-- `gf64_scale_slice(row r [c..], k)`. -/
def scaleFrom (M : Nat → Nat → F) (r c : Nat) (k : F) : Nat → Nat → F := fun i j =>
  if i = r ∧ c ≤ j then k * M i j else M i j

/-- `gf64_mul_add_slice(row i [c..], lead [c..], row i [c])` for every row `i ≠ r` below `m`
(the Rust skips `f = 0`, which adds nothing). -/
def clearFrom (M : Nat → Nat → F) (m r c : Nat) : Nat → Nat → F := fun i j =>
  if i ≠ r ∧ i < m ∧ c ≤ j then M i j + M i c * M r j else M i j

/-- One column of `FlatMatrix::eliminate` on `m` rows: the matrix and the pivot columns so far. -/
def step (m : Nat) (st : (Nat → Nat → F) × List Nat) (c : Nat) : (Nat → Nat → F) × List Nat :=
  if m ≤ st.2.length then st else
  match findPivot st.1 c st.2.length (m - st.2.length) with
  | none => st
  | some p =>
    let M1 := swapFrom st.1 st.2.length p c
    let M2 := scaleFrom M1 st.2.length c (M1 st.2.length c)⁻¹
    (clearFrom M2 m st.2.length c, st.2 ++ [c])

/-- The columns `c, c + 1, .., c + k - 1` in order. -/
def elimFrom (m : Nat) : Nat → Nat → (Nat → Nat → F) × List Nat → (Nat → Nat → F) × List Nat
  | _, 0, st => st
  | c, k + 1, st => elimFrom m (c + 1) k (step m st c)

/-- `FlatMatrix::eliminate(n)` on a matrix of `m` rows: the reduced matrix and the pivot column of
each leading row. The rank is the number of pivots. -/
def eliminate (m n : Nat) (M : Nat → Nat → F) : (Nat → Nat → F) × List Nat :=
  elimFrom m 0 n (M, [])

/-- Every right-hand side on the first `m` rows has a solution on the first `n` columns. -/
def Solvable (n m : Nat) (M : Nat → Nat → F) : Prop :=
  ∀ b : Nat → F, ∃ x : Nat → F, (∀ j, n ≤ j → x j = 0) ∧
    ∀ i, i < m → psum n (fun j => M i j * x j) = b i

theorem findPivot_some (M : Nat → Nat → F) (c : Nat) :
    ∀ (k r p : Nat), findPivot M c r k = some p → r ≤ p ∧ p < r + k ∧ M p c ≠ 0
  | 0, _, _, h => by simp [findPivot] at h
  | k + 1, r, p, h => by
    simp only [findPivot] at h
    by_cases hr : M r c ≠ 0
    · simp only [hr, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq] at h
      subst h; exact ⟨Nat.le_refl _, by omega, hr⟩
    · simp only [hr, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := findPivot_some M c k (r + 1) p h
      exact ⟨by omega, by omega, h3⟩

theorem findPivot_none (M : Nat → Nat → F) (c : Nat) :
    ∀ (k r : Nat), findPivot M c r k = none → ∀ i, r ≤ i → i < r + k → M i c = 0
  | 0, _, _, i, h1, h2 => by omega
  | k + 1, r, h, i, h1, h2 => by
    simp only [findPivot] at h
    by_cases hr : M r c ≠ 0
    · simp only [hr, ↓reduceIte, ne_eq, not_false_eq_true, reduceCtorEq] at h
    · simp only [hr, ↓reduceIte] at h
      by_cases hi : i = r
      · subst hi; exact Classical.not_not.mp hr
      · exact findPivot_none M c k (r + 1) h i (by omega) (by omega)

/-! ### Full row operations and their solutions -/

def swapFull (M : Nat → Nat → F) (a b : Nat) : Nat → Nat → F := fun i j =>
  if i = a then M b j else if i = b then M a j else M i j

def scaleFull (M : Nat → Nat → F) (r : Nat) (k : F) : Nat → Nat → F := fun i j =>
  if i = r then k * M i j else M i j

def clearFull (M : Nat → Nat → F) (m r : Nat) (f : Nat → F) : Nat → Nat → F := fun i j =>
  if i ≠ r ∧ i < m then M i j + f i * M r j else M i j

theorem solvable_of_swap {n m : Nat} {M : Nat → Nat → F} {a b : Nat} (ha : a < m) (hb : b < m)
    (h : Solvable n m (swapFull M a b)) : Solvable n m M := by
  intro t
  obtain ⟨x, hx, hs⟩ := h (fun i => if i = a then t b else if i = b then t a else t i)
  refine ⟨x, hx, fun i hi => ?_⟩
  by_cases hia : i = a
  · rw [hia]
    have hb' := hs b hb
    by_cases hab : b = a
    · rw [hab] at hb'; simpa only [swapFull, ↓reduceIte] using hb'
    · simpa only [swapFull, hab, ↓reduceIte] using hb'
  · by_cases hib : i = b
    · rw [hib]
      have ha' := hs a ha
      simpa only [swapFull, ↓reduceIte] using ha'
    · have hi' := hs i hi
      simpa only [swapFull, hia, hib, ↓reduceIte] using hi'

theorem solvable_of_scale {n m : Nat} {M : Nat → Nat → F} {r : Nat} {k : F} (hk : k ≠ 0)
    (h : Solvable n m (scaleFull M r k)) : Solvable n m M := by
  intro t
  obtain ⟨x, hx, hs⟩ := h (fun i => if i = r then k * t i else t i)
  refine ⟨x, hx, fun i hi => ?_⟩
  have := hs i hi
  by_cases hir : i = r
  · subst hir
    simp only [scaleFull, ↓reduceIte] at this
    rw [psum_congr n _ (fun j => k * (M i j * x j)) (fun j _ => by grind), psum_mul_left] at this
    have hinv := Field.mul_inv_cancel hk
    calc psum n (fun j => M i j * x j) = (k⁻¹ * k) * psum n (fun j => M i j * x j) := by
          rw [show k⁻¹ * k = k * k⁻¹ by grind, hinv]; grind
      _ = k⁻¹ * (k * psum n (fun j => M i j * x j)) := by grind
      _ = k⁻¹ * (k * t i) := by rw [this]
      _ = t i := by rw [show k⁻¹ * (k * t i) = (k * k⁻¹) * t i by grind, hinv]; grind
  · simp only [scaleFull, hir, ↓reduceIte] at this
    exact this

theorem solvable_of_clear {n m : Nat} {M : Nat → Nat → F} {r : Nat} {f : Nat → F} (hr : r < m)
    (h : Solvable n m (clearFull M m r f)) : Solvable n m M := by
  intro t
  obtain ⟨x, hx, hs⟩ := h (fun i => if i ≠ r ∧ i < m then t i + f i * t r else t i)
  refine ⟨x, hx, fun i hi => ?_⟩
  have hrow := hs r hr
  simp only [clearFull, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hrow
  by_cases hir : i = r
  · subst hir; exact hrow
  · have := hs i hi
    have hc : i ≠ r ∧ i < m := ⟨hir, hi⟩
    simp only [clearFull, hc, ↓reduceIte] at this
    rw [psum_congr n _ (fun j => M i j * x j + f i * (M r j * x j)) (fun j _ => by grind),
      psum_add, psum_mul_left, hrow] at this
    grind

/-! ### The elimination's invariants -/

/-- The state after the columns below `c`: `ps` the pivot columns in order, each a unit column of
`M` on the first `m` rows, and the rows from `ps.length` on zero on every column below `c`. -/
structure Inv (m c : Nat) (M : Nat → Nat → F) (ps : List Nat) : Prop where
  len : ps.length ≤ m
  unit : ∀ k (hk : k < ps.length), ∀ i, i < m → M i ps[k] = if i = k then 1 else 0
  low : ∀ i, ps.length ≤ i → i < m → ∀ j, j < c → M i j = 0
  lt : ∀ k (hk : k < ps.length), ps[k] < c
  mono : ∀ k₁ k₂ (h₁ : k₁ < ps.length) (h₂ : k₂ < ps.length), k₁ < k₂ → ps[k₁] < ps[k₂]

theorem inv_start (m : Nat) (M : Nat → Nat → F) : Inv m 0 M [] :=
  ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _),
    fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩

theorem ne_zero_inv {a : F} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h0
  have := Field.mul_inv_cancel ha
  rw [h0] at this
  exact Field.zero_ne_one (α := F) (by grind)

/-- One column keeps the invariants, and a solution after it gives one before it. -/
theorem step_spec (h2 : (2 : F) = 0) {m c : Nat} {M : Nat → Nat → F} {ps : List Nat}
    (hI : Inv m c M ps) (n : Nat) :
    Inv m (c + 1) (step m (M, ps) c).1 (step m (M, ps) c).2 ∧
      (Solvable n m (step m (M, ps) c).1 → Solvable n m M) := by
  by_cases hfull : m ≤ ps.length
  · have hst : step m (M, ps) c = (M, ps) := by simp only [step, hfull, ↓reduceIte]
    rw [hst]
    dsimp only
    refine ⟨⟨hI.len, hI.unit, fun i hi hm => by omega, fun k hk => by have := hI.lt k hk; omega,
      hI.mono⟩, id⟩
  cases hp : findPivot M c ps.length (m - ps.length) with
  | none =>
    have hst : step m (M, ps) c = (M, ps) := by simp only [step, hfull, ↓reduceIte, hp]
    rw [hst]
    dsimp only
    have hz := findPivot_none M c _ _ hp
    refine ⟨⟨hI.len, hI.unit, fun i hi hm j hj => ?_, fun k hk => by have := hI.lt k hk; omega,
      hI.mono⟩, id⟩
    by_cases hjc : j < c
    · exact hI.low i hi hm j hjc
    · have : j = c := by omega
      subst this; exact hz i hi (by omega)
  | some p =>
    obtain ⟨hp1, hp2, hpc⟩ := findPivot_some M c _ _ _ hp
    have hr : ps.length < m := by omega
    have hpm : p < m := by omega
    let M1 := swapFrom M ps.length p c
    let M2 := scaleFrom M1 ps.length c (M1 ps.length c)⁻¹
    let M3 := clearFrom M2 m ps.length c
    have hst : step m (M, ps) c = (M3, ps ++ [c]) := by simp only [step, hfull, ↓reduceIte, hp]; rfl
    rw [hst]
    dsimp only
    -- the rows `ps.length` and `p` are zero below column `c`
    have hzr : ∀ j, j < c → M ps.length j = 0 := fun j hj => hI.low ps.length (Nat.le_refl _) hr j hj
    have hzp : ∀ j, j < c → M p j = 0 := fun j hj => hI.low p hp1 hpm j hj
    have hM1lo : ∀ i j, j < c → M1 i j = M i j := by
      intro i j hj; simp only [M1, swapFrom, show ¬ c ≤ j by omega, ↓reduceIte]
    have hM2lo : ∀ i j, j < c → M2 i j = M1 i j := by
      intro i j hj; simp only [M2, scaleFrom, show ¬ c ≤ j by omega, and_false, ↓reduceIte]
    have hM3lo : ∀ i j, j < c → M3 i j = M2 i j := by
      intro i j hj; simp only [M3, clearFrom, show ¬ c ≤ j by omega, and_false, ↓reduceIte]
    have hlo : ∀ i j, j < c → M3 i j = M i j := fun i j hj => by
      rw [hM3lo i j hj, hM2lo i j hj, hM1lo i j hj]
    have hM1rc : M1 ps.length c = M p c := by simp only [M1, swapFrom, Nat.le_refl, ↓reduceIte]
    have hk : (M1 ps.length c)⁻¹ ≠ 0 := ne_zero_inv (by rw [hM1rc]; exact hpc)
    have hM2rc : M2 ps.length c = 1 := by
      simp only [M2, scaleFrom, Nat.le_refl, and_self, ↓reduceIte]
      have := Field.mul_inv_cancel (show M1 ps.length c ≠ 0 by rw [hM1rc]; exact hpc)
      grind
    have hM3c : ∀ i, i < m → M3 i c = if i = ps.length then 1 else 0 := by
      intro i hi
      by_cases hir : i = ps.length
      · subst hir
        simp only [M3, clearFrom, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        exact hM2rc
      · have hc : i ≠ ps.length ∧ i < m ∧ c ≤ c := ⟨hir, hi, Nat.le_refl _⟩
        simp only [M3, clearFrom, hc, ↓reduceIte, hir, and_self, ne_eq, not_false_eq_true]
        rw [hM2rc]
        have : M2 i c + M2 i c * 1 = 2 * M2 i c := by grind
        rw [this, h2]; grind
    have hlen : (ps ++ [c]).length = ps.length + 1 := by simp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hlen]; omega
    · intro k hk i hi
      by_cases hkr : k < ps.length
      · rw [List.getElem_append_left hkr, hlo i _ (hI.lt k hkr)]
        exact hI.unit k hkr i hi
      · have hkr' : k = ps.length := by rw [hlen] at hk; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hkr', Nat.sub_self, List.getElem_cons_zero]
        rw [hM3c i hi]
    · intro i hi hm j hj
      rw [hlen] at hi
      by_cases hjc : j < c
      · rw [hlo i j hjc]; exact hI.low i (by omega) hm j hjc
      · have : j = c := by omega
        subst this
        rw [hM3c i hm]
        simp only [show i ≠ ps.length by omega, ↓reduceIte]
    · intro k hk
      by_cases hkr : k < ps.length
      · rw [List.getElem_append_left hkr]; have := hI.lt k hkr; omega
      · rw [List.getElem_append_right (by omega)]
        have hkr' : k - ps.length = 0 := by rw [hlen] at hk; omega
        simp only [hkr', List.getElem_cons_zero]; omega
    · intro k₁ k₂ h₁ h₂ h12
      rw [hlen] at h₁ h₂
      by_cases hk2 : k₂ < ps.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk2]
        exact hI.mono k₁ k₂ (by omega) hk2 h12
      · rw [List.getElem_append_left (show k₁ < ps.length by omega),
          List.getElem_append_right (show ps.length ≤ k₂ by omega)]
        have hk2' : k₂ - ps.length = 0 := by omega
        simp only [hk2', List.getElem_cons_zero]
        exact hI.lt k₁ (by omega)
    · -- the three restricted operations are full row operations here
      intro hs
      have e1 : M1 = swapFull M ps.length p := by
        funext i j
        simp only [M1, swapFrom, swapFull]
        by_cases hj : c ≤ j
        · simp only [hj, ↓reduceIte]
        · have hj' : j < c := by omega
          simp only [hj, ↓reduceIte]
          by_cases hia : i = ps.length
          · rw [hia]; simp only [↓reduceIte]; rw [hzr j hj', hzp j hj']
          · by_cases hib : i = p
            · subst hib; simp only [hia, ↓reduceIte]; rw [hzr j hj', hzp j hj']
            · simp only [hia, hib, ↓reduceIte]
      have e2 : M2 = scaleFull M1 ps.length (M1 ps.length c)⁻¹ := by
        funext i j
        simp only [M2, scaleFrom, scaleFull]
        by_cases hj : c ≤ j
        · simp only [hj, and_true]
        · have hj' : j < c := by omega
          simp only [hj, and_false, ↓reduceIte]
          by_cases hir : i = ps.length
          · rw [hir, hM1lo ps.length j hj', hzr j hj']; simp only [↓reduceIte]; grind
          · simp only [hir, ↓reduceIte]
      have e3 : M3 = clearFull M2 m ps.length (fun i => M2 i c) := by
        funext i j
        simp only [M3, clearFrom, clearFull]
        by_cases hj : c ≤ j
        · simp only [hj, and_true]
        · have hj' : j < c := by omega
          simp only [hj, and_false, ↓reduceIte]
          have : M2 ps.length j = 0 := by rw [hM2lo ps.length j hj', hM1lo ps.length j hj', hzr j hj']
          by_cases hc : i ≠ ps.length ∧ i < m
          · simp only [hc, ↓reduceIte, and_self, this]; grind
          · simp only [hc, ↓reduceIte]
      have s2 : Solvable n m M2 := solvable_of_clear hr (by rw [← e3]; exact hs)
      have s1 : Solvable n m M1 := solvable_of_scale hk (by rw [← e2]; exact s2)
      exact solvable_of_swap hr hpm (by rw [← e1]; exact s1)

theorem elimFrom_spec (h2 : (2 : F) = 0) (m n : Nat) :
    ∀ (k c : Nat) (M : Nat → Nat → F) (ps : List Nat), Inv m c M ps →
      Inv m (c + k) (elimFrom m c k (M, ps)).1 (elimFrom m c k (M, ps)).2 ∧
        (Solvable n m (elimFrom m c k (M, ps)).1 → Solvable n m M)
  | 0, c, M, ps, hI => ⟨hI, id⟩
  | k + 1, c, M, ps, hI => by
    obtain ⟨hI', hs'⟩ := step_spec h2 hI n
    have ih := elimFrom_spec h2 m n k (c + 1) _ _ hI'
    simp only [elimFrom]
    rw [show c + (k + 1) = c + 1 + k by omega]
    exact ⟨ih.1, fun h => hs' (ih.2 h)⟩

/-- With a pivot in every row and the pivot columns unit columns, every right-hand side is
solved by placing it on the pivot columns. -/
theorem solvable_of_inv {m c n : Nat} {M : Nat → Nat → F} {ps : List Nat} (hI : Inv m c M ps)
    (hm : ps.length = m) (hn : c ≤ n) : Solvable n m M := by
  intro t
  let x : Nat → F := fun j => if j ∈ ps then t (ps.idxOf j) else 0
  refine ⟨x, fun j hj => ?_, fun i hi => ?_⟩
  · have : j ∉ ps := by
      intro hmem
      have hk := List.idxOf_lt_length_of_mem hmem
      have := hI.lt _ hk
      rw [List.getElem_idxOf hk] at this
      omega
    simp only [x, this, ↓reduceIte]
  · have hil : i < ps.length := by omega
    rw [psum_congr n _ (fun j => if j = ps[i] then t i else 0) (fun j _ => ?_),
      psum_single n ps[i] (fun _ => t i)]
    · have := hI.lt i hil
      simp only [show ps[i] < n by omega, ↓reduceIte]
    · by_cases hj : j ∈ ps
      · have hk := List.idxOf_lt_length_of_mem hj
        have hjk : ps[ps.idxOf j] = j := List.getElem_idxOf hk
        have hu := hI.unit _ hk i hi
        rw [hjk] at hu
        have hxj : x j = t (ps.idxOf j) := by simp only [x, hj, ↓reduceIte]
        rw [hxj, hu]
        by_cases hik : i = ps.idxOf j
        · have hpi : ps[i] = j := by simp only [hik]; exact hjk
          rw [ite_eq_left hik, ite_eq_left hpi.symm, ← hik]
          grind
        · have hne : j ≠ ps[i] := by
            intro he
            rw [← hjk] at he
            rcases Nat.lt_or_gt_of_ne hik with h | h
            · have := hI.mono i _ hil hk h; omega
            · have := hI.mono _ i hk hil h; omega
          rw [ite_eq_right hik, ite_eq_right hne]
          grind
      · have hne : j ≠ ps[i] := fun he => hj (he ▸ List.getElem_mem hil)
        simp only [x, hj, ↓reduceIte, hne]
        grind

/-- **A pivot in every row: every right-hand side is reached.** If `FlatMatrix::eliminate(n)` on
the `m` rows of `M` finds `m` pivots, then for every `b` there is `x`, zero from column `n` on,
with `Σ_(j < n) M i j x j = b i` for every row `i < m`. -/
theorem solvable_of_eliminate (h2 : (2 : F) = 0) (m n : Nat) (M : Nat → Nat → F)
    (h : (eliminate m n M).2.length = m) : Solvable n m M := by
  have hspec := elimFrom_spec h2 m n n 0 M [] (inv_start m M)
  rw [Nat.zero_add] at hspec
  exact hspec.2 (solvable_of_inv hspec.1 h (Nat.le_refl _))

end Elim

/-! ## The pencil of the uniform rows -/

section Pencil

variable {F : Type} [Field F] [DecidableEq F]

set_option linter.unusedSectionVars false

variable {limbs : Nat} [NeZero limbs]

/-- Limb `i mod limbs`. -/
def limb (i : Nat) : Fin limbs := ⟨i % limbs, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne limbs))⟩

theorem limb_eq (d : Nat) (l : Fin limbs) : limb (limbs * d + l.val) = l := Fin.ext (by simp only [limb, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt])

/-- `UniformPlan::pencil_flat(weights, n)`: `limbs (n + 1)` rows on the `J n` coefficients `e_(d, v)`
(column `d J + v`); rows `limbs d + l` hold limb `l` of `w0 v` and rows `limbs (d + 1) + l` limb `l` of
`w1 v`. `J` is `weights.len()`, `(w0 v, w1 v)` its entry `v`. -/
def pencilMat (J n : Nat) (w0 w1 : Nat → Fin limbs → F) : Nat → Nat → F := fun i j =>
  if j < J * n then
    (if j / J = i / limbs then w0 (j % J) (limb i) else 0)
      + (if j / J + 1 = i / limbs then w1 (j % J) (limb i) else 0)
  else 0

/-- `J n` columns as `n` blocks of `J`. -/
theorem psum_blocks (J : Nat) (g : Nat → F) :
    ∀ n, psum (J * n) g = psum n (fun d => psum J (fun v => g (d * J + v)))
  | 0 => by simp only [Nat.mul_zero, psum]
  | n + 1 => by
    rw [Nat.mul_succ, psum_split, psum_blocks J g n]
    simp only [psum]
    congr 1
    exact psum_congr _ _ _ fun v _ => by rw [Nat.mul_comm n J]

theorem psum_ite (P : Prop) [Decidable P] (J : Nat) (g : Nat → F) :
    psum J (fun v => if P then g v else 0) = if P then psum J g else 0 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
  · simp only [hP, ↓reduceIte]; exact psum_zero' J

/-- The entry of the pencil at row `limbs d + l`, column `d' J + v`. -/
theorem pencilMat_entry (J n : Nat) (hJ : 0 < J) (w0 w1 : Nat → Fin limbs → F) (d d' v : Nat) (l : Fin limbs)
    (hd' : d' < n) (hv : v < J) :
    pencilMat J n w0 w1 (limbs * d + l.val) (d' * J + v)
      = (if d' = d then w0 v l else 0) + (if d' + 1 = d then w1 v l else 0) := by
  have hdiv : (d' * J + v) / J = d' := by
    rw [Nat.mul_comm, Nat.mul_add_div hJ, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (d' * J + v) % J = v := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have hjn : d' * J + v < J * n := by
    have : (d' + 1) * J ≤ n * J := Nat.mul_le_mul_right J (by omega)
    rw [Nat.succ_mul] at this; rw [Nat.mul_comm J n]; omega
  have hiL : (limbs * d + l.val) / limbs = d := by rw [Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne limbs)), Nat.div_eq_of_lt l.isLt, Nat.add_zero]
  simp only [pencilMat, hjn, ↓reduceIte, hdiv, hmod, hiL, limb_eq]

/-- Row `limbs d + l` of the pencil against `x`: limb `l` of `Σ_v w0 v x_(d, v)` (when `d < n`) plus
limb `l` of `Σ_v w1 v x_(d - 1, v)` (when `d ≥ 1`). -/
theorem pencilMat_row (J n : Nat) (hJ : 0 < J) (w0 w1 : Nat → Fin limbs → F) (x : Nat → F) (d : Nat)
    (l : Fin limbs) (hd : d ≤ n) :
    psum (J * n) (fun j => pencilMat J n w0 w1 (limbs * d + l.val) j * x j)
      = (if d < n then psum J (fun v => w0 v l * x (d * J + v)) else 0)
        + (if d = 0 then 0 else psum J (fun v => w1 v l * x ((d - 1) * J + v))) := by
  rw [psum_blocks J _ n]
  have hblk : ∀ d', d' < n →
      psum J (fun v => pencilMat J n w0 w1 (limbs * d + l.val) (d' * J + v) * x (d' * J + v))
        = (if d' = d then psum J (fun v => w0 v l * x (d * J + v)) else 0)
          + (if d' = d - 1 ∧ d ≠ 0 then psum J (fun v => w1 v l * x ((d - 1) * J + v)) else 0) := by
    intro d' hd'
    rw [← psum_ite, ← psum_ite, ← psum_add]
    refine psum_congr _ _ _ fun v hv => ?_
    rw [pencilMat_entry J n hJ w0 w1 d d' v l hd' hv]
    by_cases h0 : d' = d
    · have h1 : ¬ (d' = d - 1 ∧ d ≠ 0) := by omega
      have h2 : ¬ d' + 1 = d := by omega
      simp only [h0, ↓reduceIte, h1, h2]
      rw [← h0]; grind
    · by_cases h1 : d' = d - 1 ∧ d ≠ 0
      · have h2 : d' + 1 = d := by omega
        simp only [h0, h1, h2, ↓reduceIte, and_self, ne_eq, not_false_eq_true]
        rw [show d - 1 = d' by omega]; grind
      · have h2 : ¬ d' + 1 = d := by omega
        simp only [h0, h1, h2, ↓reduceIte]; grind
  rw [psum_congr n _ _ hblk, psum_add, psum_single n d (fun _ => psum J (fun v => w0 v l * x (d * J + v)))]
  congr 1
  by_cases hd0 : d = 0
  · simp only [hd0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    exact psum_zero' n
  · have hc : ∀ d', (d' = d - 1 ∧ d ≠ 0) ↔ d' = d - 1 := fun d' => ⟨fun h => h.1, fun h => ⟨h, hd0⟩⟩
    simp only [hc, hd0, ↓reduceIte]
    rw [psum_single n (d - 1) (fun _ => psum J (fun v => w1 v l * x ((d - 1) * J + v)))]
    simp only [show d - 1 < n by omega, ↓reduceIte]

/-- **The pencil's rank gives `Reaches`.** If `FlatMatrix::eliminate` finds a pivot in each of the
`limbs (n + 1)` rows of `pencilMat J n w0 w1` (the check `UniformPlan::family` makes, with `n = n0`
and `(w0 v, w1 v)` the weights of uniform row `v`, the stage of the unit row), then every target of
`n + 1` coefficients in `GF(2^64)^limbs` is `(C0 + w C1) e` for some `e` of `n` coefficients, `C0`,
`C1` the pencil `e ↦ Σ_v w_v e_v` (`OpeningShipped.pencil`). -/
theorem reaches_of_rank (h2 : (2 : F) = 0) (J n : Nat) (hJ : 0 < J) (w0 w1 : Nat → Fin limbs → F)
    (h : (eliminate (limbs * (n + 1)) (J * n) (pencilMat J n w0 w1)).2.length = limbs * (n + 1)) :
    Reaches (fun (e : Nat → F) (r : Fin limbs) => psum J (fun v => w0 v r * e v))
      (fun (e : Nat → F) (r : Fin limbs) => psum J (fun v => w1 v r * e v)) n := by
  intro T
  obtain ⟨x, -, hx⟩ := solvable_of_eliminate h2 _ _ _ h (fun i => T (i / limbs) (limb i))
  let e : Nat → Nat → F := fun d v => if d < n then x (d * J + v) else 0
  have hC : ∀ (w : Nat → Fin limbs → F) d (l : Fin limbs),
      psum J (fun v => w v l * e d v) = if d < n then psum J (fun v => w v l * x (d * J + v)) else 0 := by
    intro w d l
    rw [← psum_ite]
    exact psum_congr _ _ _ fun v _ => by
      by_cases hdn : d < n
      · simp only [e, hdn, ↓reduceIte]
      · simp only [e, hdn, ↓reduceIte]; grind
  refine ⟨e, fun i hi => ?_, fun d hd => ?_⟩
  · funext v; simp only [e, zero, show ¬ i < n by omega, ↓reduceIte]
  · funext l
    have hrow := hx (limbs * d + l.val) (by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hd) l.isLt)
    rw [pencilMat_row J n hJ w0 w1 x d l hd] at hrow
    have hiL : (limbs * d + l.val) / limbs = d := by rw [Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne limbs)), Nat.div_eq_of_lt l.isLt, Nat.add_zero]
    simp only [hiL, limb_eq] at hrow
    rw [← hrow]
    cases d with
    | zero => simp only [conv, hC, ↓reduceIte]; grind
    | succ d =>
      simp only [conv, add, hC, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show d < n by omega]

end Pencil

/-! ## Concrete checks over `GF(4)` -/

open Dsig.Crypto.OpeningMask (G4)

/-- The pivot count of `eliminate` on an `m x n` matrix over `GF(4)` given by rows. -/
def rankOf (m n : Nat) (rows : List (List G4)) : Nat :=
  (eliminate m n (fun i j => (rows.getD i []).getD j 0)).2.length

#guard rankOf 2 3 [[1, 1, 0], [0, 1, 1]] == 2
#guard rankOf 3 3 [[1, 1, 0], [0, 1, 1], [1, 0, 1]] == 2
#guard rankOf 3 3 [[0, 1, 0], [1, 1, 0], [0, 0, 1]] == 3
#guard rankOf 2 2 [[0, 0], [0, 1]] == 1
#guard rankOf 2 2 [[1, G4.w], [G4.w, G4.w2]] == 1
#guard rankOf 2 2 [[1, G4.w], [G4.w, 1]] == 2

/-- Two uniform rows with weights `(1, 0)` and `(0, 1)`, every limb alike: the `10 x 2` pencil at
`n = 1` has rank `2`, short of `10`. -/
def toyW0 : Nat → Fin 5 → G4 := fun v _ => if v = 0 then 1 else 0
def toyW1 : Nat → Fin 5 → G4 := fun v _ => if v = 1 then 1 else 0

#guard (eliminate 10 2 (pencilMat 2 1 toyW0 toyW1)).2.length == 2

/-- Ten uniform rows, row `v < 5` carrying `1` in limb `v` of `w0` and row `v ≥ 5` in limb `v - 5`
of `w1`: the pencil at `n = 1` has a pivot in each of its `10` rows, so the hypothesis of
`reaches_of_rank` holds here. -/
def fullW0 : Nat → Fin 5 → G4 := fun v l => if v < 5 ∧ l.val = v then 1 else 0
def fullW1 : Nat → Fin 5 → G4 := fun v l => if 5 ≤ v ∧ l.val + 5 = v then 1 else 0

example : (eliminate 10 (10 * 1) (pencilMat 10 1 fullW0 fullW1)).2.length = 5 * (1 + 1) := by decide

example : Reaches (fun (e : Nat → G4) (r : Fin 5) => psum 10 (fun v => fullW0 v r * e v))
    (fun (e : Nat → G4) (r : Fin 5) => psum 10 (fun v => fullW1 v r * e v)) 1 :=
  reaches_of_rank (by decide) 10 1 (by decide) fullW0 fullW1 (by decide)

#assert_std_axioms findPivot_some
#assert_std_axioms findPivot_none
#assert_std_axioms solvable_of_swap
#assert_std_axioms solvable_of_scale
#assert_std_axioms solvable_of_clear
#assert_std_axioms ne_zero_inv
#assert_std_axioms step_spec
#assert_std_axioms elimFrom_spec
#assert_std_axioms solvable_of_inv
#assert_std_axioms solvable_of_eliminate
#assert_std_axioms psum_blocks
#assert_std_axioms psum_ite
#assert_std_axioms limb_eq
#assert_std_axioms pencilMat_entry
#assert_std_axioms pencilMat_row
#assert_std_axioms reaches_of_rank

end Dsig.Crypto.RowRank
