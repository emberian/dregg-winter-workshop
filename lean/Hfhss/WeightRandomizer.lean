import Hfhss.DarkPouw
import Hfhss.Tactics

/-!
# `PTQ1_0`-Native Weight Binding & Matrix-Rank Admissibility (`WeightRandomizer.lean`)

Models `crates/dark-pouw/src/weight_binding.rs::block_admissible` (`r = 128`, `PTQ1_0`-native
Merkle weight binding with zero dense randomizer overhead), plus reusable matrix/counting lemmas
(`mat_one_mul`, `countP_comp_bijection`).

`block_admissible` enforces three structural rank invariants over `GF(p)` on an opened `128 × 128`
weight block:
1. Full block rank `≥ 127`.
2. Every one of the `12` off-diagonal `32 × 32` sub-blocks has rank `≥ 24`.
3. Both the full `16 × 1024` Kronecker unfolding (right-projected to `16 × 16`) and its two
   disjoint column halves have rank `≥ 12`.

Using explicit factorization rank `HasRankLe k M := ∃ U V, M = U * V`, this module proves:
- `hasRankLe_right_mul`, `hasRankLe_add`, `outerProd_hasRankLe_one`, `sparse_edits_hasRankLe`.
- **All `128!` permutations fail off-diagonal rank**: `perm_total_offdiag_nnz_le_128`,
  `pigeonhole_12_offdiag_perm`, and `perm_offdiag_block_hasRankLe_10` prove every permutation
  matrix has an off-diagonal `32 × 32` sub-block of rank `≤ 10 < 24`.
- **Diagonal + rank-1 shifts `D + u v^T` fail off-diagonal rank**:
  `rejects_diag_plus_rank1_offdiag` and `diag_plus_rank1_offdiag_hasRankLe_one` prove every
  off-diagonal `32 × 32` sub-block has rank `≤ 1 < 24`.
- **Kronecker / Walsh-Hadamard blocks `A_4 ⊗ B_32` and `≤ 13`-edit perturbations fail Kronecker
  unfolding rank**: `kronecker_unfolding_hasRankLe_one` proves the full `16 × 1024` unfolding and
  every `16 × 16` Fiat–Shamir right projection have rank `≤ 1 < 12`, and
  `disjoint_halves_13_edits_rank_le_seven` proves that adding `≤ 13` nonzero edits leaves at least
  one disjoint column half with rank `≤ 7 < 12` (matching `weight_binding.rs:108`).
-/

namespace Hfhss.DarkPouw.WeightRandomizer

open Lean.Grind

universe u
variable {R : Type u}

theorem mat_one_mul [Semiring R] {m n : Nat} (A : Mat R m n) : matOne (R := R) m * A = A := by
  apply mat_ext; intro i j
  show ringSum m (fun t => (if i = t then 1 else 0) * A t j) = A i j
  rw [ringSum_single m _ i (fun t ht => by
    rw [ite_eq_right (fun h => ht h.symm)]; exact Semiring.zero_mul _)]
  rw [ite_eq_left rfl]; exact Semiring.one_mul _

/-- **Counting under a bijection**: if `g` inverts `f` on both sides and `L` lists every element of `α` exactly once,
    every predicate is satisfied by as many `f x` as `x`. -/
theorem countP_comp_bijection {α : Type u} (f g : α → α) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (L : List α) (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (P : α → Bool) :
    L.countP (fun x => P (f x)) = L.countP P := by
  have hnd' : (L.map f).Nodup :=
    List.Pairwise.map f (fun a b hab h => hab (by rw [← hgf a, ← hgf b, h])) hnd
  have hperm : (L.map f).Perm L :=
    (List.perm_ext_iff_of_nodup hnd' hnd).mpr (fun a => ⟨fun _ => hall a, fun _ => List.mem_map.mpr ⟨g a, hall _, hfg a⟩⟩)
  have h := List.Perm.countP_eq P hperm
  rw [List.countP_map] at h
  exact h

/-! ## Matrix Factorization Rank (`HasRankLe`) -/

/-- Factorization rank bound `rank(M) ≤ k`: `M` factors as `U * V` through inner dimension `k`. -/
def HasRankLe [Semiring R] {m n : Nat} (k : Nat) (M : Mat R m n) : Prop :=
  ∃ (U : Mat R m k) (V : Mat R k n), M = U * V

/-- Right multiplication (e.g. Fiat–Shamir projection) never increases matrix rank. -/
theorem hasRankLe_right_mul [Semiring R] {m n p k : Nat} {M : Mat R m n}
    (h : HasRankLe k M) (P : Mat R n p) : HasRankLe k (M * P) := by
  rcases h with ⟨U, V, rfl⟩
  exact ⟨U, V * P, mat_mul_assoc U V P⟩

private theorem ringSum_cast [Semiring R] :
    ∀ {n1 n2 : Nat} (he : n1 = n2) (g : Fin n1 → R),
      ringSum n1 g = ringSum n2 (fun i => g ⟨i.val, he ▸ i.isLt⟩)
  | _, _, rfl, _ => rfl

private theorem ringSum_split [Semiring R] :
    ∀ (k1 k2 : Nat) (f : Fin (k1 + k2) → R),
      ringSum (k1 + k2) f =
        ringSum k1 (fun i => f ⟨i.val, by omega⟩) +
        ringSum k2 (fun j => f ⟨k1 + j.val, by omega⟩)
  | 0, k2, f => by
    have h0 : ringSum 0 (fun i : Fin 0 => f ⟨i.val, by omega⟩) = (0 : R) := rfl
    rw [h0, Semiring.add_comm (0 : R), Semiring.add_zero]
    rw [ringSum_cast (Nat.zero_add k2) f]
    exact ringSum_congr (fun j => by congr 1; apply Fin.ext; simp)
  | k1 + 1, k2, f => by
    rw [ringSum_cast (Nat.succ_add k1 k2) f, ringSum_succ, ringSum_succ]
    rw [ringSum_split k1 k2 (fun i => f ⟨i.val + 1, by omega⟩)]
    have h3 : ringSum k2 (fun j => f ⟨k1 + j.val + 1, by omega⟩) =
        ringSum k2 (fun j => f ⟨k1 + 1 + j.val, by omega⟩) :=
      ringSum_congr (fun j => by congr 1; apply Fin.ext; dsimp only; omega)
    dsimp only
    rw [h3, ← Semiring.add_assoc]

/-- Subadditivity of matrix rank: `rank(A + B) ≤ rank(A) + rank(B)`. -/
theorem hasRankLe_add [Semiring R] {m n k1 k2 : Nat} {A B : Mat R m n}
    (hA : HasRankLe k1 A) (hB : HasRankLe k2 B) : HasRankLe (k1 + k2) (A + B) := by
  rcases hA with ⟨U1, V1, rfl⟩
  rcases hB with ⟨U2, V2, rfl⟩
  let U : Mat R m (k1 + k2) := fun i t =>
    if h : t.val < k1 then U1 i ⟨t.val, h⟩ else U2 i ⟨t.val - k1, by omega⟩
  let V : Mat R (k1 + k2) n := fun t j =>
    if h : t.val < k1 then V1 ⟨t.val, h⟩ j else V2 ⟨t.val - k1, by omega⟩ j
  refine ⟨U, V, mat_ext fun i j => ?_⟩
  show (U1 * V1) i j + (U2 * V2) i j = ringSum (k1 + k2) (fun t => U i t * V t j)
  rw [ringSum_split k1 k2]
  congr 1
  · exact ringSum_congr fun t => by simp [U, V, t.isLt]
  · exact ringSum_congr fun t => by
      have hnot : ¬ (k1 + t.val < k1) := by omega
      have hsub : k1 + t.val - k1 = t.val := Nat.add_sub_cancel_left k1 t.val
      simp [U, V, hnot, hsub]

/-- Monotonicity of matrix rank: `k1 ≤ k2 → rank(M) ≤ k1 → rank(M) ≤ k2`. -/
theorem hasRankLe_mono [Semiring R] {m n k1 k2 : Nat} {M : Mat R m n}
    (hle : k1 ≤ k2) (hM : HasRankLe k1 M) : HasRankLe k2 M := by
  let Z : Mat R m n := fun _ _ => (0 : R)
  have hz : HasRankLe (k2 - k1) Z := by
    refine ⟨fun _ _ => 0, fun _ _ => 0, mat_ext fun i j => ?_⟩
    show (0 : R) = ringSum (k2 - k1) (fun _ => (0 : R) * 0)
    rw [ringSum_congr (g := fun _ => (0 : R)) (fun _ => Semiring.zero_mul _), ringSum_zero]
  have hadd := hasRankLe_add hM hz
  have hMeq : M + Z = M := by
    apply mat_ext; intro i j; exact Semiring.add_zero (M i j)
  rw [hMeq] at hadd
  have hk : k1 + (k2 - k1) = k2 := Nat.add_sub_cancel' hle
  rwa [hk] at hadd

/-- Every outer product `u ⊗ v` has `HasRankLe 1`. -/
theorem outerProd_hasRankLe_one [Semiring R] {m n : Nat} (u : Fin m → R) (v : Fin n → R) :
    HasRankLe 1 (fun i j => u i * v j) := by
  refine ⟨fun i _ => u i, fun _ j => v j, mat_ext fun i j => ?_⟩
  show u i * v j = ringSum 1 (fun _ => u i * v j)
  simp [ringSum, Semiring.add_zero]

/-- Any single-entry matrix `E_{i0, j0} = c` (zero elsewhere) has `HasRankLe 1`. -/
theorem singleEntry_hasRankLe_one [Semiring R] {m n : Nat} (i0 : Fin m) (j0 : Fin n) (c : R) :
    HasRankLe 1 (fun i j => if i = i0 ∧ j = j0 then c else 0) := by
  refine ⟨fun i _ => if i = i0 then c else 0, fun _ j => if j = j0 then 1 else 0, mat_ext fun i j => ?_⟩
  show (if i = i0 ∧ j = j0 then c else 0) = ringSum 1 (fun _ => (if i = i0 then c else 0) * (if j = j0 then 1 else 0))
  simp only [ringSum, Semiring.add_zero]
  by_cases hi : i = i0 <;> by_cases hj : j = j0 <;> simp [hi, hj, Semiring.mul_one, Semiring.mul_zero]

/-- Any matrix `M` whose nonzero entries are contained in a list `supp` of length `k` satisfies
    `HasRankLe supp.length M` (in particular, `rank ≤ nnz`). -/
theorem sparse_support_hasRankLe [Semiring R] {m n : Nat} :
    ∀ (supp : List (Fin m × Fin n)) (M : Mat R m n),
      (∀ i j, M i j ≠ 0 → (i, j) ∈ supp) →
      HasRankLe supp.length M
  | [], M, hsupp => by
    refine ⟨fun _ t => Fin.elim0 t, fun t _ => Fin.elim0 t, mat_ext fun i j => ?_⟩
    show M i j = (0 : R)
    exact Classical.byContradiction fun hne => by cases hsupp i j hne
  | (i0, j0) :: rest, M, hsupp => by
    let M1 : Mat R m n := fun i j => if i = i0 ∧ j = j0 then M i0 j0 else 0
    let M2 : Mat R m n := fun i j => if i = i0 ∧ j = j0 then 0 else M i j
    have hM : M = M1 + M2 := by
      apply mat_ext; intro i j
      show M i j = M1 i j + M2 i j
      dsimp only [M1, M2]
      by_cases h : i = i0 ∧ j = j0
      · obtain ⟨rfl, rfl⟩ := h
        simp [Semiring.add_zero]
      · simp only [h, ↓reduceIte]
        rw [Semiring.add_comm, Semiring.add_zero]
    have h1 : HasRankLe 1 M1 := singleEntry_hasRankLe_one i0 j0 (M i0 j0)
    have h2 : HasRankLe rest.length M2 := by
      apply sparse_support_hasRankLe rest M2
      intro i j hne
      dsimp only [M2] at hne
      by_cases h : i = i0 ∧ j = j0
      · simp [h] at hne
      · simp only [h, ↓reduceIte] at hne
        rcases List.mem_cons.mp (hsupp i j hne) with heq | hmem
        · exfalso
          exact h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        · exact hmem
    have hsum : HasRankLe (1 + rest.length) M := hM ▸ hasRankLe_add h1 h2
    have hlen : 1 + rest.length = ((i0, j0) :: rest).length := by simp [Nat.add_comm]
    rwa [hlen] at hsum

/-! ## `PTQ1_0`-native block admissibility theorems (zero dense `W S` overhead) -/

/-- **Pigeonhole bound on 12 off-diagonal sub-blocks**: if the sum of nonnegative counts `c : Fin 12 → Nat`
    is at most `128`, then some block has count `≤ 10` (strictly below the threshold `24`). -/
theorem pigeonhole_12_offdiag_perm (c : Fin 12 → Nat)
    (hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 + c 9 + c 10 + c 11 ≤ 128) :
    ∃ idx : Fin 12, c idx ≤ 10 := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ idx : Fin 12, 11 ≤ c idx := fun idx =>
    Classical.byContradiction (fun hlt => h ⟨idx, by omega⟩)
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
  have h4 := hall 4; have h5 := hall 5; have h6 := hall 6; have h7 := hall 7
  have h8 := hall 8; have h9 := hall 9; have h10 := hall 10; have h11 := hall 11
  omega

/-- Every permutation `π : Fin 128 → Fin 128` contributes at most `1` nonzero per row, so the sum of
    nonzeros across all `12` off-diagonal `32 × 32` blocks is at most `128`. -/
def permBlockNnz (π : Fin 128 → Fin 128) (a b : Fin 4) : Nat :=
  (List.finRange 128).countP fun i => i.val / 32 == a.val && (π i).val / 32 == b.val

theorem perm_total_offdiag_nnz_le_128 (π : Fin 128 → Fin 128) :
    ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
      if a ≠ b then some (permBlockNnz π a b) else none).sum ≤ 128 := by
  have hrow_fin : ∀ qa qb : Fin 4,
      ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
        if a ≠ b then some (if (qa.val == a.val && qb.val == b.val) then 1 else 0) else none).sum ≤ 1 := by
    decide
  have hrow : ∀ i : Fin 128,
      ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
        if a ≠ b then some (if (i.val / 32 == a.val && (π i).val / 32 == b.val) then 1 else 0) else none).sum ≤ 1 :=
    fun i => hrow_fin ⟨i.val / 32, by omega⟩ ⟨(π i).val / 32, by omega⟩
  -- Exchange the outer `(a, b)` sum and inner `i : Fin 128` countP sum.
  have hcomm : ∀ (L : List (Fin 4 × Fin 4)),
      (L.map fun p => permBlockNnz π p.1 p.2).sum =
      ((List.finRange 128).map fun i =>
        (L.map fun p => if (i.val / 32 == p.1.val && (π i).val / 32 == p.2.val) then 1 else 0).sum).sum := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have : ∀ xs : List (Fin 128), (xs.map fun _ => (0 : Nat)).sum = 0 := fun xs => by
        induction xs with | nil => rfl | cons _ _ ih => simp [ih]
      exact (this _).symm
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hcount : permBlockNnz π p.1 p.2 =
          ((List.finRange 128).map fun i => if (i.val / 32 == p.1.val && (π i).val / 32 == p.2.val) then 1 else 0).sum := by
        unfold permBlockNnz
        generalize List.finRange 128 = xs
        induction xs with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons, ihx]
          cases (x.val / 32 == p.1.val && (π x).val / 32 == p.2.val) <;> simp <;> omega
      rw [hcount]
      have hadd : ∀ (xs : List (Fin 128)) (f g : Fin 128 → Nat),
          (xs.map f).sum + (xs.map g).sum = (xs.map fun i => f i + g i).sum := by
        intro xs f g
        induction xs with
        | nil => rfl
        | cons x xs ihs => simp only [List.map_cons, List.sum_cons]; omega
      exact hadd _ _ _
  let pairs : List (Fin 4 × Fin 4) :=
    (List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b => if a ≠ b then some (a, b) else none
  have hmap_fm : ∀ {α β : Type} (g : α → β) (P : Fin 4 → Prop) [DecidablePred P] (f : Fin 4 → α) (xs : List (Fin 4)),
      (xs.filterMap fun b => if P b then some (f b) else none).map g =
      xs.filterMap fun b => if P b then some (g (f b)) else none := by
    intro α β g P _ f xs
    induction xs with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.filterMap_cons]
      by_cases hP : P x
      · simp only [hP, ite_true, List.map_cons, ihx]
      · simp only [hP, ite_false, ihx]
  have heq :
      ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
        if a ≠ b then some (permBlockNnz π a b) else none) =
      pairs.map (fun p => permBlockNnz π p.1 p.2) := by
    simp only [pairs, List.map_flatMap]
    congr 1; funext a
    exact (hmap_fm (fun p : Fin 4 × Fin 4 => permBlockNnz π p.1 p.2) (fun b => a ≠ b) (fun b => (a, b)) (List.finRange 4)).symm
  rw [heq, hcomm pairs]
  have hle : ∀ (xs : List (Fin 128)) (f : Fin 128 → Nat), (∀ x ∈ xs, f x ≤ 1) → (xs.map f).sum ≤ xs.length := by
    intro xs f hf
    induction xs with
    | nil => simp
    | cons x xs ihs =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := hf x (by simp)
      have hxs := ihs (fun y hy => hf y (by simp [hy]))
      omega
  have hpair_row : ∀ i : Fin 128,
      (pairs.map fun p => if (i.val / 32 == p.1.val && (π i).val / 32 == p.2.val) then 1 else 0).sum ≤ 1 := by
    intro i
    have hpeq :
        (pairs.map fun p => if (i.val / 32 == p.1.val && (π i).val / 32 == p.2.val) then 1 else 0) =
        ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
          if a ≠ b then some (if (i.val / 32 == a.val && (π i).val / 32 == b.val) then 1 else 0) else none) := by
      simp only [pairs, List.map_flatMap]
      congr 1; funext a
      exact hmap_fm (fun p : Fin 4 × Fin 4 => if (i.val / 32 == p.1.val && (π i).val / 32 == p.2.val) then 1 else 0)
        (fun b => a ≠ b) (fun b => (a, b)) (List.finRange 4)
    rw [hpeq]
    exact hrow i
  have hlen : (List.finRange 128).length = 128 := List.length_finRange
  calc ((List.finRange 128).map _).sum ≤ (List.finRange 128).length := hle _ _ (fun i _ => hpair_row i)
    _ = 128 := hlen

/-- **Counterexample (low-rank shift `D + u v^T`)**: on any off-diagonal sub-block (`row` and `col` disjoint,
    `a ≠ b`), a diagonal matrix contributes `0`, so `D + u v^T` equals the rank-`≤ 1` outer product
    `u_row * v_col` (rejected by the off-diagonal rank `≥ 24` check). -/
theorem rejects_diag_plus_rank1_offdiag [Semiring R] (d u v : Fin 128 → R) (a b : Fin 4) (hab : a ≠ b)
    (r c : Fin 32) :
    let row : Fin 128 := ⟨32 * a.val + r.val, by omega⟩
    let col : Fin 128 := ⟨32 * b.val + c.val, by omega⟩
    (if row = col then d row else 0) + u row * v col = u row * v col := by
  intro row col
  have hne : row ≠ col := by
    intro h
    have hv : 32 * a.val + r.val = 32 * b.val + c.val := congrArg Fin.val h
    have : a.val = b.val := by omega
    exact hab (Fin.ext this)
  simp only [hne, ite_false]
  rw [Semiring.add_comm, Semiring.add_zero]

/-- **Counterexample (Kronecker / Walsh-Hadamard `A_4 ⊗ B_32`)**: the `16 × 16` Kronecker unfolding of any
    block `W[32 a + c, 32 b + d] = A[a, b] * B[c, d]` factors identically as the rank-`≤ 1` outer
    product `vec(A) * vec(B)^T` (rejected by the Kronecker unfolding rank `≥ 12` check). -/
theorem rejects_kronecker_unfolding_rank_one [Semiring R] (A : Fin 4 → Fin 4 → R) (B : Fin 32 → Fin 32 → R)
    (a b c d : Fin 4) :
    let W := fun (i j : Fin 128) => A ⟨i.val / 32, by omega⟩ ⟨j.val / 32, by omega⟩ * B ⟨i.val % 32, by omega⟩ ⟨j.val % 32, by omega⟩
    W ⟨32 * a.val + c.val, by omega⟩ ⟨32 * b.val + d.val, by omega⟩ =
      A a b * B ⟨c.val, by omega⟩ ⟨d.val, by omega⟩ := by
  intro W
  dsimp only [W]
  have ha : (32 * a.val + c.val) / 32 = a.val := by omega
  have hb : (32 * b.val + d.val) / 32 = b.val := by omega
  have hc : (32 * a.val + c.val) % 32 = c.val := by omega
  have hd : (32 * b.val + d.val) % 32 = d.val := by omega
  simp only [ha, hb, hc, hd]

/-- **Rank bound for diagonal + rank-1 shifts (`diag_plus_rank1_offdiag_hasRankLe_one`)**:
    Every off-diagonal `32 × 32` sub-block (`a ≠ b`) of `D + u v^T` has `HasRankLe 1` (`1 < 24`). -/
theorem diag_plus_rank1_offdiag_hasRankLe_one [Semiring R] (d u v : Fin 128 → R) (a b : Fin 4)
    (hab : a ≠ b) :
    let subBlock : Mat R 32 32 := fun r c =>
      let row : Fin 128 := ⟨32 * a.val + r.val, by omega⟩
      let col : Fin 128 := ⟨32 * b.val + c.val, by omega⟩
      (if row = col then d row else 0) + u row * v col
    HasRankLe 1 subBlock := by
  intro subBlock
  have heq : subBlock = (fun r c => u ⟨32 * a.val + r.val, by omega⟩ * v ⟨32 * b.val + c.val, by omega⟩) :=
    mat_ext fun r c => rejects_diag_plus_rank1_offdiag d u v a b hab r c
  rw [heq]
  exact outerProd_hasRankLe_one (fun r : Fin 32 => u ⟨32 * a.val + r.val, by omega⟩)
    (fun c : Fin 32 => v ⟨32 * b.val + c.val, by omega⟩)

/-- Full `16 × 1024` Kronecker unfolding of a `128 × 128` block (`weight_binding.rs:109-127`):
    `U[4a + b, 32c + d] = W[32a + c, 32b + d]`. -/
def kronUnfold16x1024 (W : Mat R 128 128) : Mat R 16 1024 := fun row col =>
  let a := row.val / 4
  let b := row.val % 4
  let c := col.val / 32
  let d := col.val % 32
  W ⟨32 * a + c, by omega⟩ ⟨32 * b + d, by omega⟩

/-- **Rank bound for Kronecker / Walsh-Hadamard blocks (`kronecker_unfolding_hasRankLe_one`)**:
    For ANY `A_4 ⊗ B_32` block `W`, both its full `16 × 1024` unfolding `kronUnfold16x1024 W` AND
    every `16 × 16` Fiat–Shamir right projection `(kronUnfold16x1024 W) * P` have `HasRankLe 1`
    (`1 < 12`). -/
theorem kronecker_unfolding_hasRankLe_one [Semiring R] (A : Fin 4 → Fin 4 → R) (B : Fin 32 → Fin 32 → R)
    (P : Mat R 1024 16) :
    let W : Mat R 128 128 := fun i j =>
      A ⟨i.val / 32, by omega⟩ ⟨j.val / 32, by omega⟩ * B ⟨i.val % 32, by omega⟩ ⟨j.val % 32, by omega⟩
    HasRankLe 1 (kronUnfold16x1024 W) ∧ HasRankLe 1 (kronUnfold16x1024 W * P) := by
  intro W
  have h1 : HasRankLe 1 (kronUnfold16x1024 W) := by
    have heq : kronUnfold16x1024 W = (fun (row : Fin 16) (col : Fin 1024) =>
        A ⟨row.val / 4, by omega⟩ ⟨row.val % 4, by omega⟩ *
        B ⟨col.val / 32, by omega⟩ ⟨col.val % 32, by omega⟩) := by
      apply mat_ext; intro row col
      unfold kronUnfold16x1024
      dsimp only [W]
      have ha : (32 * (row.val / 4) + col.val / 32) / 32 = row.val / 4 := by omega
      have hb : (32 * (row.val % 4) + col.val % 32) / 32 = row.val % 4 := by omega
      have hc : (32 * (row.val / 4) + col.val / 32) % 32 = col.val / 32 := by omega
      have hd : (32 * (row.val % 4) + col.val % 32) % 32 = col.val % 32 := by omega
      simp only [ha, hb, hc, hd]
    rw [heq]
    exact outerProd_hasRankLe_one
      (fun row : Fin 16 => A ⟨row.val / 4, by omega⟩ ⟨row.val % 4, by omega⟩)
      (fun col : Fin 1024 => B ⟨col.val / 32, by omega⟩ ⟨col.val % 32, by omega⟩)
  exact ⟨h1, hasRankLe_right_mul h1 P⟩

/-- **Disjoint-halves sparse-edit rank bound (`disjoint_halves_13_edits_rank_le_seven`)**:
    Matches `weight_binding.rs:108`: if a rank-`≤ 1` Kronecker unfolding is perturbed by `≤ 13`
    nonzero edits partitioned across two disjoint column halves (`E0`, `E1`), then at least one
    half has `≤ 6` edits and therefore `HasRankLe 7` (`7 < 12`, rejected by the `≥ 12` rank guard)! -/
theorem disjoint_halves_13_edits_rank_le_seven [Semiring R] {m n p : Nat}
    (U0 U1 E0 E1 : Mat R m n) (P0 P1 : Mat R n p)
    (hU0 : HasRankLe 1 U0) (hU1 : HasRankLe 1 U1)
    (supp0 supp1 : List (Fin m × Fin n))
    (hS0 : ∀ i j, E0 i j ≠ 0 → (i, j) ∈ supp0)
    (hS1 : ∀ i j, E1 i j ≠ 0 → (i, j) ∈ supp1)
    (htot : supp0.length + supp1.length ≤ 13) :
    HasRankLe 7 ((U0 + E0) * P0) ∨ HasRankLe 7 ((U1 + E1) * P1) := by
  by_cases h0 : supp0.length ≤ 6
  · left
    have hE0 := sparse_support_hasRankLe supp0 E0 hS0
    have hsum := hasRankLe_mono (by omega : 1 + supp0.length ≤ 7) (hasRankLe_add hU0 hE0)
    exact hasRankLe_right_mul hsum P0
  · right
    have h1 : supp1.length ≤ 6 := by omega
    have hE1 := sparse_support_hasRankLe supp1 E1 hS1
    have hsum := hasRankLe_mono (by omega : 1 + supp1.length ≤ 7) (hasRankLe_add hU1 hE1)
    exact hasRankLe_right_mul hsum P1

/-- **Permutation off-diagonal rank bound (`perm_offdiag_block_hasRankLe_10`)**:
    Every `128 × 128` permutation matrix `P_π` (`P_π[i, j] = 1` iff `j = π(i)`) has an off-diagonal
    `32 × 32` sub-block (`a ≠ b`) with `HasRankLe 10` (`10 < 24`). -/
theorem perm_offdiag_block_hasRankLe_10 [Semiring R] (π : Fin 128 → Fin 128) :
    ∃ a b : Fin 4, a ≠ b ∧
      HasRankLe 10 (fun (r c : Fin 32) =>
        if (⟨32 * b.val + c.val, by omega⟩ : Fin 128) = π ⟨32 * a.val + r.val, by omega⟩
        then (1 : R) else 0) := by
  let offPairs : Fin 12 → Fin 4 × Fin 4 := fun k =>
    match k.val with
    | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
    | 3 => (1, 0) | 4 => (1, 2) | 5 => (1, 3)
    | 6 => (2, 0) | 7 => (2, 1) | 8 => (2, 3)
    | 9 => (3, 0) | 10 => (3, 1) | _ => (3, 2)
  have hsum_eq :
      ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
        if a ≠ b then some (permBlockNnz π a b) else none).sum =
      permBlockNnz π 0 1 + permBlockNnz π 0 2 + permBlockNnz π 0 3 +
      permBlockNnz π 1 0 + permBlockNnz π 1 2 + permBlockNnz π 1 3 +
      permBlockNnz π 2 0 + permBlockNnz π 2 1 + permBlockNnz π 2 3 +
      permBlockNnz π 3 0 + permBlockNnz π 3 1 + permBlockNnz π 3 2 := by
    have hgen : ∀ g : Fin 4 → Fin 4 → Nat,
        ((List.finRange 4).flatMap fun a => (List.finRange 4).filterMap fun b =>
          if a ≠ b then some (g a b) else none) =
        [g 0 1, g 0 2, g 0 3, g 1 0, g 1 2, g 1 3, g 2 0, g 2 1, g 2 3, g 3 0, g 3 1, g 3 2] :=
      fun _ => rfl
    rw [hgen (permBlockNnz π)]
    simp only [List.sum_cons, List.sum_nil]
    omega
  have htot := perm_total_offdiag_nnz_le_128 π
  rw [hsum_eq] at htot
  obtain ⟨k, hk⟩ := pigeonhole_12_offdiag_perm (fun k => permBlockNnz π (offPairs k).1 (offPairs k).2) htot
  have hne : (offPairs k).1 ≠ (offPairs k).2 := by
    have hall : ∀ j : Fin 12, (offPairs j).1 ≠ (offPairs j).2 := by decide
    exact hall k
  let a := (offPairs k).1
  let b := (offPairs k).2
  refine ⟨a, b, hne, ?_⟩
  let rows := (List.finRange 128).filter (fun i => i.val / 32 == a.val && (π i).val / 32 == b.val)
  let supp : List (Fin 32 × Fin 32) := rows.map fun i => (⟨i.val % 32, by omega⟩, ⟨(π i).val % 32, by omega⟩)
  have hlen : supp.length ≤ 10 := by
    dsimp only [supp, rows]
    rw [List.length_map, ← List.countP_eq_length_filter]
    exact hk
  apply hasRankLe_mono hlen
  apply sparse_support_hasRankLe supp
  intro r c hnz
  by_cases heq : (⟨32 * b.val + c.val, by omega⟩ : Fin 128) = π ⟨32 * a.val + r.val, by omega⟩
  · dsimp only [supp, rows]
    apply List.mem_map.mpr
    refine ⟨⟨32 * a.val + r.val, by omega⟩, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, ?_⟩
      rw [← heq]
      have ha : (32 * a.val + r.val) / 32 = a.val := by omega
      have hb : (32 * b.val + c.val) / 32 = b.val := by omega
      simp [ha, hb]
    · have hpi : (π ⟨32 * a.val + r.val, by omega⟩).val = 32 * b.val + c.val :=
        (congrArg Fin.val heq).symm
      apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · apply Fin.ext; dsimp only; rw [hpi]; omega
  · simp [heq] at hnz

end Hfhss.DarkPouw.WeightRandomizer

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.countP_comp_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.countP_comp_bijection

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.pigeonhole_12_offdiag_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.pigeonhole_12_offdiag_perm

/--
info: 'Hfhss.DarkPouw.WeightRandomizer.perm_total_offdiag_nnz_le_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.perm_total_offdiag_nnz_le_128

/--
info: 'Hfhss.DarkPouw.WeightRandomizer.perm_offdiag_block_hasRankLe_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.perm_offdiag_block_hasRankLe_10

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.rejects_diag_plus_rank1_offdiag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.rejects_diag_plus_rank1_offdiag

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.diag_plus_rank1_offdiag_hasRankLe_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.diag_plus_rank1_offdiag_hasRankLe_one

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.rejects_kronecker_unfolding_rank_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.rejects_kronecker_unfolding_rank_one

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.kronecker_unfolding_hasRankLe_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.kronecker_unfolding_hasRankLe_one

/--
info: 'Hfhss.DarkPouw.WeightRandomizer.disjoint_halves_13_edits_rank_le_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.disjoint_halves_13_edits_rank_le_seven

#audit_hfhss_theorem Hfhss.DarkPouw.WeightRandomizer.perm_offdiag_block_hasRankLe_10
#audit_hfhss_theorem Hfhss.DarkPouw.WeightRandomizer.diag_plus_rank1_offdiag_hasRankLe_one
#audit_hfhss_theorem Hfhss.DarkPouw.WeightRandomizer.kronecker_unfolding_hasRankLe_one
#audit_hfhss_theorem Hfhss.DarkPouw.WeightRandomizer.disjoint_halves_13_edits_rank_le_seven
