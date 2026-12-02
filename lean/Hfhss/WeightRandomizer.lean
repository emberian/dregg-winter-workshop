import Hfhss.DarkPouw

/-!
# The weight randomizer: `W S` is distributed like `S` (`WeightRandomizer.lean`)

Models `crates/dark-pouw/src/weight_binding.rs`. A job on a registered weight mines `W~ = W S`, each column tile of `W`
multiplied on the right by `S_j`, a pseudorandom element of `GL_r(GF(p))` hashed from the registered root
(`randomizer_block`). A structured block (a permutation, a diagonal) makes `X W` a gather; the randomizer is meant to
take that away from every miner.

1. `randomizer_left_mul_bijection`: for invertible `W` (`W W' = W' W = 1`), `S ↦ W S` is a bijection of `r × r`
   matrices with inverse `T ↦ W' T`.
2. `randomizer_preserves_units`: `S` is invertible iff `W S` is.
3. `randomized_block_uniform_on_units`: given an enumeration `L` of all `r × r` matrices (each once) and the unit
   predicate, for every predicate `P` the number of units `S` with `P (W S)` equals the number with `P S`
   (`countP_comp_bijection`). With `S` uniform on `GL_r`, `W S` is uniform on `GL_r`: the mined block's distribution does
   not depend on `W`'s structure.
4. `randomized_swap_block_uniform_gf3` instantiates 3 over `GF(3)`, `r = 2`, with `W` the swap permutation, an
   enumeration proved complete and duplicate-free (`allM2_complete`, `allM2_nodup`) and the unit predicate by search
   (`unitB_iff`). `randomized_permutation_block_is_gatherable_no_more_often_than_random` evaluates one predicate:
   `swap · S` is a permutation matrix for `2` of the `48` units, as is `S`.
5. Teeth: `rejects_unrandomized_permutation_is_gatherable` (without the randomizer the mined block is the permutation
   itself, gatherable with probability `1`) and `rejects_zero_block_not_rescued` (`0 S = 0`, so the verifier's rank check
   on the opened block stays).

The Rust side multiplies each column tile `W_{l,j}` on the right by `S_{t,j}`, i.e. `W_{l,j} S_{t,j}`, the product these
theorems are about (`mul2_eq_mat_mul` ties the enumerated product to `Mat` multiplication). Recovery of `A W` from
`A W S` is tested in Rust (`randomizer_round_trip`), not stated here.

This is a statement about the distribution of the mined block, not a circuit lower bound: a miner of a structured
invertible `W` faces exactly the same block distribution as a miner of a uniformly random invertible block. The step
from `TurboSHAKE256` output to uniform `S` is not mechanized.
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

/-- `W` has the two-sided inverse `W'`. -/
def IsInverse [Semiring R] {r : Nat} (W W' : Mat R r r) : Prop := W * W' = matOne r ∧ W' * W = matOne r

/-- **Bijection**: for invertible `W`, `S ↦ W S` has the two-sided inverse `T ↦ W' T`. -/
theorem randomizer_left_mul_bijection [Semiring R] {r : Nat} (W W' : Mat R r r) (h : IsInverse W W') :
    Function.LeftInverse (fun T : Mat R r r => W' * T) (fun S => W * S) ∧
    Function.RightInverse (fun T : Mat R r r => W' * T) (fun S => W * S) := by
  refine ⟨fun S => ?_, fun T => ?_⟩
  · show W' * (W * S) = S
    rw [← mat_mul_assoc, h.2, mat_one_mul]
  · show W * (W' * T) = T
    rw [← mat_mul_assoc, h.1, mat_one_mul]

/-- **Units to units**: `S` is invertible iff `W S` is, for invertible `W`. -/
theorem randomizer_preserves_units [Semiring R] {r : Nat} (W W' : Mat R r r) (h : IsInverse W W') (S : Mat R r r) :
    (∃ S', IsInverse S S') ↔ (∃ T', IsInverse (W * S) T') := by
  constructor
  · rintro ⟨S', hs⟩
    refine ⟨S' * W', ?_, ?_⟩
    · rw [mat_mul_assoc, ← mat_mul_assoc S S' W', hs.1, mat_one_mul, h.1]
    · rw [mat_mul_assoc, ← mat_mul_assoc W' W S, h.2, mat_one_mul, hs.2]
  · rintro ⟨T', ht⟩
    refine ⟨T' * W, ?_, ?_⟩
    · have : S = W' * (W * S) := by rw [← mat_mul_assoc, h.2, mat_one_mul]
      rw [this, mat_mul_assoc, ← mat_mul_assoc (W * S) T' W, ht.1, mat_one_mul, h.2]
    · rw [mat_mul_assoc, ht.2]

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

/-- **Uniformity of the randomized block on `GL_r`**: let `L` enumerate all `r x r` matrices once each and let `U` be the
    unit predicate. For invertible `W` and every predicate `P`, the number of units `S` with `P (W S)` equals the number
    of units `S` with `P S`. With `S` uniform on `GL_r`, `W S` is therefore uniform on `GL_r`: whatever `W`'s structure,
    the mined block is distributed exactly like `S`. -/
theorem randomized_block_uniform_on_units [Semiring R] {r : Nat} (W W' : Mat R r r) (h : IsInverse W W')
    (L : List (Mat R r r)) (hnd : L.Nodup) (hall : ∀ S, S ∈ L)
    (U : Mat R r r → Bool) (hU : ∀ S, U S = true ↔ ∃ S', IsInverse S S') (P : Mat R r r → Bool) :
    L.countP (fun S => U S && P (W * S)) = L.countP (fun S => U S && P S) := by
  have hUW : ∀ S, U (W * S) = U S := fun S => by
    apply Bool.eq_iff_iff.mpr
    rw [hU, hU]
    exact (randomizer_preserves_units W W' h S).symm
  have hb := randomizer_left_mul_bijection W W' h
  have := countP_comp_bijection (fun S => W * S) (fun T => W' * T) (fun S => hb.1 S) (fun T => hb.2 T) L hnd hall
    (fun T => U T && P T)
  simp only [hUW] at this
  exact this

/-! ## A concrete instance over `GF(3)`, `r = 2`, by enumeration -/

abbrev M2 := Mat (Fin 3) 2 2

instance : NeZero (3 : Nat) := ⟨by decide⟩

def mk (a b c d : Fin 3) : M2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => a | 0, _ => b | _, 0 => c | _, _ => d

def ent (M : M2) (i j : Nat) (hi : i < 2) (hj : j < 2) : Fin 3 := M ⟨i, hi⟩ ⟨j, hj⟩

/-- All `81` matrices. -/
def allM2 : List M2 :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).flatMap fun c => (List.finRange 3).map fun d => mk a b c d

/-- `M` is a permutation matrix: `I` or the swap. -/
def isPerm (M : M2) : Bool :=
  (ent M 0 0 (by decide) (by decide) == 1 && ent M 0 1 (by decide) (by decide) == 0 &&
    ent M 1 0 (by decide) (by decide) == 0 && ent M 1 1 (by decide) (by decide) == 1) ||
  (ent M 0 0 (by decide) (by decide) == 0 && ent M 0 1 (by decide) (by decide) == 1 &&
    ent M 1 0 (by decide) (by decide) == 1 && ent M 1 1 (by decide) (by decide) == 0)

/-- `det M ≠ 0` over `GF(3)`. -/
def isUnit (M : M2) : Bool :=
  ent M 0 0 (by decide) (by decide) * ent M 1 1 (by decide) (by decide) -
    ent M 0 1 (by decide) (by decide) * ent M 1 0 (by decide) (by decide) != 0

/-- The swap permutation, a structured (gatherable) invertible block. -/
def swapW : M2 := mk 0 1 1 0

def mul2 (A B : M2) : M2 :=
  mk (ent A 0 0 (by decide) (by decide) * ent B 0 0 (by decide) (by decide) + ent A 0 1 (by decide) (by decide) * ent B 1 0 (by decide) (by decide))
     (ent A 0 0 (by decide) (by decide) * ent B 0 1 (by decide) (by decide) + ent A 0 1 (by decide) (by decide) * ent B 1 1 (by decide) (by decide))
     (ent A 1 0 (by decide) (by decide) * ent B 0 0 (by decide) (by decide) + ent A 1 1 (by decide) (by decide) * ent B 1 0 (by decide) (by decide))
     (ent A 1 0 (by decide) (by decide) * ent B 0 1 (by decide) (by decide) + ent A 1 1 (by decide) (by decide) * ent B 1 1 (by decide) (by decide))

/-- `mul2` is the `Mat` product (so the enumeration below is about the same multiplication as the bijection). -/
theorem mul2_eq_mat_mul (A B : M2) : mul2 A B = A * B := by
  apply mat_ext; intro i j
  show mul2 A B i j = ringSum 2 (fun t => A i t * B t j)
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
    first | (exfalso; omega) | (simp only [mul2, mk, ent, ringSum]; try rw [Semiring.add_zero])

def m2eqb (A B : M2) : Bool :=
  ent A 0 0 (by decide) (by decide) == ent B 0 0 (by decide) (by decide) &&
  ent A 0 1 (by decide) (by decide) == ent B 0 1 (by decide) (by decide) &&
  ent A 1 0 (by decide) (by decide) == ent B 1 0 (by decide) (by decide) &&
  ent A 1 1 (by decide) (by decide) == ent B 1 1 (by decide) (by decide)

theorem m2_eq_of (A B : M2) (h : m2eqb A B = true) : A = B := by
  simp only [m2eqb, Bool.and_eq_true, beq_iff_eq, ent] at h
  obtain ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ := h
  funext i j
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;> first | (exfalso; omega) | assumption

instance : DecidableEq M2 := fun A B =>
  if h : m2eqb A B = true then isTrue (m2_eq_of A B h) else isFalse (fun e => h (by subst e; simp [m2eqb]))

theorem m2_eta (S : M2) : S = mk (ent S 0 0 (by decide) (by decide)) (ent S 0 1 (by decide) (by decide))
    (ent S 1 0 (by decide) (by decide)) (ent S 1 1 (by decide) (by decide)) := by
  funext i j
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;> first | (exfalso; omega) | rfl

theorem allM2_complete : ∀ S, S ∈ allM2 := by
  have h : ∀ a b c d : Fin 3, mk a b c d ∈ allM2 := by decide +kernel
  intro S
  rw [m2_eta S]
  exact h _ _ _ _

theorem allM2_nodup : allM2.Nodup := by decide +kernel

def one2 : M2 := matOne 2

/-- The unit predicate, by search: `S` has a two-sided inverse among all matrices. -/
def unitB (S : M2) : Bool := allM2.any fun S' => m2eqb (mul2 S S') one2 && m2eqb (mul2 S' S) one2

theorem unitB_iff (S : M2) : unitB S = true ↔ ∃ S', IsInverse S S' := by
  constructor
  · intro h
    obtain ⟨S', _, h'⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h'
    refine ⟨S', ?_, ?_⟩
    · rw [← mul2_eq_mat_mul]; exact m2_eq_of _ _ h'.1
    · rw [← mul2_eq_mat_mul]; exact m2_eq_of _ _ h'.2
  · rintro ⟨S', h1, h2⟩
    apply List.any_eq_true.mpr
    refine ⟨S', allM2_complete S', ?_⟩
    rw [mul2_eq_mat_mul, mul2_eq_mat_mul, h1, h2]
    simp [m2eqb, one2]

theorem swap_inverse : IsInverse swapW swapW := by
  refine ⟨?_, ?_⟩ <;> (rw [← mul2_eq_mat_mul]; exact m2_eq_of _ _ (by decide +kernel))

/-- **Instance**: over `GF(3)`, `r = 2`, with `W` the swap permutation, `W S` for uniform `S ∈ GL_2(GF(3))` is uniform on
    `GL_2(GF(3))`: for every predicate `P`, as many units `S` have `P (W S)` as have `P S`. -/
theorem randomized_swap_block_uniform_gf3 (P : M2 → Bool) :
    allM2.countP (fun S => unitB S && P (swapW * S)) = allM2.countP (fun S => unitB S && P S) :=
  randomized_block_uniform_on_units swapW swapW swap_inverse allM2 allM2_nodup allM2_complete unitB unitB_iff P

/-- **`GF(3)`, `r = 2`**: `swap · S` is a permutation matrix for exactly as many `S` as `S` itself (`2` of `81`), and
    for exactly as many invertible `S` (`2` of the `48` units). The randomized structured block is gatherable no more
    often than a uniformly random block. -/
theorem randomized_permutation_block_is_gatherable_no_more_often_than_random :
    allM2.length = 81 ∧
    (allM2.filter fun S => isPerm (mul2 swapW S)).length = (allM2.filter isPerm).length ∧
    (allM2.filter isPerm).length = 2 ∧
    (allM2.filter isUnit).length = 48 ∧
    (allM2.filter fun S => isUnit S && isPerm (mul2 swapW S)).length = (allM2.filter fun S => isUnit S && isPerm S).length ∧
    (allM2.filter fun S => isUnit S && isPerm S).length = 2 ∧
    (allM2.filter unitB).length = 48 := by
  decide +kernel

/-- **#falsifier**: without the randomizer the mined block is `W` itself, a permutation, so a miner gathers instead of
    multiplying, every time. -/
theorem rejects_unrandomized_permutation_is_gatherable : isPerm swapW = true := by decide

/-- **#falsifier**: a zero block stays zero under the randomizer, so the verifier's rank check on the opened block is still
    needed. -/
def zeroMat [Semiring R] (r : Nat) : Mat R r r := fun _ _ => 0

theorem rejects_zero_block_not_rescued [Semiring R] {r : Nat} (S : Mat R r r) :
    zeroMat (R := R) r * S = zeroMat r := by
  apply mat_ext; intro i j
  show ringSum r (fun t => (0 : R) * S t j) = 0
  rw [ringSum_congr (g := fun _ => (0 : R)) (fun t => Semiring.zero_mul _)]
  exact ringSum_zero r

/-! ## `PTQ1_0`-native block admissibility teeth (zero dense `W S` overhead)

In the unified `PTQ1_0`-native weight binding (`weight_binding::block_admissible`), an opened `128 × 128`
ternary block must satisfy:
1. full rank `≥ 127`,
2. every one of the `12` off-diagonal `32 × 32` sub-blocks has rank `≥ 24`, and
3. the `16 × 16` Kronecker unfolding `K[4a+b, 4c+d] = W[32a+c, 32b+d]` has rank `≥ 12`.

Below we prove the structural rejection teeth:
- **Pigeonhole for every permutation in `S_128`**: any `128 × 128` matrix with `≤ 128` total nonzeros across
  the `12` off-diagonal `32 × 32` blocks must have at least one off-diagonal block with `≤ 10 < 24` nonzeros
  (hence rank `≤ 10 < 24`).
- **Diagonal / low-rank shift `D + u v^T`**: every off-diagonal block of a diagonal matrix is identically zero,
  and every off-diagonal block of `D + u v^T` equals the rank-`≤ 1` outer product `u_i v_j`.
- **Kronecker / Walsh-Hadamard `A ⊗ B`**: the `16 × 16` unfolding of any `A_4 ⊗ B_32` block factors as a
  single outer product `vec(A) vec(B)^T` (rank `≤ 1 < 12`). -/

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

/-- **#falsifier (low-rank shift `D + u v^T`)**: on any off-diagonal sub-block (`row` and `col` disjoint,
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

/-- **#falsifier (Kronecker / Walsh-Hadamard `A_4 ⊗ B_32`)**: the `16 × 16` Kronecker unfolding of any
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

end Hfhss.DarkPouw.WeightRandomizer

#print axioms Hfhss.DarkPouw.WeightRandomizer.pigeonhole_12_offdiag_perm
#print axioms Hfhss.DarkPouw.WeightRandomizer.perm_total_offdiag_nnz_le_128
#print axioms Hfhss.DarkPouw.WeightRandomizer.rejects_diag_plus_rank1_offdiag
#print axioms Hfhss.DarkPouw.WeightRandomizer.rejects_kronecker_unfolding_rank_one
