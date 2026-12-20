module

public import DsigProximity.Remaining
public import Mathlib.Algebra.CharP.Basic

/-!
# Novel-Basis Additive-Domain Affine Fold Correspondence

Links the Rust/main-tree BaseFold fiber combiner (`BinPcsVerify.foldPair`, `pcs.rs::fold_pair`) and
canonical final codeword (`BinPcsVerify.finalCodeword`, length `2^finalVars + 1` per `5ec899a3`) to
the `[CWYZ26]` Section 1.1 / Theorem 4.10 affine combiner `f_e + (α + β Y) f_o` over characteristic-2
fields:

1. **Normalized subspace vanishing recurrence (`subspacePolyIter`, `subspaceStep`):**
   `T_0(X) = X` and `T_{i+1}(X) = (T_i(X)^2 + T_i(X)) / a_i` (`a_i ≠ 0`). In characteristic 2 each step
   `q_i(x) = (x^2 + x) / a_i` is `𝔽_2`-linear, collapses fiber pairs `(x, x + 1)` to a single point `y`,
   has exact 2-to-1 preimage `{x, x + 1}`, and halves any injective coset / `𝔽_2`-linear subspace domain
   (`HalvingStep`, `cosetHalvingStep`).
2. **Fiber recovery & `foldPair` combiner identity (`foldPair_eq_affineCombiner`):**
   Recovering `f_e(y) = lo + x (lo + hi)` (`recoverEven`) and `f_o(y) = lo + hi` (`recoverOdd`) on the
   halved domain is an explicit bijection with `(lo, hi)` (`even_odd_bijection`), and
   `foldPair lo hi x y α β = lo + (x + α + β y)(lo + hi)` equals `f_e(y) + (α + β y) f_o(y)`,
   identifying `agreeSet` of `foldWord` directly with `Remaining.affineAgree`.
3. **Exact even/odd polynomial decomposition & novel-basis final encoding (`liftPoly`, `polyFoldStep`,
   `novelListPoly`, `novelFinalPoly`):**
   Every `P : F[X]` decomposes uniquely as `P = P_e(q(X)) + X P_o(q(X))` (`exists_unique_liftPoly`),
   with `deg P ≤ 2 d ↔ deg P_e ≤ d ∧ deg P_o ≤ d - 1` (`1 ≤ d`). Recursive novel-basis evaluation
   `novelListPoly` on coefficient lists of exact length `2^f + 1` maps injectively into
   `{P : F[X] | P.natDegree ≤ 2^f}`, whereas dropping the length guard breaks injectivity
   (`novelFinalPoly_length_tooth`, matching `5ec899a3`).
4. **Concrete `GF(4)` non-vacuity instance & perturbation tooth (`F4` section).**
-/

@[expose] public section

open Polynomial Finset

namespace DsigProximity

/-! ### Characteristic-2 ring helpers -/

section CharTwoHelpers

variable {R : Type*} [CommRing R] [CharP R 2]

theorem charTwo_two_eq_zero : (2 : R) = 0 := by
  simpa using (CharP.cast_eq_zero R 2)

theorem charTwo_add_self (x : R) : x + x = 0 := by
  calc x + x = (2 : R) * x := (two_mul x).symm
    _ = 0 * x := by rw [charTwo_two_eq_zero]
    _ = 0 := zero_mul x

theorem charTwo_neg (x : R) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact charTwo_add_self x

theorem charTwo_sub (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, charTwo_neg]

theorem charTwo_eq_iff_add_eq_zero {x y : R} : x = y ↔ x + y = 0 := by
  rw [← charTwo_sub, sub_eq_zero]

theorem charTwo_add_sq (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : R) * (x * y) := by ring
  rw [h, charTwo_two_eq_zero, zero_mul, add_zero]

end CharTwoHelpers

/-! ### Normalized subspace vanishing recurrence `T_0(x) = x`, `T_{i+1} = (T_i^2 + T_i) / a_i` -/

/-- Single normalized subspace quotient map `q_a(x) = (x^2 + x) / a`. -/
def subspaceStep {F : Type*} [Field F] (a x : F) : F := (x ^ 2 + x) / a

/-- Polynomial form `q_a(X) = a⁻¹ (X^2 + X)` of one domain-halving step. -/
noncomputable def subspaceStepPoly {F : Type*} [Field F] (a : F) : F[X] :=
  C a⁻¹ * (X ^ 2 + X)

/-- Normalized subspace vanishing polynomial recurrence:
`T_0(X) = X` and `T_{i+1}(X) = a_i⁻¹ (T_i(X)^2 + T_i(X))`. -/
noncomputable def subspacePolyIter {F : Type*} [Field F] (a : ℕ → F) : ℕ → F[X]
  | 0 => X
  | i + 1 => C (a i)⁻¹ * (subspacePolyIter a i ^ 2 + subspacePolyIter a i)

/-- Evaluation `T_i(x)` of the `i`-th normalized subspace polynomial. -/
noncomputable def subspaceEval {F : Type*} [Field F] (a : ℕ → F) (i : ℕ) (x : F) : F :=
  (subspacePolyIter a i).eval x

section SubspaceRecurrence

variable {F : Type*} [Field F]

theorem subspaceStepPoly_eval (a x : F) : (subspaceStepPoly a).eval x = subspaceStep a x := by
  simp [subspaceStepPoly, subspaceStep, div_eq_inv_mul]

theorem subspacePolyIter_succ_eq_comp (a : ℕ → F) (i : ℕ) :
    subspacePolyIter a (i + 1) = (subspaceStepPoly (a i)).comp (subspacePolyIter a i) := by
  simp [subspacePolyIter, subspaceStepPoly, add_comp, pow_comp]

theorem subspaceEval_zero_step (a : ℕ → F) (x : F) : subspaceEval a 0 x = x := by
  simp [subspaceEval, subspacePolyIter]

theorem subspaceEval_succ (a : ℕ → F) (i : ℕ) (x : F) :
    subspaceEval a (i + 1) x = subspaceStep (a i) (subspaceEval a i x) := by
  rw [subspaceEval, subspacePolyIter_succ_eq_comp, eval_comp, subspaceStepPoly_eval]
  rfl

theorem subspaceStepPoly_natDegree {a : F} (ha : a ≠ 0) : (subspaceStepPoly a).natDegree = 2 := by
  unfold subspaceStepPoly
  rw [natDegree_C_mul (inv_ne_zero ha)]
  have hlt : (X : F[X]).natDegree < (X ^ 2 : F[X]).natDegree := by simp
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

theorem subspaceStepPoly_ne_zero {a : F} (ha : a ≠ 0) : subspaceStepPoly a ≠ 0 := by
  intro h0
  have hd := subspaceStepPoly_natDegree ha
  rw [h0, natDegree_zero] at hd
  omega

theorem subspacePolyIter_natDegree {a : ℕ → F} :
    ∀ i, (∀ j < i, a j ≠ 0) → (subspacePolyIter a i).natDegree = 2 ^ i
  | 0, _ => by simp [subspacePolyIter]
  | i + 1, ha => by
    rw [subspacePolyIter_succ_eq_comp, natDegree_comp,
      subspaceStepPoly_natDegree (ha i (Nat.lt_succ_self i)),
      subspacePolyIter_natDegree i (fun j hj => ha j (Nat.lt_succ_of_lt hj))]
    ring

theorem subspaceStep_zero (a : F) : subspaceStep a 0 = 0 := by
  simp [subspaceStep]

variable [CharP F 2]

theorem subspaceStep_one (a : F) : subspaceStep a 1 = 0 := by
  simp [subspaceStep, charTwo_add_self]

/-- `q_a` is `𝔽_2`-linear in characteristic 2. -/
theorem subspaceStep_add (a x y : F) :
    subspaceStep a (x + y) = subspaceStep a x + subspaceStep a y := by
  unfold subspaceStep
  rw [charTwo_add_sq, ← add_div]
  congr 1
  ring

/-- Both points `(x, x + 1)` of a fiber pair map to the same point on the halved domain. -/
theorem subspaceStep_add_one (a x : F) : subspaceStep a (x + 1) = subspaceStep a x := by
  rw [subspaceStep_add, subspaceStep_one, add_zero]

/-- Exact 2-to-1 kernel of `subspaceStep a` when `a ≠ 0`. -/
theorem subspaceStep_eq_iff {a x x' : F} (ha : a ≠ 0) :
    subspaceStep a x = subspaceStep a x' ↔ x' = x ∨ x' = x + 1 := by
  constructor
  · intro h
    unfold subspaceStep at h
    have hnum : x ^ 2 + x = x' ^ 2 + x' := (div_left_inj₀ ha).mp h
    have hfac : (x' + x) * (x' + x + 1) = 0 := by
      have hexp : (x' + x) * (x' + x + 1) =
          (x' ^ 2 + x') + (x ^ 2 + x) + (2 : F) * (x * x') := by ring
      rw [hexp, hnum, charTwo_add_self, charTwo_two_eq_zero, zero_mul, add_zero]
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl (charTwo_eq_iff_add_eq_zero.mpr h0)
    · right
      refine charTwo_eq_iff_add_eq_zero.mpr ?_
      simpa [add_assoc] using h1
  · rintro (rfl | rfl)
    · rfl
    · exact (subspaceStep_add_one a x).symm

omit [CharP F 2] in
theorem subspaceEval_zero (a : ℕ → F) (i : ℕ) : subspaceEval a i 0 = 0 := by
  induction i with
  | zero => simp [subspaceEval_zero_step]
  | succ i ih => rw [subspaceEval_succ, ih, subspaceStep_zero]

theorem subspaceEval_add (a : ℕ → F) (i : ℕ) (x y : F) :
    subspaceEval a i (x + y) = subspaceEval a i x + subspaceEval a i y := by
  induction i with
  | zero => simp [subspaceEval_zero_step]
  | succ i ih => rw [subspaceEval_succ, subspaceEval_succ, subspaceEval_succ, ih, subspaceStep_add]

end SubspaceRecurrence

/-! ### Injective coset / `𝔽_2`-linear subspace domain halving -/

/-- One domain-halving step from `2 n` points to `n` points with fiber pairs `(x_j, x_j + 1)`
mapped to `y_j = (x_j^2 + x_j) / a`. Covers both linear subspaces and coset domains (`wire.md`). -/
structure HalvingStep (F : Type*) [Field F] (n : ℕ) where
  dom₀ : Fin (2 * n) → F
  dom₁ : Fin n → F
  a : F
  ha : a ≠ 0
  hdom₀ : Function.Injective dom₀
  hpair : ∀ j : Fin n, dom₀ ⟨2 * j.val + 1, by omega⟩ = dom₀ ⟨2 * j.val, by omega⟩ + 1
  hhalve : ∀ j : Fin n, dom₁ j = subspaceStep a (dom₀ ⟨2 * j.val, by omega⟩)

namespace HalvingStep

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

theorem dom₁_eq_odd (H : HalvingStep F n) (j : Fin n) :
    H.dom₁ j = subspaceStep H.a (H.dom₀ ⟨2 * j.val + 1, by omega⟩) := by
  rw [H.hhalve j, H.hpair j, subspaceStep_add_one]

/-- Halving an injective pair-structured domain preserves injectivity. -/
theorem dom₁_injective (H : HalvingStep F n) : Function.Injective H.dom₁ := by
  intro j k hjk
  rw [H.hhalve j, H.hhalve k] at hjk
  rcases (subspaceStep_eq_iff H.ha).mp hjk with heven | hodd
  · have hidx := H.hdom₀ heven.symm
    have hval : 2 * j.val = 2 * k.val := congrArg Fin.val hidx
    exact Fin.ext (by omega)
  · rw [← H.hpair j] at hodd
    have hidx := H.hdom₀ hodd
    have hval : 2 * k.val = 2 * j.val + 1 := congrArg Fin.val hidx
    omega

end HalvingStep

/-- Binary linear combination `∑_{k < m} bit_k(idx) · v_k` indexing an `𝔽_2`-subspace. -/
def f2Sum {F : Type*} [AddCommMonoid F] {m : ℕ} (v : Fin m → F) (idx : Fin (2 ^ m)) : F :=
  ∑ k : Fin m, if idx.val.testBit k.val then v k else 0

/-- Coset domain `c₀ + ∑_{k < m} bit_k(idx) · v_k`. -/
def cosetDomain {F : Type*} [AddCommMonoid F] {m : ℕ} (c₀ : F) (v : Fin m → F)
    (idx : Fin (2 ^ m)) : F :=
  c₀ + f2Sum v idx

/-- `v` is `𝔽_2`-linearly independent when binary sums over `Fin (2 ^ m)` are injective. -/
def F2Independent {F : Type*} [AddCommMonoid F] {m : ℕ} (v : Fin m → F) : Prop :=
  Function.Injective (f2Sum v)

section CosetSubspaceStep

theorem cosetDomain_injective {F : Type*} [AddCancelCommMonoid F] {m : ℕ} (c₀ : F)
    {v : Fin m → F} (hv : F2Independent v) :
    Function.Injective (cosetDomain c₀ v) := by
  intro i j hij
  exact hv (add_left_cancel hij)

theorem f2Sum_zero {F : Type*} [AddCommMonoid F] {m : ℕ} (v : Fin m → F) :
    f2Sum v ⟨0, Nat.two_pow_pos m⟩ = 0 := by
  simp [f2Sum]

theorem f2Sum_single_bit {F : Type*} [AddCommMonoid F] {m : ℕ} (v : Fin m → F) (r : Fin m) :
    f2Sum v ⟨2 ^ r.val, Nat.pow_lt_pow_right (by omega) r.isLt⟩ = v r := by
  unfold f2Sum
  rw [Finset.sum_eq_single r]
  · simp [Nat.testBit_two_pow_self]
  · intro k _ hkr
    have hne : r.val ≠ k.val := fun h => hkr (Fin.ext h).symm
    simp [hne]
  · intro hr; exact False.elim (hr (mem_univ r))

theorem f2Sum_pair {F : Type*} [AddCommMonoid F] {d : ℕ} (v : Fin (d + 1) → F)
    (j : Fin (2 ^ d)) (b : Bool) :
    f2Sum v ⟨2 * j.val + b.toNat, by cases b <;> (simp [Nat.pow_succ]; omega)⟩ =
      (if b then v 0 else 0) + f2Sum (fun k : Fin d => v k.succ) j := by
  unfold f2Sum
  rw [Fin.sum_univ_succ]
  congr 1
  · cases b <;> simp [Nat.testBit_zero]
  · refine sum_congr rfl fun k _ => ?_
    have hbit : (2 * j.val + b.toNat).testBit (k.val + 1) = j.val.testBit k.val := by
      have hdiv : (2 * j.val + b.toNat) / 2 = j.val := by
        cases b
        · simp
        · simp; omega
      rw [Nat.testBit_succ, hdiv]
    rw [Fin.val_succ, hbit]

variable {F : Type*} [Field F] [CharP F 2]

/-- In an `𝔽_2`-independent normalized basis (`v 0 = 1`), the first twiddle scale
`a = v_1^2 + v_1` is nonzero. -/
theorem f2Independent_scale_ne_zero {d : ℕ} {v : Fin (d + 2) → F}
    (hv : F2Independent v) (hv0 : v 0 = 1) : (v 1) ^ 2 + v 1 ≠ 0 := by
  intro ha0
  have h1 : subspaceStep (1 : F) (v 1) = subspaceStep (1 : F) 0 := by
    simp [subspaceStep, ha0]
  rcases (subspaceStep_eq_iff one_ne_zero).mp (h1.symm) with h0' | h1'
  · have heq : f2Sum v ⟨2 ^ (1 : Fin (d + 2)).val,
        Nat.pow_lt_pow_right (by omega) (1 : Fin (d + 2)).isLt⟩ =
        f2Sum v ⟨0, Nat.two_pow_pos (d + 2)⟩ := by
      rw [f2Sum_single_bit v 1, f2Sum_zero, h0']
    have hval := congrArg Fin.val (hv heq)
    simp at hval
  · have heq : f2Sum v ⟨2 ^ (1 : Fin (d + 2)).val,
        Nat.pow_lt_pow_right (by omega) (1 : Fin (d + 2)).isLt⟩ =
        f2Sum v ⟨2 ^ (0 : Fin (d + 2)).val,
          Nat.pow_lt_pow_right (by omega) (0 : Fin (d + 2)).isLt⟩ := by
      rw [f2Sum_single_bit v 1, f2Sum_single_bit v 0, h1', zero_add, hv0]
    have hval := congrArg Fin.val (hv heq)
    simp at hval

/-- Advancing an `𝔽_2`-independent normalized basis (`v 0 = 1`) by `v'_k = (v_{k+1}^2 + v_{k+1}) / a`
preserves `𝔽_2`-independence and `v' 0 = 1`. -/
theorem cosetBasis_advance {d : ℕ} {v : Fin (d + 2) → F}
    (hv : F2Independent v) (hv0 : v 0 = 1) :
    let a := (v 1) ^ 2 + v 1
    let v₁ : Fin (d + 1) → F := fun k => subspaceStep a (v k.succ)
    F2Independent v₁ ∧ v₁ 0 = 1 := by
  intro a v₁
  have ha : a ≠ 0 := f2Independent_scale_ne_zero hv hv0
  have hsum : ∀ j : Fin (2 ^ (d + 1)),
      f2Sum v₁ j = subspaceStep a (f2Sum (fun k : Fin (d + 1) => v k.succ) j) := by
    intro j
    unfold f2Sum
    induction (univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simp [subspaceStep_zero]
    | insert k s hks ih =>
      rw [sum_insert hks, sum_insert hks, subspaceStep_add, ih]
      split_ifs <;> simp [v₁, subspaceStep_zero]
  refine ⟨?_, div_self ha⟩
  intro j₁ j₂ hj
  rw [hsum j₁, hsum j₂] at hj
  rcases (subspaceStep_eq_iff ha).mp hj with heq | hodd
  · have hp1 := f2Sum_pair v j₁ false
    have hp2 := f2Sum_pair v j₂ false
    simp only [Bool.toNat_false, add_zero, Bool.false_eq_true, ↓reduceIte, zero_add] at hp1 hp2
    have hfv : f2Sum v ⟨2 * j₁.val, by simp [Nat.pow_succ]; omega⟩ =
        f2Sum v ⟨2 * j₂.val, by simp [Nat.pow_succ]; omega⟩ := by
      rw [hp1, hp2, heq]
    have hval : 2 * j₁.val = 2 * j₂.val := congrArg Fin.val (hv hfv)
    exact Fin.ext (by omega)
  · have hp1 := f2Sum_pair v j₁ true
    have hp2 := f2Sum_pair v j₂ false
    simp only [Bool.toNat_true, Bool.toNat_false, add_zero, ↓reduceIte,
      Bool.false_eq_true, zero_add, hv0] at hp1 hp2
    have hfv : f2Sum v ⟨2 * j₂.val, by simp [Nat.pow_succ]; omega⟩ =
        f2Sum v ⟨2 * j₁.val + 1, by simp [Nat.pow_succ]; omega⟩ := by
      rw [hp2, hp1, hodd, add_comm]
    have hval : 2 * j₂.val = 2 * j₁.val + 1 := congrArg Fin.val (hv hfv)
    omega

/-- Concrete `HalvingStep` built from any `𝔽_2`-independent normalized basis (`v 0 = 1`) and
coset shift `c₀` (`pcs.rs::Subspaces`). -/
noncomputable def cosetHalvingStep {d : ℕ} (c₀ : F) (v : Fin (d + 2) → F)
    (hv : F2Independent v) (hv0 : v 0 = 1) : HalvingStep F (2 ^ (d + 1)) :=
  let a := (v 1) ^ 2 + v 1
  let v₁ : Fin (d + 1) → F := fun k => subspaceStep a (v k.succ)
  let c₁ : F := subspaceStep a c₀
  { dom₀ := fun i => cosetDomain c₀ v ⟨i.val, by simp [Nat.pow_succ]; omega⟩
    dom₁ := cosetDomain c₁ v₁
    a := a
    ha := f2Independent_scale_ne_zero hv hv0
    hdom₀ := fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (cosetDomain_injective c₀ hv h))
    hpair := fun j => by
      have hp0 := f2Sum_pair v j false
      have hp1 := f2Sum_pair v j true
      simp only [Bool.toNat_false, add_zero, Bool.false_eq_true, ↓reduceIte, zero_add,
        Bool.toNat_true, hv0] at hp0 hp1
      simp only [cosetDomain, hp0, hp1]
      ring
    hhalve := fun j => by
      have hp := f2Sum_pair v j false
      simp only [Bool.toNat_false, add_zero, Bool.false_eq_true, ↓reduceIte, zero_add] at hp
      have hsum : f2Sum v₁ j = subspaceStep a (f2Sum (fun k : Fin (d + 1) => v k.succ) j) := by
        unfold f2Sum
        induction (univ : Finset (Fin (d + 1))) using Finset.induction_on with
        | empty => simp [subspaceStep_zero]
        | insert k s hks ih =>
          rw [sum_insert hks, sum_insert hks, subspaceStep_add, ih]
          split_ifs <;> simp [v₁, subspaceStep_zero]
      simp only [cosetDomain, c₁, subspaceStep_add, hsum, hp] }

end CosetSubspaceStep

/-! ### `foldPair`, even/odd recovery on the halved domain, and `[CWYZ26]` combiner identity -/

/-- Exact copy of the main-tree/Rust fiber fold (`BinPcsVerify.foldPair`, `pcs.rs::fold_pair`):
`lo + (x + α + β y)(lo + hi)`. -/
def foldPair {R : Type*} [CommRing R] (lo hi x y α β : R) : R :=
  lo + (x + α + β * y) * (lo + hi)

/-- Recovered even word `f_e(y_j) = lo + x_j (lo + hi)` on the halved domain. -/
def recoverEven {R : Type*} [CommRing R] {n : ℕ} (w dom₀ : Fin (2 * n) → R) (j : Fin n) : R :=
  let lo := w ⟨2 * j.val, by omega⟩
  let hi := w ⟨2 * j.val + 1, by omega⟩
  lo + dom₀ ⟨2 * j.val, by omega⟩ * (lo + hi)

/-- Recovered odd word `f_o(y_j) = lo + hi` on the halved domain. -/
def recoverOdd {R : Type*} [CommRing R] {n : ℕ} (w : Fin (2 * n) → R) (j : Fin n) : R :=
  w ⟨2 * j.val, by omega⟩ + w ⟨2 * j.val + 1, by omega⟩

/-- One whole-word fiber fold from `2 n` points to `n` points. -/
def foldWord {R : Type*} [CommRing R] {n : ℕ} (w dom₀ : Fin (2 * n) → R) (dom₁ : Fin n → R)
    (α β : R) (j : Fin n) : R :=
  foldPair (w ⟨2 * j.val, by omega⟩) (w ⟨2 * j.val + 1, by omega⟩)
    (dom₀ ⟨2 * j.val, by omega⟩) (dom₁ j) α β

/-- **Pointwise fold-to-combiner correspondence.** `foldPair lo hi x y α β` evaluates the
`[CWYZ26]` Section 1.1 affine combiner `f_e + (α + β y) f_o` on `f_e = lo + x (lo + hi)` and
`f_o = lo + hi`. -/
theorem foldPair_eq_affineCombiner {R : Type*} [CommRing R] (lo hi x y α β : R) :
    foldPair lo hi x y α β = (lo + x * (lo + hi)) + (α + β * y) * (lo + hi) := by
  unfold foldPair
  ring

theorem foldWord_eq_affineCombiner {R : Type*} [CommRing R] {n : ℕ} (w dom₀ : Fin (2 * n) → R)
    (dom₁ : Fin n → R) (α β : R) (j : Fin n) :
    foldWord w dom₀ dom₁ α β j =
      recoverEven w dom₀ j + (α + β * dom₁ j) * recoverOdd w j :=
  foldPair_eq_affineCombiner _ _ _ _ _ _

/-- **Agreement-set bridge to `CWYZ26_Thm4_10`.** Agreement of `P` with `foldWord` on `dom₁` is
identically `Remaining.affineAgree` for `(recoverEven w dom₀, recoverOdd w)`. -/
theorem agreeSet_foldWord_eq_affineAgree {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (w dom₀ : Fin (2 * n) → F) (dom₁ : Fin n → F) (α β : F) (P : F[X]) :
    agreeSet dom₁ (foldWord w dom₀ dom₁ α β) P =
      affineAgree dom₁ (recoverEven w dom₀) (recoverOdd w) α β P := by
  ext j
  simp [agreeSet, affineAgree, foldWord_eq_affineCombiner]

/-- **Inverse recovery in characteristic 2.** `(lo, hi)` and `(f_e, f_o)` determine each other
bijectively via `lo = f_e + x f_o` and `hi = f_e + (x + 1) f_o`. -/
theorem even_odd_bijection {R : Type*} [CommRing R] [CharP R 2] (lo hi x : R) :
    let fe := lo + x * (lo + hi)
    let fo := lo + hi
    fe + x * fo = lo ∧ fe + (x + 1) * fo = hi := by
  dsimp only
  constructor
  · calc lo + x * (lo + hi) + x * (lo + hi)
        = lo + (x * (lo + hi) + x * (lo + hi)) := by ring
      _ = lo + 0 := by rw [charTwo_add_self]
      _ = lo := add_zero lo
  · calc lo + x * (lo + hi) + (x + 1) * (lo + hi)
        = (lo + lo) + hi + (x * (lo + hi) + x * (lo + hi)) := by ring
      _ = 0 + hi + 0 := by rw [charTwo_add_self lo, charTwo_add_self (x * (lo + hi))]
      _ = hi := by simp

theorem recover_eq_iff_pair_eq {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (w dom₀ : Fin (2 * n) → R) (hpair : ∀ j : Fin n,
      dom₀ ⟨2 * j.val + 1, by omega⟩ = dom₀ ⟨2 * j.val, by omega⟩ + 1)
    (j : Fin n) (feVal foVal : R) :
    (recoverEven w dom₀ j = feVal ∧ recoverOdd w j = foVal) ↔
      (w ⟨2 * j.val, by omega⟩ = feVal + dom₀ ⟨2 * j.val, by omega⟩ * foVal ∧
       w ⟨2 * j.val + 1, by omega⟩ = feVal + dom₀ ⟨2 * j.val + 1, by omega⟩ * foVal) := by
  set lo := w ⟨2 * j.val, by omega⟩
  set hi := w ⟨2 * j.val + 1, by omega⟩
  set x := dom₀ ⟨2 * j.val, by omega⟩
  rw [hpair j]
  constructor
  · rintro ⟨hfe, hfo⟩
    rw [← hfe, ← hfo]
    exact ⟨(even_odd_bijection lo hi x).1.symm, (even_odd_bijection lo hi x).2.symm⟩
  · rintro ⟨hlo, hhi⟩
    have hfo : lo + hi = foVal := by
      rw [hlo, hhi]
      calc (feVal + x * foVal) + (feVal + (x + 1) * foVal)
          = (feVal + feVal) + (x * foVal + x * foVal) + foVal := by ring
        _ = 0 + 0 + foVal := by rw [charTwo_add_self, charTwo_add_self]
        _ = foVal := by simp
    refine ⟨?_, hfo⟩
    show lo + x * (lo + hi) = feVal
    rw [hfo, hlo]
    calc feVal + x * foVal + x * foVal = feVal + (x * foVal + x * foVal) := by ring
      _ = feVal + 0 := by rw [charTwo_add_self]
      _ = feVal := add_zero _

/-! ### Polynomial lift `P_e(q(X)) + X P_o(q(X))`, exact degree split, and `polyFoldStep` -/

/-- Lift an even/odd polynomial pair `(P_e, P_o)` on the halved variable `Y = q_a(X)` back to the
parent domain: `P(X) = P_e(q_a(X)) + X P_o(q_a(X))`. -/
noncomputable def liftPoly {F : Type*} [Field F] (a : F) (Pe Po : F[X]) : F[X] :=
  Pe.comp (subspaceStepPoly a) + X * Po.comp (subspaceStepPoly a)

/-- The `[CWYZ26]` affine polynomial combiner `P_e(Y) + (α + β Y) P_o(Y)`. -/
noncomputable def affineFoldPoly {F : Type*} [Field F] (α β : F) (Pe Po : F[X]) : F[X] :=
  Pe + (C α + C β * X) * Po

section PolyFold

variable {F : Type*} [Field F]

theorem liftPoly_zero (a : F) : liftPoly a (0 : F[X]) 0 = 0 := by
  simp [liftPoly]

theorem liftPoly_add (a : F) (Pe₁ Po₁ Pe₂ Po₂ : F[X]) :
    liftPoly a (Pe₁ + Pe₂) (Po₁ + Po₂) = liftPoly a Pe₁ Po₁ + liftPoly a Pe₂ Po₂ := by
  simp only [liftPoly, add_comp]
  ring

theorem liftPoly_C (a c : F) : liftPoly a (C c) 0 = C c := by
  simp [liftPoly]

theorem liftPoly_eval (a : F) (Pe Po : F[X]) (x : F) :
    (liftPoly a Pe Po).eval x =
      Pe.eval (subspaceStep a x) + x * Po.eval (subspaceStep a x) := by
  simp [liftPoly, eval_comp, subspaceStepPoly_eval]

theorem comp_subspaceStepPoly_ne_zero {a : F} (ha : a ≠ 0) {P : F[X]} (hP : P ≠ 0) :
    P.comp (subspaceStepPoly a) ≠ 0 := by
  by_cases hd : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hP ⊢
    simpa using hP
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [natDegree_comp, subspaceStepPoly_natDegree ha, natDegree_zero] at hdeg
    omega

theorem natDegree_affineFoldPoly_le {d : ℕ} (hd : 1 ≤ d) (α β : F) {Pe Po : F[X]}
    (hPe : Pe.natDegree ≤ d) (hPo : Po.natDegree ≤ d - 1) :
    (affineFoldPoly α β Pe Po).natDegree ≤ d := by
  unfold affineFoldPoly
  refine (natDegree_add_le _ _).trans (max_le hPe ?_)
  refine natDegree_mul_le.trans ?_
  have hlin : (C α + C β * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le β X).trans natDegree_X_le
  omega

variable [CharP F 2]

/-- Novel-basis `times_y` step (`pcs.rs::times_y_ext`): since `X^2 = a q_a(X) + X` in
characteristic 2, multiplying `P_e(q_a(X)) + X P_o(q_a(X))` by `X` yields
`(a Y P_o)(q_a(X)) + X (P_e + P_o)(q_a(X))`. -/
theorem mul_X_liftPoly {a : F} (ha : a ≠ 0) (Pe Po : F[X]) :
    X * liftPoly a Pe Po = liftPoly a (C a * X * Po) (Pe + Po) := by
  have hXX : (X : F[X]) + X = 0 := by
    ext k
    simp [charTwo_add_self]
  have hX2 : (X : F[X]) ^ 2 = C a * subspaceStepPoly a + X := by
    unfold subspaceStepPoly
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, add_assoc, hXX, add_zero]
  unfold liftPoly
  simp only [mul_comp, C_comp, X_comp, add_comp]
  calc X * (Pe.comp (subspaceStepPoly a) + X * Po.comp (subspaceStepPoly a))
      = X * Pe.comp (subspaceStepPoly a) + X ^ 2 * Po.comp (subspaceStepPoly a) := by ring
    _ = X * Pe.comp (subspaceStepPoly a) +
          (C a * subspaceStepPoly a + X) * Po.comp (subspaceStepPoly a) := by rw [hX2]
    _ = C a * subspaceStepPoly a * Po.comp (subspaceStepPoly a) +
          X * (Pe.comp (subspaceStepPoly a) + Po.comp (subspaceStepPoly a)) := by ring

theorem liftPoly_eval_add_one (a : F) (Pe Po : F[X]) (x : F) :
    (liftPoly a Pe Po).eval (x + 1) =
      Pe.eval (subspaceStep a x) + (x + 1) * Po.eval (subspaceStep a x) := by
  rw [liftPoly_eval, subspaceStep_add_one]

/-- **Honest polynomial fold link.** Applying `foldPair` to the pair evaluations `(P(x), P(x + 1))`
of `P = liftPoly a Pe Po` evaluates `affineFoldPoly α β Pe Po = Pe + (α + β Y) Po` at
`y = subspaceStep a x`. -/
theorem foldPair_liftPoly_eval (a : F) (Pe Po : F[X]) (x α β : F) :
    foldPair ((liftPoly a Pe Po).eval x) ((liftPoly a Pe Po).eval (x + 1))
        x (subspaceStep a x) α β =
      (affineFoldPoly α β Pe Po).eval (subspaceStep a x) := by
  rw [foldPair_eq_affineCombiner, liftPoly_eval, liftPoly_eval_add_one]
  simp only [affineFoldPoly, eval_add, eval_mul, eval_C, eval_X]
  set y := subspaceStep a x
  have hfo : (Pe.eval y + x * Po.eval y) + (Pe.eval y + (x + 1) * Po.eval y) = Po.eval y := by
    calc (Pe.eval y + x * Po.eval y) + (Pe.eval y + (x + 1) * Po.eval y)
        = (Pe.eval y + Pe.eval y) + (x * Po.eval y + x * Po.eval y) + Po.eval y := by ring
      _ = 0 + 0 + Po.eval y := by rw [charTwo_add_self, charTwo_add_self]
      _ = Po.eval y := by simp
  have hfe : (Pe.eval y + x * Po.eval y) + x * Po.eval y = Pe.eval y := by
    calc Pe.eval y + x * Po.eval y + x * Po.eval y
        = Pe.eval y + (x * Po.eval y + x * Po.eval y) := by ring
      _ = Pe.eval y + 0 := by rw [charTwo_add_self]
      _ = Pe.eval y := add_zero _
  rw [hfo, hfe]

omit [CharP F 2] in
/-- Parity of degrees prevents any cancellation between `Pe(q_a(X))` (even degree) and
`X Po(q_a(X))` (odd degree), so `liftPoly a` has trivial kernel. -/
theorem liftPoly_eq_zero_iff {a : F} (ha : a ≠ 0) (Pe Po : F[X]) :
    liftPoly a Pe Po = 0 ↔ Pe = 0 ∧ Po = 0 := by
  constructor
  · intro h0
    unfold liftPoly at h0
    by_cases hPe : Pe = 0
    · subst hPe
      simp only [zero_comp, zero_add, mul_eq_zero, X_ne_zero, false_or] at h0
      refine ⟨rfl, ?_⟩
      by_contra hPo
      exact comp_subspaceStepPoly_ne_zero ha hPo h0
    · by_cases hPo : Po = 0
      · subst hPo
        simp only [zero_comp, mul_zero, add_zero] at h0
        exact False.elim (comp_subspaceStepPoly_ne_zero ha hPe h0)
      · have hEven : (Pe.comp (subspaceStepPoly a)).natDegree = 2 * Pe.natDegree := by
          rw [natDegree_comp, subspaceStepPoly_natDegree ha]; ring
        have hPoComp : Po.comp (subspaceStepPoly a) ≠ 0 := comp_subspaceStepPoly_ne_zero ha hPo
        have hOdd : (X * Po.comp (subspaceStepPoly a)).natDegree = 1 + 2 * Po.natDegree := by
          have h1 : (X * Po.comp (subspaceStepPoly a)).natDegree =
              1 + (Po.comp (subspaceStepPoly a)).natDegree := by
            simpa using natDegree_mul X_ne_zero hPoComp
          rw [h1, natDegree_comp, subspaceStepPoly_natDegree ha]
          ring
        have hne : (Pe.comp (subspaceStepPoly a)).natDegree ≠
            (X * Po.comp (subspaceStepPoly a)).natDegree := by omega
        have hpos : 0 < (Pe.comp (subspaceStepPoly a) +
            X * Po.comp (subspaceStepPoly a)).natDegree := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [natDegree_add_eq_right_of_natDegree_lt hlt]; omega
          · rw [natDegree_add_eq_left_of_natDegree_lt hgt]; omega
        rw [h0, natDegree_zero] at hpos
        omega
  · rintro ⟨rfl, rfl⟩
    exact liftPoly_zero a

theorem liftPoly_injective {a : F} (ha : a ≠ 0) {Pe₁ Po₁ Pe₂ Po₂ : F[X]} :
    liftPoly a Pe₁ Po₁ = liftPoly a Pe₂ Po₂ ↔ Pe₁ = Pe₂ ∧ Po₁ = Po₂ := by
  constructor
  · intro h
    have hsum : liftPoly a (Pe₁ + Pe₂) (Po₁ + Po₂) = 0 := by
      rw [liftPoly_add, h]
      ext k
      simp [charTwo_add_self]
    obtain ⟨he, ho⟩ := (liftPoly_eq_zero_iff ha _ _).mp hsum
    refine ⟨?_, ?_⟩
    · ext k; exact charTwo_eq_iff_add_eq_zero.mpr (by simpa using congrArg (fun p => p.coeff k) he)
    · ext k; exact charTwo_eq_iff_add_eq_zero.mpr (by simpa using congrArg (fun p => p.coeff k) ho)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every polynomial in `F[X]` decomposes as `liftPoly a Pe Po` when `a ≠ 0`. -/
theorem exists_liftPoly {a : F} (ha : a ≠ 0) (P : F[X]) :
    ∃ Pe Po : F[X], P = liftPoly a Pe Po := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨C c, 0, (liftPoly_C a c).symm⟩
  | add p q ihp ihq =>
    obtain ⟨Pe₁, Po₁, rfl⟩ := ihp
    obtain ⟨Pe₂, Po₂, rfl⟩ := ihq
    exact ⟨Pe₁ + Pe₂, Po₁ + Po₂, (liftPoly_add a Pe₁ Po₁ Pe₂ Po₂).symm⟩
  | monomial n c ihn =>
    obtain ⟨Pe, Po, hP⟩ := ihn
    refine ⟨C a * X * Po, Pe + Po, ?_⟩
    calc C c * X ^ (n + 1) = X * (C c * X ^ n) := by ring
      _ = X * liftPoly a Pe Po := by rw [hP]
      _ = liftPoly a (C a * X * Po) (Pe + Po) := mul_X_liftPoly ha Pe Po

/-- Exact existence and uniqueness of the novel-basis even/odd split. -/
theorem exists_unique_liftPoly {a : F} (ha : a ≠ 0) (P : F[X]) :
    ∃! pair : F[X] × F[X], P = liftPoly a pair.1 pair.2 := by
  obtain ⟨Pe, Po, hP⟩ := exists_liftPoly ha P
  refine ⟨(Pe, Po), hP, ?_⟩
  rintro ⟨Qe, Qo⟩ hQ
  obtain ⟨rfl, rfl⟩ := (liftPoly_injective ha).mp (hQ.symm.trans hP)
  rfl

omit [CharP F 2] in
/-- Exact degree characterization of `liftPoly a Pe Po` for `1 ≤ d` (`a ≠ 0`). -/
theorem liftPoly_natDegree_le_iff {a : F} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (Pe Po : F[X]) :
    (liftPoly a Pe Po).natDegree ≤ 2 * d ↔ Pe.natDegree ≤ d ∧ Po.natDegree ≤ d - 1 := by
  constructor
  · intro hdeg
    unfold liftPoly at hdeg
    by_cases hPo : Po = 0
    · subst hPo
      simp only [zero_comp, mul_zero, add_zero, natDegree_comp,
        subspaceStepPoly_natDegree ha] at hdeg
      exact ⟨by omega, by simp⟩
    · have hPoComp : Po.comp (subspaceStepPoly a) ≠ 0 := comp_subspaceStepPoly_ne_zero ha hPo
      have hOdd : (X * Po.comp (subspaceStepPoly a)).natDegree = 1 + 2 * Po.natDegree := by
        have h1 : (X * Po.comp (subspaceStepPoly a)).natDegree =
            1 + (Po.comp (subspaceStepPoly a)).natDegree := by
          simpa using natDegree_mul X_ne_zero hPoComp
        rw [h1, natDegree_comp, subspaceStepPoly_natDegree ha]
        ring
      by_cases hPe : Pe = 0
      · subst hPe
        simp only [zero_comp, zero_add, hOdd] at hdeg
        exact ⟨by simp, by omega⟩
      · have hEven : (Pe.comp (subspaceStepPoly a)).natDegree = 2 * Pe.natDegree := by
          rw [natDegree_comp, subspaceStepPoly_natDegree ha]; ring
        have hne : (Pe.comp (subspaceStepPoly a)).natDegree ≠
            (X * Po.comp (subspaceStepPoly a)).natDegree := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [natDegree_add_eq_right_of_natDegree_lt hlt] at hdeg
          omega
        · rw [natDegree_add_eq_left_of_natDegree_lt hgt] at hdeg
          omega
  · rintro ⟨hPe, hPo⟩
    unfold liftPoly
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_comp, subspaceStepPoly_natDegree ha]; omega
    · by_cases hPo0 : Po = 0
      · simp [hPo0]
      · have hPoComp : Po.comp (subspaceStepPoly a) ≠ 0 := comp_subspaceStepPoly_ne_zero ha hPo0
        have h1 : (X * Po.comp (subspaceStepPoly a)).natDegree =
            1 + (Po.comp (subspaceStepPoly a)).natDegree := by
          simpa using natDegree_mul X_ne_zero hPoComp
        rw [h1, natDegree_comp, subspaceStepPoly_natDegree ha]
        omega

open Classical in
/-- Unique `(P_e, P_o)` pair satisfying `P = liftPoly a P_e P_o` when `a ≠ 0`. -/
noncomputable def evenOddSplit (a : F) (P : F[X]) : F[X] × F[X] :=
  if ha : a ≠ 0 then Classical.choose (exists_unique_liftPoly ha P) else (0, 0)

theorem liftPoly_evenOddSplit {a : F} (ha : a ≠ 0) (P : F[X]) :
    liftPoly a (evenOddSplit a P).1 (evenOddSplit a P).2 = P := by
  classical
  have heq : evenOddSplit a P = Classical.choose (exists_unique_liftPoly ha P) := by
    unfold evenOddSplit
    exact dite_eq_left_of_eq_true (eq_true ha)
  rw [heq]
  exact (Classical.choose_spec (exists_unique_liftPoly ha P)).1.symm

theorem evenOddSplit_liftPoly {a : F} (ha : a ≠ 0) (Pe Po : F[X]) :
    evenOddSplit a (liftPoly a Pe Po) = (Pe, Po) := by
  have h := liftPoly_evenOddSplit ha (liftPoly a Pe Po)
  obtain ⟨he, ho⟩ := (liftPoly_injective ha).mp h
  exact Prod.ext he ho

/-- Total polynomial fold step `P ↦ P_e + (α + β Y) P_o` on `F[X]`. -/
noncomputable def polyFoldStep (a α β : F) (P : F[X]) : F[X] :=
  let pair := evenOddSplit a P
  affineFoldPoly α β pair.1 pair.2

theorem polyFoldStep_liftPoly {a : F} (ha : a ≠ 0) (α β : F) (Pe Po : F[X]) :
    polyFoldStep a α β (liftPoly a Pe Po) = affineFoldPoly α β Pe Po := by
  simp [polyFoldStep, evenOddSplit_liftPoly ha Pe Po]

theorem natDegree_polyFoldStep_le {a : F} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (α β : F) {P : F[X]} (hP : P.natDegree ≤ 2 * d) :
    (polyFoldStep a α β P).natDegree ≤ d := by
  rw [← liftPoly_evenOddSplit ha P] at hP
  obtain ⟨hPe, hPo⟩ := (liftPoly_natDegree_le_iff ha hd _ _).mp hP
  exact natDegree_affineFoldPoly_le hd α β hPe hPo

theorem foldPair_eval_eq_polyFoldStep_eval {a : F} (ha : a ≠ 0) (P : F[X]) (x α β : F) :
    foldPair (P.eval x) (P.eval (x + 1)) x (subspaceStep a x) α β =
      (polyFoldStep a α β P).eval (subspaceStep a x) := by
  conv_lhs => rw [← liftPoly_evenOddSplit ha P]
  rw [foldPair_liftPoly_eval]
  rfl

/-! ### Recursive novel-basis final polynomial (`finalCodeword` & `5ec899a3` length `2^f + 1`) -/

/-- Recursive novel-basis polynomial corresponding to `BinPcsVerify.finalCodeword`'s `m`-layer
butterfly starting at normalization index `step`. -/
noncomputable def novelListPoly (a : ℕ → F) (step : ℕ) : ℕ → (ℕ → F) → F[X]
  | 0, c => C (c 0)
  | m + 1, c =>
    liftPoly (a step)
      (novelListPoly a (step + 1) m (fun i => c (2 * i)))
      (novelListPoly a (step + 1) m (fun i => c (2 * i + 1)))

/-- Canonical novel-basis polynomial decoded from a prover's final coefficient list `fc` at
`finalVars = f` (`vars = f + 1` butterfly layers, default-zero outside `fc`). -/
noncomputable def novelFinalPoly (a : ℕ → F) (step f : ℕ) (fc : List F) : F[X] :=
  novelListPoly a step (f + 1) (fun i => fc.getD i 0)

omit [CharP F 2] in
theorem novelListPoly_zero_fn (a : ℕ → F) :
    ∀ (step m : ℕ), novelListPoly a step m (fun _ => 0) = 0
  | _, 0 => by simp [novelListPoly]
  | step, m + 1 => by
    simp [novelListPoly, novelListPoly_zero_fn a (step + 1) m, liftPoly_zero]

omit [CharP F 2] in
theorem novelListPoly_one_layer (a : ℕ → F) (step : ℕ) (c : ℕ → F) :
    novelListPoly a step 1 c = C (c 0) + X * C (c 1) := by
  simp [novelListPoly, liftPoly]

/-- At depth `m`, `novelListPoly a step m` injects functions on `[0, 2^m)` whenever the first
`m - 1` scales `a step, ..., a (step + m - 2)` are nonzero (at `m = 1` the two subpolynomials are
constants, so `a step` is not used). -/
theorem novelListPoly_injective (a : ℕ → F) :
    ∀ (m step : ℕ), (∀ t, t + 1 < m → a (step + t) ≠ 0) →
      ∀ {c₁ c₂ : ℕ → F}, novelListPoly a step m c₁ = novelListPoly a step m c₂ →
        ∀ i < 2 ^ m, c₁ i = c₂ i
  | 0, _, _, c₁, c₂, h, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simpa [novelListPoly] using congrArg (fun p => p.coeff 0) h
  | 1, step, _, c₁, c₂, h, i, hi => by
    rw [novelListPoly_one_layer, novelListPoly_one_layer] at h
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · simpa using congrArg (fun p => p.coeff 0) h
    · simpa using congrArg (fun p => p.coeff 1) h
  | m + 2, step, ha, c₁, c₂, h, i, hi => by
    change liftPoly (a step) (novelListPoly a (step + 1) (m + 1) fun i => c₁ (2 * i))
        (novelListPoly a (step + 1) (m + 1) fun i => c₁ (2 * i + 1)) =
      liftPoly (a step) (novelListPoly a (step + 1) (m + 1) fun i => c₂ (2 * i))
        (novelListPoly a (step + 1) (m + 1) fun i => c₂ (2 * i + 1)) at h
    have ha0 : a step ≠ 0 := by simpa using ha 0 (by omega)
    obtain ⟨he, ho⟩ := (liftPoly_injective ha0).mp h
    have ha' : ∀ t, t + 1 < m + 1 → a (step + 1 + t) ≠ 0 := fun t ht => by
      have := ha (t + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact novelListPoly_injective a (m + 1) (step + 1) ha' he k
        (by simp [Nat.pow_succ] at hi; omega)
    · exact novelListPoly_injective a (m + 1) (step + 1) ha' ho k
        (by simp [Nat.pow_succ] at hi; omega)

omit [CharP F 2] in
/-- If `c i = 0` for all `i > 2^f`, `novelListPoly` at depth `f + 1` has `natDegree ≤ 2^f`. -/
theorem novelListPoly_natDegree_le_of_support_lt (a : ℕ → F) :
    ∀ (f step : ℕ), (∀ t < f, a (step + t) ≠ 0) →
      ∀ {c : ℕ → F}, (∀ i, 2 ^ f < i → c i = 0) →
        (novelListPoly a step (f + 1) c).natDegree ≤ 2 ^ f
  | 0, step, _, c, _ => by
    rw [novelListPoly_one_layer]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    rw [mul_comm]
    exact (natDegree_C_mul_le (c 1) X).trans natDegree_X_le
  | f + 1, step, ha, c, hsupp => by
    rw [novelListPoly]
    have ha0 : a step ≠ 0 := by simpa using ha 0 (by omega)
    have ha' : ∀ t < f, a (step + 1 + t) ≠ 0 := fun t ht => by
      have := ha (t + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    have h2pow : 2 ^ (f + 1) = 2 * 2 ^ f := by simp [Nat.pow_succ]; ring
    rw [h2pow]
    refine (liftPoly_natDegree_le_iff ha0 (Nat.two_pow_pos f) _ _).mpr ⟨?_, ?_⟩
    · exact novelListPoly_natDegree_le_of_support_lt a f (step + 1) ha' fun i hi =>
        hsupp (2 * i) (by simp [Nat.pow_succ]; omega)
    · have hodd : ∀ (g s0 : ℕ), (∀ t < g, a (s0 + t) ≠ 0) →
          ∀ {co : ℕ → F}, (∀ i, 2 ^ g ≤ i → co i = 0) →
            (novelListPoly a s0 (g + 1) co).natDegree ≤ 2 ^ g - 1 := by
        intro g
        induction g with
        | zero =>
          intro s0 _ co hco
          rw [novelListPoly_one_layer, hco 1 (by omega)]
          simp
        | succ g ih =>
          intro s0 hag co hco
          rw [novelListPoly]
          have hag0 : a s0 ≠ 0 := by simpa using hag 0 (by omega)
          have hag' : ∀ t < g, a (s0 + 1 + t) ≠ 0 := fun t ht => by
            have := hag (t + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
          have hPe : (novelListPoly a (s0 + 1) (g + 1) (fun i => co (2 * i))).natDegree ≤
              2 ^ g - 1 :=
            ih (s0 + 1) hag' fun i hi => hco (2 * i) (by simp [Nat.pow_succ]; omega)
          have hPo : (novelListPoly a (s0 + 1) (g + 1) (fun i => co (2 * i + 1))).natDegree ≤
              2 ^ g - 1 :=
            ih (s0 + 1) hag' fun i hi => hco (2 * i + 1) (by simp [Nat.pow_succ]; omega)
          unfold liftPoly
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · rw [natDegree_comp, subspaceStepPoly_natDegree hag0]
            have := Nat.two_pow_pos g
            simp [Nat.pow_succ]; omega
          · by_cases hPo0 : novelListPoly a (s0 + 1) (g + 1) (fun i => co (2 * i + 1)) = 0
            · simp [hPo0]
            · have hComp := comp_subspaceStepPoly_ne_zero hag0 hPo0
              have h1 : (X * (novelListPoly a (s0 + 1) (g + 1)
                  (fun i => co (2 * i + 1))).comp (subspaceStepPoly (a s0))).natDegree =
                  1 + ((novelListPoly a (s0 + 1) (g + 1)
                    (fun i => co (2 * i + 1))).comp (subspaceStepPoly (a s0))).natDegree := by
                simpa using natDegree_mul X_ne_zero hComp
              rw [h1, natDegree_comp, subspaceStepPoly_natDegree hag0]
              have := Nat.two_pow_pos g
              simp [Nat.pow_succ]; omega
      exact hodd f (step + 1) ha' fun i hi =>
        hsupp (2 * i + 1) (by simp [Nat.pow_succ]; omega)

omit [Field F] [CharP F 2] in
theorem list_getD_eq_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

omit [CharP F 2] in
/-- A final coefficient list of exact length `2^f + 1` (`5ec899a3` / `shapeBad`) decodes to a
polynomial of degree at most `2^f`. -/
theorem novelFinalPoly_natDegree_le (a : ℕ → F) (step f : ℕ)
    (ha : ∀ t < f, a (step + t) ≠ 0) {fc : List F} (hlen : fc.length = 2 ^ f + 1) :
    (novelFinalPoly a step f fc).natDegree ≤ 2 ^ f := by
  refine novelListPoly_natDegree_le_of_support_lt a f step ha fun i hi => ?_
  exact list_getD_eq_of_le fc 0 (by omega)

/-- **Canonical final-list injectivity (`5ec899a3`).** Two lists of exact length `2^f + 1` with the
same novel-basis polynomial are identical as lists. -/
theorem novelFinalPoly_injective_of_length (a : ℕ → F) (step f : ℕ)
    (ha : ∀ t < f, a (step + t) ≠ 0) {fc₁ fc₂ : List F}
    (hlen₁ : fc₁.length = 2 ^ f + 1) (hlen₂ : fc₂.length = 2 ^ f + 1)
    (heq : novelFinalPoly a step f fc₁ = novelFinalPoly a step f fc₂) :
    fc₁ = fc₂ := by
  have hinj := novelListPoly_injective a (f + 1) step (fun t ht => ha t (by omega)) heq
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ => ?_
  have hbound : i < 2 ^ (f + 1) := by
    have := Nat.two_pow_pos f
    simp [Nat.pow_succ]; omega
  have hget := hinj i hbound
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂] using hget

omit [CharP F 2] in
/-- **Tooth for the `5ec899a3` length guard:** without `fc.length = 2^f + 1`, the empty list `[]`
and the canonical zero list `List.replicate (2^f + 1) 0` produce the exact same `novelFinalPoly`
(`0`), refuting unguarded injectivity. -/
theorem novelFinalPoly_length_tooth (a : ℕ → F) (step f : ℕ) :
    ([] : List F) ≠ List.replicate (2 ^ f + 1) 0 ∧
      novelFinalPoly a step f ([] : List F) =
        novelFinalPoly a step f (List.replicate (2 ^ f + 1) 0) := by
  refine ⟨by simp, ?_⟩
  unfold novelFinalPoly
  congr 1
  funext i
  by_cases hi : i < 2 ^ f + 1
  · have hlen : i < (List.replicate (2 ^ f + 1) (0 : F)).length := by simpa using hi
    rw [list_getD_eq_of_le [] 0 (by simp), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen]
    simp
  · rw [list_getD_eq_of_le [] 0 (by simp),
      list_getD_eq_of_le (List.replicate (2 ^ f + 1) (0 : F)) 0 (by simp; omega)]

end PolyFold

/-! ### Concrete `GF(4)` non-vacuity instance and perturbation tooth -/

/-- Explicit 4-element characteristic-2 field `GF(4) = GF(2)[ω] / (ω^2 + ω + 1)`. -/
inductive F4 where
  | zero | one | w | w2
  deriving DecidableEq, Repr

namespace F4

def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, w => w2
  | one, w2 => w
  | w, one => w2
  | w, w => zero
  | w, w2 => one
  | w2, one => w
  | w2, w => one
  | w2, w2 => zero

def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | w, w => w2
  | w, w2 => one
  | w2, w => one
  | w2, w2 => w

def inv : F4 → F4
  | zero => zero
  | one => one
  | w => w2
  | w2 => w

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Inv F4 := ⟨inv⟩

instance : Fintype F4 where
  elems := {zero, one, w, w2}
  complete := fun x => by cases x <;> decide

instance : CommRing F4 where
  add := add
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero := zero
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  nsmul := nsmulRec
  neg := id
  sub := add
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := zsmulRec
  neg_add_cancel := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  mul := mul
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one := one
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl

instance : Field F4 where
  __ := (inferInstance : CommRing F4)
  inv := inv
  div := fun a b => mul a (inv b)
  div_eq_mul_inv := fun _ _ => rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel := fun a ha => by cases a <;> first | contradiction | rfl
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem natCast_eq (n : ℕ) : (n : F4) = if n % 2 = 0 then (0 : F4) else (1 : F4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp only [h, h1, ↓reduceIte, Nat.one_ne_zero]; rfl
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte, Nat.one_ne_zero]; rfl

instance : CharP F4 2 where
  cast_eq_zero_iff := fun n => by
    rw [natCast_eq]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp only [h, ↓reduceIte, Nat.dvd_iff_mod_eq_zero]
    · have hne : (1 : F4) ≠ (0 : F4) := by decide
      simp only [h, Nat.one_ne_zero, ↓reduceIte, hne, Nat.dvd_iff_mod_eq_zero]

end F4

/-- Concrete `GF(4)` coset basis `[1, ω]` is `𝔽_2`-independent (`[0, 1, ω, ω + 1]`). -/
theorem f4_basis_independent :
    F2Independent (fun i : Fin 2 => if i.val = 0 then (1 : F4) else F4.w) := by
  intro i j hij
  have heval : ∀ k : Fin 4,
      f2Sum (fun t : Fin 2 => if t.val = 0 then (1 : F4) else F4.w) k =
        if k.val = 0 then 0 else if k.val = 1 then 1 else if k.val = 2 then F4.w else F4.w2 := by
    intro k
    fin_cases k <;> simp [f2Sum, Fin.sum_univ_two] <;> rfl
  rw [heval i, heval j] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **Concrete `GF(4)` satisfiable instance & perturbation tooth for `foldPair` and `liftPoly`.**
On `GF(4)` at `x = ω` (`x + 1 = ω^2`, `y = subspaceStep 1 ω = 1`), `P = liftPoly 1 (Y + 1) ω^2`
folds at `(α, β) = (ω, 1)` via `foldPair` to `(Y + 1) + (ω + Y) ω^2` evaluated at `y = 1`, whereas
perturbing `hi` from `P(x + 1)` to `P(x + 1) + 1` changes `foldPair`'s output (`ω + ω + 1 = 1 ≠ 0`
in `GF(4)`), ruling out fold acceptance of the corrupted fiber. -/
theorem f4_foldPair_instance_and_tooth :
    let Pe : F4[X] := X + C 1
    let Po : F4[X] := C F4.w2
    let P : F4[X] := liftPoly (1 : F4) Pe Po
    let x : F4 := F4.w
    let y : F4 := subspaceStep (1 : F4) x
    y = 1 ∧
      foldPair (P.eval x) (P.eval (x + 1)) x y F4.w 1 =
        (affineFoldPoly F4.w 1 Pe Po).eval y ∧
      foldPair (P.eval x) (P.eval (x + 1) + 1) x y F4.w 1 ≠
        (affineFoldPoly F4.w 1 Pe Po).eval y := by
  intro Pe Po P x y
  have hy : y = 1 := rfl
  refine ⟨hy, foldPair_liftPoly_eval 1 Pe Po x F4.w 1, ?_⟩
  rw [← foldPair_liftPoly_eval 1 Pe Po x F4.w 1]
  intro heq
  have hdiff : foldPair (P.eval x) (P.eval (x + 1) + 1) x y F4.w 1 +
      foldPair (P.eval x) (P.eval (x + 1)) x y F4.w 1 = 0 := by
    rw [heq, charTwo_add_self]
  have hsimp : foldPair (P.eval x) (P.eval (x + 1) + 1) x y F4.w 1 +
      foldPair (P.eval x) (P.eval (x + 1)) x y F4.w 1 = x + F4.w + 1 * y := by
    unfold foldPair
    set lo := P.eval x
    set hi := P.eval (x + 1)
    calc (lo + (x + F4.w + 1 * y) * (lo + (hi + 1))) + (lo + (x + F4.w + 1 * y) * (lo + hi))
        = (lo + lo) + ((x + F4.w + 1 * y) * (lo + hi) + (x + F4.w + 1 * y) * (lo + hi)) +
            (x + F4.w + 1 * y) := by ring
      _ = 0 + 0 + (x + F4.w + 1 * y) := by rw [charTwo_add_self, charTwo_add_self]
      _ = x + F4.w + 1 * y := by simp
  rw [hsimp, hy] at hdiff
  change F4.add (F4.add F4.w F4.w) (F4.mul F4.one F4.one) = F4.zero at hdiff
  cases hdiff

end DsigProximity
