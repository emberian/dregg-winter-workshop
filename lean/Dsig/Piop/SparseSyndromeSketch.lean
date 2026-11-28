import Dsig.Piop.Core
import Dsig.Tooth

/-! # `Dsig.Piop.SparseSyndromeSketch` — Prony / Ben-Or–Tiwari Power-Sum Syndrome Sketching for Sparse Witnesses

Proves over any `LawfulIntegralDomain R` (and concretely `Fp61`) that any sparse vector or
signed multiset of support weight `≤ m` over an ambient domain of size `K` (`2m ≤ K < p61`,
e.g. `K = 2^40`, `2m = 64`) is **uniquely determined** by just `2m` power-sum syndromes
`S_0, S_1, ..., S_{2m-1}`:
1. **Difference Support & Annihilator Polynomial (`sparseDiffSupport`, `lagrangeAnnihilator`)**:
   the difference of two weight-`≤ m` witnesses has support weight `≤ 2m`, and its Lagrange-dual
   locator polynomial has degree `< 2m`.
2. **Ben-Or–Tiwari `2m`-Syndrome Injectivity (`sparseSyndrome_injective` & `sparseSyndrome_injective_fp61`)**:
   matching `2m` power sums forces exact witness equality across all `K` ambient coordinates without
   committing `K - m` zero cells!
3. **Prony Hankel / Toeplitz Recurrence Completeness & Support-Pinning Soundness
   (`prony_hankel_complete` & `prony_hankel_pins_active_support`)**:
   the degree-`≤ m` error-locator polynomial `Λ(X) = ∏ (X - u_i)` satisfies `∑ Λ_j S_{d+j} = 0`,
   and any degree-`≤ m` annihilator satisfying the `m × m` Hankel recurrence must vanish at every
   active support coordinate!
4. **Sharpness `#tooth` (`tooth_2m_minus_1_syndromes_collide`)**: `2m - 1` syndromes are strictly
   insufficient (`m = 1`: `2m - 1 = 1` syndrome collides distinct weight-1 witnesses).
-/
namespace Dsig.Piop

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Power-Sum Syndromes & Polynomial Functional Linearity -/

/-- A sparse witness entry `(locator, weight)` in `R × R`. -/
abbrev SparseEntry (R : Type) := R × R

/-- Filter to active entries (`weight ≠ 0`). -/
def activeEntries {R : Type} [CommRingOps R] [DecidableEq R] (v : List (SparseEntry R)) :
    List (SparseEntry R) :=
  v.filter (fun p => decide (p.2 ≠ CommRingOps.zero))

/-- Support locators of active entries. -/
def supportLocators {R : Type} [CommRingOps R] [DecidableEq R] (v : List (SparseEntry R)) : List R :=
  (activeEntries v).map Prod.fst

/-- `r`-th power-sum syndrome `S_r(v) = ∑_{(u, c) ∈ v} c · u^r`. -/
def powerSumAt {R : Type} [CommRingOps R] (r : Nat) : List (SparseEntry R) → R
  | [] => CommRingOps.zero
  | (u, c) :: rest => CommRingOps.add (CommRingOps.mul c (ringPow u r)) (powerSumAt r rest)

/-- Vector of the first `numSyndromes` power-sum syndromes `[S_0(v), S_1(v), ..., S_{numSyndromes-1}(v)]`. -/
def syndromeSketch {R : Type} [CommRingOps R] (numSyndromes : Nat) (v : List (SparseEntry R)) : List R :=
  (List.range numSyndromes).map (fun r => powerSumAt r v)

/-- Linear evaluation functional `ℒ_v(P) = ∑_{(u, c) ∈ v} c · P(u)`. -/
def weightedEvalSum {R : Type} [CommRingOps R] (P : UniPoly R) : List (SparseEntry R) → R
  | [] => CommRingOps.zero
  | (u, c) :: rest => CommRingOps.add (CommRingOps.mul c (P.eval u)) (weightedEvalSum P rest)

/-- Syndrome-side inner product `∑_{r} coeff_r · S_{shift + r}(v)`. -/
def coeffSyndromePair {R : Type} [CommRingOps R] (v : List (SparseEntry R)) :
    Nat → List R → R
  | _, [] => CommRingOps.zero
  | shift, lam :: lams =>
    CommRingOps.add (CommRingOps.mul lam (powerSumAt shift v))
      (coeffSyndromePair v (shift + 1) lams)

theorem powerSumAt_append {R : Type} [LawfulCommRing R] (r : Nat) :
    ∀ u v : List (SparseEntry R),
      powerSumAt r (u ++ v) = CommRingOps.add (powerSumAt r u) (powerSumAt r v)
  | [], _ => (LawfulCommRing.zero_add _).symm
  | (loc, c) :: us, v => by
    simp only [List.cons_append, powerSumAt, powerSumAt_append r us v, LawfulCommRing.add_assoc]

theorem powerSumAt_neg {R : Type} [LawfulCommRing R] (r : Nat) :
    ∀ v : List (SparseEntry R),
      powerSumAt r (v.map fun (u, c) => (u, CommRingOps.neg c)) = CommRingOps.neg (powerSumAt r v)
  | [] => (LawfulCommRing.neg_zero R).symm
  | (u, c) :: vs => by
    simp only [List.map_cons, powerSumAt, LawfulCommRing.neg_mul,
      powerSumAt_neg r vs, LawfulCommRing.neg_add]

theorem powerSumAt_activeEntries {R : Type} [LawfulCommRing R] [DecidableEq R] (r : Nat) :
    ∀ v : List (SparseEntry R), powerSumAt r (activeEntries v) = powerSumAt r v
  | [] => rfl
  | (u, c) :: vs => by
    simp only [activeEntries, List.filter_cons]
    by_cases hc : c = CommRingOps.zero
    · subst hc
      simp [powerSumAt, LawfulCommRing.zero_mul, LawfulCommRing.zero_add,
        ← powerSumAt_activeEntries r vs, activeEntries]
    · simp [hc, powerSumAt, ← powerSumAt_activeEntries r vs, activeEntries]

private theorem ringPow_mul_right {R : Type} [LawfulCommRing R] (u : R) :
    ∀ d : Nat, CommRingOps.mul (ringPow u d) u = ringPow u (d + 1)
  | 0 => by simp [ringPow, LawfulCommRing.one_mul, LawfulCommRing.mul_one]
  | k + 1 => by
    change CommRingOps.mul (CommRingOps.mul u (ringPow u k)) u = CommRingOps.mul u (ringPow u (k + 1))
    rw [LawfulCommRing.mul_assoc, ringPow_mul_right u k]

private theorem evalCoeffs_eq_sum_pow {R : Type} [LawfulCommRing R] (u : R) :
    ∀ (cs : List R) (d : Nat),
      CommRingOps.mul (ringPow u d) (UniPoly.evalCoeffs cs u) =
        match cs with
        | [] => CommRingOps.zero
        | c :: rest =>
          CommRingOps.add (CommRingOps.mul c (ringPow u d))
            (CommRingOps.mul (ringPow u (d + 1)) (UniPoly.evalCoeffs rest u))
  | [], _ => LawfulCommRing.mul_zero _
  | c :: rest, d => by
    simp only [UniPoly.evalCoeffs, LawfulCommRing.left_distrib]
    congr 1
    · exact LawfulCommRing.mul_comm (ringPow u d) c
    · rw [← LawfulCommRing.mul_assoc, ringPow_mul_right u d]

/-- **Fundamental Duality Identity (`coeffSyndromePair_eq_weightedEval`)**:
    `∑_r P_r · S_{d + r}(v) = ∑_{(u, c) ∈ v} c · u^d · P(u)`! -/
theorem coeffSyndromePair_eq_weightedEval {R : Type} [LawfulCommRing R]
    (v : List (SparseEntry R)) :
    ∀ (cs : List R) (d : Nat),
      coeffSyndromePair v d cs =
        weightedEvalSum ⟨cs⟩ (v.map fun (u, c) => (u, CommRingOps.mul c (ringPow u d)))
  | [], d => by
    induction v with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨u, c⟩ := hd
      simp [coeffSyndromePair, weightedEvalSum, UniPoly.eval, UniPoly.evalCoeffs,
        LawfulCommRing.mul_zero, LawfulCommRing.zero_add, ← ih]
  | lam :: lams, d => by
    simp only [coeffSyndromePair, coeffSyndromePair_eq_weightedEval v lams (d + 1)]
    induction v with
    | nil => simp [powerSumAt, weightedEvalSum, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    | cons hd tl ih =>
      obtain ⟨u, c⟩ := hd
      simp only [powerSumAt, List.map_cons, weightedEvalSum, LawfulCommRing.left_distrib]
      rw [LawfulCommRing.add_add_add_comm, ih]
      congr 1
      have hStep := evalCoeffs_eq_sum_pow u (lam :: lams) d
      dsimp only at hStep
      unfold UniPoly.eval
      calc CommRingOps.add (CommRingOps.mul lam (CommRingOps.mul c (ringPow u d)))
             (CommRingOps.mul (CommRingOps.mul c (ringPow u (d + 1))) (UniPoly.evalCoeffs lams u))
        _ = CommRingOps.add (CommRingOps.mul c (CommRingOps.mul lam (ringPow u d)))
             (CommRingOps.mul c (CommRingOps.mul (ringPow u (d + 1)) (UniPoly.evalCoeffs lams u))) := by
          congr 1
          · rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm lam c, LawfulCommRing.mul_assoc]
          · exact LawfulCommRing.mul_assoc c _ _
        _ = CommRingOps.mul c (CommRingOps.add (CommRingOps.mul lam (ringPow u d))
             (CommRingOps.mul (ringPow u (d + 1)) (UniPoly.evalCoeffs lams u))) :=
          (LawfulCommRing.left_distrib c _ _).symm
        _ = CommRingOps.mul c (CommRingOps.mul (ringPow u d) (UniPoly.evalCoeffs (lam :: lams) u)) := by
          rw [← hStep]
        _ = CommRingOps.mul (CommRingOps.mul c (ringPow u d)) (UniPoly.evalCoeffs (lam :: lams) u) :=
          (LawfulCommRing.mul_assoc c _ _).symm

/-! ## 2. Lagrange Annihilator & Zero-Weight Vanishing Under `Nodup` Locators -/

private theorem coeffSyndromePair_eq_zero_of_all_zero {R : Type} [LawfulCommRing R]
    (v : List (SparseEntry R)) :
    ∀ (cs : List R) (shift : Nat),
      (∀ r, shift ≤ r → r < shift + cs.length → powerSumAt r v = CommRingOps.zero) →
      coeffSyndromePair v shift cs = CommRingOps.zero
  | [], _, _ => rfl
  | lam :: lams, shift, hz => by
    simp only [coeffSyndromePair,
      hz shift (Nat.le_refl shift) (by simp),
      LawfulCommRing.mul_zero, LawfulCommRing.zero_add]
    exact coeffSyndromePair_eq_zero_of_all_zero v lams (shift + 1) fun r hr1 hr2 =>
      hz r (by omega) (by simp; omega)

private theorem weightedEvalSum_scale_one {R : Type} [LawfulCommRing R] (P : UniPoly R) :
    ∀ v : List (SparseEntry R),
      weightedEvalSum P (v.map fun (u, c) => (u, CommRingOps.mul c (ringPow u 0))) =
        weightedEvalSum P v
  | [] => rfl
  | (u, c) :: vs => by
    change CommRingOps.add (CommRingOps.mul (CommRingOps.mul c (ringPow u 0)) (P.eval u))
      (weightedEvalSum P (vs.map fun (u, c) => (u, CommRingOps.mul c (ringPow u 0)))) = _
    rw [ringPow, LawfulCommRing.mul_one, weightedEvalSum_scale_one P vs]
    rfl

private theorem weightedEvalSum_eq_zero_of_roots {R : Type} [LawfulCommRing R] (P : UniPoly R) :
    ∀ v : List (SparseEntry R),
      (∀ p ∈ v, P.eval p.1 = CommRingOps.zero) →
      weightedEvalSum P v = CommRingOps.zero
  | [], _ => rfl
  | (u, c) :: vs, hRoots => by
    simp [weightedEvalSum, hRoots (u, c) List.mem_cons_self,
      LawfulCommRing.mul_zero, LawfulCommRing.zero_add,
      weightedEvalSum_eq_zero_of_roots P vs (fun p hp => hRoots p (List.mem_cons_of_mem _ hp))]

private theorem weightedEvalSum_lagrange_at {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (others : List R) :
    ∀ (v : List (SparseEntry R)) (u₀ c₀ : R),
      (v.map Prod.fst).Nodup →
      (u₀, c₀) ∈ v →
      (∀ p ∈ v, p.1 ≠ u₀ → p.1 ∈ others) →
      weightedEvalSum (charPoly others) v = CommRingOps.mul c₀ ((charPoly others).eval u₀)
  | [], _, _, _, hm, _ => nomatch hm
  | (u, c) :: vs, u₀, c₀, hNd, hm, hInOthers => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hm with hEq | hTail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hRestZero : weightedEvalSum (charPoly others) vs = CommRingOps.zero := by
        apply weightedEvalSum_eq_zero_of_roots
        intro p hp
        have hNe : p.1 ≠ u₀ := fun he => hNd.1 (he ▸ List.mem_map_of_mem hp)
        exact (charPoly_eval_eq_zero_iff p.1 others).mpr
          (hInOthers p (List.mem_cons_of_mem _ hp) hNe)
      simp [weightedEvalSum, hRestZero, LawfulCommRing.add_zero]
    · have huNe : u ≠ u₀ := fun he => by
        subst he; exact hNd.1 (List.mem_map.mpr ⟨(u, c₀), hTail, rfl⟩)
      have huZero : (charPoly others).eval u = CommRingOps.zero :=
        (charPoly_eval_eq_zero_iff u others).mpr (hInOthers (u, c) List.mem_cons_self huNe)
      simp [weightedEvalSum, huZero, LawfulCommRing.mul_zero, LawfulCommRing.zero_add,
        weightedEvalSum_lagrange_at others vs u₀ c₀ hNd.2 hTail
          (fun p hp => hInOthers p (List.mem_cons_of_mem _ hp))]

/-- **Lagrange Vanishing Lemma (`vanishing_powerSums_force_zero_weights`)**:
    Over any `LawfulIntegralDomain R`, if `v` has `≤ B` pairwise-distinct locators and its first `B`
    power sums `S_0(v), ..., S_{B-1}(v)` vanish, then EVERY weight in `v` is zero! -/
theorem vanishing_powerSums_force_zero_weights {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (v : List (SparseEntry R)) (B : Nat)
    (hNd : (v.map Prod.fst).Nodup)
    (hLen : v.length ≤ B)
    (hZero : ∀ r < B, powerSumAt r v = CommRingOps.zero) :
    ∀ p ∈ v, p.2 = CommRingOps.zero := by
  rintro ⟨u₀, c₀⟩ hm
  have hMemFst : u₀ ∈ v.map Prod.fst := List.mem_map.mpr ⟨(u₀, c₀), hm, rfl⟩
  let others := (v.map Prod.fst).erase u₀
  have hNotMem : u₀ ∉ others :=
    (List.nodup_cons.mp ((perm_extract hMemFst).nodup_iff.mp hNd)).1
  have hPosLen : 1 ≤ (v.map Prod.fst).length := List.length_pos_of_mem hMemFst
  have hOthersLen : others.length = v.length - 1 := by
    have := length_erase_member hMemFst
    simpa using this
  let L₀ := charPoly others
  have hL₀Len : L₀.coeffs.length = v.length := by
    dsimp only [L₀]; rw [charPoly_length, hOthersLen]; simp at hPosLen; omega
  have hPairZero : coeffSyndromePair v 0 L₀.coeffs = CommRingOps.zero :=
    coeffSyndromePair_eq_zero_of_all_zero v L₀.coeffs 0 fun r _ hr => hZero r (by omega)
  rw [coeffSyndromePair_eq_weightedEval, weightedEvalSum_scale_one] at hPairZero
  have hEvalEq := weightedEvalSum_lagrange_at others v u₀ c₀ hNd hm fun p hp hNe =>
    (mem_erase_other hNe).mpr (List.mem_map_of_mem hp)
  rw [hEvalEq] at hPairZero
  have hNz : L₀.eval u₀ ≠ CommRingOps.zero := charPoly_eval_ne_zero_of_not_mem hNotMem
  exact (LawfulIntegralDomain.mul_eq_zero c₀ (L₀.eval u₀) hPairZero).resolve_right hNz

/-! ## 3. Prony Hankel Recurrence & Ben-Or–Tiwari `2m`-Syndrome Injectivity -/

/-- **Prony Hankel Recurrence Completeness (`prony_hankel_complete`)**:
    For the true error-locator polynomial `Λ(X) = ∏_{u ∈ U} (X - u)` covering all active support
    locators of `v`, `∑_r Λ_r · S_{d + r}(v) = 0` holds at EVERY shift `d : Nat`! -/
theorem prony_hankel_complete {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (v : List (SparseEntry R)) (U : List R)
    (hCover : ∀ p ∈ v, p.2 ≠ CommRingOps.zero → p.1 ∈ U) (d : Nat) :
    coeffSyndromePair v d (charPoly U).coeffs = CommRingOps.zero := by
  rw [coeffSyndromePair_eq_weightedEval]
  induction v with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨u, c⟩ := hd
    simp only [List.map_cons, weightedEvalSum,
      ih (fun p hp => hCover p (List.mem_cons_of_mem _ hp)), LawfulCommRing.add_zero]
    by_cases hc : c = CommRingOps.zero
    · subst hc; simp [LawfulCommRing.zero_mul]
    · have huU := hCover (u, c) List.mem_cons_self hc
      rw [(charPoly_eval_eq_zero_iff u U).mpr huU, LawfulCommRing.mul_zero]

/-- **Prony Hankel Support-Pinning Soundness (`prony_hankel_pins_active_support`)**:
    If `v` has `≤ m` pairwise-distinct active locators and ANY candidate polynomial `Λ` satisfies
    the Hankel recurrence `∑_r Λ_r · S_{d + r}(v) = 0` for `0 ≤ d < m`, then `Λ` MUST vanish at
    EVERY active support locator `(u₀, c₀) ∈ v` (`c₀ ≠ 0 → Λ.eval u₀ = 0`)! -/
theorem prony_hankel_pins_active_support {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (v : List (SparseEntry R)) (m : Nat) (Λ : UniPoly R)
    (hNd : (v.map Prod.fst).Nodup)
    (hWeight : v.length ≤ m)
    (hHankel : ∀ d < m, coeffSyndromePair v d Λ.coeffs = CommRingOps.zero) :
    ∀ p ∈ v, p.2 ≠ CommRingOps.zero → Λ.eval p.1 = CommRingOps.zero := by
  rintro ⟨u₀, c₀⟩ hm hc₀
  have hMemFst : u₀ ∈ v.map Prod.fst := List.mem_map.mpr ⟨(u₀, c₀), hm, rfl⟩
  let others := (v.map Prod.fst).erase u₀
  have hNotMem : u₀ ∉ others :=
    (List.nodup_cons.mp ((perm_extract hMemFst).nodup_iff.mp hNd)).1
  have hPosLen : 1 ≤ (v.map Prod.fst).length := List.length_pos_of_mem hMemFst
  let L₀ := charPoly others
  have hL₀Len : L₀.coeffs.length = v.length := by
    dsimp +zetaDelta only [L₀, others]
    rw [charPoly_length]
    have := length_erase_member hMemFst
    simp at hPosLen this
    omega
  let prodPoly := L₀.mul Λ
  -- On one hand, `weightedEvalSum prodPoly v = 0` by expanding `L₀` and applying `hHankel`:
  have hLinCombZero : ∀ (ls : List R) (shift : Nat),
      shift + ls.length ≤ m →
      weightedEvalSum ⟨UniPoly.mulCoeffs ls Λ.coeffs⟩
        (v.map fun (u, c) => (u, CommRingOps.mul c (ringPow u shift))) = CommRingOps.zero := by
    intro ls; induction ls with
    | nil =>
      intro _ _
      exact weightedEvalSum_eq_zero_of_roots ⟨[]⟩ _ (fun _ _ => rfl)
    | cons a as ih =>
      intro shift hSh
      have hHeadZero : weightedEvalSum (Λ.scale a)
          (v.map fun (u, c) => (u, CommRingOps.mul c (ringPow u shift))) = CommRingOps.zero := by
        have hBase := hHankel shift (by simp at hSh; omega)
        rw [coeffSyndromePair_eq_weightedEval] at hBase
        have hScale : ∀ ws : List (SparseEntry R),
            weightedEvalSum (Λ.scale a) ws = CommRingOps.mul a (weightedEvalSum Λ ws) := by
          intro ws; induction ws with
          | nil => exact (LawfulCommRing.mul_zero a).symm
          | cons w rest ihW =>
            obtain ⟨u, wt⟩ := w
            simp only [weightedEvalSum, UniPoly.eval_scale, ihW, LawfulCommRing.left_distrib]
            congr 1
            rw [← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm wt a, LawfulCommRing.mul_assoc]
        rw [hScale, hBase, LawfulCommRing.mul_zero]
      have hTailEq : ∀ ws : List (SparseEntry R),
          weightedEvalSum ⟨UniPoly.mulCoeffs (a :: as) Λ.coeffs⟩ ws =
            CommRingOps.add (weightedEvalSum (Λ.scale a) ws)
              (weightedEvalSum ⟨UniPoly.mulCoeffs as Λ.coeffs⟩
                (ws.map fun (u, wt) => (u, CommRingOps.mul wt u))) := by
        intro ws; induction ws with
        | nil => exact (LawfulCommRing.add_zero _).symm
        | cons w rest ihW =>
          obtain ⟨u, wt⟩ := w
          simp only [List.map_cons, weightedEvalSum, ihW, LawfulCommRing.add_add_add_comm]
          congr 1
          change CommRingOps.mul wt (UniPoly.evalCoeffs (UniPoly.mulCoeffs (a :: as) Λ.coeffs) u) = _
          rw [UniPoly.mulCoeffs, UniPoly.evalCoeffs_add, UniPoly.evalCoeffs_scale,
              UniPoly.evalCoeffs, LawfulCommRing.zero_add, LawfulCommRing.left_distrib,
              ← LawfulCommRing.mul_assoc wt u]
          simp only [UniPoly.eval, UniPoly.scale, UniPoly.evalCoeffs_scale]
      rw [hTailEq, hHeadZero, LawfulCommRing.zero_add]
      have hMapShift : (v.map fun (u, c) => (u, CommRingOps.mul c (ringPow u shift))).map
          (fun (u, wt) => (u, CommRingOps.mul wt u)) =
          v.map (fun (u, c) => (u, CommRingOps.mul c (ringPow u (shift + 1)))) := by
        rw [List.map_map]
        apply List.map_congr_left; rintro ⟨u, c⟩ _
        simp only [Function.comp_apply, Prod.mk.injEq, true_and, LawfulCommRing.mul_assoc]
        exact congrArg (CommRingOps.mul c) (ringPow_mul_right u shift)
      rw [hMapShift]
      exact ih (shift + 1) (by simp at hSh; omega)
  have hProdZero : weightedEvalSum prodPoly v = CommRingOps.zero := by
    rw [← weightedEvalSum_scale_one prodPoly v]
    exact hLinCombZero L₀.coeffs 0 (by rw [hL₀Len]; omega)
  -- On the other hand, `prodPoly` vanishes at all `u ≠ u₀` in `v`, leaving `c₀ * L₀(u₀) * Λ(u₀)`:
  have hSingle : ∀ ws : List (SparseEntry R),
      (ws.map Prod.fst).Nodup →
      (u₀, c₀) ∈ ws →
      (∀ p ∈ ws, p.1 ≠ u₀ → p.1 ∈ others) →
      weightedEvalSum prodPoly ws =
        CommRingOps.mul c₀ (CommRingOps.mul (L₀.eval u₀) (Λ.eval u₀)) := by
    intro ws; induction ws with
    | nil => intro _ h; cases h
    | cons w rest ihW =>
      obtain ⟨u, wt⟩ := w
      intro hNdW hmW hOth
      simp only [List.map_cons, List.nodup_cons] at hNdW
      rcases List.mem_cons.mp hmW with hEq | hTl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hRestZ : weightedEvalSum prodPoly rest = CommRingOps.zero := by
          apply weightedEvalSum_eq_zero_of_roots; intro p hp
          have hNe : p.1 ≠ u₀ := fun he => hNdW.1 (he ▸ List.mem_map_of_mem hp)
          rw [UniPoly.eval_mul, (charPoly_eval_eq_zero_iff p.1 others).mpr (hOth p (List.mem_cons_of_mem _ hp) hNe),
              LawfulCommRing.zero_mul]
        simp [weightedEvalSum, prodPoly, UniPoly.eval_mul, hRestZ, LawfulCommRing.add_zero]
      · have huNe : u ≠ u₀ := fun he => by
          subst he; exact hNdW.1 (List.mem_map.mpr ⟨(u, c₀), hTl, rfl⟩)
        have huZ : prodPoly.eval u = CommRingOps.zero := by
          dsimp only [prodPoly]; rw [UniPoly.eval_mul,
            (charPoly_eval_eq_zero_iff u others).mpr (hOth (u, wt) List.mem_cons_self huNe),
            LawfulCommRing.zero_mul]
        simp [weightedEvalSum, huZ, LawfulCommRing.mul_zero, LawfulCommRing.zero_add,
          ihW hNdW.2 hTl (fun p hp => hOth p (List.mem_cons_of_mem _ hp))]
  rw [hSingle v hNd hm (fun p hp hNe => (mem_erase_other hNe).mpr (List.mem_map_of_mem hp))] at hProdZero
  have hL₀Nz : L₀.eval u₀ ≠ CommRingOps.zero := charPoly_eval_ne_zero_of_not_mem hNotMem
  have hProdZero2 := (LawfulIntegralDomain.mul_eq_zero c₀ _ hProdZero).resolve_left hc₀
  exact (LawfulIntegralDomain.mul_eq_zero (L₀.eval u₀) (Λ.eval u₀) hProdZero2).resolve_left hL₀Nz

/-! ## 4. Dense-`K` / Sparse-`m` Vector & Multiset Ben-Or–Tiwari `2m`-Syndrome Injectivity -/

/-- Hamming weight `|{j | vec[j] ≠ 0}|` of a ring vector. -/
def hammingWeight {R : Type} [CommRingOps R] [DecidableEq R] (vec : List R) : Nat :=
  (vec.filter (fun x => decide (x ≠ CommRingOps.zero))).length

/-- Elementwise difference `vec₁ - vec₂`. -/
def zipSub {R : Type} [CommRingOps R] : List R → List R → List R
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => CommRingOps.sub a b :: zipSub as bs

/-- `2m`-syndrome sketch of a length-`K` vector `vec` evaluated at ambient locators `locs`. -/
def vectorSyndromeSketch {R : Type} [CommRingOps R] (locs : List R) (numSyndromes : Nat)
    (vec : List R) : List R :=
  syndromeSketch numSyndromes (locs.zip vec)

/-- Explicit difference error-locator polynomial `Λ_Δ(X) = ∏_{j : vec₁[j] ≠ vec₂[j]} (X - locs[j])`. -/
def diffLocatorPoly {R : Type} [CommRingOps R] [DecidableEq R] (locs vec₁ vec₂ : List R) :
    UniPoly R :=
  charPoly (supportLocators (locs.zip (zipSub vec₁ vec₂)))

private theorem activeEntries_zipSub_len_le {R : Type} [LawfulCommRing R] [DecidableEq R] :
    ∀ (locs v₁ v₂ : List R),
      v₁.length = locs.length → v₂.length = locs.length →
      (activeEntries (locs.zip (zipSub v₁ v₂))).length ≤ hammingWeight v₁ + hammingWeight v₂
  | [], [], [], _, _ => Nat.zero_le _
  | u :: us, a :: as, b :: bs, h1, h2 => by
    have ih := activeEntries_zipSub_len_le us as bs (Nat.succ.inj h1) (Nat.succ.inj h2)
    simp only [activeEntries, hammingWeight] at ih
    simp only [zipSub, List.zip_cons_cons, activeEntries, hammingWeight, List.filter_cons]
    by_cases hDiff : CommRingOps.sub a b = CommRingOps.zero
    · have hDecDiff : decide (CommRingOps.sub a b ≠ CommRingOps.zero) = false :=
        decide_eq_false (fun hne => hne hDiff)
      simp only [hDecDiff, Bool.false_eq_true, ↓reduceIte]
      cases decide (a ≠ CommRingOps.zero) <;> cases decide (b ≠ CommRingOps.zero) <;>
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    · have hDecDiff : decide (CommRingOps.sub a b ≠ CommRingOps.zero) = true :=
        decide_eq_true hDiff
      simp only [hDecDiff, ↓reduceIte, List.length_cons]
      have hOneNz : a ≠ CommRingOps.zero ∨ b ≠ CommRingOps.zero := by
        by_cases ha : a = CommRingOps.zero
        · right; intro hb; apply hDiff; rw [ha, hb, LawfulCommRing.sub_self]
        · exact .inl ha
      rcases hOneNz with ha | hb
      · simp only [decide_eq_true ha, ↓reduceIte, List.length_cons]
        cases decide (b ≠ CommRingOps.zero) <;>
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      · simp only [decide_eq_true hb, ↓reduceIte, List.length_cons]
        cases decide (a ≠ CommRingOps.zero) <;>
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem activeEntries_fst_nodup {R : Type} [CommRingOps R] [DecidableEq R] :
    ∀ (locs vec : List R), locs.Nodup →
      ((activeEntries (locs.zip vec)).map Prod.fst).Nodup
  | [], _, _ => List.Pairwise.nil
  | _ :: _, [], _ => by simp [activeEntries]
  | u :: us, a :: as, hNd => by
    rw [List.nodup_cons] at hNd
    have ih := activeEntries_fst_nodup us as hNd.2
    simp only [List.zip_cons_cons, activeEntries, List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hNd.1 ?_, ih⟩
      rcases List.mem_map.mp hm with ⟨⟨x, c⟩, hMemF, rfl⟩
      have hZip := (List.mem_filter.mp hMemF).1
      exact (List.of_mem_zip hZip).1
    · exact ih

private theorem powerSumAt_zipSub {R : Type} [LawfulCommRing R] (r : Nat) :
    ∀ (locs v₁ v₂ : List R),
      v₁.length = locs.length → v₂.length = locs.length →
      powerSumAt r (locs.zip (zipSub v₁ v₂)) =
        CommRingOps.sub (powerSumAt r (locs.zip v₁)) (powerSumAt r (locs.zip v₂))
  | [], [], [], _, _ => (LawfulCommRing.sub_self _).symm
  | u :: us, a :: as, b :: bs, h1, h2 => by
    simp only [zipSub, List.zip_cons_cons, powerSumAt,
      powerSumAt_zipSub r us as bs (Nat.succ.inj h1) (Nat.succ.inj h2),
      LawfulCommRing.sub_mul, LawfulCommRing.add_sub_sub_comm]

private theorem eq_of_zipSub_all_zero {R : Type} [LawfulCommRing R] [DecidableEq R] :
    ∀ (locs v₁ v₂ : List R),
      v₁.length = locs.length → v₂.length = locs.length →
      (∀ p ∈ activeEntries (locs.zip (zipSub v₁ v₂)), p.2 = CommRingOps.zero) →
      v₁ = v₂
  | [], [], [], _, _, _ => rfl
  | u :: us, a :: as, b :: bs, h1, h2, hZero => by
    have hHead : a = b := by
      by_cases hd : CommRingOps.sub a b = CommRingOps.zero
      · exact LawfulCommRing.eq_of_sub_eq_zero hd
      · exfalso
        have hm : (u, CommRingOps.sub a b) ∈ activeEntries ((u :: us).zip (zipSub (a :: as) (b :: bs))) := by
          simp [zipSub, activeEntries, hd]
        exact hd (hZero _ hm)
    subst hHead
    congr 1
    exact eq_of_zipSub_all_zero us as bs (Nat.succ.inj h1) (Nat.succ.inj h2) fun p hp => by
      apply hZero p
      simp [zipSub, activeEntries, LawfulCommRing.sub_self] at hp ⊢
      exact hp

/-- **Ben-Or–Tiwari `2m`-Syndrome Difference-Polynomial & Injectivity Theorem (`sparseSyndrome_injective`)**:
    Over ANY `LawfulIntegralDomain R` (e.g. `Fp61`), let `locs` be `K` pairwise-distinct domain
    elements (`2m ≤ K` or arbitrary `K`). For any two length-`K` vectors `vec₁, vec₂` of Hamming
    support weight `≤ m`:
    1. Their difference locator polynomial `diffLocatorPoly locs vec₁ vec₂` has degree `≤ 2m`
       (`coeffs.length ≤ 2 * m + 1`), and
    2. Matching just `2m` power-sum syndromes (`vectorSyndromeSketch locs (2 * m) vec₁ =
       vectorSyndromeSketch locs (2 * m) vec₂`) forces **exact vector equality `vec₁ = vec₂`**! -/
theorem sparseSyndrome_injective {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (locs vec₁ vec₂ : List R) (m : Nat)
    (hLocsNd : locs.Nodup)
    (hLen₁ : vec₁.length = locs.length) (hLen₂ : vec₂.length = locs.length)
    (hW₁ : hammingWeight vec₁ ≤ m) (hW₂ : hammingWeight vec₂ ≤ m) :
    (diffLocatorPoly locs vec₁ vec₂).coeffs.length ≤ 2 * m + 1 ∧
    (vectorSyndromeSketch locs (2 * m) vec₁ = vectorSyndromeSketch locs (2 * m) vec₂ → vec₁ = vec₂) := by
  have hActLen := activeEntries_zipSub_len_le locs vec₁ vec₂ hLen₁ hLen₂
  have hDiffDeg : (diffLocatorPoly locs vec₁ vec₂).coeffs.length ≤ 2 * m + 1 := by
    unfold diffLocatorPoly supportLocators
    rw [charPoly_length, List.length_map]
    omega
  refine ⟨hDiffDeg, fun hSketchEq => ?_⟩
  let act := activeEntries (locs.zip (zipSub vec₁ vec₂))
  have hActNd : (act.map Prod.fst).Nodup := activeEntries_fst_nodup locs (zipSub vec₁ vec₂) hLocsNd
  have hActBnd : act.length ≤ 2 * m := by dsimp only [act]; omega
  have hPowerZero : ∀ r < 2 * m, powerSumAt r act = CommRingOps.zero := by
    intro r hr
    dsimp only [act]
    rw [powerSumAt_activeEntries, powerSumAt_zipSub r locs vec₁ vec₂ hLen₁ hLen₂]
    have hGet1 : (vectorSyndromeSketch locs (2 * m) vec₁)[r]? = some (powerSumAt r (locs.zip vec₁)) := by
      unfold vectorSyndromeSketch syndromeSketch
      rw [List.getElem?_map, List.getElem?_range hr]; rfl
    have hGet2 : (vectorSyndromeSketch locs (2 * m) vec₂)[r]? = some (powerSumAt r (locs.zip vec₂)) := by
      unfold vectorSyndromeSketch syndromeSketch
      rw [List.getElem?_map, List.getElem?_range hr]; rfl
    rw [hSketchEq] at hGet1
    have hEqR := Option.some.inj (hGet1.symm.trans hGet2)
    rw [hEqR, LawfulCommRing.sub_self]
  have hAllZero := vanishing_powerSums_force_zero_weights act (2 * m) hActNd hActBnd hPowerZero
  exact eq_of_zipSub_all_zero locs vec₁ vec₂ hLen₁ hLen₂ hAllZero

/-- **Concrete `Fp61` Specialization (`sparseSyndrome_injective_fp61`)**:
    Over `Fp61`, any two weight-`≤ m` witnesses across `K` distinct coordinates (`2m < K`) have
    degree-`≤ 2m` difference locator polynomial and are uniquely pinned by `2m` power sums! -/
theorem sparseSyndrome_injective_fp61
    (locs vec₁ vec₂ : List Fp61) (m : Nat)
    (hLocsNd : locs.Nodup) (_hSublinear : 2 * m < locs.length)
    (hLen₁ : vec₁.length = locs.length) (hLen₂ : vec₂.length = locs.length)
    (hW₁ : hammingWeight vec₁ ≤ m) (hW₂ : hammingWeight vec₂ ≤ m) :
    (diffLocatorPoly locs vec₁ vec₂).coeffs.length ≤ 2 * m + 1 ∧
    (vectorSyndromeSketch locs (2 * m) vec₁ = vectorSyndromeSketch locs (2 * m) vec₂ ↔ vec₁ = vec₂) := by
  obtain ⟨hDeg, hInj⟩ := sparseSyndrome_injective locs vec₁ vec₂ m hLocsNd hLen₁ hLen₂ hW₁ hW₂
  exact ⟨hDeg, ⟨hInj, fun hEq => hEq ▸ rfl⟩⟩

/-- `#tooth` (`tooth_2m_minus_1_syndromes_collide`):
    The `2m` syndrome threshold is **strictly tight**: for `m = 1` over `K = 4` coordinates in `Fp61`,
    using `2m - 1 = 1` syndrome (`S_0` only) lets two DISTINCT weight-1 vectors `[1, 0, 0, 0]` and
    `[0, 1, 0, 0]` collide (`S_0 = 1`), whereas `2m = 2` syndromes (`[S_0, S_1]`) distinguish them! -/
#tooth tooth_2m_minus_1_syndromes_collide :
    let locs : List Fp61 := [Fp61.ofNat 1, Fp61.ofNat 2, Fp61.ofNat 3, Fp61.ofNat 4]
    let v1 : List Fp61 := [Fp61.ofNat 1, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0]
    let v2 : List Fp61 := [Fp61.ofNat 0, Fp61.ofNat 1, Fp61.ofNat 0, Fp61.ofNat 0]
    hammingWeight v1 ≤ 1 ∧ hammingWeight v2 ≤ 1 ∧ v1 ≠ v2 ∧
    vectorSyndromeSketch locs 1 v1 = vectorSyndromeSketch locs 1 v2 ∧
    vectorSyndromeSketch locs 2 v1 ≠ vectorSyndromeSketch locs 2 v2 := by
  decide

end Dsig.Piop
