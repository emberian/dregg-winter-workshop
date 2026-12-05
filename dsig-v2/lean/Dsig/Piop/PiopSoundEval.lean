/-
# `Dsig.Piop.PiopSoundEval` — soundness of the eval phase against `SatEval`

`Dsig.Piop.Verifier.verify` checks a descriptor's eval checks (`Dsig.Ir.EvalCheck`) after the
GKRs: `rho`, the check weights `1, λ, λ², …`, then per eval table the prover's sum `s_t`, a
degree-2 sum-check of `Σ_rows W(row) · value(row)` from `s_t`, and finally `Σ_t s_t = 0`. The true
sums add to `Q(rho, λ) = Σ_c λ^c · E_c(rho)`, where `E_c` is check `c`'s polynomial; a false check
makes `Q` a nonzero polynomial. An accepting run whose claims hold on `C` either sent a false sum
on some table and passed its sum-check, or sent true sums only and then `Q(rho, λ) = 0`.

1. Sums and powers: `psum a x K = Σ_{e<K} a_e x^e`, the Cauchy product (`conv_psum`).
2. The spec's coefficients evaluated at a point (`psum_checkCoeff_eq`): check `c`'s coefficient
   polynomial at `x` is `Σ_terms coeff · x^shift · F(x) · V(x)` on the true columns.
3. One eval table as sum-check terms (`evTerms`): the cube sum is `Σ_terms cw[c] · term(rho)`
   (`cubeSum_evTerms`), the value on the columns' extensions is what the verifier compares
   against (`evalMle_evTerms`); the tables' sums add to `Q` (`sum_tables_eq_Q`).
4. The eval phase inside a run (`runGood_eval`).
5. Counting: `verify_eval_sound`, then `piop_sound_eval` and `piop_sound_eval_deferred`.
-/
import Dsig.Piop.PiopSoundSat
import Dsig.Ir.EvalCheck

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Sums and powers -/

section Algebra

variable {F : Type} [LawfulField F]

/-- `Σ_{e < K} a_e · x^e`. -/
def psum (a : Nat → F) (x : F) (K : Nat) : F := sumTo (fun e => mul (a e) (ringPow x e)) K

theorem ringPow_add_exp (x : F) (a : Nat) : ∀ b, ringPow x (a + b) = mul (ringPow x a) (ringPow x b)
  | 0 => by show ringPow x a = mul (ringPow x a) one; rw [mul_one]
  | b + 1 => by
    show mul x (ringPow x (a + b)) = mul (ringPow x a) (mul x (ringPow x b))
    rw [ringPow_add_exp x a b, ← mul_assoc, mul_comm x (ringPow x a), mul_assoc]

theorem sumTo_mul_right (c : F) (f : Nat → F) (n : Nat) :
    sumTo (fun i => mul (f i) c) n = mul (sumTo f n) c := by
  rw [mul_comm _ c, ← sumTo_mul_left c f n]
  exact sumTo_congr n (fun i _ => mul_comm _ _)

theorem sumTo_comm (f : Nat → Nat → F) (a : Nat) : ∀ b,
    sumTo (fun i => sumTo (fun j => f i j) b) a = sumTo (fun j => sumTo (fun i => f i j) a) b
  | 0 => sumTo_eq_zero a (fun _ _ => rfl)
  | b + 1 => by
    show sumTo (fun i => add (sumTo (fun j => f i j) b) (f i b)) a
      = add (sumTo (fun j => sumTo (fun i => f i j) a) b) (sumTo (fun i => f i b) a)
    rw [sumTo_add, sumTo_comm f a b]

theorem psum_extend (a : Nat → F) (x : F) (K K' : Nat) (h : ∀ e, K ≤ e → a e = zero)
    (hK : K ≤ K') : psum a x K' = psum a x K := by
  obtain ⟨e, rfl⟩ : ∃ e, K' = K + e := ⟨K' - K, by omega⟩
  exact sumTo_extend K (fun i hi => by show mul (a i) _ = zero; rw [h i hi, zero_mul]) e

/-- **The Cauchy product, untruncated.** -/
theorem cauchy (a b : Nat → F) (x : F) : ∀ M,
    sumTo (fun m => mul (sumTo (fun e => mul (a e) (b (m - e))) (m + 1)) (ringPow x m)) M
      = sumTo (fun e => mul (mul (a e) (ringPow x e)) (psum b x (M - e))) M
  | 0 => rfl
  | M + 1 => by
    show add (sumTo _ M) (mul (sumTo (fun e => mul (a e) (b (M - e))) (M + 1)) (ringPow x M))
      = add (sumTo (fun e => mul (mul (a e) (ringPow x e)) (psum b x (M + 1 - e))) M)
          (mul (mul (a M) (ringPow x M)) (psum b x (M + 1 - M)))
    rw [cauchy a b x M]
    have hstep : sumTo (fun e => mul (mul (a e) (ringPow x e)) (psum b x (M + 1 - e))) M
        = add (sumTo (fun e => mul (mul (a e) (ringPow x e)) (psum b x (M - e))) M)
          (sumTo (fun e => mul (mul (a e) (b (M - e))) (ringPow x M)) M) := by
      rw [← sumTo_add]
      apply sumTo_congr
      intro e he
      rw [show M + 1 - e = (M - e) + 1 by omega]
      show mul (mul (a e) (ringPow x e)) (add (psum b x (M - e)) (mul (b (M - e)) (ringPow x (M - e))))
        = add _ _
      rw [left_distrib]
      congr 1
      have hx : ringPow x M = mul (ringPow x e) (ringPow x (M - e)) := by
        rw [← ringPow_add_exp]; congr 1; omega
      rw [hx, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, mul_comm (ringPow x e) (b (M - e))]
    rw [hstep, add_assoc]
    congr 1
    rw [Nat.add_sub_cancel_left, show sumTo (fun e => mul (a e) (b (M - e))) (M + 1)
      = add (sumTo (fun e => mul (a e) (b (M - e))) M) (mul (a M) (b (M - M))) from rfl,
      right_distrib, ← sumTo_mul_right]
    congr 1
    show mul (mul (a M) (b (M - M))) (ringPow x M)
      = mul (mul (a M) (ringPow x M)) (add zero (mul (b 0) (ringPow x 0)))
    rw [Nat.sub_self, zero_add, show ringPow x 0 = one from rfl, mul_one, mul_assoc, mul_assoc,
      mul_comm (b 0)]

/-- **The Cauchy product of two polynomials of degree at most `A` and `B`**: the coefficients
`Σ_{e ≤ m} a_e b_{m - e}` up to any `M > A + B` sum to the product of the evaluations. -/
theorem conv_psum (a b : Nat → F) (x : F) (A B M : Nat) (ha : ∀ e, A < e → a e = zero)
    (hb : ∀ j, B < j → b j = zero) (hM : A + B < M) :
    sumTo (fun m => mul (sumTo (fun e => mul (a e) (b (m - e))) (m + 1)) (ringPow x m)) M
      = mul (psum a x (A + 1)) (psum b x (B + 1)) := by
  rw [cauchy]
  have h1 : sumTo (fun e => mul (mul (a e) (ringPow x e)) (psum b x (M - e))) M
      = sumTo (fun e => mul (mul (a e) (ringPow x e)) (psum b x (B + 1))) M := by
    apply sumTo_congr
    intro e _
    by_cases he : A < e
    · rw [ha e he, zero_mul, zero_mul, zero_mul]
    · rw [psum_extend b x (B + 1) (M - e) (fun j hj => hb j (by omega)) (by omega)]
  rw [h1, sumTo_mul_right]
  congr 1
  exact psum_extend a x (A + 1) M (fun e he => ha e (by omega)) (by omega)

/-- A coefficient list evaluated at `x` (`UniPoly.evalCoeffs`) is its `psum`. -/
theorem evalCoeffs_append_single (x c : F) : ∀ l : List F,
    UniPoly.evalCoeffs (l ++ [c]) x = add (UniPoly.evalCoeffs l x) (mul c (ringPow x l.length))
  | [] => by
    show add c (mul x zero) = add zero (mul c one)
    rw [mul_zero, add_zero, zero_add, mul_one]
  | y :: l => by
    show add y (mul x (UniPoly.evalCoeffs (l ++ [c]) x))
      = add (add y (mul x (UniPoly.evalCoeffs l x))) (mul c (mul x (ringPow x l.length)))
    rw [evalCoeffs_append_single x c l, left_distrib, add_assoc]
    congr 2
    rw [← mul_assoc, ← mul_assoc, mul_comm x c]

theorem evalCoeffs_range (f : Nat → F) (x : F) : ∀ K,
    UniPoly.evalCoeffs ((List.range K).map f) x = psum f x K
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, evalCoeffs_append_single,
      evalCoeffs_range f x K]
    simp only [List.length_map, List.length_range]
    rfl

/-- The `i`-th entry of `powers x n` is `x^i`. -/
theorem powers_getD (x : F) : ∀ (n i : Nat), i < n → (powers x n).getD i zero = ringPow x i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, h => by
    show ((powers x n).map (mul x)).getD i zero = mul x (ringPow x i)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [powers_length]; omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [← powers_getD x n i (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [powers_length]; omega), Option.getD_some]
where
  powers_length : ∀ (m : Nat), (powers x m).length = m
    | 0 => rfl
    | m + 1 => by show ((powers x m).map (mul x)).length + 1 = m + 1; rw [List.length_map, powers_length m]

/-- `Σ_{(ch, i)} x^i · g ch` over a list indexed from `k` is `x^k` times its coefficient
evaluation. -/
theorem zipIdx_pow_sum {α : Type} (g : α → F) (x : F) : ∀ (l : List α) (k : Nat),
    ((l.zipIdx k).map (fun p => mul (ringPow x p.2) (g p.1))).foldr add zero
      = mul (ringPow x k) (UniPoly.evalCoeffs (l.map g) x)
  | [], k => (mul_zero _).symm
  | y :: l, k => by
    show add (mul (ringPow x k) (g y)) (((l.zipIdx (k + 1)).map _).foldr add zero)
      = mul (ringPow x k) (add (g y) (mul x (UniPoly.evalCoeffs (l.map g) x)))
    rw [zipIdx_pow_sum g x l (k + 1), left_distrib]
    congr 1
    rw [show ringPow x (k + 1) = mul (ringPow x k) x by
      rw [ringPow_add_exp]; show mul _ (mul x one) = mul _ x; rw [mul_one], mul_assoc]

end Algebra

end Dsig.Piop.Verifier
