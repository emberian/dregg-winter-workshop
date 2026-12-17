import Dsig.Piop.TwistMultilinear
import Dsig.Tactics

/-! # `Dsig.Spine.HonestRounds`: the round polynomials of a sum of two tables' products

Every degree-2 sum-check of the slab (the claim batch, each wiring block) runs on a sum
`Σ_{j < 2^n} f(j) g(j)` of two tables `f`, `g : Nat → R`, whose variables it binds low first
(`Dsig.Piop.Twist.foldAll`, `dsig_field::poly::fold_low`). The honest prover's partial sums and
round polynomials are functions of the two tables; this module defines them and proves the five
facts `Dsig.Piop.Twist.sumcheck_sound` asks of them, for every `n`, `f`, `g` over any
`LawfulCommRing`:

* `honestSum n f g pref`: `Σ_{j < 2^(n - |pref|)} f_pref(j) g_pref(j)`, the sum after binding the
  low `|pref|` variables of both tables to `pref` (`foldAll`).
* `honestPoly n f g pref`: its restriction to the next variable, three coefficients: with
  `a_j = f_pref(2j)`, `da_j = f_pref(2j+1) - f_pref(2j)` (and `b`, `db` of `g`), the product
  `(a_j + X da_j)(b_j + X db_j)` summed over `j`.
* `honestSum_nil`: at the start it is `Σ_{j < 2^n} f(j) g(j)`.
* `honestPoly_eval`: the polynomial at `x` is the sum after binding `x` next.
* `honestPoly_length`: three coefficients (degree at most two).
* `honestSum_split`: the sum is its two halves, `pref ++ [0]` and `pref ++ [1]`.
* `honestSum_final`: after all `n` variables it is `f~(ρ) g~(ρ)`.
* `honest_sumcheck_sound`: so a degree-2 sum-check from a claim that is not
  `Σ_{j < 2^n} f(j) g(j)`, against any prover strategy, ends at `f~(ρ) g~(ρ)` on at most
  `2 n |S|^(n - 1)` of the `ρ ∈ S^n`. Its hypotheses are `S.Nodup` and the false claim.
-/

namespace Dsig.Spine.HonestRounds

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

section Lawful

variable [LawfulCommRing R]

/-- The partial sum after binding `pref`: `Σ_{j < 2^(n - |pref|)} f_pref(j) g_pref(j)`. -/
def honestSum (n : Nat) (f g : Nat → R) (pref : List R) : R :=
  sumTo (fun j => mul (foldAll f pref j) (foldAll g pref j)) (2 ^ (n - pref.length))

/-- The change of `v` along the low variable at `j`: `v(2j+1) - v(2j)`. -/
def slope (v : Nat → R) (j : Nat) : R := sub (v (2 * j + 1)) (v (2 * j))

/-- The round polynomial after `pref`: `Σ_j (a_j + X da_j)(b_j + X db_j)` as three coefficients. -/
def honestPoly (n : Nat) (f g : Nat → R) (pref : List R) : UniPoly R :=
  ⟨[sumTo (fun j => mul (foldAll f pref (2 * j)) (foldAll g pref (2 * j))) (2 ^ (n - pref.length - 1)),
    sumTo (fun j => add (mul (foldAll f pref (2 * j)) (slope (foldAll g pref) j))
      (mul (slope (foldAll f pref) j) (foldAll g pref (2 * j)))) (2 ^ (n - pref.length - 1)),
    sumTo (fun j => mul (slope (foldAll f pref) j) (slope (foldAll g pref) j)) (2 ^ (n - pref.length - 1))]⟩

theorem honestSum_nil (n : Nat) (f g : Nat → R) :
    honestSum n f g [] = sumTo (fun j => mul (f j) (g j)) (2 ^ n) := rfl

theorem honestPoly_length (n : Nat) (f g : Nat → R) (pref : List R) :
    (honestPoly n f g pref).coeffs.length = 3 := rfl

/-- A sum of quadratics evaluated at `x` is the quadratic of the sums. -/
theorem sumTo_evalCoeffs (p q s : Nat → R) (x : R) : ∀ K,
    sumTo (fun j => UniPoly.evalCoeffs [p j, q j, s j] x) K
      = UniPoly.evalCoeffs [sumTo p K, sumTo q K, sumTo s K] x
  | 0 => by
    show (zero : R) = UniPoly.evalCoeffs [zero, zero, zero] x
    simp only [UniPoly.evalCoeffs]
    field_alg
  | K + 1 => by
    show add (sumTo (fun j => UniPoly.evalCoeffs [p j, q j, s j] x) K) (UniPoly.evalCoeffs [p K, q K, s K] x)
      = UniPoly.evalCoeffs [add (sumTo p K) (p K), add (sumTo q K) (q K), add (sumTo s K) (s K)] x
    rw [sumTo_evalCoeffs p q s x K]
    simp only [UniPoly.evalCoeffs]
    field_alg

/-- **The round polynomial at `x` is the sum after binding `x` next.** -/
theorem honestPoly_eval (n : Nat) (f g : Nat → R) (pref : List R) (_hlt : pref.length < n) (x : R) :
    (honestPoly n f g pref).eval x = honestSum n f g (pref ++ [x]) := by
  unfold honestSum
  rw [List.length_append, List.length_singleton,
    show n - (pref.length + 1) = n - pref.length - 1 by omega]
  simp only [foldAll_snoc]
  show UniPoly.evalCoeffs [_, _, _] x = _
  rw [← sumTo_evalCoeffs]
  refine sumTo_congr _ (fun j _ => ?_)
  simp only [UniPoly.evalCoeffs, foldLow, slope]
  field_alg

/-- **The partial sum is its two halves.** -/
theorem honestSum_split (n : Nat) (f g : Nat → R) (pref : List R) (hlt : pref.length < n) :
    honestSum n f g pref = add (honestSum n f g (pref ++ [zero])) (honestSum n f g (pref ++ [one])) := by
  unfold honestSum
  obtain ⟨k, hk⟩ : ∃ k, n - pref.length = k + 1 := ⟨n - pref.length - 1, by omega⟩
  simp only [List.length_append, List.length_singleton, show n - (pref.length + 1) = k by omega, hk]
  rw [Nat.pow_succ, Nat.mul_comm, sumTo_double]
  simp only [foldAll_snoc, foldLow_zero, foldLow_one]

/-- **After all `n` variables the partial sum is `f~(ρ) g~(ρ)`.** -/
theorem honestSum_final (n : Nat) (f g : Nat → R) (ρ : List R) (hρ : ρ.length = n) :
    honestSum n f g ρ = mul (mle f ρ) (mle g ρ) := by
  unfold honestSum
  rw [hρ, Nat.sub_self, Nat.pow_zero]
  show add zero _ = _
  rw [zero_add]
  rfl

end Lawful

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- **A degree-2 sum-check of a product of two tables.** From a claim that is not
`Σ_{j < 2^n} f(j) g(j)`, a sum-check run against any prover strategy `P` ends at `f~(ρ) g~(ρ)`
on at most `2 n |S|^(n - 1)` of the `ρ ∈ S^n`: `sumcheck_sound` at `honestSum`, `honestPoly`.
Hypotheses: `hS` (the challenge set has no repeats) and `hfalse` (the claim is false). -/
theorem honest_sumcheck_sound (S : List R) (hS : S.Nodup) (n : Nat) (f g : Nat → R)
    (P : List R → UniPoly R) (claim : R) (hfalse : claim ≠ sumTo (fun j => mul (f j) (g j)) (2 ^ n)) :
    ((tuples S n).filter
        (fun ρ => decide (scRun P (fun _ => 2) [] claim ρ = some (mul (mle f ρ) (mle g ρ))))).length
        * S.length
      ≤ (2 * n) * S.length ^ n := by
  have h := sumcheck_sound S hS n (fun _ => 2) (honestSum n f g) (honestPoly n f g)
    (fun pref x hlt => honestPoly_eval n f g pref hlt x)
    (fun pref _ => Nat.le_of_eq (honestPoly_length n f g pref))
    (fun pref hlt => honestSum_split n f g pref hlt) P claim hfalse
  rw [degSum_const _ 2 n 0 (fun _ _ => rfl), Nat.mul_comm n 2] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 2
  apply List.filter_congr
  intro ρ hρ
  rw [honestSum_final n f g ρ (tuples_length S n ρ hρ)]

end Sound

#assert_std_axioms honestPoly_eval honestSum_split honestSum_final honest_sumcheck_sound

end Dsig.Spine.HonestRounds
