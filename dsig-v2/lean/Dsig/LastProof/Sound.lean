-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Table

/-!
# `Dsig.LastProof.Sound` — what an accepted last proof says

The verifier (`SolanaLift.LastProof.Verifier`) holds a commitment to a table `T`, two transcripts of a sum-check, ten values, and one opening,
of the combination of the ten by the powers of `γ`. `Accepts` is what it checks, the opening taken as true of `T`:

* `cells`: the first sum-check ends on `eq(τ, z) t (t - used(z))`, for the value `t` it was sent;
* `rows`: the second ends on `sel(r) (a v + φ q + c - w - h)`, for the five values it was sent;
* `opened`: `Σ γ^j value_j` is `Σ γ^j truth_j`, where the truths are the linear functions of `T` the ten values are said to be, the
  ends of the run among them.

`accepted_run`: when these hold and the bits of `T` are not a run between the public values, one of six things happened to the verifier's coins,
each of which has at most the stated share of them:

| Case | Coins | Share of them, over `|S|` | Theorem |
|---|---|---|---|
| a false value among ten true sums | `γ` | `9` | `combination_points` |
| a cell that is not a bit, hidden | `τ` | `n` | `cells_point` |
| a false first sum-check that ends true | `z` | `3 n` | `cells_sumcheck` |
| a false run whose equations all hold at a point | `β` | `383` | `chain_points` |
| a false row, hidden | `ρ` | `k` | `rows_point` |
| a false second sum-check that ends true | `r` | `3 k` | `rows_sumcheck` |

With `|E| > 2^185` and `n ≤ 27` each is below `2^-176`.

**What is not here.** That the opening's combination is true of one table `T` fixed by the commitment, but for the errors `Plan.sound` adds up, is the
soundness of WHIR (ePrint 2024/1586, Theorem 5.2) with the mutual correlated agreement of ePrint 2026/2056, Theorem 5.12; it is not
proved in this tree for a prime field. That the public factors the program evaluates in closed form are the extensions named here, and
that `F_p[X]/(X^6 - 31)` is a field, are obligations too. So is the program: it is written in Lean and tested, not proved to compute `Accepts`.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

section Sound

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- `Σ_j γ^j v_j`. -/
def combine (γ : E) (v : List E) : E := UniPoly.evalCoeffs v γ

/-- **One claim from many.** Values that differ from the truth somewhere combine to the same at fewer than `v.length` points. -/
theorem combination_points (S : List E) (hS : S.Nodup) (v w : List E) (hlen : v.length = w.length) (hne : v ≠ w) :
    (S.filter fun γ => decide (combine γ v = combine γ w)).length ≤ v.length - 1 := by
  have hpos : 0 < v.length := by
    rcases v with _ | ⟨a, v⟩
    · exact absurd (List.length_eq_zero_iff.mp hlen.symm).symm hne
    · simp
  let R : UniPoly E := ⟨UniPoly.subCoeffs v w⟩
  have hR : R.coeffs.length ≤ v.length - 1 + 1 := by
    refine Nat.le_trans (UniPoly.subCoeffs_length_le _ _) ?_
    omega
  have hf : (S.filter fun γ => decide (combine γ v = combine γ w)) = S.filter fun γ => decide (R.eval γ = zero) := by
    apply List.filter_congr
    intro γ _
    show decide (UniPoly.evalCoeffs v γ = UniPoly.evalCoeffs w γ) = decide (UniPoly.evalCoeffs (UniPoly.subCoeffs v w) γ = zero)
    rw [UniPoly.evalCoeffs_sub]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h, sub_self], fun h => LawfulCommRing.eq_of_sub_eq_zero h⟩
  rw [hf]
  apply Nat.le_of_not_lt
  intro hgt
  have hco := getD_eq_of_subCoeffs_zero _ _ (all_zero_of_roots_gt_deg _ R S hS hR hgt)
  apply hne
  apply List.ext_getElem hlen
  intro i h1 h2
  have h := hco i
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h

/-- The coins, in the order they are drawn, but for the opening's own. -/
structure Coins (E : Type) where
  zeta : List E
  beta : E
  tau : List E
  z : List E
  rho : List E
  r : List E
  gamma : E

/-- What the prover sends beside the commitment: the round polynomials, each after the challenges before it, and the values. -/
structure Sent (E : Type) where
  cells : List E → UniPoly E
  rows : List E → UniPoly E
  /-- The table at the random point drawn on the commitment, and at `z`. -/
  ood : E
  t : E
  /-- One row on, the row, two rows on; the quotient, twice the carries. -/
  a : E
  v : E
  w : E
  q : E
  h : E

/-- The statement: the four public values, by their bits. -/
structure Ends where
  first : List Nat
  second : List Nat
  const : List Nat
  last : List Nat

/-- The ten values, in the order they are combined. -/
def values (e : Ends) (β : E) (p : Sent E) : List E :=
  [p.ood, p.t, p.v, p.a, p.w, evN β e.first, evN β e.second, evN β e.last, p.q, p.h]

/-- The linear functions of the table they are said to be. -/
def truths (T : Nat → E) (k : Nat) (c : Coins E) : List E :=
  [mle T c.zeta, mle T c.z, mle (linV T c.beta) c.r, mle (ahead k 1 (linV T c.beta)) c.r, mle (ahead k 2 (linV T c.beta)) c.r,
   linV T c.beta 0, linV T c.beta 1, linV T c.beta (2 ^ k - 1), mle (linQ T c.beta) c.r, mle (linH T c.beta) c.r]

/-- What the verifier checks of a proof over a table of `2^k` rows, its opening taken as true of `T`. -/
structure Accepts (φ : Modulus GF2) (k : Nat) (e : Ends) (T : Nat → E) (c : Coins E) (p : Sent E) : Prop where
  cells : scRun p.cells (fun _ => 3) [] zero c.z = some (mul (mle (eqTab c.tau) c.z) (mul p.t (sub p.t (mle usedE c.z))))
  rows : scRun p.rows (fun _ => 3) [] zero c.r = some (mul (mle (selEq k c.rho) c.r)
    (sub (add (add (mul p.a p.v) (mul (evN c.beta (modN φ)) p.q)) (evN c.beta e.const)) (add p.w p.h)))
  opened : combine c.gamma (values e c.beta p) = combine c.gamma (truths T k c)

theorem cells_last (T : Nat → E) (τ z : List E) :
    evalMle (cellTerms T τ) z = mul (mle (eqTab τ) z) (mul (mle T z) (sub (mle T z) (mle usedE z))) := by
  show add (mul one (mul (mle (eqTab τ) z) (mul (mle T z) (mul (mle T z) one))))
    (add (mul (neg one) (mul (mle (eqTab τ) z) (mul (mle T z) (mul (mle usedE z) one)))) zero) = _
  rw [one_mul, mul_one, mul_one, add_zero, LawfulCommRing.neg_mul, one_mul, LawfulCommRing.mul_sub, LawfulCommRing.mul_sub,
    sub_eq_add_neg]

theorem rows_algebra (s a v m q c w h : E) :
    add (mul one (mul s (mul a (mul v one)))) (add (mul m (mul s (mul q one))) (add (mul c (mul s one))
      (add (mul (neg one) (mul s (mul w one))) (add (mul (neg one) (mul s (mul h one))) zero))))
    = mul s (sub (add (add (mul a v) (mul m q)) c) (add w h)) := by
  have := row_algebra s one a v m q c w h
  simpa only [mul_one, one_mul] using this

theorem rows_last (T : Nat → E) (k : Nat) (β : E) (p : Pub E) (ρ r : List E) :
    evalMle (rowTerms T k β p ρ) r = mul (mle (selEq k ρ) r)
      (sub (add (add (mul (mle (ahead k 1 (linV T β)) r) (mle (linV T β) r)) (mul p.modulus (mle (linQ T β) r))) p.const)
        (add (mle (ahead k 2 (linV T β)) r) (mle (linH T β) r))) :=
  rows_algebra _ _ _ _ _ _ _ _

/-- **An accepted proof.** Where the checks pass, the opening being true of `T`, the bits of `T` are a run of products of `K φ` between the public
values, or the coins fell in one of six cases, each bounded by the theorem named beside it in the table above. -/
theorem accepted_run (φ : Modulus GF2) {k : Nat} (hk : 1 ≤ k) (e : Ends) (T : Nat → E) (c : Coins E) (p : Sent E)
    (h : Accepts φ k e T c p) :
    Run φ (2 ^ k) (reduce2phi φ e.first) (reduce2phi φ e.second) (reduce2phi φ e.const) (reduce2phi φ e.last)
      (fun i => reduce2phi φ (valueBits T i)) ∨
    (values e c.beta p ≠ truths T k c ∧ combine c.gamma (values e c.beta p) = combine c.gamma (truths T k c)) ∨
    (¬ Cells T (12 + k) ∧ mle (cellDefect T) c.tau = zero) ∨
    (mle (cellDefect T) c.tau ≠ zero ∧ scRun p.cells (fun _ => 3) [] zero c.z = some (evalMle (cellTerms T c.tau) c.z)) ∨
    (¬ Run φ (2 ^ k) (reduce2phi φ e.first) (reduce2phi φ e.second) (reduce2phi φ e.const) (reduce2phi φ e.last)
        (fun i => reduce2phi φ (valueBits T i)) ∧
      At φ (2 ^ k) e.first e.second e.const e.last (valueBits T) (quotBits T) (carries T) c.beta) ∨
    ((∃ r, r < 2 ^ k ∧ rowDefect T k c.beta ⟨evN c.beta (modN φ), evN c.beta e.const⟩ r ≠ zero) ∧
      mle (rowDefect T k c.beta ⟨evN c.beta (modN φ), evN c.beta e.const⟩) c.rho = zero) ∨
    (mle (rowDefect T k c.beta ⟨evN c.beta (modN φ), evN c.beta e.const⟩) c.rho ≠ zero ∧
      scRun p.rows (fun _ => 3) [] zero c.r =
        some (evalMle (rowTerms T k c.beta ⟨evN c.beta (modN φ), evN c.beta e.const⟩ c.rho) c.r)) := by
  by_cases hrun : Run φ (2 ^ k) (reduce2phi φ e.first) (reduce2phi φ e.second) (reduce2phi φ e.const) (reduce2phi φ e.last)
      (fun i => reduce2phi φ (valueBits T i))
  · exact .inl hrun
  refine .inr ?_
  by_cases hv : values e c.beta p = truths T k c
  rotate_left
  · exact .inl ⟨hv, h.opened⟩
  refine .inr ?_
  simp only [values, truths, List.cons.injEq, and_true] at hv
  obtain ⟨_, ht, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  by_cases hτ : mle (cellDefect T) c.tau = zero
  rotate_left
  · refine .inr (.inl ⟨hτ, ?_⟩)
    rw [h.cells, cells_last, ht]
  by_cases hT : Cells T (12 + k)
  rotate_left
  · exact .inl ⟨hT, hτ⟩
  refine .inr (.inr ?_)
  by_cases hρ : mle (rowDefect T k c.beta ⟨evN c.beta (modN φ), evN c.beta e.const⟩) c.rho = zero
  rotate_left
  · refine .inr (.inr ⟨hρ, ?_⟩)
    rw [h.rows, rows_last, h1, h2, h3, h7, h8]
  by_cases hr : ∃ r, r < 2 ^ k ∧ rowDefect T k c.beta ⟨evN c.beta (modN φ), evN c.beta e.const⟩ r ≠ zero
  · exact .inr (.inl ⟨hr, hρ⟩)
  refine .inl ⟨hrun, at_of_rows φ hk hT c.beta _ _ _ _ (fun r hr' => Classical.byContradiction fun hne => hr ⟨r, hr', hne⟩) ?_ ?_ ?_⟩
  · exact h4.symm
  · exact h5.symm
  · exact h6.symm

end Sound

#assert_std_axioms combination_points accepted_run

end Dsig.LastProof
