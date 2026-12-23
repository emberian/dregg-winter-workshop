-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Arith
import Dsig.Piop.TwistSharedAlg
import Dsig.Tactics.FieldAlg

/-!
# `Dsig.LastProof.Table` — the committed table of the last proof, and what its checks leave

One table `T` is committed, `2048` cells a row. A row holds one product of `GF(2^192)` (`Dsig.LastProof.Arith`):

    cells          0 .. 191            the digits of the value `V r`
                 256 .. 447            the digits of the quotient `Q r`
      512 j + i,  i < 384              digit `j - 1` of carry `i` of `H r` in base five, for `j` from 1 to 3

The other cells of a row stand in no equation. Two sum-checks are run on the table.
* **Cells** (`cells_*`): `Σ_x eq(τ, x) Z(T(x)) = 0` for `Z(t) = t (t - 1) (t - 2) (t - 3) (t - 4)`: every cell holds a digit below five.
* **Rows** (`rows_*`): `Σ_r eq(ρ, r) sel(r) (V(r+1) V(r) + φ Q(r) + c - V(r+2) - 2 H(r)) = 0`, all of them read at the point `β`,
  where each of `V(r)`, `Q(r)`, `2 H(r)` is a linear function of the row (`linV`, `linQ`, `linH`).

For each, `*_point` says how few points `τ` or `ρ` hide a fault, and `*_sumcheck` is the sum-check at such a point, against any prover,
its last claim read off the true multilinear extensions. Those last claims are linear in `T`; one opening answers them all.

A carry was seven cells, each a bit, and a row `4096` cells. Three digits of base five carry `h < 125`, which an honest row never
passes (`h ≤ 99`), at the price of a check of degree six in place of three.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

section Layout

/-- Cells of a row. -/
def width : Nat := 2048

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- `t (t - 1) (t - 2) (t - 3) (t - 4)`: zero on the digits below five, and in a field of more than four elements nowhere else. -/
def z5 (t : E) : E :=
  mul t (mul (sub t one) (mul (sub t (natToRing 2)) (mul (sub t (natToRing 3)) (sub t (natToRing 4)))))

/-- What the first check sums, less its `eq`. -/
def cellDefect (T : Nat → E) (x : Nat) : E := z5 (T x)

/-- A table of digits below five. -/
def Cells (T : Nat → E) (n : Nat) : Prop := ∀ x, x < 2 ^ n → ∃ d, d ≤ 4 ∧ T x = natToRing d

theorem digit_of_z5 {t : E} (h : z5 t = zero) : ∃ d, d ≤ 4 ∧ t = natToRing d := by
  unfold z5 at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨0, by omega, h⟩
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨1, by omega, by rw [natToRing_one']; exact LawfulCommRing.eq_of_sub_eq_zero h⟩
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨2, by omega, LawfulCommRing.eq_of_sub_eq_zero h⟩
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h | h
  · exact ⟨3, by omega, LawfulCommRing.eq_of_sub_eq_zero h⟩
  · exact ⟨4, by omega, LawfulCommRing.eq_of_sub_eq_zero h⟩

theorem cells_of_defect (T : Nat → E) (n : Nat) (h : ∀ x, x < 2 ^ n → cellDefect T x = zero) : Cells T n :=
  fun x hx => digit_of_z5 (h x hx)

/-- **Cells, the point.** A table that is not of digits is hidden by at most `n / |S|` of the points `τ`. -/
theorem cells_point (S : List E) (hS : S.Nodup) (T : Nat → E) (n : Nat) (hbad : ¬ Cells T n) :
    ((tuples S n).filter fun τ => decide (mle (cellDefect T) τ = zero)).length * S.length ≤ n * S.length ^ n := by
  apply mle_zero_count S hS
  apply Classical.byContradiction
  intro hno
  exact hbad (cells_of_defect T n fun x hx => Classical.byContradiction fun h => hno ⟨x, hx, h⟩)

/-- The summand of the first check: `eq · Z(T)`, by the powers of `T`. -/
def cellTerms (T : Nat → E) (τ : List E) : List (Term E) :=
  [(one, [.full (eqTab τ), .full T, .full T, .full T, .full T, .full T]),
   (neg (natToRing 10), [.full (eqTab τ), .full T, .full T, .full T, .full T]),
   (natToRing 35, [.full (eqTab τ), .full T, .full T, .full T]),
   (neg (natToRing 50), [.full (eqTab τ), .full T, .full T]),
   (natToRing 24, [.full (eqTab τ), .full T])]

theorem full_valid_terms (ts : List (E × List (Nat → E))) :
    TermsValid (ts.map fun t => (t.1, t.2.map Factor.full)) := by
  intro t ht f hf
  simp only [List.mem_map] at ht
  obtain ⟨t', _, rfl⟩ := ht
  simp only [List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact Factor.full_valid g

/-- `Z` by its coefficients. -/
theorem z5_expand (e t : E) :
    add (mul one (mul e (mul t (mul t (mul t (mul t (mul t one)))))))
      (add (mul (neg (natToRing 10)) (mul e (mul t (mul t (mul t (mul t one))))))
        (add (mul (natToRing 35) (mul e (mul t (mul t (mul t one)))))
          (add (mul (neg (natToRing 50)) (mul e (mul t (mul t one)))) (add (mul (natToRing 24) (mul e (mul t one))) zero))))
    = mul e (z5 t) := by
  simp only [z5, natToRing]
  field_alg

theorem cellTerms_sum (T : Nat → E) (τ : List E) :
    cubeSum (cellTerms T τ) τ.length = mle (cellDefect T) τ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  exact z5_expand (eqTab τ x) (T x)

/-- **Cells, the sum-check.** At a point that does not hide the fault, the rounds and the last check, against the true extensions, pass
on at most `6 n / |S|` of the challenges, whatever the prover sends. -/
theorem cells_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (τ : List E) (hτ : mle (cellDefect T) τ ≠ zero)
    (P : List E → UniPoly E) :
    ((tuples S τ.length).filter fun rs => decide
        (scRun P (fun _ => 6) [] zero rs = some (evalMle (cellTerms T τ) rs))).length * S.length
      ≤ degSum (fun _ => 6) 0 τ.length * S.length ^ τ.length := by
  refine sumcheck_sound_terms S hS τ.length (cellTerms T τ) ?_ (fun _ => 6) ?_ P zero ?_
  · exact full_valid_terms [(one, [eqTab τ, T, T, T, T, T]), (neg (natToRing 10), [eqTab τ, T, T, T, T]),
      (natToRing 35, [eqTab τ, T, T, T]), (neg (natToRing 50), [eqTab τ, T, T]), (natToRing 24, [eqTab τ, T])]
  · intro t ht i
    simp only [cellTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [termDeg, Factor.full]
  · rw [cellTerms_sum]; exact fun h => hτ h.symm

/-! ## The rows, read at `β` -/

/-- The digit a cell holds. -/
def dig (t : E) : Nat :=
  if t = zero then 0 else if t = one then 1 else if t = natToRing 2 then 2 else if t = natToRing 3 then 3 else 4

theorem dig_le (t : E) : dig t ≤ 4 := by
  unfold dig
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

theorem natToRing_dig {t : E} (h : ∃ d, d ≤ 4 ∧ t = natToRing d) : natToRing (dig t) = t := by
  unfold dig
  by_cases h0 : t = zero
  · rw [ite_eq_left h0]; exact h0.symm
  rw [ite_eq_right h0]
  by_cases h1 : t = one
  · rw [ite_eq_left h1, natToRing_one']; exact h1.symm
  rw [ite_eq_right h1]
  by_cases h2 : t = natToRing 2
  · rw [ite_eq_left h2]; exact h2.symm
  rw [ite_eq_right h2]
  by_cases h3 : t = natToRing 3
  · rw [ite_eq_left h3]; exact h3.symm
  rw [ite_eq_right h3]
  obtain ⟨d, hd, rfl⟩ := h
  have h4 : d = 4 := by
    rcases d with _ | _ | _ | _ | _ | d
    · exact absurd rfl h0
    · exact absurd natToRing_one' h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl
    · omega
  rw [h4]

def valueDigits (T : Nat → E) (r : Nat) : List Nat := (List.range 192).map fun i => dig (T (width * r + i))
def quotDigits (T : Nat → E) (r : Nat) : List Nat := (List.range 192).map fun i => dig (T (width * r + (256 + i)))

/-- The carry at `X^i`, by its first `j` digits of base five. -/
def carry (T : Nat → E) (r i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => carry T r i j + 5 ^ j * dig (T (width * r + (512 * (j + 1) + i)))

def carries (T : Nat → E) (r : Nat) : List Nat := (List.range 384).map fun i => carry T r i 3

theorem carry_lt (T : Nat → E) (r i : Nat) : ∀ j, carry T r i j < 5 ^ j
  | 0 => by simp [carry]
  | j + 1 => by
    have h := carry_lt T r i j
    have hb := dig_le (T (width * r + (512 * (j + 1) + i)))
    have : 5 ^ j * dig (T (width * r + (512 * (j + 1) + i))) ≤ 5 ^ j * 4 := Nat.mul_le_mul_left _ hb
    rw [carry, Nat.pow_succ]
    omega

theorem valueDigits_ok (T : Nat → E) (r : Nat) : Digits 192 (valueDigits T r) := by
  refine ⟨fun x hx => ?_, by simp [valueDigits]⟩
  simp only [valueDigits, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact dig_le _

theorem quotDigits_ok (T : Nat → E) (r : Nat) : Digits 192 (quotDigits T r) := by
  refine ⟨fun x hx => ?_, by simp [quotDigits]⟩
  simp only [quotDigits, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact dig_le _

theorem carries_ok (T : Nat → E) (r : Nat) : (∀ x ∈ carries T r, x ≤ 124) ∧ (carries T r).length ≤ 2 * 192 := by
  refine ⟨fun x hx => ?_, by simp [carries]⟩
  simp only [carries, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have := carry_lt T r i 3
  omega

/-- A polynomial given by its coefficients, as a sum. -/
theorem evN_range (β : E) (f : Nat → Nat) : ∀ n, evN β ((List.range n).map f) =
    sumTo (fun i => mul (ringPow β i) (natToRing (f i))) n
  | 0 => rfl
  | n + 1 => by
    have key : ∀ (l : List Nat) (x : Nat), evN β (l ++ [x]) = add (evN β l) (mul (ringPow β l.length) (natToRing x)) := by
      intro l x
      induction l with
      | nil =>
        show add (natToRing x) (mul β (evN β [])) = add zero (mul one (natToRing x))
        rw [evN_nil, mul_zero, add_zero, zero_add, one_mul]
      | cons a l ih =>
        show add (natToRing a) (mul β (evN β (l ++ [x]))) = add (add (natToRing a) (mul β (evN β l))) (mul (mul β (ringPow β l.length)) _)
        rw [ih, left_distrib, mul_assoc, add_assoc]
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, key, evN_range β f n]
    simp only [List.length_map, List.length_range]
    rfl

/-- The three linear functions of a row. -/
def linV (T : Nat → E) (β : E) (r : Nat) : E := sumTo (fun i => mul (ringPow β i) (T (width * r + i))) 192
def linQ (T : Nat → E) (β : E) (r : Nat) : E := sumTo (fun i => mul (ringPow β i) (T (width * r + (256 + i)))) 192
def linH (T : Nat → E) (β : E) (r : Nat) : E :=
  sumTo (fun j => mul (natToRing (2 * 5 ^ j)) (sumTo (fun i => mul (ringPow β i) (T (width * r + (512 * (j + 1) + i)))) 384)) 3

theorem linV_eq {T : Nat → E} {n : Nat} (hT : Cells T n) (β : E) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) :
    linV T β r = evN β (valueDigits T r) := by
  rw [valueDigits, evN_range, linV]
  have hw : width * (r + 1) = width * r + 2048 := by rw [Nat.mul_succ]; rfl
  apply sumTo_congr
  intro i hi
  rw [natToRing_dig (hT (width * r + i) (by omega))]

theorem linQ_eq {T : Nat → E} {n : Nat} (hT : Cells T n) (β : E) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) :
    linQ T β r = evN β (quotDigits T r) := by
  rw [quotDigits, evN_range, linQ]
  have hw : width * (r + 1) = width * r + 2048 := by rw [Nat.mul_succ]; rfl
  apply sumTo_congr
  intro i hi
  rw [natToRing_dig (hT (width * r + (256 + i)) (by omega))]

theorem carry_sum {T : Nat → E} {n : Nat} (hT : Cells T n) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) (i : Nat) (hi : i < 384) :
    ∀ j, j ≤ 3 → (natToRing (2 * carry T r i j) : E) =
      sumTo (fun k => mul (natToRing (2 * 5 ^ k)) (T (width * r + (512 * (k + 1) + i)))) j
  | 0, _ => rfl
  | j + 1, hj => by
    have hw : width * (r + 1) = width * r + 2048 := by rw [Nat.mul_succ]; rfl
    show _ = add (sumTo _ j) (mul (natToRing (2 * 5 ^ j)) (T (width * r + (512 * (j + 1) + i))))
    rw [← carry_sum hT r hr i hi j (by omega), carry, Nat.mul_add, natToRing_add, ← Nat.mul_assoc,
      natToRing_mul (2 * 5 ^ j), natToRing_dig (hT (width * r + (512 * (j + 1) + i)) (by omega))]

theorem linH_eq {T : Nat → E} {n : Nat} (hT : Cells T n) (β : E) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) :
    linH T β r = evN β (nScale 2 (carries T r)) := by
  rw [carries, nScale, List.map_map, evN_range, linH]
  have h1 : ∀ j, j < 3 → mul (natToRing (2 * 5 ^ j)) (sumTo (fun i => mul (ringPow β i) (T (width * r + (512 * (j + 1) + i)))) 384) =
      sumTo (fun i => mul (ringPow β i) (mul (natToRing (2 * 5 ^ j)) (T (width * r + (512 * (j + 1) + i))))) 384 := by
    intro j _
    rw [← sumTo_scale]
    apply sumTo_congr
    intro i _
    rw [← mul_assoc, mul_comm (natToRing _) (ringPow β i), mul_assoc]
  rw [sumTo_congr 3 h1, sumTo_swap]
  apply sumTo_congr
  intro i hi
  rw [sumTo_scale]
  congr 1
  exact (carry_sum hT r hr i hi 3 (Nat.le_refl _)).symm

/-! ## The row equation -/

/-- What the verifier knows at `β`: the modulus and the constant. -/
structure Pub (E : Type) where
  modulus : E
  const : E

/-- The rows that have two after them. -/
def sel (k r : Nat) : E := if r + 2 < 2 ^ k then one else zero

/-- `f` read `s` rows on, and zero past the last. -/
def ahead (k s : Nat) (f : Nat → E) (r : Nat) : E := if r + s < 2 ^ k then f (r + s) else zero

/-- The row equation's defect at `β`. -/
def rowDefect (T : Nat → E) (k : Nat) (β : E) (p : Pub E) (r : Nat) : E :=
  mul (sel k r) (sub (add (add (mul (ahead k 1 (linV T β) r) (linV T β r)) (mul p.modulus (linQ T β r))) p.const)
    (add (ahead k 2 (linV T β) r) (linH T β r)))

/-- **Rows, the point.** Where some row's equation fails at `β`, at most `k / |S|` of the points `ρ` hide it. -/
theorem rows_point (S : List E) (hS : S.Nodup) (T : Nat → E) (k : Nat) (β : E) (p : Pub E)
    (hbad : ∃ r, r < 2 ^ k ∧ rowDefect T k β p r ≠ zero) :
    ((tuples S k).filter fun ρ => decide (mle (rowDefect T k β p) ρ = zero)).length * S.length ≤ k * S.length ^ k :=
  mle_zero_count S hS _ _ hbad

/-- The weight of the second check: `eq(ρ, r)` on the rows that have two after them. -/
def selEq (k : Nat) (ρ : List E) (r : Nat) : E := mul (eqTab ρ r) (sel k r)

/-- The summand of the second check. -/
def rowTerms (T : Nat → E) (k : Nat) (β : E) (p : Pub E) (ρ : List E) : List (Term E) :=
  [(one, [.full (selEq k ρ), .full (ahead k 1 (linV T β)), .full (linV T β)]), (p.modulus, [.full (selEq k ρ), .full (linQ T β)]),
   (p.const, [.full (selEq k ρ)]), (neg one, [.full (selEq k ρ), .full (ahead k 2 (linV T β))]),
   (neg one, [.full (selEq k ρ), .full (linH T β)])]

theorem row_algebra (e s a v m q c w h : E) :
    add (mul one (mul (mul e s) (mul a (mul v one)))) (add (mul m (mul (mul e s) (mul q one))) (add (mul c (mul (mul e s) one))
      (add (mul (neg one) (mul (mul e s) (mul w one))) (add (mul (neg one) (mul (mul e s) (mul h one))) zero))))
    = mul e (mul s (sub (add (add (mul a v) (mul m q)) c) (add w h))) := by
  field_alg

theorem rowTerms_sum (T : Nat → E) (k : Nat) (β : E) (p : Pub E) (ρ : List E) :
    cubeSum (rowTerms T k β p ρ) ρ.length = mle (rowDefect T k β p) ρ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  exact row_algebra _ _ _ _ _ _ _ _ _

/-- **Rows, the sum-check.** As `cells_sumcheck`, for the second check: at most `3 k / |S|`. -/
theorem rows_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (β : E) (p : Pub E) (ρ : List E)
    (hρ : mle (rowDefect T ρ.length β p) ρ ≠ zero) (P : List E → UniPoly E) :
    ((tuples S ρ.length).filter fun rs => decide
        (scRun P (fun _ => 3) [] zero rs = some (evalMle (rowTerms T ρ.length β p ρ) rs))).length * S.length
      ≤ degSum (fun _ => 3) 0 ρ.length * S.length ^ ρ.length := by
  refine sumcheck_sound_terms S hS ρ.length (rowTerms T ρ.length β p ρ) ?_ (fun _ => 3) ?_ P zero ?_
  · exact full_valid_terms [(one, [selEq ρ.length ρ, ahead ρ.length 1 (linV T β), linV T β]), (p.modulus, [selEq ρ.length ρ, linQ T β]),
      (p.const, [selEq ρ.length ρ]), (neg one, [selEq ρ.length ρ, ahead ρ.length 2 (linV T β)]), (neg one, [selEq ρ.length ρ, linH T β])]
  · intro t ht i
    simp only [rowTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [termDeg, Factor.full]
  · rw [rowTerms_sum]; exact fun h => hρ h.symm

/-- Where every row's defect is zero and the ends agree, the committed digits satisfy the equations of `Dsig.LastProof.Arith` at `β`. -/
theorem at_of_rows (φ : Modulus GF2) {T : Nat → E} {k : Nat} (hk : 1 ≤ k) (hT : Cells T (11 + k)) (β : E)
    (first second c last : List Nat)
    (hrow : ∀ r, r < 2 ^ k → rowDefect T k β ⟨evN β (modN φ), evN β c⟩ r = zero)
    (h0 : linV T β 0 = evN β first) (h1 : linV T β 1 = evN β second) (hl : linV T β (2 ^ k - 1) = evN β last) :
    At φ (2 ^ k) first second c last (valueDigits T) (quotDigits T) (carries T) β := by
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hrows : ∀ r, r < 2 ^ k → width * (r + 1) ≤ 2 ^ (11 + k) := fun r hr => by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_left 2048 hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← linV_eq hT β 0 (hrows 0 (by omega))]; exact h0
  · rw [← linV_eq hT β 1 (hrows 1 (by omega))]; exact h1
  · intro i hi
    have h := hrow i (by omega)
    have hs : sel (E := E) k i = one := ite_eq_left hi
    have ha1 : ahead k 1 (linV T β) i = linV T β (i + 1) := ite_eq_left (by omega)
    have ha2 : ahead k 2 (linV T β) i = linV T β (i + 2) := ite_eq_left hi
    unfold rowDefect at h
    rw [hs, one_mul, ha1, ha2] at h
    have h := LawfulCommRing.eq_of_sub_eq_zero h
    rw [linV_eq hT β _ (hrows (i + 1) (by omega)), linV_eq hT β _ (hrows i (by omega)), linV_eq hT β _ (hrows (i + 2) hi),
      linQ_eq hT β _ (hrows i (by omega)), linH_eq hT β _ (hrows i (by omega))] at h
    rw [lhs, rhs, evN_nAdd, evN_nAdd, evN_nAdd, evN_nMul, evN_nMul, mul_comm (evN β (quotDigits T i))]
    exact h
  · rw [← linV_eq hT β _ (hrows (2 ^ k - 1) (by omega))]; exact hl

end Layout

#assert_std_axioms cells_point cells_sumcheck rows_point rows_sumcheck at_of_rows

end Dsig.LastProof
