-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Arith
import Dsig.Piop.TwistSharedAlg

/-!
# `Dsig.LastProof.Table` — the committed table of the last proof, and what its checks leave

One table `T` is committed, `4096` cells a row. A row holds one product of `GF(2^192)` (`Dsig.LastProof.Arith`):

    cells        0 .. 255    the bits of the value `V r`             (192 of them used)
               256 .. 511    the bits of the quotient `Q r`          (192 used)
      512 j .. 512 j + 511   bit `j - 1` of the carries `H r`, for `j` from 1 to 7 (384 used)

Two sum-checks are run on it.
* **Cells** (`cells_*`): `Σ_x eq(τ, x) T(x) (T(x) - used(x)) = 0`: a used cell holds a bit, the others hold zero.
* **Rows** (`rows_*`): `Σ_r eq(ρ, r) sel(r) (V(r+1) V(r) + φ Q(r) + c - V(r+2) - 2 H(r)) = 0`, all of them read at the point `β`,
  where each of `V(r)`, `Q(r)`, `2 H(r)` is a linear function of the row (`linV`, `linQ`, `linH`) whose weights are a tensor.

For each, `*_point` says how few points `τ` or `ρ` hide a fault, and `*_sumcheck` is the sum-check at such a point, against any prover,
its last claim read off the true multilinear extensions. Those last claims are linear in `T`; one opening answers them all.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

section Layout

/-- Cells of a row. -/
def width : Nat := 4096

/-- Whether cell `c` of a row is used. -/
def used (c : Nat) : Bool := if c < 512 then c % 256 < 192 else c % 512 < 384

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

def usedE (x : Nat) : E := if used (x % width) then one else zero

/-- What the first check sums, less its `eq`. -/
def cellDefect (T : Nat → E) (x : Nat) : E := mul (T x) (sub (T x) (usedE x))

/-- A table of bits, in the used cells. -/
def Cells (T : Nat → E) (n : Nat) : Prop := ∀ x, x < 2 ^ n → T x = zero ∨ (T x = one ∧ used (x % width) = true)

theorem cells_of_defect (T : Nat → E) (n : Nat) (h : ∀ x, x < 2 ^ n → cellDefect T x = zero) : Cells T n := by
  intro x hx
  rcases LawfulIntegralDomain.mul_eq_zero _ _ (h x hx) with h0 | h1
  · exact .inl h0
  · have := LawfulCommRing.eq_of_sub_eq_zero h1
    unfold usedE at this
    by_cases hu : used (x % width) = true
    · rw [ite_eq_left hu] at this; exact .inr ⟨this, hu⟩
    · rw [ite_eq_right hu] at this; exact .inl this

/-- **Cells, the point.** A table that is not of bits in used cells is hidden by at most `n / |S|` of the points `τ`. -/
theorem cells_point (S : List E) (hS : S.Nodup) (T : Nat → E) (n : Nat) (hbad : ¬ Cells T n) :
    ((tuples S n).filter fun τ => decide (mle (cellDefect T) τ = zero)).length * S.length ≤ n * S.length ^ n := by
  apply mle_zero_count S hS
  apply Classical.byContradiction
  intro hno
  exact hbad (cells_of_defect T n fun x hx => Classical.byContradiction fun h => hno ⟨x, hx, h⟩)

/-- The summand of the first check. -/
def cellTerms (T : Nat → E) (τ : List E) : List (Term E) :=
  [(one, [.full (eqTab τ), .full T, .full T]), (neg one, [.full (eqTab τ), .full T, .full usedE])]

theorem full_valid_terms (ts : List (E × List (Nat → E))) :
    TermsValid (ts.map fun t => (t.1, t.2.map Factor.full)) := by
  intro t ht f hf
  simp only [List.mem_map] at ht
  obtain ⟨t', _, rfl⟩ := ht
  simp only [List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact Factor.full_valid g

theorem cellTerms_sum (T : Nat → E) (τ : List E) :
    cubeSum (cellTerms T τ) τ.length = mle (cellDefect T) τ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  show add (mul one (mul (eqTab τ x) (mul (T x) (mul (T x) one))))
    (add (mul (neg one) (mul (eqTab τ x) (mul (T x) (mul (usedE x) one)))) zero) = mul (eqTab τ x) (mul (T x) (sub (T x) (usedE x)))
  rw [one_mul, mul_one, mul_one, add_zero, LawfulCommRing.neg_mul, one_mul, LawfulCommRing.mul_sub, LawfulCommRing.mul_sub,
    sub_eq_add_neg]

/-- **Cells, the sum-check.** At a point that does not hide the fault, the rounds and the last check, against the true extensions, pass
on at most `3 n / |S|` of the challenges, whatever the prover sends. -/
theorem cells_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (τ : List E) (hτ : mle (cellDefect T) τ ≠ zero)
    (P : List E → UniPoly E) :
    ((tuples S τ.length).filter fun rs => decide
        (scRun P (fun _ => 3) [] zero rs = some (evalMle (cellTerms T τ) rs))).length * S.length
      ≤ degSum (fun _ => 3) 0 τ.length * S.length ^ τ.length := by
  refine sumcheck_sound_terms S hS τ.length (cellTerms T τ) ?_ (fun _ => 3) ?_ P zero ?_
  · exact full_valid_terms [(one, [eqTab τ, T, T]), (neg one, [eqTab τ, T, usedE])]
  · intro t ht i
    simp only [cellTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]
  · rw [cellTerms_sum]; exact fun h => hτ h.symm

/-! ## The rows, read at `β` -/

/-- The bit a cell holds. -/
def bit (t : E) : Nat := if t = zero then 0 else 1

theorem bit_le (t : E) : bit t ≤ 1 := by unfold bit; split <;> omega

theorem natToRing_bit {t : E} (h : t = zero ∨ t = one) : natToRing (bit t) = t := by
  unfold bit
  rcases h with rfl | rfl
  · rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right (fun h => LawfulIntegralDomain.zero_ne_one h.symm)]; exact natToRing_one'

def valueBits (T : Nat → E) (r : Nat) : List Nat := (List.range 192).map fun i => bit (T (width * r + i))
def quotBits (T : Nat → E) (r : Nat) : List Nat := (List.range 192).map fun i => bit (T (width * r + (256 + i)))

/-- The carry at `X^i`: its seven bits. -/
def carry (T : Nat → E) (r i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => carry T r i j + 2 ^ j * bit (T (width * r + (512 * (j + 1) + i)))

def carries (T : Nat → E) (r : Nat) : List Nat := (List.range 384).map fun i => carry T r i 7

theorem carry_lt (T : Nat → E) (r i : Nat) : ∀ j, carry T r i j < 2 ^ j
  | 0 => by simp [carry]
  | j + 1 => by
    have h := carry_lt T r i j
    have hb := bit_le (T (width * r + (512 * (j + 1) + i)))
    have : 2 ^ j * bit (T (width * r + (512 * (j + 1) + i))) ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ hb
    rw [carry, Nat.pow_succ]
    omega

theorem valueBits_ok (T : Nat → E) (r : Nat) : Bits 192 (valueBits T r) := by
  refine ⟨fun x hx => ?_, by simp [valueBits]⟩
  simp only [valueBits, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact bit_le _

theorem quotBits_ok (T : Nat → E) (r : Nat) : Bits 192 (quotBits T r) := by
  refine ⟨fun x hx => ?_, by simp [quotBits]⟩
  simp only [quotBits, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact bit_le _

theorem carries_ok (T : Nat → E) (r : Nat) : (∀ x ∈ carries T r, x ≤ 127) ∧ (carries T r).length ≤ 2 * 192 := by
  refine ⟨fun x hx => ?_, by simp [carries]⟩
  simp only [carries, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have := carry_lt T r i 7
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

/-- The three linear functions of a row, over the cells the verifier's weights cover. -/
def linV (T : Nat → E) (β : E) (r : Nat) : E := sumTo (fun i => mul (ringPow β i) (T (width * r + i))) 256
def linQ (T : Nat → E) (β : E) (r : Nat) : E := sumTo (fun i => mul (ringPow β i) (T (width * r + (256 + i)))) 256
def linH (T : Nat → E) (β : E) (r : Nat) : E :=
  sumTo (fun j => mul (natToRing (2 ^ (j + 1))) (sumTo (fun i => mul (ringPow β i) (T (width * r + (512 * (j + 1) + i)))) 512)) 7

theorem sumTo_tail_zero (f : Nat → E) (a : Nat) : ∀ b, (∀ i, i < b → f (a + i) = zero) → sumTo f (a + b) = sumTo f a := by
  intro b h
  rw [sumTo_split, sumTo_eq_zero b h, add_zero]

theorem linV_eq {T : Nat → E} {n : Nat} (hT : Cells T n) (β : E) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) :
    linV T β r = evN β (valueBits T r) := by
  rw [valueBits, evN_range, linV]
  have hw : width * (r + 1) = width * r + 4096 := by rw [Nat.mul_succ]; rfl
  rw [show (256 : Nat) = 192 + 64 from rfl, sumTo_tail_zero _ 192 64]
  · apply sumTo_congr
    intro i hi
    rw [natToRing_bit ((hT (width * r + i) (by omega)).imp id And.left)]
  · intro i hi
    rcases hT (width * r + (192 + i)) (by omega) with h | ⟨_, h⟩
    · rw [h, mul_zero]
    · exfalso
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show 192 + i < width by show _ < 4096; omega)] at h
      simp only [used, show 192 + i < 512 by omega, ite_true, decide_eq_true_eq] at h
      omega

theorem linQ_eq {T : Nat → E} {n : Nat} (hT : Cells T n) (β : E) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) :
    linQ T β r = evN β (quotBits T r) := by
  rw [quotBits, evN_range, linQ]
  have hw : width * (r + 1) = width * r + 4096 := by rw [Nat.mul_succ]; rfl
  rw [show sumTo (fun i => mul (ringPow β i) (T (width * r + (256 + i)))) 256 =
    sumTo (fun i => mul (ringPow β i) (T (width * r + (256 + i)))) (192 + 64) from rfl, sumTo_tail_zero _ 192 64]
  · apply sumTo_congr
    intro i hi
    rw [natToRing_bit ((hT (width * r + (256 + i)) (by omega)).imp id And.left)]
  · intro i hi
    rcases hT (width * r + (256 + (192 + i))) (by omega) with h | ⟨_, h⟩
    · rw [h, mul_zero]
    · exfalso
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show 256 + (192 + i) < width by show _ < 4096; omega)] at h
      simp only [used, show 256 + (192 + i) < 512 by omega, ite_true, decide_eq_true_eq] at h
      omega

theorem carry_sum {T : Nat → E} {n : Nat} (hT : Cells T n) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) (i : Nat) (hi : i < 512) :
    ∀ j, j ≤ 7 → (natToRing (2 * carry T r i j) : E) =
      sumTo (fun k => mul (natToRing (2 ^ (k + 1))) (T (width * r + (512 * (k + 1) + i)))) j
  | 0, _ => rfl
  | j + 1, hj => by
    have hw : width * (r + 1) = width * r + 4096 := by rw [Nat.mul_succ]; rfl
    show _ = add (sumTo _ j) (mul (natToRing (2 ^ (j + 1))) (T (width * r + (512 * (j + 1) + i))))
    rw [← carry_sum hT r hr i hi j (by omega), carry, Nat.mul_add, natToRing_add, ← Nat.mul_assoc, ← Nat.pow_succ',
      natToRing_mul (2 ^ (j + 1)), natToRing_bit ((hT (width * r + (512 * (j + 1) + i)) (by omega)).imp id And.left)]

theorem linH_eq {T : Nat → E} {n : Nat} (hT : Cells T n) (β : E) (r : Nat) (hr : width * (r + 1) ≤ 2 ^ n) :
    linH T β r = evN β (nScale 2 (carries T r)) := by
  have hw : width * (r + 1) = width * r + 4096 := by rw [Nat.mul_succ]; rfl
  rw [carries, nScale, List.map_map, evN_range, linH]
  have h1 : ∀ j, j < 7 → mul (natToRing (2 ^ (j + 1))) (sumTo (fun i => mul (ringPow β i) (T (width * r + (512 * (j + 1) + i)))) 512) =
      sumTo (fun i => mul (ringPow β i) (mul (natToRing (2 ^ (j + 1))) (T (width * r + (512 * (j + 1) + i))))) 384 := by
    intro j hj
    rw [show sumTo (fun i => mul (ringPow β i) (T (width * r + (512 * (j + 1) + i)))) 512 =
      sumTo (fun i => mul (ringPow β i) (T (width * r + (512 * (j + 1) + i)))) (384 + 128) from rfl, sumTo_tail_zero _ 384 128]
    · rw [← sumTo_scale]
      apply sumTo_congr
      intro i _
      rw [← mul_assoc, mul_comm (natToRing _) (ringPow β i), mul_assoc]
    · intro i hi
      rcases hT (width * r + (512 * (j + 1) + (384 + i))) (by omega) with h | ⟨_, h⟩
      · rw [h, mul_zero]
      · exfalso
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show 512 * (j + 1) + (384 + i) < width by show _ < 4096; omega)] at h
        simp only [used, show ¬ 512 * (j + 1) + (384 + i) < 512 by omega, ite_false, decide_eq_true_eq] at h
        omega
  rw [sumTo_congr 7 h1, sumTo_swap]
  apply sumTo_congr
  intro i hi
  rw [sumTo_scale]
  congr 1
  exact (carry_sum hT r hr i (by omega) 7 (Nat.le_refl _)).symm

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
  have hm : ∀ x y : E, mul x (mul (mul e s) y) = mul e (mul s (mul x y)) := by
    intro x y
    rw [← mul_assoc, mul_comm x, mul_assoc, mul_assoc]
  simp only [mul_one, one_mul, add_zero, LawfulCommRing.neg_mul]
  rw [hm, mul_comm c, sub_eq_add_neg, LawfulCommRing.neg_add]
  simp only [mul_assoc, left_distrib, LawfulCommRing.mul_neg, add_assoc]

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

/-- Where every row's defect is zero and the ends agree, the committed bits satisfy the equations of `Dsig.LastProof.Arith` at `β`. -/
theorem at_of_rows (φ : Modulus GF2) {T : Nat → E} {k : Nat} (hk : 1 ≤ k) (hT : Cells T (12 + k)) (β : E)
    (first second c last : List Nat)
    (hrow : ∀ r, r < 2 ^ k → rowDefect T k β ⟨evN β (modN φ), evN β c⟩ r = zero)
    (h0 : linV T β 0 = evN β first) (h1 : linV T β 1 = evN β second) (hl : linV T β (2 ^ k - 1) = evN β last) :
    At φ (2 ^ k) first second c last (valueBits T) (quotBits T) (carries T) β := by
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hrows : ∀ r, r < 2 ^ k → width * (r + 1) ≤ 2 ^ (12 + k) := fun r hr => by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_left 4096 hr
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
    rw [lhs, rhs, evN_nAdd, evN_nAdd, evN_nAdd, evN_nMul, evN_nMul, mul_comm (evN β (quotBits T i))]
    exact h
  · rw [← linV_eq hT β _ (hrows (2 ^ k - 1) (by omega))]; exact hl

end Layout

#assert_std_axioms cells_point cells_sumcheck rows_point rows_sumcheck at_of_rows

end Dsig.LastProof
