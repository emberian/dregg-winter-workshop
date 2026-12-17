import Dsig.Bls12381.Field

/-!
# `Dsig.Bls12381.Frobenius` — `x ^ (p¹²) = x` on `Fp12`, and `x ^ (p⁶) = conj x`

The multiplicative facts the residue check rests on, proved from the primality of `p` alone:

* `add_pow` (the binomial theorem in any `Lean.Grind.CommRing`) and `prime_dvd_choose` give
  `add_pow_char`: in a ring where `p = 0`, `(a + b) ^ p = a ^ p + b ^ p`, hence `x ↦ x ^ (p^n)`
  is additive (`add_pow_char_pow`) and, by commutativity, multiplicative.
* `Fp.pow_p`: Fermat, `a ^ p = a` on `Fin p` (induction over the numerals).
* `Quad.pow_fix`, `Cubic.pow_fix`: an additive power fixing the base ring and the generator fixes
  the extension (every element is `ι c0 + ι c1 u`, resp. `ι c0 + ι c1 v + ι c2 v²`).
* The generators: `u ^ p = -u`; `v ^ (p^n) = ι (gam n) v` and `w ^ (p^n) = ι (ι (del n)) w`, where
  `gam`, `del` iterate `Γ ↦ conj Γ * ξ ^ ((p - 1) / 3)` and `Δ ↦ conj Δ * ξ ^ ((p - 1) / 6)` from
  `1`; their values at `6` and `12` are computed by the kernel (`gam 6 = gam 12 = 1`,
  `del 6 = -1`, `del 12 = 1`).
* Hence `Fp2.pow_p2`, `Fp6.pow_p6`, `Fp12.pow_p6 : x ^ (p⁶) = conj x` and `Fp12.pow_p12`.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## Binomial coefficients and the binomial theorem -/

/-- `n choose k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (by omega)]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_zero_right, choose_one_right n]; omega

/-- `(n + 1) * C(n, k) = C(n + 1, k + 1) * (k + 1)`. -/
theorem succ_mul_choose_eq : ∀ n k : Nat, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by rw [choose_zero_right, choose_one_right]
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq n k
    have h2 := succ_mul_choose_eq n (k + 1)
    have hX := choose_succ_succ n k
    rw [choose_succ_succ (n + 1) (k + 1)]
    generalize choose n k = A at h1 hX
    generalize choose n (k + 1) = B at h1 h2 hX
    generalize choose (n + 1) (k + 1) = X at h1 hX ⊢
    generalize choose (n + 1) (k + 1 + 1) = Y at h2 ⊢
    subst hX
    simp only [Nat.add_mul, Nat.mul_add] at h1 h2 ⊢
    omega

theorem prime_dvd_choose {q k : Nat} (hq : IsPrime q) (hk0 : 0 < k) (hkq : k < q) :
    q ∣ choose q k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := hq.1; omega⟩
  have h := succ_mul_choose_eq m j
  rw [← hm] at h
  have hdvd : q ∣ (j + 1) * choose q (j + 1) := ⟨choose m j, by rw [Nat.mul_comm, ← h]⟩
  refine hq.dvd_mul hdvd ?_
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

section Binomial

variable {α : Type} [CommRing α]

/-- `Σ_{i < n} f i`. -/
def sumTo (f : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_shift (f : Nat → α) : ∀ n : Nat, sumTo f (n + 1) = f 0 + sumTo (fun i => f (i + 1)) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by
    rw [sumTo, sumTo_shift f n, sumTo]; grind

theorem sumTo_add (f g : Nat → α) : ∀ n : Nat, sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by rw [sumTo, sumTo_add f g n, sumTo, sumTo]; grind

theorem mul_sumTo (c : α) (f : Nat → α) : ∀ n : Nat, c * sumTo f n = sumTo (fun i => c * f i) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by rw [sumTo, sumTo, ← mul_sumTo c f n]; grind

theorem sumTo_congr {f g : Nat → α} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, sumTo_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_zero : ∀ n : Nat, sumTo (fun _ => (0 : α)) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumTo, sumTo_zero n]; grind

/-- The binomial terms `C(n, k) a^k b^(n-k)`. -/
def binTerm (a b : α) (n k : Nat) : α := (choose n k : α) * (a ^ k * b ^ (n - k))

/-- The binomial theorem. -/
theorem add_pow (a b : α) : ∀ n : Nat, (a + b) ^ n = sumTo (binTerm a b n) (n + 1)
  | 0 => by
    simp only [sumTo, binTerm, choose_zero_right, Semiring.pow_zero, Nat.sub_zero,
      Semiring.natCast_one]
    grind
  | n + 1 => by
    rw [Semiring.pow_succ, add_pow a b n]
    -- S_{n+1} = b^{n+1} + Σ_{k ≤ n} (C(n,k) + C(n,k+1)) a^{k+1} b^{n-k}
    rw [sumTo_shift (binTerm a b (n + 1)) (n + 1)]
    have hterm : ∀ i, i < n + 1 → binTerm a b (n + 1) (i + 1) =
        a * binTerm a b n i + binTerm a b n (i + 1) * b := by
      intro i hi
      simp only [binTerm, choose_succ_succ, Semiring.natCast_add]
      have e1 : n + 1 - (i + 1) = n - i := by omega
      rw [e1]
      by_cases hin : i < n
      · have e2 : n - i = (n - (i + 1)) + 1 := by omega
        rw [e2, Semiring.pow_succ, Semiring.pow_succ]; grind
      · have hi' : i = n := by omega
        subst hi'
        rw [choose_eq_zero_of_lt (by omega : i < i + 1), Semiring.pow_succ]
        simp only [Nat.sub_self, Semiring.natCast_zero]
        grind
    rw [sumTo_congr hterm, sumTo_add, ← mul_sumTo]
    -- Σ_{k ≤ n} C(n,k+1) a^{k+1} b^{n-k} = b * S_n - b^{n+1}
    have hshift := sumTo_shift (fun k => binTerm a b n k * b) (n + 1)
    have hlast : binTerm a b n (n + 1) * b = 0 := by
      simp only [binTerm, choose_eq_zero_of_lt (by omega : n < n + 1), Semiring.natCast_zero]; grind
    have hfirst : binTerm a b (n + 1) 0 = binTerm a b n 0 * b := by
      simp only [binTerm, choose_zero_right, Nat.sub_zero, Semiring.pow_zero, Semiring.pow_succ]
      grind
    have hsplit : sumTo (fun k => binTerm a b n k * b) (n + 1 + 1) =
        sumTo (fun k => binTerm a b n k * b) (n + 1) + binTerm a b n (n + 1) * b := rfl
    rw [hlast] at hsplit
    have hb : sumTo (fun k => binTerm a b n k * b) (n + 1) = b * sumTo (binTerm a b n) (n + 1) := by
      rw [mul_sumTo]; exact sumTo_congr (fun i _ => by grind)
    rw [hfirst]
    grind

/-- Freshman's dream: in a ring of prime characteristic `q`, `(a + b)^q = a^q + b^q`. -/
theorem add_pow_char {q : Nat} (hq : IsPrime q) (h0 : ((q : Nat) : α) = 0) (a b : α) :
    (a + b) ^ q = a ^ q + b ^ q := by
  obtain ⟨m, hm⟩ : ∃ m, q = m + 2 := ⟨q - 2, by have := hq.1; omega⟩
  rw [add_pow, hm, sumTo, sumTo_shift]
  have hmid : sumTo (fun i => binTerm a b (m + 2) (i + 1)) (m + 1) = 0 := by
    rw [← sumTo_zero (α := α) (m + 1)]
    refine sumTo_congr (fun i hi => ?_)
    obtain ⟨c, hc⟩ := prime_dvd_choose hq (k := i + 1) (by omega) (by omega)
    simp only [binTerm]
    rw [← hm, hc, Semiring.natCast_mul, h0]; grind
  rw [hmid]
  simp only [binTerm, choose_zero_right, choose_self, Semiring.natCast_one, Nat.sub_zero,
    Nat.sub_self, Semiring.pow_zero]
  grind

theorem add_pow_char_pow {q : Nat} (hq : IsPrime q) (h0 : ((q : Nat) : α) = 0) :
    ∀ (n : Nat) (a b : α), (a + b) ^ (q ^ n) = a ^ (q ^ n) + b ^ (q ^ n)
  | 0, a, b => by simp only [Nat.pow_zero, Semiring.pow_one]
  | n + 1, a, b => by
    rw [Nat.pow_succ, pow_mul', add_pow_char_pow hq h0 n, add_pow_char hq h0, ← pow_mul',
      ← pow_mul']

end Binomial

/-! ## Fermat on `Fp` -/

theorem Fp.natCast_p : ((p : Nat) : Fp) = 0 :=
  (IsCharP.natCast_eq_zero_iff (α := Fp) p p).2 (Nat.mod_self p)

theorem Fp.natCast_val (a : Fp) : ((a.val : Nat) : Fp) = a := Fin.ofNat_val_eq_self a

theorem zero_pow_succ' {α : Type} [CommRing α] (n : Nat) : (0 : α) ^ (n + 1) = 0 := by
  rw [Semiring.pow_succ]; grind

theorem Fp.pow_p (a : Fp) : a ^ p = a := by
  have hnat : ∀ n : Nat, ((n : Nat) : Fp) ^ p = (n : Fp) := by
    intro n
    induction n with
    | zero =>
      rw [Semiring.natCast_zero]
      exact (congrArg (fun e => (0 : Fp) ^ e) (show p = (p - 1) + 1 by decide)).trans
        (zero_pow_succ' _)
    | succ n ih =>
      rw [Semiring.natCast_succ, add_pow_char p_prime Fp.natCast_p, ih, one_pow']
  rw [← Fp.natCast_val a]; exact hnat a.val

theorem Fp.pow_p_pow (a : Fp) : ∀ n : Nat, a ^ (p ^ n) = a
  | 0 => by simp only [Nat.pow_zero, Semiring.pow_one]
  | n + 1 => by rw [Nat.pow_succ, pow_mul', Fp.pow_p_pow a n, Fp.pow_p]

/-! ## Lifting a Frobenius power through an extension -/

theorem Quad.natCast_eq {K : Type} [CommRing K] {β : K} (n : Nat) :
    ((n : Nat) : Quad K β) = Quad.ι (n : K) := rfl

theorem Cubic.natCast_eq {K : Type} [CommRing K] {ξ : K} (n : Nat) :
    ((n : Nat) : Cubic K ξ) = Cubic.ι (n : K) := rfl

/-- A power that is additive, fixes the base ring and fixes `u`, fixes every element. -/
theorem Quad.pow_fix {K : Type} [CommRing K] {β : K} (N : Nat)
    (hadd : ∀ x y : Quad K β, (x + y) ^ N = x ^ N + y ^ N) (hK : ∀ a : K, a ^ N = a)
    (hgen : (Quad.gen : Quad K β) ^ N = Quad.gen) (x : Quad K β) : x ^ N = x := by
  rw [Quad.eq_decomp x, hadd, CommSemiring.mul_pow, ← Quad.ι_pow, ← Quad.ι_pow, hK, hK, hgen]

/-- A power that is additive, fixes the base ring and fixes `v`, fixes every element. -/
theorem Cubic.pow_fix {K : Type} [CommRing K] {ξ : K} (N : Nat)
    (hadd : ∀ x y : Cubic K ξ, (x + y) ^ N = x ^ N + y ^ N) (hK : ∀ a : K, a ^ N = a)
    (hgen : (Cubic.gen : Cubic K ξ) ^ N = Cubic.gen) (x : Cubic K ξ) : x ^ N = x := by
  rw [Cubic.eq_decomp x, hadd, hadd, CommSemiring.mul_pow, CommSemiring.mul_pow,
    CommSemiring.mul_pow, ← Cubic.ι_pow, ← Cubic.ι_pow, ← Cubic.ι_pow, hK, hK, hK, hgen]

/-! ## `Fp2` -/

theorem Fp2.natCast_p : ((p : Nat) : Fp2) = 0 := by
  rw [Quad.natCast_eq, Fp.natCast_p]; rfl

theorem Fp6.natCast_p : ((p : Nat) : Fp6) = 0 := by
  rw [Cubic.natCast_eq, Fp2.natCast_p]; rfl

theorem Fp12.natCast_p : ((p : Nat) : Fp12) = 0 := by
  rw [Quad.natCast_eq, Fp6.natCast_p]; rfl

/-- `(p - 1) / 2` is odd (`p ≡ 3 mod 4`). -/
theorem p_half : p = 2 * (2 * ((p - 3) / 4) + 1) + 1 := by decide

/-- `u ^ p = -u`. -/
theorem Fp2.gen_pow_p : (Quad.gen : Fp2) ^ p = -Quad.gen := by
  have hsq : (Quad.gen : Fp2) ^ 2 = -1 := by
    rw [Semiring.pow_two, Quad.gen_sq]; rfl
  rw [congrArg (fun e => (Quad.gen : Fp2) ^ e) p_half]
  rw [Semiring.pow_succ, pow_mul', hsq, neg_one_pow_odd]; grind

/-- Frobenius on `Fp2` is conjugation. -/
theorem Fp2.pow_p (x : Fp2) : x ^ p = Quad.conj x := by
  conv => lhs; rw [Quad.eq_decomp x]
  rw [add_pow_char p_prime Fp2.natCast_p, CommSemiring.mul_pow, ← Quad.ι_pow,
    ← Quad.ι_pow, Fp.pow_p, Fp.pow_p, Fp2.gen_pow_p, Quad.conj_eq]
  grind

theorem Fp2.conj_conj (x : Fp2) : Quad.conj (Quad.conj x) = x :=
  Quad.ext rfl (show - -x.c1 = x.c1 by grind)

theorem Fp2.pow_p2 (x : Fp2) : x ^ (p ^ 2) = x := by
  rw [Nat.pow_two, pow_mul', Fp2.pow_p, Fp2.pow_p, Fp2.conj_conj]

theorem Fp2.pow_p2n (x : Fp2) : ∀ n : Nat, x ^ (p ^ (2 * n)) = x
  | 0 => by simp only [Nat.mul_zero, Nat.pow_zero, Semiring.pow_one]
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.pow_add, pow_mul', Fp2.pow_p2n x n, Fp2.pow_p2]

/-! ## `Fp6` -/

/-- `ξ ^ ((p - 1) / 3)`, the factor `v ^ p = γ v`. -/
def gam1 : Fp2 := powBin ξ ((p - 1) / 3)

/-- `v ^ (p^n) = ι (gam n) * v`. -/
def gam : Nat → Fp2
  | 0 => 1
  | n + 1 => Quad.conj (gam n) * gam1

theorem p_third : p = 3 * ((p - 1) / 3) + 1 := by decide

theorem Fp6.gen_pow_p : (Cubic.gen : Fp6) ^ p = Cubic.ι gam1 * Cubic.gen := by
  have hcube : (Cubic.gen : Fp6) ^ 3 = Cubic.ι ξ := by
    rw [Semiring.pow_succ, Semiring.pow_two, Cubic.gen_cube]
  rw [congrArg (fun e => (Cubic.gen : Fp6) ^ e) p_third]
  rw [Semiring.pow_succ, pow_mul', hcube, ← Cubic.ι_pow, gam1, powBin_eq]

theorem Fp6.gen_pow_pn : ∀ n : Nat, (Cubic.gen : Fp6) ^ (p ^ n) = Cubic.ι (gam n) * Cubic.gen
  | 0 => by simp only [Nat.pow_zero, Semiring.pow_one, gam]; rw [Cubic.ι_one]; grind
  | n + 1 => by
    rw [Nat.pow_succ, pow_mul', Fp6.gen_pow_pn n, CommSemiring.mul_pow, ← Cubic.ι_pow, Fp2.pow_p,
      Fp6.gen_pow_p, gam, Cubic.ι_mul]
    grind

set_option maxRecDepth 100000 in
theorem gam_six : gam 6 = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem gam_twelve : gam 12 = 1 := by decide +kernel

theorem Fp6.pow_p6 (x : Fp6) : x ^ (p ^ 6) = x := by
  refine Cubic.pow_fix (p ^ 6) (add_pow_char_pow p_prime Fp6.natCast_p 6) (fun a => ?_) ?_ x
  · exact Fp2.pow_p2n a 3
  · rw [Fp6.gen_pow_pn, gam_six, Cubic.ι_one]; grind

theorem Fp6.pow_p12 (x : Fp6) : x ^ (p ^ 12) = x := by
  rw [show p ^ 12 = (p ^ 6) ^ 2 by rw [← Nat.pow_mul], Nat.pow_two, pow_mul', Fp6.pow_p6,
    Fp6.pow_p6]

/-! ## `Fp12` -/

/-- `ξ ^ ((p - 1) / 6)`, the factor `w ^ p = δ w`. -/
def del1 : Fp2 := powBin ξ ((p - 1) / 6)

/-- `w ^ (p^n) = ι (ι (del n)) * w`. -/
def del : Nat → Fp2
  | 0 => 1
  | n + 1 => Quad.conj (del n) * del1

theorem p_sixth : p = 2 * (3 * ((p - 1) / 6)) + 1 := by decide

theorem Fp12.gen_pow_p : (Quad.gen : Fp12) ^ p = Quad.ι (Cubic.ι del1) * Quad.gen := by
  have hsq : (Quad.gen : Fp12) ^ 2 = Quad.ι vv := by rw [Semiring.pow_two, Quad.gen_sq]
  have hv3 : vv ^ 3 = Cubic.ι ξ := by
    rw [Semiring.pow_succ, Semiring.pow_two]; exact Cubic.gen_cube
  rw [congrArg (fun e => (Quad.gen : Fp12) ^ e) p_sixth]
  rw [Semiring.pow_succ, pow_mul', hsq, ← Quad.ι_pow, pow_mul', hv3,
    ← Cubic.ι_pow, del1, powBin_eq]

theorem Fp12.gen_pow_pn :
    ∀ n : Nat, (Quad.gen : Fp12) ^ (p ^ n) = Quad.ι (Cubic.ι (del n)) * Quad.gen
  | 0 => by simp only [Nat.pow_zero, Semiring.pow_one, del]; rw [Cubic.ι_one, Quad.ι_one]; grind
  | n + 1 => by
    rw [Nat.pow_succ, pow_mul', Fp12.gen_pow_pn n, CommSemiring.mul_pow, ← Quad.ι_pow,
      ← Cubic.ι_pow, Fp2.pow_p, Fp12.gen_pow_p, del, Cubic.ι_mul, Quad.ι_mul]
    grind

set_option maxRecDepth 100000 in
theorem del_six : del 6 = -1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem del_twelve : del 12 = 1 := by decide +kernel

/-- `x ↦ x ^ (p⁶)` on `Fp12` is conjugation. -/
theorem Fp12.pow_p6 (x : Fp12) : x ^ (p ^ 6) = Quad.conj x := by
  conv => lhs; rw [Quad.eq_decomp x]
  rw [add_pow_char_pow p_prime Fp12.natCast_p 6, CommSemiring.mul_pow,
    ← Quad.ι_pow, ← Quad.ι_pow, Fp6.pow_p6, Fp6.pow_p6, Fp12.gen_pow_pn, del_six, Cubic.ι_neg,
    Cubic.ι_one, Quad.ι_neg, Quad.ι_one, Quad.conj_eq]
  grind

/-- `x ^ (p¹²) = x` on `Fp12`. -/
theorem Fp12.pow_p12 (x : Fp12) : x ^ (p ^ 12) = x := by
  refine Quad.pow_fix (p ^ 12) (add_pow_char_pow p_prime Fp12.natCast_p 12) Fp6.pow_p12 ?_ x
  rw [Fp12.gen_pow_pn, del_twelve, Cubic.ι_one, Quad.ι_one]; grind

end Dsig.Bls12381
