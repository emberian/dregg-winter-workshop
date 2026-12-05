import Lean

/-!
# Elementary algebra shared by the other modules

Everything here sits on the commutative-ring classes that ship with the Lean toolchain
(`Lean.Grind.CommRing`); there is no Mathlib or Batteries dependency.

* `fsum`: finite sums over `Fin n` with the usual reindexing, distributivity and interchange lemmas.
* `Fld`: a field, as a commutative ring with explicit inverses of nonzero elements.
* Prime fields `Fin p`, with primality given as the absence of divisors in `[2, p)`, and the
  Mersenne prime `2^31 - 1` (`M31`) instantiated by a kernel-checked trial-division certificate.
-/

namespace DragonsBreath

open Lean.Grind

universe u

/-! ## Finite sums over `Fin n` -/

/-- `fsum n f = f 0 + f 1 + ... + f (n-1)`. -/
def fsum {R : Type u} [CommRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + fsum n (fun i => f i.succ)

section Fsum

variable {R : Type u} [CommRing R]

@[simp] theorem fsum_zero (f : Fin 0 → R) : fsum 0 f = 0 := rfl

@[simp] theorem fsum_succ {n : Nat} (f : Fin (n + 1) → R) :
    fsum (n + 1) f = f 0 + fsum n (fun i => f i.succ) := rfl

theorem fsum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  have : f = g := funext h
  rw [this]

theorem fsum_const_zero (n : Nat) : fsum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, ih]; grind

theorem fsum_add (n : Nat) (f g : Fin n → R) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [fsum_succ, fsum_succ, fsum_succ, ih (fun i => f i.succ) (fun i => g i.succ)]; grind

theorem fsum_sub (n : Nat) (f g : Fin n → R) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [fsum_succ, fsum_succ, fsum_succ, ih (fun i => f i.succ) (fun i => g i.succ)]; grind

theorem fsum_neg (n : Nat) (f : Fin n → R) : fsum n (fun i => -f i) = -fsum n f := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [fsum_succ, fsum_succ, ih (fun i => f i.succ)]; grind

theorem mul_fsum (n : Nat) (c : R) (f : Fin n → R) :
    c * fsum n f = fsum n (fun i => c * f i) := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [fsum_succ, fsum_succ, ← ih (fun i => f i.succ)]; grind

theorem fsum_mul (n : Nat) (f : Fin n → R) (c : R) :
    fsum n f * c = fsum n (fun i => f i * c) := by
  rw [CommSemiring.mul_comm, mul_fsum]
  exact fsum_congr (fun i => CommSemiring.mul_comm _ _)

/-- Interchange of two finite sums. -/
theorem fsum_comm (n m : Nat) (f : Fin n → Fin m → R) :
    fsum n (fun i => fsum m (fun j => f i j)) = fsum m (fun j => fsum n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp
    exact (fsum_const_zero m).symm
  | succ n ih =>
    rw [fsum_succ, ih (fun i j => f i.succ j), ← fsum_add]
    rfl

/-- A sum with a single possibly nonzero term. -/
theorem fsum_single {n : Nat} (f : Fin n → R) (i : Fin n) (h : ∀ j, j ≠ i → f j = 0) :
    fsum n f = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [fsum_succ]
    cases i using Fin.cases with
    | zero =>
      have : fsum n (fun j => f j.succ) = 0 := by
        rw [← fsum_const_zero n]
        exact fsum_congr (fun j => h _ (Fin.succ_ne_zero j))
      rw [this]; grind
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm]
      have := ih (fun j => f j.succ) i (fun j hj => h _ (fun e => hj (Fin.succ_inj.mp e)))
      rw [this]; grind

/-- Sum against the indicator of a point. -/
theorem fsum_ite_mul {n : Nat} (i : Fin n) (f : Fin n → R) :
    fsum n (fun j => (if j = i then (1 : R) else 0) * f j) = f i := by
  rw [fsum_single _ i (fun j hj => by simp [hj, Semiring.zero_mul])]
  simp [Semiring.one_mul]

theorem fsum_ite_mul' {n : Nat} (i : Fin n) (f : Fin n → R) :
    fsum n (fun j => f j * (if j = i then (1 : R) else 0)) = f i := by
  rw [← fsum_ite_mul i f]
  exact fsum_congr (fun j => CommSemiring.mul_comm _ _)

theorem fsum_ite_eq {n : Nat} (i : Fin n) (c : R) :
    fsum n (fun j => if j = i then c else 0) = c := by
  rw [fsum_single _ i (fun j hj => by simp [hj])]
  simp

/-- The image of a natural number in a ring. -/
def ncast {R : Type u} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => ncast n + 1

@[simp] theorem ncast_zero : (ncast 0 : R) = 0 := rfl
@[simp] theorem ncast_succ (n : Nat) : (ncast (n + 1) : R) = ncast n + 1 := rfl

theorem ncast_add (m n : Nat) : (ncast (m + n) : R) = ncast m + ncast n := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [← Nat.add_assoc, ncast_succ, ncast_succ, ih]; grind

theorem ncast_mul (m n : Nat) : (ncast (m * n) : R) = ncast m * ncast n := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [Nat.mul_succ, ncast_add, ih, ncast_succ]; grind

theorem ncast_int (n : Nat) : (ncast n : Int) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ncast_succ, ih]; omega

end Fsum

/-! ## Fields -/

/-- A field: a commutative ring in which every nonzero element has an inverse and `0 ≠ 1`. -/
class Fld (K : Type u) extends CommRing K where
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : K) ≠ 1

namespace Fld

variable {K : Type u} [Fld K]

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := mul_inv_cancel a ha
    calc b = (inv a * a) * b := by rw [CommSemiring.mul_comm (inv a) a, h1, Semiring.one_mul]
      _ = inv a * (a * b) := Semiring.mul_assoc _ _ _
      _ = 0 := by rw [h, Semiring.mul_zero]

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (mul_eq_zero h).elim ha hb

theorem sub_ne_zero {a b : K} (h : a ≠ b) : a - b ≠ 0 := by
  intro h0
  apply h
  grind

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by grind

theorem one_ne_zero : (1 : K) ≠ 0 := fun h => zero_ne_one h.symm

end Fld

/-! ## Prime fields -/

/-- `p` has no divisor in `[2, p)`. -/
def IsPrimeNat (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

/-- Bezout coefficients over the integers. -/
theorem bezout (a b : Nat) : ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n hm ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - ((n / m : Nat) : Int) * x, x, ?_⟩
    rw [Nat.gcd_rec m n, ← h]
    have hn : (n : Int) = (m : Int) * ((n / m : Nat) : Int) + ((n % m : Nat) : Int) := by
      have := Nat.div_add_mod n m
      omega
    generalize ((n / m : Nat) : Int) = Q at hn ⊢
    generalize ((n % m : Nat) : Int) = Rm at hn h ⊢
    rw [hn]
    grind

theorem exists_inv_fin {p : Nat} (hp : IsPrimeNat p) (a : Nat) (ha0 : 0 < a) (hap : a < p) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  have hg : Nat.gcd a p = 1 := by
    have h1 : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_left p ha0
    have h2 : Nat.gcd a p ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a p)
    by_cases h3 : 2 ≤ Nat.gcd a p
    · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a p)) (hp.2 _ h3 (by omega))
    · omega
  obtain ⟨x, y, hxy⟩ := bezout a p
  rw [hg] at hxy
  have hp0 : 0 < p := by have := hp.1; omega
  refine ⟨(x % (p : Int)).toNat, ?_, ?_⟩
  · have h1 : 0 ≤ x % (p : Int) := Int.emod_nonneg _ (by omega)
    have h2 : x % (p : Int) < p := Int.emod_lt_of_pos _ (by omega)
    omega
  · have h1 : 0 ≤ x % (p : Int) := Int.emod_nonneg _ (by omega)
    have hc : (((x % (p : Int)).toNat : Nat) : Int) = x % (p : Int) := Int.toNat_of_nonneg h1
    have key : (((a * (x % (p : Int)).toNat) % p : Nat) : Int) = 1 := by
      rw [Int.natCast_emod, Int.natCast_mul, hc]
      have e : (a : Int) * x = 1 - (p : Int) * y := by grind
      have h3 : (a : Int) * (x % (p : Int)) = 1 - (p : Int) * (y + (a : Int) * (x / (p : Int))) := by
        rw [Int.emod_def]; grind
      rw [h3, Int.sub_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
    omega

/-- The field `Z/p` for a prime `p`. -/
@[instance_reducible] noncomputable def primeFld (p : Nat) (hp : IsPrimeNat p) : Fld (Fin p) :=
  haveI : NeZero p := ⟨by have := hp.1; omega⟩
  { (inferInstance : CommRing (Fin p)) with
    inv := fun a =>
      if h : a = 0 then 0
      else if hb : ∃ b : Nat, b < p ∧ (a.val * b) % p = 1 then ⟨Classical.choose hb, (Classical.choose_spec hb).1⟩
      else 0
    mul_inv_cancel := by
      intro a ha
      have ha0 : 0 < a.val := by
        rcases Nat.eq_zero_or_pos a.val with h | h
        · exact absurd (Fin.ext (by simpa using h)) ha
        · exact h
      have hb := exists_inv_fin hp a.val ha0 a.isLt
      simp only [ha, dite_false, hb, dite_true]
      apply Fin.ext
      have := (Classical.choose_spec hb).2
      have hp1 : 1 < p := by have := hp.1; omega
      show (a.val * Classical.choose hb) % p = 1 % p
      rw [this, Nat.mod_eq_of_lt hp1]
    zero_ne_one := by
      intro h
      have hp1 : 1 < p := by have := hp.1; omega
      have := congrArg Fin.val h
      change 0 % p = 1 % p at this
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp1] at this
      omega }

/-! ## Trial-division certificate -/

/-- `noSmallDivisor p k` checks that `p` has no divisor among `2, ..., k + 1`. -/
def noSmallDivisor (p : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (p % (k + 2) != 0) && noSmallDivisor p k

theorem noSmallDivisor_spec (p : Nat) : ∀ k, noSmallDivisor p k = true →
    ∀ d, 2 ≤ d → d ≤ k + 1 → p % d ≠ 0
  | 0, _, d, h1, h2 => by omega
  | k + 1, h, d, h1, h2 => by
    simp only [noSmallDivisor, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases hd : d = k + 2
    · subst hd; exact h.1
    · exact noSmallDivisor_spec p k h.2 d h1 (by omega)

/-- Trial division up to `k + 1` proves primality when `(k + 2)^2 > p`. -/
theorem isPrimeNat_of_check (p k : Nat) (hp : 2 ≤ p) (hk : p < (k + 2) * (k + 2))
    (h : noSmallDivisor p k = true) : IsPrimeNat p := by
  refine ⟨hp, fun d hd2 hdp hmod => ?_⟩
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨e, he⟩ := hdvd
  have he2 : 2 ≤ e := by
    rcases e with _ | _ | e
    · omega
    · omega
    · omega
  by_cases hd : d ≤ k + 1
  · exact noSmallDivisor_spec p k h d hd2 hd hmod
  · by_cases hee : e ≤ k + 1
    · have hmod' : p % e = 0 := by rw [he, Nat.mul_comm]; exact Nat.mul_mod_right _ _
      exact noSmallDivisor_spec p k h e he2 hee hmod'
    · have h1 : (k + 2) * (k + 2) ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
      omega

/-! ## M31 -/

/-- The Mersenne prime `2^31 - 1`. -/
def m31 : Nat := 2 ^ 31 - 1

theorem m31_noSmallDivisor : noSmallDivisor m31 46339 = true := by decide +kernel

/-- `2^31 - 1` is prime, by trial division up to `46340`; the check is a kernel computation. -/
theorem m31_prime : IsPrimeNat m31 :=
  isPrimeNat_of_check m31 46339 (by decide) (by decide) m31_noSmallDivisor

instance : NeZero m31 := ⟨by decide⟩

/-- The field of residues modulo `2^31 - 1`. -/
noncomputable instance m31Fld : Fld (Fin m31) := primeFld m31 m31_prime

end DragonsBreath
