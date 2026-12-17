import Dsig.Curves.Fp25519

/-!
# `Dsig.Sidecar.Prime` — primality of the sidecar moduli, by a kernel-checked certificate

The prime-field sidecar circuits (`Dsig.Sidecar.QuadCircuit`) compute in `Fin q`. A bit check
`b * b = b` pins `b` to `0` or `1` only when `Fin q` has no zero divisors, that is when `q` is
prime (`fin_mul_eq_zero`, `fin_idem`). This module proves the moduli prime in core Lean.

## Contents

* `IsPrime n`: `2 ≤ n` and the only divisors of `n` are `1` and `n`. Euclid's lemma
  (`IsPrime.dvd_mul`) and the existence of a prime divisor (`exists_prime_dvd`).
* Fermat's little theorem (`IsPrime.fermat`), from the binomial theorem (`add_one_pow`) and
  `p ∣ choose p k` for `0 < k < p`.
* Pocklington's criterion (`pocklington`): let `F ∣ n - 1` and `a ^ (n - 1) ≡ 1 (mod n)`, and
  for every prime `r ∣ F` let `gcd (a ^ ((n - 1) / r) - 1, n) = 1`. Then every prime divisor
  `q` of `n` has `F ∣ q - 1`: the order `k` of `a` modulo `q` divides `n - 1` and, by Fermat,
  `q - 1`, and the gcd conditions leave no prime of `F` free to drop out of `k`, so `F ∣ k`.
  When moreover `n < (F + 1) ^ 2`, no prime divisor of `n` is at most `√n`, so `n` is prime.
* A certificate is a chain of `Entry`s, each a prime proved either by trial division or by
  Pocklington's criterion over primes proved by earlier entries. `check` is a `Bool` function:
  structural recursion over the chain and over a fuel argument for trial division, modular
  powers by `Nat.powMod` (square-and-multiply), `Nat.gcd`. The kernel evaluates it on GMP
  numbers, so `decide +kernel` closes `check c = true` and `check_sound` turns it into
  `IsPrime c.n`.
* Instances: `p25519_prime` for `2 ^ 255 - 19` and `secp256k1_base_prime` for
  `2 ^ 256 - 2 ^ 32 - 977`.

The chains were found with PARI/GP: factor `n - 1`, take its largest prime powers until
`n < (F + 1) ^ 2`, recurse on those primes down to `2 ^ 20` (trial division below), and take the
least base `a` that passes. Only the kernel's evaluation of `check` is trusted, so a new modulus
needs only a new chain.
-/

namespace Dsig.Sidecar.Prime

/-! ## Primes -/

/-- `n` is prime: `2 ≤ n` and its only divisors are `1` and `n`. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) h

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · exact .inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem IsPrime.not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ p ∣ 1 := by
  intro h
  have := Nat.le_of_dvd Nat.one_pos h
  have := hp.two_le
  omega

theorem IsPrime.dvd_of_dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k : Nat}, p ∣ a ^ k → p ∣ a
  | 0, h => absurd (by rwa [Nat.pow_zero] at h) hp.not_dvd_one
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h | h
    · exact hp.dvd_of_dvd_pow h
    · exact h

theorem IsPrime.eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q :=
  (hq.2 p h).resolve_left (by have := hp.two_le; omega)

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h2
    by_cases hex : ∃ d, d ∣ n ∧ 2 ≤ d ∧ d < n
    · obtain ⟨d, hd, hd2, hdn⟩ := hex
      obtain ⟨q, hq, hqd⟩ := ih d hdn hd2
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩
    · refine ⟨n, ⟨h2, fun d hd => ?_⟩, Nat.dvd_refl n⟩
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
      have h0 : d ≠ 0 := by
        rintro rfl
        rw [Nat.zero_dvd] at hd
        omega
      by_cases h1 : d = 1
      · exact .inl h1
      by_cases hn : d = n
      · exact .inr hn
      exact absurd ⟨d, hd, by omega, by omega⟩ hex

/-- `n ≥ 2` is prime when each of its prime divisors `q` has `n < q * q`: a composite `n` has a
divisor `2 ≤ m` with `m * m ≤ n`, and a prime divisor of `m` would be a smaller one. -/
theorem isPrime_of_forall_prime_dvd {n : Nat} (h2 : 2 ≤ n)
    (h : ∀ q, IsPrime q → q ∣ n → n < q * q) : IsPrime n := by
  refine ⟨h2, fun d hd => Classical.byContradiction fun hne => ?_⟩
  have hd1 : d ≠ 1 := fun h' => hne (.inl h')
  have hdn : d ≠ n := fun h' => hne (.inr h')
  obtain ⟨e, he⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; omega
  have he0 : e ≠ 0 := by rintro rfl; omega
  have he1 : e ≠ 1 := by rintro rfl; omega
  have hsmall : ∃ m, m ∣ n ∧ 2 ≤ m ∧ m * m ≤ n := by
    by_cases hde : d ≤ e
    · exact ⟨d, ⟨e, he⟩, by omega, he ▸ Nat.mul_le_mul_left d hde⟩
    · refine ⟨e, ⟨d, by rw [he, Nat.mul_comm]⟩, by omega, ?_⟩
      rw [he]
      exact Nat.mul_le_mul_right e (by omega)
  obtain ⟨m, hm, hm2, hmm⟩ := hsmall
  obtain ⟨q, hq, hqm⟩ := exists_prime_dvd m hm2
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  have := h q hq (Nat.dvd_trans hqm hm)
  have := Nat.mul_le_mul hqle hqle
  omega

/-! ## `Fin p` has no zero divisors -/

theorem fin_mul_eq_zero {n : Nat} [NeZero n] (hn : IsPrime n) {a b : Fin n} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  have h' : a.val * b.val % n = 0 := by
    have := congrArg Fin.val h
    rwa [Fin.val_mul, Fin.val_zero] at this
  rcases hn.dvd_mul (Nat.dvd_of_mod_eq_zero h') with h1 | h1
  · exact .inl (Fin.ext (by rw [Fin.val_zero]; exact Nat.eq_zero_of_dvd_of_lt h1 a.isLt))
  · exact .inr (Fin.ext (by rw [Fin.val_zero]; exact Nat.eq_zero_of_dvd_of_lt h1 b.isLt))

/-- Over a prime modulus, `b * b = b` holds only for `b = 0` and `b = 1`. -/
theorem fin_idem {n : Nat} [NeZero n] (hn : IsPrime n) {b : Fin n} (h : b * b = b) :
    b = 0 ∨ b = 1 := by
  have h2 : b * (b - 1) = 0 := by grind
  rcases fin_mul_eq_zero hn h2 with h3 | h3
  · exact .inl h3
  · exact .inr (by grind)

/-! ## Binomial coefficients and Fermat's little theorem -/

/-- Binomial coefficients by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) :=
  rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_zero_right, choose_one_right n]; omega

theorem succ_mul_choose : ∀ n k, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (Nat.succ_pos k),
      choose_eq_zero_of_lt (Nat.succ_pos (k + 1)), Nat.mul_zero, Nat.zero_mul]
  | n + 1, 0 => by rw [choose_zero_right, choose_one_right]
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose n k
    have ih2 := succ_mul_choose n (k + 1)
    have hx := choose_succ_succ n k
    rw [choose_succ_succ (n + 1) (k + 1)]
    generalize choose (n + 1) (k + 1) = x at *
    generalize choose (n + 1) (k + 1 + 1) = y at *
    generalize choose n k = u at *
    generalize choose n (k + 1) = v at *
    subst hx
    have e1 : (n + 1 + 1) * (u + v) = (n + 1) * u + (n + 1) * v + (u + v) := by
      rw [Nat.add_mul (n + 1) 1 (u + v), Nat.one_mul, Nat.mul_add (n + 1) u v]
    have e2 : (u + v + y) * (k + 1 + 1) = (u + v) * (k + 1) + (u + v) + y * (k + 1 + 1) := by
      rw [Nat.add_mul (u + v) y, Nat.mul_add (u + v) (k + 1) 1, Nat.mul_one]
    rw [e1, e2, ih1, ih2]
    omega

/-- `Σ_{k < n} f k`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_succ' (f : Nat → Nat) :
    ∀ n, sumRange f (n + 1) = f 0 + sumRange (fun k => f (k + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by rw [sumRange, sumRange_succ' f n, sumRange]; omega

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by simp only [sumRange, sumRange_add f g n]; omega

theorem sumRange_mul (f : Nat → Nat) (c : Nat) :
    ∀ n, sumRange (fun k => f k * c) n = sumRange f n * c
  | 0 => by simp [sumRange]
  | n + 1 => by simp only [sumRange, sumRange_mul f c n, Nat.add_mul]

theorem sumRange_congr {f g : Nat → Nat} :
    ∀ n, (∀ k, k < n → f k = g k) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem dvd_sumRange {d : Nat} {f : Nat → Nat} :
    ∀ n, (∀ k, k < n → d ∣ f k) → d ∣ sumRange f n
  | 0, _ => Nat.dvd_zero d
  | n + 1, h => Nat.dvd_add (dvd_sumRange n (fun k hk => h k (by omega))) (h n (by omega))

/-- The binomial theorem for `(x + 1) ^ n`. -/
theorem add_one_pow (x : Nat) :
    ∀ n, (x + 1) ^ n = sumRange (fun k => choose n k * x ^ k) (n + 1)
  | 0 => by simp [sumRange, choose]
  | n + 1 => by
    rw [Nat.pow_succ, add_one_pow x n, sumRange_succ' _ (n + 1), choose_zero_right,
      Nat.pow_zero, Nat.one_mul]
    have hC : sumRange (fun k => choose (n + 1) (k + 1) * x ^ (k + 1)) (n + 1)
        = sumRange (fun k => choose n k * x ^ k * x + choose n (k + 1) * x ^ (k + 1)) (n + 1) :=
      sumRange_congr (n + 1) fun k _ => by
        rw [choose_succ_succ, Nat.add_mul, Nat.pow_succ x k, Nat.mul_assoc]
    rw [hC, sumRange_add, sumRange_mul (fun k => choose n k * x ^ k) x]
    have hS : 1 + sumRange (fun k => choose n (k + 1) * x ^ (k + 1)) (n + 1)
        = sumRange (fun k => choose n k * x ^ k) (n + 1) := by
      have h1 := sumRange_succ' (fun k => choose n k * x ^ k) (n + 1)
      simp only [choose_zero_right, Nat.pow_zero, Nat.one_mul] at h1
      rw [← h1, sumRange, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero]
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem IsPrime.dvd_choose {p k : Nat} (hp : IsPrime p) (h0 : 0 < k) (hk : k < p) :
    p ∣ choose p k := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := succ_mul_choose n j
  rcases hp.dvd_mul (h ▸ Nat.dvd_mul_right (n + 1) (choose n j)) with h1 | h1
  · exact h1
  · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)

/-- The freshman's dream modulo a prime, for `x + 1`. -/
theorem IsPrime.add_one_pow_mod {p : Nat} (hp : IsPrime p) (x : Nat) :
    (x + 1) ^ p % p = (x ^ p + 1) % p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [add_one_pow, sumRange_succ', choose_zero_right, Nat.pow_zero, Nat.one_mul, sumRange,
    choose_self, Nat.one_mul]
  have hD : m + 1 ∣ sumRange (fun k => choose (m + 1) (k + 1) * x ^ (k + 1)) m :=
    dvd_sumRange m (fun k hk =>
      Nat.dvd_trans (hp.dvd_choose (Nat.succ_pos k) (by omega)) (Nat.dvd_mul_right _ _))
  obtain ⟨c, hc⟩ := hD
  rw [hc, ← Nat.add_mul_mod_self_left (x ^ (m + 1) + 1) (m + 1) c]
  congr 1
  omega

/-- Fermat's little theorem, `a ^ p ≡ a (mod p)`. -/
theorem IsPrime.pow_mod_self {p : Nat} (hp : IsPrime p) : ∀ a, a ^ p % p = a % p
  | 0 => by rw [Nat.zero_pow (by have := hp.two_le; omega)]
  | a + 1 => by
    rw [hp.add_one_pow_mod, Nat.add_mod, hp.pow_mod_self a, ← Nat.add_mod]

/-- Fermat's little theorem, `a ^ (p - 1) ≡ 1 (mod p)` for `p ∤ a`. -/
theorem IsPrime.fermat {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) : a ^ (p - 1) % p = 1 := by
  have h2 := hp.two_le
  have ha0 : a ≠ 0 := by rintro rfl; exact h (Nat.dvd_zero p)
  have hy : 1 ≤ a ^ (p - 1) := Nat.pow_pos (by omega)
  have hfl := hp.pow_mod_self a
  have hsplit : a ^ p = a * a ^ (p - 1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [hsplit] at hfl
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    rw [Nat.mul_sub_one]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hfl)
  rcases hp.dvd_mul hdvd with h1 | ⟨c, hc⟩
  · exact absurd h1 h
  · have : a ^ (p - 1) = p * c + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## Orders and Pocklington's criterion -/

theorem exists_least {P : Nat → Prop} :
    ∀ n, 0 < n → P n → ∃ k, 0 < k ∧ P k ∧ ∀ j, 0 < j → j < k → ¬ P j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases h : ∃ j, 0 < j ∧ j < n ∧ P j
    · obtain ⟨j, hj0, hjn, hPj⟩ := h
      exact ih j hjn hj0 hPj
    · exact ⟨n, hn, hP, fun j hj0 hjn hPj => h ⟨j, hj0, hjn, hPj⟩⟩

theorem pow_mod_eq_one_of_dvd {q a k m : Nat} (hq : 2 ≤ q) (hk : a ^ k % q = 1) (hd : k ∣ m) :
    a ^ m % q = 1 := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.pow_mul, Nat.pow_mod, hk, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]

/-- The multiplicative order of `a` modulo `q`, when some positive power of `a` is `1`. -/
theorem exists_order {q a N : Nat} (hq : 2 ≤ q) (hN : 0 < N) (h : a ^ N % q = 1) :
    ∃ k, 0 < k ∧ ∀ m, a ^ m % q = 1 ↔ k ∣ m := by
  obtain ⟨k, hk0, hk, hmin⟩ := exists_least (P := fun m => a ^ m % q = 1) N hN h
  refine ⟨k, hk0, fun m => ⟨fun hm => ?_, pow_mod_eq_one_of_dvd hq hk⟩⟩
  have hsplit : a ^ m = (a ^ k) ^ (m / k) * a ^ (m % k) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have hpow : (a ^ k) ^ (m / k) % q = 1 := by
    rw [← Nat.pow_mul]
    exact pow_mod_eq_one_of_dvd hq hk (Nat.dvd_mul_right k (m / k))
  have hr : a ^ (m % k) % q = 1 := by
    rw [hsplit, Nat.mul_mod, hpow, Nat.one_mul, Nat.mod_mod] at hm
    exact hm
  by_cases h0 : m % k = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exact absurd hr (hmin _ (by omega) (Nat.mod_lt m hk0))

/-- If `k ∣ N`, `F ∣ N` and `k ∤ N / r` for every prime `r ∣ F`, then `F ∣ k`. -/
theorem dvd_of_forall_not_dvd_div {k F N : Nat} (hF : 0 < F) (hkN : k ∣ N) (hFN : F ∣ N)
    (h : ∀ r, IsPrime r → r ∣ F → ¬ k ∣ N / r) : F ∣ k := by
  refine Classical.byContradiction fun hne => ?_
  have hg : 0 < Nat.gcd k F := Nat.gcd_pos_of_pos_right k hF
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  generalize ht : F / Nat.gcd k F = t at hcop
  generalize hk' : k / Nat.gcd k F = k' at hcop
  have hFgt : F = Nat.gcd k F * t := by rw [← ht, Nat.mul_div_cancel' (Nat.gcd_dvd_right k F)]
  have hkgk : k = Nat.gcd k F * k' := by rw [← hk', Nat.mul_div_cancel' (Nat.gcd_dvd_left k F)]
  generalize Nat.gcd k F = g at hg hFgt hkgk
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hne (by rw [hFgt, Nat.mul_one, hkgk]; exact Nat.dvd_mul_right g k')
  have ht0 : t ≠ 0 := by rintro rfl; omega
  obtain ⟨r, hr, hrt⟩ := exists_prime_dvd t (by omega)
  obtain ⟨s, rfl⟩ := hrt
  obtain ⟨R, rfl⟩ := hFN
  apply h r hr ⟨g * s, by rw [hFgt, Nat.mul_left_comm]⟩
  have hk'R : k' ∣ R := by
    apply hcop.dvd_of_dvd_mul_left
    rw [hkgk, hFgt, Nat.mul_assoc] at hkN
    exact Nat.dvd_of_mul_dvd_mul_left hg hkN
  have hdiv : g * (r * s) * R / r = g * (s * R) := by
    rw [show g * (r * s) * R = r * (g * (s * R)) by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm]]
    exact Nat.mul_div_cancel_left _ (by have := hr.two_le; omega)
  rw [hFgt, hdiv, hkgk]
  exact Nat.mul_dvd_mul_left g (Nat.dvd_trans hk'R (Nat.dvd_mul_left R s))

/-- Pocklington: under the certificate conditions on `n`, `F` and `a`, every prime divisor `q`
of `n` has `F ∣ q - 1`. -/
theorem pocklington {n a F : Nat} (hn : 2 ≤ n) (hF : F ∣ n - 1) (ha : a ^ (n - 1) % n = 1)
    (hr : ∀ r, IsPrime r → r ∣ F → Nat.gcd (a ^ ((n - 1) / r) % n - 1) n = 1)
    {q : Nat} (hq : IsPrime q) (hqn : q ∣ n) : F ∣ q - 1 := by
  have hq2 := hq.two_le
  have hmod : ∀ e, a ^ e % n % q = a ^ e % q := fun e => Nat.mod_mod_of_dvd _ hqn
  have haq : a ^ (n - 1) % q = 1 := by rw [← hmod, ha, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k, hk0, hk⟩ := exists_order hq2 (by omega) haq
  have hqa : ¬ q ∣ a := by
    intro hqa
    have h1 : a ^ 1 ∣ a ^ (n - 1) := Nat.pow_dvd_pow a (show 1 ≤ n - 1 by omega)
    have : q ∣ a ^ (n - 1) := Nat.dvd_trans hqa (by rwa [Nat.pow_one] at h1)
    rw [Nat.mod_eq_zero_of_dvd this] at haq
    contradiction
  have hkq : k ∣ q - 1 := (hk _).mp (hq.fermat hqa)
  have hkn : k ∣ n - 1 := (hk _).mp haq
  have hF0 : 0 < F := Nat.pos_of_dvd_of_pos hF (by omega)
  refine Nat.dvd_trans (dvd_of_forall_not_dvd_div hF0 hkn hF fun r hrp hrF hkr => ?_) hkq
  have hx : a ^ ((n - 1) / r) % n % q = 1 := by rw [hmod]; exact (hk _).mpr hkr
  have hx1 : 1 ≤ a ^ ((n - 1) / r) % n := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.zero_mod] at hx
    contradiction
  have hqx : q ∣ a ^ ((n - 1) / r) % n - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hx, Nat.mod_eq_of_lt (by omega)]))
  have := Nat.le_of_dvd Nat.one_pos (hr r hrp hrF ▸ Nat.dvd_gcd hqx hqn)
  omega

/-- Pocklington's criterion: with `n < (F + 1) ^ 2` the conditions make `n` prime. -/
theorem pocklington_prime {n a F : Nat} (hn : 2 ≤ n) (hF : F ∣ n - 1)
    (hsq : n < (F + 1) * (F + 1)) (ha : a ^ (n - 1) % n = 1)
    (hr : ∀ r, IsPrime r → r ∣ F → Nat.gcd (a ^ ((n - 1) / r) % n - 1) n = 1) : IsPrime n := by
  refine isPrime_of_forall_prime_dvd hn fun q hq hqn => ?_
  have hq2 := hq.two_le
  have h1 := Nat.le_of_dvd (by omega) (pocklington hn hF ha hr hq hqn)
  have := Nat.mul_le_mul (show F + 1 ≤ q by omega) (show F + 1 ≤ q by omega)
  omega

/-! ## Certificates -/

/-- `n % d ≠ 0` for every `d` from `d₀` while `d * d ≤ n`; `false` when the fuel runs out. -/
def trialFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d => decide (n < d * d) || (!decide (n % d = 0) && trialFrom n fuel (d + 1))

theorem trialFrom_sound {n : Nat} :
    ∀ {fuel d : Nat}, trialFrom n fuel d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, _, h => by simp [trialFrom] at h
  | fuel + 1, d, h => by
    intro m hdm hmm hmn
    simp only [trialFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rcases h with h | ⟨hd, hrest⟩
    · have := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hm : m = d
      · exact hd (hm ▸ Nat.mod_eq_zero_of_dvd hmn)
      · exact trialFrom_sound hrest m (by omega) hmm hmn

/-- `∏ r ^ e` over a factor list. -/
def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | f :: fs => f.1 ^ f.2 * prodPow fs

theorem IsPrime.dvd_prodPow {r : Nat} (hr : IsPrime r) :
    ∀ {fs : List (Nat × Nat)}, r ∣ prodPow fs → ∃ f ∈ fs, r ∣ f.1
  | [], h => absurd h hr.not_dvd_one
  | f :: fs, h => by
    rcases hr.dvd_mul h with h | h
    · exact ⟨f, List.mem_cons_self .., hr.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hrg⟩ := hr.dvd_prodPow h
      exact ⟨g, List.mem_cons_of_mem f hg, hrg⟩

/-- Membership of a number in a list, as a `Bool`. -/
def memB (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (x = y) || memB x ys

theorem memB_sound {x : Nat} : ∀ {l : List Nat}, memB x l = true → x ∈ l
  | [], h => by simp [memB] at h
  | y :: ys, h => by
    simp only [memB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem y (memB_sound h)

/-- One prime of a certificate chain. -/
inductive Entry where
  /-- `n` is prime by trial division up to `√n`. -/
  | trial (n : Nat)
  /-- `n` is prime by Pocklington's criterion with base `a` and `F = prodPow fs`; each prime
  `r` of `fs = [(r, e), …]` is proved by an earlier entry. -/
  | pock (n a : Nat) (fs : List (Nat × Nat))

/-- The number an entry proves prime. -/
def Entry.n : Entry → Nat
  | .trial n => n
  | .pock n _ _ => n

/-- The conditions of one entry, given the primes `known` proved by earlier entries. -/
def Entry.check (known : List Nat) : Entry → Bool
  | .trial n => decide (2 ≤ n) && trialFrom n n 2
  | .pock n a fs =>
    decide (2 ≤ n) && decide ((n - 1) % prodPow fs = 0) &&
    decide (n < (prodPow fs + 1) * (prodPow fs + 1)) && decide (Nat.powMod a (n - 1) n = 1) &&
    fs.all fun f =>
      memB f.1 known && decide (Nat.gcd (Nat.powMod a ((n - 1) / f.1) n - 1) n = 1)

theorem Entry.check_sound {known : List Nat} (hk : ∀ r ∈ known, IsPrime r) :
    ∀ {e : Entry}, e.check known = true → IsPrime e.n
  | .trial n, h => by
    simp only [Entry.check, Bool.and_eq_true, decide_eq_true_eq] at h
    refine isPrime_of_forall_prime_dvd h.1 fun q hq hqn => ?_
    refine Nat.lt_of_not_le fun hle => ?_
    exact trialFrom_sound h.2 q hq.two_le hle hqn
  | .pock n a fs, h => by
    simp only [Entry.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Nat.powMod_def] at h
    obtain ⟨⟨⟨⟨h2, hF⟩, hsq⟩, ha⟩, hfs⟩ := h
    refine pocklington_prime h2 (Nat.dvd_of_mod_eq_zero hF) hsq ha fun r hr hrF => ?_
    obtain ⟨f, hf, hrf⟩ := hr.dvd_prodPow hrF
    obtain ⟨hmem, hgcd⟩ := hfs f hf
    rw [hr.eq_of_dvd (hk _ (memB_sound hmem)) hrf]
    exact hgcd

/-- Check a chain of entries, each against the primes proved before it. -/
def checkChain : List Nat → List Entry → Bool
  | _, [] => true
  | known, e :: es => e.check known && checkChain (e.n :: known) es

theorem checkChain_sound :
    ∀ {known : List Nat} {es : List Entry}, checkChain known es = true →
      (∀ r ∈ known, IsPrime r) → ∀ e ∈ es, IsPrime e.n
  | _, [], _, _ => by simp
  | known, e :: es, h, hk => by
    simp only [checkChain, Bool.and_eq_true] at h
    have he := Entry.check_sound hk h.1
    have hk' : ∀ r ∈ e.n :: known, IsPrime r := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact he
      · exact hk r hr
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact he
    · exact checkChain_sound h.2 hk' e' he'

/-- A primality certificate for `n`: a chain of entries one of which proves `n`. -/
structure Cert where
  n : Nat
  chain : List Entry

/-- The certificate checker, evaluated by the kernel. -/
def check (c : Cert) : Bool := checkChain [] c.chain && memB c.n (c.chain.map Entry.n)

theorem check_sound {c : Cert} (h : check c = true) : IsPrime c.n := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨e, he, hen⟩ := List.mem_map.mp (memB_sound h.2)
  exact hen ▸ checkChain_sound h.1 (by simp) e he

/-! ## Instances -/

/-- Certificate for `2 ^ 255 - 19`. -/
def p25519Cert : Cert where
  n := Dsig.Curves.Fp25519.p
  chain := [
    .trial 991,
    .trial 103,
    .pock 8574133 2 [(991, 1), (103, 1)],
    .trial 47,
    .pock 1919519569386763 2 [(8574133, 1), (47, 2)],
    .trial 569003,
    .pock 2773320623 2 [(569003, 1)],
    .pock 72106336199 2 [(2773320623, 1)],
    .pock 75445702479781427272750846543864801 2 [(1919519569386763, 1), (72106336199, 1)],
    .trial 430751,
    .trial 4153,
    .pock 31757755568855353 2 [(430751, 1), (4153, 1)],
    .pock 74058212732561358302231226437062788676166966415465897661863160754340907 2
      [(75445702479781427272750846543864801, 1), (31757755568855353, 1)],
    .pock 57896044618658097711785492504343953926634992332820282019728792003956564819949 2
      [(74058212732561358302231226437062788676166966415465897661863160754340907, 1)]]

theorem p25519_prime : IsPrime Dsig.Curves.Fp25519.p :=
  check_sound (c := p25519Cert) (by decide +kernel)

/-- secp256k1's base field modulus. -/
def secp256k1BaseP : Nat := 2 ^ 256 - 2 ^ 32 - 977

/-- Certificate for `2 ^ 256 - 2 ^ 32 - 977`. -/
def secp256k1BaseCert : Cert where
  n := secp256k1BaseP
  chain := [
    .trial 5,
    .trial 53,
    .pock 107590001 2 [(5, 4), (53, 1)],
    .trial 20113,
    .pock 1206781 2 [(20113, 1)],
    .pock 7240687 2 [(1206781, 1)],
    .trial 96557,
    .pock 255515944373312847190720520512484175977 2
      [(107590001, 1), (7240687, 1), (96557, 1)],
    .pock 205115282021455665897114700593932402728804164701536103180137503955397371 2
      [(255515944373312847190720520512484175977, 1)],
    .pock 115792089237316195423570985008687907853269984665640564039457584007908834671663 2
      [(205115282021455665897114700593932402728804164701536103180137503955397371, 1)]]

theorem secp256k1_base_prime : IsPrime secp256k1BaseP :=
  check_sound (c := secp256k1BaseCert) (by decide +kernel)

/-- P-256's base field modulus (SP 800-186 §3.2.1.3). -/
def p256BaseP : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

/-- Certificate for `2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1`: `p - 1` is
`2 · 3 · 5² · 17 · 257 · 641 · 1531 · 65537 · 490463 · 6700417 · q₁₆₀` with `q₁₆₀` a 160-bit prime. -/
def p256BaseCert : Cert where
  n := p256BaseP
  chain := [
    .trial 2, .trial 3, .trial 5, .trial 17, .trial 257, .trial 641, .trial 1531, .trial 65537,
    .trial 490463, .trial 6700417, .trial 2411, .trial 7, .trial 11, .trial 23, .trial 107,
    .pock 204061199 11 [(2, 1), (11, 1), (23, 1), (107, 1)],
    .pock 34282281433 17 [(2, 3), (3, 1), (7, 1), (204061199, 1)],
    .trial 53, .trial 173, .trial 197,
    .pock 66417393611 6 [(2, 1), (5, 1), (53, 1), (173, 1), (197, 1)],
    .pock 11290956913871 13 [(2, 1), (5, 1), (17, 1), (66417393611, 1)],
    .pock 774023187263532362759620327192479577272145303 3
      [(2, 1), (3, 2), (2411, 1), (34282281433, 1), (11290956913871, 1)],
    .pock 835945042244614951780389953367877943453916927241 11
      [(2, 3), (3, 3), (5, 1), (774023187263532362759620327192479577272145303, 1)],
    .pock 115792089210356248762697446949407573530086143415290314195533631308867097853951 6
      [(2, 1), (3, 1), (5, 2), (17, 1), (257, 1), (641, 1), (1531, 1), (65537, 1), (490463, 1),
        (6700417, 1), (835945042244614951780389953367877943453916927241, 1)]]

theorem p256_base_prime : IsPrime p256BaseP :=
  check_sound (c := p256BaseCert) (by decide +kernel)

end Dsig.Sidecar.Prime
