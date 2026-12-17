/-!
# `Dsig.Bls12381.Prime` — the BLS12-381 base-field modulus is prime

`IsPrime n` is the elementary predicate (`2 ≤ n` and every divisor is `1` or `n`). A Lucas–Pratt
certificate step for `n` names a base `g` and the factorisation of `n - 1` into primes already
certified; `isPrime_of_lucas_pratt` shows that `g ^ (n - 1) ≡ 1` and `g ^ ((n - 1) / q) ≢ 1` for
every prime factor `q` make `n` prime (the powers of `g` then run through every residue
`1 .. n - 1`, so no divisor other than `1` and `n` exists). `checkPrattDAG` checks a list of steps,
each against the primes before it, by kernel evaluation (`decide +kernel`); `p_prime` is the
conclusion for `p`, the modulus of `Fp`.

The checker and its soundness proof are carried over from `qsag/lean/Qsag/Math/EllipticCurves.lean`
(a Lean 4.35 project this one cannot import), restricted to the 63 steps `p` needs.
-/

namespace Dsig.Bls12381

set_option autoImplicit false

/-- The BLS12-381 base-field modulus. -/
def p : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- The elementary primality predicate. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

namespace Pratt

theorem _root_.Dsig.Bls12381.IsPrime.dvd_mul {q a b : Nat} (hp : IsPrime q) (h : q ∣ a * b) (hna : ¬ (q ∣ a)) : q ∣ b := by
  rcases hp.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with h1 | hpg
  · exact Nat.Coprime.dvd_of_dvd_mul_left h1 h
  · exact False.elim (hna (hpg ▸ Nat.gcd_dvd_right q a))

def posRange : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: posRange n

theorem mem_posRange_iff {x : Nat} : ∀ {n : Nat}, x ∈ posRange n ↔ 1 ≤ x ∧ x ≤ n
  | 0 => by
    constructor
    · intro h; cases h
    · rintro ⟨hLo, hHi⟩; omega
  | n + 1 => by
    simp only [posRange, List.mem_cons, mem_posRange_iff]
    constructor
    · intro h
      rcases h with hEq | ⟨hLo, hHi⟩
      · subst hEq; exact ⟨Nat.succ_pos n, Nat.le_refl _⟩
      · exact ⟨hLo, Nat.le_trans hHi (Nat.le_succ n)⟩
    · rintro ⟨hLo, hHi⟩
      by_cases hEq : x = n + 1
      · exact .inl hEq
      · exact .inr ⟨hLo, by omega⟩

theorem posRange_nodup : ∀ (n : Nat), (posRange n).Nodup
  | 0 => .nil
  | n + 1 =>
    .cons
      (fun b hb heq => by
        have hle := (mem_posRange_iff.1 hb).2
        omega)
      (posRange_nodup n)

private def strictNat (n : Nat) (k : Nat → Nat) : Nat := match n with | 0 => k 0 | m + 1 => k (m + 1)
private theorem strictNat_eq (n : Nat) (k : Nat → Nat) : strictNat n k = k n := by cases n <;> rfl

/-- Eager binary modular exponentiation `base ^ exp % m` in `fuel` squaring steps. -/
def lucasPowMod : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else strictNat (lucasPowMod fuel base (exp / 2) m) fun half =>
      strictNat ((half * half) % m) fun sq => if exp % 2 = 1 then (sq * (base % m)) % m else sq

private theorem pow_two_mul_local (b k : Nat) : b ^ (2 * k) = (b ^ k) * (b ^ k) := by
  rw [Nat.mul_comm 2 k, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
private def pow2_384 : Nat := 2 ^ 192 * 2 ^ 192
set_option exponentiation.threshold 512 in
private theorem pow2_384_eq : pow2_384 = 2 ^ 384 := by rw [pow2_384, ← Nat.pow_add]

theorem lucasPowMod_eq_pow_mod :
    ∀ (fuel base exp m : Nat), exp < 2 ^ fuel → lucasPowMod fuel base exp m = (base ^ exp) % m
  | 0, _, exp, m, hlt => by have he0 : exp = 0 := by simp at hlt; omega
                            subst he0; simp [lucasPowMod]
  | fuel + 1, base, exp, m, hlt => by
    simp only [lucasPowMod]
    if h0 : exp = 0 then subst h0; simp
    else
      simp only [h0, ↓reduceIte, strictNat_eq]
      have hexpHalf : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      have ih := lucasPowMod_eq_pow_mod fuel base (exp / 2) m hexpHalf
      have hsq : ((lucasPowMod fuel base (exp / 2) m) * (lucasPowMod fuel base (exp / 2) m)) % m =
          (base ^ (2 * (exp / 2))) % m := by rw [ih, ← Nat.mul_mod, ← pow_two_mul_local]
      rcases (by omega : exp % 2 = 0 ∨ exp % 2 = 1) with hr0 | hr1
      · simp only [hr0, show ¬ (0 = 1) by decide, ↓reduceIte]; rw [hsq, show 2 * (exp / 2) = exp by omega]
      · simp only [hr1, ↓reduceIte]
        conv => rhs; rw [show exp = 2 * (exp / 2) + 1 by omega, Nat.pow_add, Nat.pow_one, Nat.mul_mod]
        rw [hsq]

private def powNatStrict (b : Nat) : Nat → Nat
  | 0 => 1 | e + 1 => strictNat (powNatStrict b e) fun p => b * p
private theorem powNatStrict_eq (b : Nat) : ∀ e : Nat, powNatStrict b e = b ^ e
  | 0 => rfl | e + 1 => by simp only [powNatStrict, strictNat_eq, powNatStrict_eq b e, Nat.pow_succ, Nat.mul_comm]

def lucasFacProd : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: rest => strictNat (powNatStrict q e) fun qe => strictNat (lucasFacProd rest) fun tail => qe * tail

structure PrattCert where
  n : Nat
  g : Nat
  facs : List (Nat × Nat)

def checkPrattStep (knownPrimes : List Nat) (c : PrattCert) : Bool :=
  decide (3 ≤ c.n) && decide (c.n < pow2_384) && (lucasFacProd c.facs == c.n - 1) &&
  c.facs.all (fun qe => decide (1 ≤ qe.2) && knownPrimes.any (fun p => p == qe.1)) &&
  (lucasPowMod 384 c.g (c.n - 1) c.n == 1) &&
  c.facs.all (fun qe => lucasPowMod 384 c.g ((c.n - 1) / qe.1) c.n != 1)

def checkPrattDAG : List Nat → List PrattCert → Bool
  | _, [] => true | known, c :: rest => checkPrattStep known c && checkPrattDAG (c.n :: known) rest

private def minPrimeDivAux (n d : Nat) : Nat → Nat
  | 0 => n | fuel + 1 => if n % d = 0 then d else minPrimeDivAux n (d + 1) fuel
private def minPrimeDiv (n : Nat) : Nat := if n < 2 then n else minPrimeDivAux n 2 n

private theorem minPrimeDivAux_spec :
    ∀ (fuel n d : Nat), 2 ≤ n → 2 ≤ d → n ≤ d + fuel → (∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ n)) →
      let q := minPrimeDivAux n d fuel
      2 ≤ q ∧ q ∣ n ∧ (∀ k : Nat, 2 ≤ k → k < q → ¬ (k ∣ n))
  | 0, n, d, hn2, _, hle, hno => by
    dsimp only [minPrimeDivAux]; exact ⟨hn2, Nat.dvd_refl n, fun k hk2 hklt => hno k hk2 (by omega)⟩
  | fuel + 1, n, d, hn2, hd, hle, hno => by
    dsimp only [minPrimeDivAux]; split
    · next hmod => exact ⟨hd, Nat.dvd_of_mod_eq_zero hmod, hno⟩
    · next hmod =>
      refine minPrimeDivAux_spec fuel n (d + 1) hn2 (by omega) (by omega) (fun k hk2 hklt => ?_)
      exact if hkd : k = d then fun hdvd => hmod (Nat.mod_eq_zero_of_dvd (hkd ▸ hdvd)) else hno k hk2 (by omega)

private theorem minPrimeDiv_isPrime {n : Nat} (hn : 2 ≤ n) : IsPrime (minPrimeDiv n) ∧ minPrimeDiv n ∣ n := by
  have hge : ¬ n < 2 := by omega
  unfold minPrimeDiv; simp only [hge, ↓reduceIte]
  obtain ⟨hq2, hqdvd, hqmin⟩ := minPrimeDivAux_spec n n 2 hn (by decide) (by omega) (by intros; omega)
  refine ⟨⟨hq2, fun d hd => ?_⟩, hqdvd⟩
  if hd1 : d = 1 then exact .inl hd1
  else if hdq : d = minPrimeDivAux n 2 n then exact .inr hdq
  else
    have := Nat.pos_of_dvd_of_pos hd (by omega); have := Nat.le_of_dvd (by omega) hd
    exact False.elim (hqmin d (by omega) (by omega) (Nat.dvd_trans hd hqdvd))

private theorem prime_dvd_pow {p q : Nat} (hp : IsPrime p) : ∀ e : Nat, p ∣ q ^ e → p ∣ q
  | 0, hd => by rw [Nat.pow_zero] at hd; have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
  | e + 1, hd => by
    rw [Nat.pow_succ] at hd
    exact if hpq : p ∣ q then hpq else prime_dvd_pow hp e (hp.dvd_mul (Nat.mul_comm _ _ ▸ hd) hpq)

private theorem prime_mem_of_dvd_facProd {p : Nat} (hp : IsPrime p) :
    ∀ {facs : List (Nat × Nat)}, (∀ qe ∈ facs, IsPrime qe.1) → p ∣ lucasFacProd facs → ∃ qe ∈ facs, qe.1 = p
  | [], _, hd => by dsimp only [lucasFacProd] at hd; have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
  | (q, e) :: rest, hPrimes, hd => by
    simp only [lucasFacProd, strictNat_eq, powNatStrict_eq] at hd
    if hdq : p ∣ q ^ e then
      rcases (hPrimes (q, e) (.head _)).2 p (prime_dvd_pow hp e hdq) with hp1 | hpEq
      · have := hp.1; omega
      · exact ⟨(q, e), .head _, hpEq.symm⟩
    else
      obtain ⟨qe, hMem, hEq⟩ := prime_mem_of_dvd_facProd hp (fun x hx => hPrimes x (.tail _ hx)) (hp.dvd_mul hd hdq)
      exact ⟨qe, .tail _ hMem, hEq⟩

private def minOrderAux (g N cur : Nat) : Nat → Nat
  | 0 => cur | fuel + 1 => if (g ^ cur) % N = 1 then cur else minOrderAux g N (cur + 1) fuel

private theorem minOrderAux_spec (g N : Nat) :
    ∀ (fuel cur : Nat), 1 ≤ cur → (g ^ (cur + fuel)) % N = 1 → (∀ k : Nat, 1 ≤ k → k < cur → (g ^ k) % N ≠ 1) →
      let d := minOrderAux g N cur fuel
      1 ≤ d ∧ d ≤ cur + fuel ∧ (g ^ d) % N = 1 ∧ (∀ k : Nat, 1 ≤ k → k < d → (g ^ k) % N ≠ 1)
  | 0, cur, hcur, hEnd, hMin => by dsimp only [minOrderAux]; exact ⟨hcur, Nat.le_refl cur, Nat.add_zero cur ▸ hEnd, hMin⟩
  | fuel + 1, cur, hcur, hEnd, hMin => by
    dsimp only [minOrderAux]; split
    · next h1 => exact ⟨hcur, by omega, h1, hMin⟩
    · next h1 =>
      have res := minOrderAux_spec g N fuel (cur + 1) (by omega)
        (by rwa [show (cur + 1) + fuel = cur + (fuel + 1) by omega])
        (fun k hk1 hklt => if hkc : k = cur then hkc ▸ h1 else hMin k hk1 (by omega))
      exact ⟨res.1, by omega, res.2.2.1, res.2.2.2⟩

private theorem pow_mod_eq_one_rep {a N : Nat} (hN : 2 ≤ N) (ha : a % N = 1) : ∀ q : Nat, (a ^ q) % N = 1
  | 0 => Nat.mod_eq_of_lt hN
  | q + 1 => by rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one_rep hN ha q, ha]; exact Nat.mod_eq_of_lt hN

private theorem order_dvd_of_pow_eq_one {g N d0 m : Nat} (hN : 2 ≤ N) (hd0 : 1 ≤ d0) (hPow0 : (g ^ d0) % N = 1)
    (hMin : ∀ k : Nat, 1 ≤ k → k < d0 → (g ^ k) % N ≠ 1) (hPowM : (g ^ m) % N = 1) : d0 ∣ m := by
  have hm' : (g ^ (d0 * (m / d0) + m % d0)) % N = 1 := (Nat.div_add_mod m d0).symm ▸ hPowM
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pow_mod_eq_one_rep hN hPow0 (m / d0), Nat.one_mul, Nat.mod_mod] at hm'
  exact if hRem0 : m % d0 = 0 then Nat.dvd_of_mod_eq_zero hRem0
        else False.elim (hMin (m % d0) (by omega) (Nat.mod_lt m (by omega)) hm')

private def eraseOne (v : Nat) : List Nat → List Nat
  | [] => [] | y :: ys => if y = v then ys else y :: eraseOne v ys

private theorem mem_of_mem_eraseOne {v z : Nat} : ∀ {ys : List Nat}, z ∈ eraseOne v ys → z ∈ ys
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp only [eraseOne] at h; split at h
    · exact .tail _ h
    · cases h with | head => exact .head _ | tail _ ht => exact .tail _ (mem_of_mem_eraseOne ht)

private theorem eraseOne_spec {v : Nat} : ∀ {ys : List Nat}, ys.Nodup → v ∈ ys →
    (eraseOne v ys).length + 1 = ys.length ∧ (eraseOne v ys).Nodup ∧ (∀ z : Nat, z ≠ v → z ∈ ys → z ∈ eraseOne v ys)
  | [], _, hmem => nomatch hmem
  | y :: ys, .cons hrel hnd, hmem => by
    dsimp only [eraseOne]; split
    · next hy =>
      subst hy; refine ⟨rfl, hnd, fun z hzne hz => ?_⟩
      cases hz with | head => exact False.elim (hzne rfl) | tail _ ht => exact ht
    · next hy =>
      have hvTail : v ∈ ys := by cases hmem with | head => exact False.elim (hy rfl) | tail _ ht => exact ht
      obtain ⟨hlen, hnd', hsub⟩ := eraseOne_spec hnd hvTail
      refine ⟨by simp only [List.length_cons]; omega,
        .cons (fun b hb heq => hrel b (mem_of_mem_eraseOne hb) heq) hnd', fun z hzne hz => ?_⟩
      cases hz with | head => exact .head _ | tail _ ht => exact .tail _ (hsub z hzne ht)

private theorem mem_of_nodup_subset_eq_length : ∀ {xs ys : List Nat}, xs.Nodup → ys.Nodup →
    xs.length = ys.length → (∀ x ∈ xs, x ∈ ys) → ∀ y ∈ ys, y ∈ xs
  | [], [], _, _, _, _, _, hy => nomatch hy
  | [], _ :: _, _, _, hlen, _, _, _ => nomatch hlen
  | x :: xs, ys, .cons hrel hndX, hndY, hlen, hsub, y, hy => by
    if hyx : y = x then subst hyx; exact .head _
    else
      obtain ⟨hlenE, hndE, hmemE⟩ := eraseOne_spec hndY (hsub x (.head _))
      simp only [List.length_cons] at hlen
      exact .tail _ (mem_of_nodup_subset_eq_length hndX hndE (by omega)
        (fun z hz => hmemE z (fun heq => hrel z hz heq.symm) (hsub z (.tail _ hz))) y (hmemE y hyx hy))

/-- **Lucas–Pratt Theorem (`isPrime_of_lucas_pratt`)**: exact prime-factor order witnesses imply `IsPrime N`. -/
theorem isPrime_of_lucas_pratt {N g : Nat} {facs : List (Nat × Nat)}
    (hN3 : 3 ≤ N) (hProd : lucasFacProd facs = N - 1) (hPrimes : ∀ qe ∈ facs, IsPrime qe.1)
    (hFermat : (g ^ (N - 1)) % N = 1) (hOrder : ∀ qe ∈ facs, (g ^ ((N - 1) / qe.1)) % N ≠ 1) : IsPrime N := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hd1, hdLe, hdPow, hdMin⟩ := minOrderAux_spec g N (N - 2) 1 (by decide)
    (by rwa [show 1 + (N - 2) = N - 1 by omega]) (by intros; omega)
  let d0 := minOrderAux g N 1 (N - 2)
  have hdDvdNm1 : d0 ∣ (N - 1) := order_dvd_of_pow_eq_one hN2 hd1 hdPow hdMin hFermat
  have hdEqNm1 : d0 = N - 1 := by
    if hEq : d0 = N - 1 then exact hEq
    else
      exfalso; obtain ⟨c, hc⟩ := hdDvdNm1
      have hc2 : 2 ≤ c := by
        if hc0 : c = 0 then rw [hc0, Nat.mul_zero] at hc; omega
        else if hc1 : c = 1 then rw [hc1, Nat.mul_one] at hc; exact False.elim (hEq hc.symm)
        else omega
      obtain ⟨hpPrime, c', hc'⟩ := minPrimeDiv_isPrime hc2
      let p := minPrimeDiv c
      have hNm1Eq : N - 1 = p * (d0 * c') := by rw [hc, hc', ← Nat.mul_assoc d0 p c', Nat.mul_comm d0 p, Nat.mul_assoc]
      obtain ⟨qe, hqeMem, hqeEq⟩ := prime_mem_of_dvd_facProd hpPrime hPrimes (by rw [hProd, hNm1Eq]; exact Nat.dvd_mul_right p _)
      refine hOrder qe hqeMem ?_
      rw [hqeEq, hNm1Eq, Nat.mul_comm p (d0 * c'), Nat.mul_div_left (d0 * c') (by have := hpPrime.1; omega), Nat.pow_mul]
      exact pow_mod_eq_one_rep hN2 hdPow c'
  have hdMinNm1 : ∀ k : Nat, 1 ≤ k → k < N - 1 → (g ^ k) % N ≠ 1 := hdEqNm1 ▸ hdMin
  let L := posRange (N - 1); let f := fun k : Nat => (g ^ k) % N
  have hMapMem : ∀ x ∈ L.map f, x ∈ L := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx; obtain ⟨hk1, hkHi⟩ := (mem_posRange_iff (n := N - 1)).1 hk
    have hfkLt : (g ^ k) % N < N := Nat.mod_lt _ (by omega)
    have hfkPos : 1 ≤ (g ^ k) % N := by
      if hz : (g ^ k) % N = 0 then
        have hdvdNm1 : N ∣ g ^ (N - 1) := by
          rw [show N - 1 = k + (N - 1 - k) by omega, Nat.pow_add]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero hz) _
        have := Nat.mod_eq_zero_of_dvd hdvdNm1; omega
      else omega
    exact (mem_posRange_iff (n := N - 1)).2 ⟨hfkPos, by dsimp only [f]; omega⟩
  have hInjStep : ∀ i j : Nat, 1 ≤ i → i < j → j ≤ N - 1 → f i = f j → False := by
    intro i j hi1 hij hjHi hEqF
    have hMulEq : ((g ^ j % N) * (g ^ (N - 1 - i) % N)) % N = ((g ^ i % N) * (g ^ (N - 1 - i) % N)) % N := by
      dsimp only [f] at hEqF; rw [hEqF]
    rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.pow_add, ← Nat.pow_add,
        show i + (N - 1 - i) = N - 1 by omega, show j + (N - 1 - i) = (N - 1) + (j - i) by omega,
        Nat.pow_add, Nat.mul_mod, hFermat, Nat.one_mul, Nat.mod_mod] at hMulEq
    exact hdMinNm1 (j - i) (by omega) (by omega) hMulEq
  have hMapNodup : (L.map f).Nodup := by
    have aux : ∀ {xs : List Nat}, xs.Nodup → (∀ z ∈ xs, z ∈ L) → (xs.map f).Nodup := by
      intro xs hnd hxs; induction hnd with
      | nil => exact .nil
      | @cons a rest hrel _ ih =>
        refine .cons (fun b hb heq => ?_) (ih (fun z hz => hxs z (.tail _ hz)))
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        obtain ⟨ha1, haHi⟩ := (mem_posRange_iff (n := N - 1)).1 (hxs a (.head _))
        obtain ⟨hy1, hyHi⟩ := (mem_posRange_iff (n := N - 1)).1 (hxs y (.tail _ hy))
        rcases Nat.lt_trichotomy a y with hlt | hEq | hgt
        · exact hInjStep a y ha1 hlt hyHi heq
        · exact hrel y hy hEq
        · exact hInjStep y a hy1 hgt haHi heq.symm
    exact aux (posRange_nodup (N - 1)) (fun z hz => hz)
  have hSurj := mem_of_nodup_subset_eq_length hMapNodup (posRange_nodup (N - 1)) (List.length_map f) hMapMem
  refine ⟨hN2, fun d hd => ?_⟩
  if hd1' : d = 1 then exact .inl hd1'
  else if hdN : d = N then exact .inr hdN
  else
    exfalso
    have hdPos := Nat.pos_of_dvd_of_pos hd (by omega); have hdLeN := Nat.le_of_dvd (by omega) hd
    obtain ⟨k, hkMem, hfkEq⟩ := List.mem_map.1 (hSurj d ((mem_posRange_iff (n := N - 1)).2 ⟨by omega, by omega⟩))
    obtain ⟨hk1, hkHi⟩ := (mem_posRange_iff (n := N - 1)).1 hkMem; dsimp only [f] at hfkEq
    have hDivK := Nat.div_add_mod (g ^ k) N; rw [hfkEq] at hDivK
    have hdGk : d ∣ g ^ k := by rw [← hDivK]; exact Nat.dvd_add (Nat.dvd_trans hd (Nat.dvd_mul_right N _)) (Nat.dvd_refl d)
    have hdGNm1 : d ∣ g ^ (N - 1) := by
      rw [show N - 1 = k + (N - 1 - k) by omega, Nat.pow_add]; exact Nat.dvd_mul_right_of_dvd hdGk _
    have hDivNm1 := Nat.div_add_mod (g ^ (N - 1)) N; rw [hFermat] at hDivNm1
    obtain ⟨u, hu⟩ := hd; obtain ⟨v, hv⟩ := hdGNm1
    have hd1Dvd : d ∣ 1 := ⟨v - u * (g ^ (N - 1) / N), by rw [Nat.mul_sub, ← hv, ← Nat.mul_assoc d u _, ← hu]; omega⟩
    have := Nat.le_of_dvd (by decide) hd1Dvd; omega

theorem checkPrattStep_sound {known : List Nat} {c : PrattCert}
    (hKnown : ∀ p ∈ known, IsPrime p) (hCheck : checkPrattStep known c = true) : IsPrime c.n := by
  unfold checkPrattStep at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.all_eq_true, List.any_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨h3, hLt⟩, hProd⟩, hFacs⟩, hFerm⟩, hOrd⟩
  rw [pow2_384_eq] at hLt; have hExpNm1 : c.n - 1 < 2 ^ 384 := by omega
  rw [lucasPowMod_eq_pow_mod 384 c.g (c.n - 1) c.n hExpNm1] at hFerm
  refine isPrime_of_lucas_pratt h3 hProd (fun qe hMem => ?_) hFerm (fun qe hMem => ?_)
  · obtain ⟨_, p, hpMem, hpEq⟩ := hFacs qe hMem; exact hpEq ▸ hKnown p hpMem
  · have hDivLt : (c.n - 1) / qe.1 < 2 ^ 384 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hExpNm1
    have hNe := hOrd qe hMem; rwa [lucasPowMod_eq_pow_mod 384 c.g ((c.n - 1) / qe.1) c.n hDivLt] at hNe

theorem checkPrattDAG_sound : ∀ (certs : List PrattCert) (known : List Nat),
    (∀ p ∈ known, IsPrime p) → checkPrattDAG known certs = true → ∀ c ∈ certs, IsPrime c.n
  | [], _, _, _, _, hc => nomatch hc
  | c :: rest, known, hKnown, hOk, target, hMem => by
    unfold checkPrattDAG at hOk; rw [Bool.and_eq_true] at hOk
    have hcPrime : IsPrime c.n := checkPrattStep_sound hKnown hOk.1
    cases hMem with
    | head => exact hcPrime
    | tail _ hTail =>
      refine checkPrattDAG_sound rest (c.n :: known) (fun p hp => ?_) hOk.2 target hTail
      cases hp with | head => exact hcPrime | tail _ hIn => exact hKnown p hIn


/-- The steps certifying `p`, each after the primes it relies on. -/
def pCerts : List PrattCert :=
  [ ⟨5, 2, [(2, 2)]⟩,
    ⟨11, 2, [(2, 1), (5, 1)]⟩,
    ⟨23, 5, [(2, 1), (11, 1)]⟩,
    ⟨47, 5, [(2, 1), (23, 1)]⟩,
    ⟨13, 2, [(2, 2), (3, 1)]⟩,
    ⟨53, 2, [(2, 2), (13, 1)]⟩,
    ⟨10177, 7, [(2, 6), (3, 1), (53, 1)]⟩,
    ⟨17, 3, [(2, 4)]⟩,
    ⟨47737, 5, [(2, 3), (3, 3), (13, 1), (17, 1)]⟩,
    ⟨859267, 2, [(2, 1), (3, 2), (47737, 1)]⟩,
    ⟨7, 3, [(2, 1), (3, 1)]⟩,
    ⟨43, 3, [(2, 1), (3, 1), (7, 1)]⟩,
    ⟨97, 5, [(2, 5), (3, 1)]⟩,
    ⟨449, 3, [(2, 6), (7, 1)]⟩,
    ⟨609743, 5, [(2, 1), (7, 1), (97, 1), (449, 1)]⟩,
    ⟨52437899, 2, [(2, 1), (43, 1), (609743, 1)]⟩,
    ⟨89, 3, [(2, 3), (11, 1)]⟩,
    ⟨941, 2, [(2, 2), (5, 1), (47, 1)]⟩,
    ⟨947, 2, [(2, 1), (11, 1), (43, 1)]⟩,
    ⟨7577, 3, [(2, 3), (947, 1)]⟩,
    ⟨67, 2, [(2, 1), (3, 1), (11, 1)]⟩,
    ⟨181, 2, [(2, 2), (3, 2), (5, 1)]⟩,
    ⟨1087, 3, [(2, 1), (3, 1), (181, 1)]⟩,
    ⟨4349, 2, [(2, 2), (1087, 1)]⟩,
    ⟨582767, 5, [(2, 1), (67, 1), (4349, 1)]⟩,
    ⟨9272813673901, 2, [(2, 2), (3, 1), (5, 2), (7, 1), (7577, 1), (582767, 1)]⟩,
    ⟨1928745244171409, 3, [(2, 4), (13, 1), (9272813673901, 1)]⟩,
    ⟨7259797099061183477, 2, [(2, 2), (941, 1), (1928745244171409, 1)]⟩,
    ⟨2584487767265781317813, 2, [(2, 2), (89, 1), (7259797099061183477, 1)]⟩,
    ⟨19, 2, [(2, 1), (3, 2)]⟩,
    ⟨191, 19, [(2, 1), (5, 1), (19, 1)]⟩,
    ⟨1686913, 10, [(2, 7), (3, 1), (23, 1), (191, 1)]⟩,
    ⟨475709467, 2, [(2, 1), (3, 1), (47, 1), (1686913, 1)]⟩,
    ⟨31, 3, [(2, 1), (3, 1), (5, 1)]⟩,
    ⟨29, 2, [(2, 2), (7, 1)]⟩,
    ⟨233, 3, [(2, 3), (29, 1)]⟩,
    ⟨467, 2, [(2, 1), (233, 1)]⟩,
    ⟨137, 3, [(2, 3), (17, 1)]⟩,
    ⟨2741, 2, [(2, 2), (5, 1), (137, 1)]⟩,
    ⟨16447, 3, [(2, 1), (3, 1), (2741, 1)]⟩,
    ⟨409, 21, [(2, 3), (3, 1), (17, 1)]⟩,
    ⟨1453, 2, [(2, 2), (3, 1), (11, 2)]⟩,
    ⟨43591, 11, [(2, 1), (3, 1), (5, 1), (1453, 1)]⟩,
    ⟨927093389, 3, [(2, 2), (13, 1), (409, 1), (43591, 1)]⟩,
    ⟨64881703735777, 5, [(2, 5), (3, 7), (927093389, 1)]⟩,
    ⟨92691255082156974996979, 3, [(2, 1), (3, 1), (31, 1), (467, 1), (16447, 1), (64881703735777, 1)]⟩,
    ⟨281, 3, [(2, 3), (5, 1), (7, 1)]⟩,
    ⟨3373, 5, [(2, 2), (3, 1), (281, 1)]⟩,
    ⟨151, 6, [(2, 1), (3, 1), (5, 2)]⟩,
    ⟨8101, 6, [(2, 2), (3, 4), (5, 2)]⟩,
    ⟨51376543, 3, [(2, 1), (3, 1), (7, 1), (151, 1), (8101, 1)]⟩,
    ⟨43670061551, 7, [(2, 1), (5, 2), (17, 1), (51376543, 1)]⟩,
    ⟨113, 3, [(2, 4), (7, 1)]⟩,
    ⟨41, 6, [(2, 3), (5, 1)]⟩,
    ⟨1151, 17, [(2, 1), (5, 2), (23, 1)]⟩,
    ⟨755057, 3, [(2, 4), (41, 1), (1151, 1)]⟩,
    ⟨1327, 3, [(2, 1), (3, 1), (13, 1), (17, 1)]⟩,
    ⟨421987, 2, [(2, 1), (3, 1), (53, 1), (1327, 1)]⟩,
    ⟨13090036741, 10, [(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (421987, 1)]⟩,
    ⟨3819663927398918131021, 6, [(2, 2), (3, 2), (5, 1), (19, 1), (113, 1), (755057, 1), (13090036741, 1)]⟩,
    ⟨1125266252156850182658904441386709967, 5, [(2, 1), (3373, 1), (43670061551, 1), (3819663927398918131021, 1)]⟩,
    ⟨15778400344354997994418419698270088123916926905054652752758194827714659, 2, [(2, 1), (3, 1), (53, 1), (475709467, 1), (92691255082156974996979, 1), (1125266252156850182658904441386709967, 1)]⟩,
    ⟨4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787, 2, [(2, 1), (3, 2), (11, 1), (23, 1), (47, 1), (10177, 1), (859267, 1), (52437899, 1), (2584487767265781317813, 1), (15778400344354997994418419698270088123916926905054652752758194827714659, 1)]⟩ ]

private theorem isPrime_two : IsPrime 2 :=
  ⟨by decide, fun d hd => by have := Nat.pos_of_dvd_of_pos hd (by decide); have := Nat.le_of_dvd (by decide) hd; omega⟩

private theorem isPrime_three : IsPrime 3 :=
  ⟨by decide, fun d hd => by
    have := Nat.pos_of_dvd_of_pos hd (by decide); have := Nat.le_of_dvd (by decide) hd
    if hd2 : d = 2 then subst hd2; obtain ⟨k, hk⟩ := hd; omega else omega⟩

private theorem pCerts_valid : checkPrattDAG [2, 3] pCerts = true := by decide +kernel

end Pratt

open Pratt in
/-- `p` is prime. -/
theorem p_prime : IsPrime p := by
  have hmem : p ∈ pCerts.map PrattCert.n := by decide
  obtain ⟨c, hc, hcn⟩ := List.mem_map.1 hmem
  rw [← hcn]
  refine checkPrattDAG_sound pCerts [2, 3] (fun q hq => ?_) pCerts_valid c hc
  cases hq with
  | head => exact isPrime_two
  | tail _ hTail => cases hTail with | head => exact isPrime_three | tail _ hNil => nomatch hNil

end Dsig.Bls12381
