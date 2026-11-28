import Dsig.Tooth

/-!
# `Dsig.Crypto.AkitaLatticePcs` — `R_{p61}` ring arithmetic, monomial-difference cofactors, two-transcript relaxed-SIS extraction (`Lean v4.36.0`)

Core-only (no Mathlib) statements for `crates/dsig-lattice-pcs`, `R_{p61} = Z_{p61}[X]/(X^64 + 1)`.

1. **Modulus.** `p61 = 127 · 2^54 + 1`.
   - `r_p61_splits_into_64_distinct_linear_slots`: the 64 odd powers of `psi61` are distinct roots
     of `X^64 + 1` modulo `p61` (a Boolean check on `powMod`).
   - `p61_prime`: the only divisors of `p61` are `1` and `p61`. Proved from the Proth witness
     `3^(127 · 2^53) ≡ -1 (mod p61)` (`p61_proth_witness`, 53 kernel squarings) and
     `order_forces_large_modulus` (an element whose `2^n`-th power is `-1` modulo `d > 2` has
     `2^(n+1)` distinct powers, so `2^(n+1) ≤ d`, by pigeonhole): every divisor `d ≥ 2` of `p61`
     is `≥ 2^54 > √p61`.
   - `p61_dvd_mul` (Euclid's lemma) and the two exact range zerochecks of `params.rs`:
     `ternary_weight_cubic_zero_iff` (`ColumnKind::Ternary`): for `w < p61`,
     `w (w - 1) (w + 1) ≡ 0 (mod p61)` iff `w ∈ {0, 1, p61 - 1}`; `bit_zerocheck_iff`
     (`ColumnKind::Bit`): `b (1 - b) ≡ 0 (mod p61)` iff `b ∈ {0, 1}`.
2. **Ring.** `RingZ = Fin 64 → Int` with `ringMul` the negacyclic convolution.
   - `ringMul_shift`: `a · b = Σ_i a_i · (X^i · b)`; `mulXPow_apply`: coefficients of `X^k · a` for
     all `k`; `mulXPow_64`: `X^64 = -1`; `ringMul_comm`, `ringMul_assoc`, bilinearity.
   - `monomial_diff_cofactor`: for all signed monomials `m1 ≠ m2` (`±X^e`, `e < 64`; 16256 ordered
     pairs), `g = monoCofactor m1 m2` satisfies `(m1 - m2) · g = 2` under `ringMul`, has
     coefficients in `{-1, 0, 1}` not all zero, and `‖g‖_1 ≤ 64`. The proof reduces to
     `(1 - X^D) · h_D = 2` for the 127 values `0 < D < 128` (`m1 - m2 = m1 (1 - X^D)` with
     `X^D = m2 / m1`), which the kernel checks coefficient by coefficient (`geomCofCheck_all`).
3. **Extraction and binding over the ring** (`A : Fin 12 → Fin m → RingZ`, congruence mod `p61`
   coefficientwise).
   - `extractOpening_valid`, `extractOpening_bounded`: two accepting transcripts
     `A z_i ≡ m_i · t + w`, `‖z_i‖_∞ ≤ β`, `m1 ≠ m2`, give `f = g · (z1 - z2)` with
     `A f ≡ 2 · t` and `‖f‖_∞ ≤ 2 · 64 · β`.
   - `extractOpening_no_wrap`: if `2 · 64 · β < p61`, a coefficient of `f` is `0 (mod p61)` iff it
     is `0`.
   - `extractRingBinding`, `extractRingBindingMod` (`Type`-valued): two slack-2 openings of the
     same `t` of norm `≤ B` agree (over `Z`, resp. modulo `q`) or yield `x = f - f'` with
     `A x ≡ 0`, `‖x‖_∞ ≤ 2B` and a named coefficient nonzero (over `Z`, resp. modulo `q`).
     `RelaxedRingOpening.eq_of_modEq` and `RingSisCollision.nonzero_mod` connect the two forms when
     `2B < q`, which for extracted openings is `4 · 64 · β < p61`.
   - These are algebraic reductions. No hardness assumption on Module-SIS is stated or used, and
     no probability of obtaining two accepting transcripts is computed here.
4. **Scalar model and bit-dot lifting.** `akitaFold_homomorphic`, `akitaFold_norm_bound`,
   `extractRelaxedBinding` work over scalar integer matrices (a `Z`-module, not the ring).
   `sparseBitDot_eq_dense_dot` and `z_to_fp61_bit_dot_no_wraparound` relate sparse, dense and
   `GF(2)` bit inner products. `subring4_ratProb_soundness_128bit` is the inequality
   `65536 · 2^128 ≤ 4097^12`.
5. **`#tooth` counterexamples**: `tooth_nonboolean_minus_one_passes_norm_fails_zerocheck`,
   `tooth_nonboolean_bit_forgery`, `tooth_unmasked_quotient_leaks_hamming_weight`,
   `tooth_rademacher_two_spike_wraps_mod_p61`, `tooth_wrapped_kernel_vector_without_no_wrap`,
   `tooth_binding_difference_wraps_under_single_no_wrap`.
-/

namespace Dsig.Crypto.AkitaLatticePcs

set_option autoImplicit false

/-! ## Section 1: `p61 = 2^61 - 2^54 + 1`, 64 Negacyclic Roots, `RatProb` -/

/-- The 61-bit Proth modulus `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`. -/
def p61 : Nat := 2287828610704211969

theorem p61_eq : p61 = 2 ^ 61 - 2 ^ 54 + 1 := by decide
theorem two_pow_54_dvd_p61_sub_one : 2 ^ 54 ∣ (p61 - 1) := ⟨127, by decide⟩

/-- Binary modular exponentiation `b^e mod m` by square-and-multiply with 64 rounds of fuel
    (exponents below `2^64`). -/
def powMod (b e m : Nat) : Nat :=
  let rec loop (fuel base exp acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        loop fuel' ((base * base) % m) (exp / 2) acc'
  loop 64 (b % m) e (1 % m)

/-- Primitive `128`-th root of unity `psi61 = 3^(127 * 2^47) mod p61`: the value of
    `Fp::two_adic_generator(7)` (`GENERATOR = 3`, `TWO_ADICITY = 54`) used by `ring64.rs`. -/
def psi61 : Nat := 29989445905543033

theorem psi61_pow64_eq_neg_one : powMod psi61 64 p61 = p61 - 1 := by decide
theorem psi61_pow128_eq_one : powMod psi61 128 p61 = 1 := by decide

/-- The 64 negacyclic NTT evaluation points `psi61^(2j + 1) mod p61` (`j = 0..63`). -/
def nttSlotRootNat (j : Nat) : Nat := powMod psi61 (2 * j + 1) p61

/-- Boolean check that every NTT slot root `α_j = psi61^(2j + 1)` satisfies
    `α_j^64 + 1 ≡ 0 (mod p61)` and that the 64 slot roots are pairwise distinct. -/
def allSlotsValidAndDistinct : Bool :=
  let idxs := List.range 64
  let allRoots := idxs.all (fun j => (powMod (nttSlotRootNat j) 64 p61 + 1) % p61 == 0)
  let pairwiseDistinct := idxs.all (fun i =>
    idxs.all (fun j => (Nat.beq i j) || !(Nat.beq (nttSlotRootNat i) (nttSlotRootNat j))))
  allRoots && pairwiseDistinct

theorem r_p61_splits_into_64_distinct_linear_slots : allSlotsValidAndDistinct = true := rfl

/-- Exact non-negative rational probability `num / den` (`0 < den`). -/
structure RatProb where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatProb

def le (p q : RatProb) : Prop := p.num * q.den ≤ q.num * p.den

theorem le_trans {p q r : RatProb} (hpq : le p q) (hqr : le q r) : le p r := by
  unfold le at *
  have hqPos := q.den_pos
  have h1 : (p.num * r.den) * q.den = (p.num * q.den) * r.den := by
    rw [Nat.mul_assoc, Nat.mul_comm r.den q.den, ← Nat.mul_assoc]
  have h2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by
    rw [Nat.mul_assoc, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
  have h3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by
    rw [Nat.mul_assoc, Nat.mul_comm q.den p.den, ← Nat.mul_assoc]
  have chain : (p.num * r.den) * q.den ≤ (r.num * p.den) * q.den :=
    calc (p.num * r.den) * q.den
      _ = (p.num * q.den) * r.den := h1
      _ ≤ (q.num * p.den) * r.den := Nat.mul_le_mul_right r.den hpq
      _ = (q.num * r.den) * p.den := h2
      _ ≤ (r.num * q.den) * p.den := Nat.mul_le_mul_right p.den hqr
      _ = (r.num * p.den) * q.den := h3
  rcases Nat.lt_or_ge (r.num * p.den) (p.num * r.den) with hgt | hab
  · exfalso
    have hm := Nat.mul_le_mul_right q.den (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hm
    omega
  · exact hab

end RatProb

/-- Cardinality `(4097^4)^3 = 4097^12` of `FOLD_LANES = 3` lanes of `Subring4Chal`
    (`4` coefficients in `[-FOLD_MAX_ABS, FOLD_MAX_ABS]`, `FOLD_MAX_ABS = 2048`; `sumcheck.rs`). -/
def subring4ThreeLaneCard : Nat := 4097 ^ 12

/-- Arithmetic fact: `r / 4097^12 ≤ 1 / 2^128` for all `r ≤ 65536`. -/
theorem subring4_ratProb_soundness_128bit (r : Nat) (hr : r ≤ 65536) :
    RatProb.le
      ⟨r, subring4ThreeLaneCard, by decide⟩
      ⟨1, 2 ^ 128, by decide⟩ := by
  unfold RatProb.le subring4ThreeLaneCard
  dsimp only
  have hBound : 65536 * (2 ^ 128) ≤ 4097 ^ 12 := by decide
  calc r * 2 ^ 128
    _ ≤ 65536 * 2 ^ 128 := Nat.mul_le_mul_right (2 ^ 128) hr
    _ ≤ 1 * 4097 ^ 12 := by rw [Nat.one_mul]; exact hBound

/-! ## Section 2: Primality of `p61` (Proth Certificate) and Ternary Norm-1 Weights -/

/-- Bounded search: either some `i < n` has `f i = v`, or none does. -/
theorem exists_or_forall_ne (f : Nat → Nat) (v : Nat) :
    ∀ n : Nat, (∃ i, i < n ∧ f i = v) ∨ (∀ i, i < n → f i ≠ v)
  | 0 => .inr (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 =>
    match exists_or_forall_ne f v n with
    | .inl ⟨i, hi, he⟩ => .inl ⟨i, Nat.lt_succ_of_lt hi, he⟩
    | .inr hAll =>
      if h : f n = v then .inl ⟨n, Nat.lt_succ_self n, h⟩
      else .inr (fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hAll i hlt
        · rw [heq]; exact h)

/-- Pigeonhole: `n + 1` values below `n` contain a repeat. -/
theorem pigeonhole : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) →
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, hf => by
    rcases exists_or_forall_ne f (f (n + 1)) (n + 1) with ⟨i, hi, he⟩ | hne
    · exact ⟨i, n + 1, hi, Nat.le_refl _, he⟩
    · let g : Nat → Nat := fun i => if f (n + 1) < f i then f i - 1 else f i
      have hg : ∀ i, i ≤ n → g i < n := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 := hf (n + 1) (Nat.le_refl _)
        have h3 := hne i (by omega)
        show (if f (n + 1) < f i then f i - 1 else f i) < n
        split <;> omega
      rcases pigeonhole n g hg with ⟨i, j, hij, hj, he⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have h3 := hne i (by omega)
      have h4 := hne j (by omega)
      have he' : (if f (n + 1) < f i then f i - 1 else f i) =
          (if f (n + 1) < f j then f j - 1 else f j) := he
      split at he' <;> split at he' <;> omega

/-- Every positive natural is a power of two times an odd number. -/
theorem two_adic_decomp : ∀ (fuel e : Nat), 0 < e → e ≤ fuel →
    ∃ s o, e = 2 ^ s * o ∧ o % 2 = 1
  | 0, _, h0, hf => absurd (Nat.lt_of_lt_of_le h0 hf) (Nat.lt_irrefl 0)
  | fuel + 1, e, h0, hf => by
    rcases Nat.mod_two_eq_zero_or_one e with hodd | hodd
    · rcases two_adic_decomp fuel (e / 2) (by omega) (by omega) with ⟨s, o, he, ho⟩
      refine ⟨s + 1, o, ?_, ho⟩
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 o, ← Nat.mul_assoc, ← he]
      omega
    · exact ⟨0, e, by simp, hodd⟩

theorem neg_one_sq_mod (d x : Nat) (hd : 2 ≤ d) (hx : x % d = d - 1) : x ^ 2 % d = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hx' : x % (k + 2) = k + 1 := hx
  have h : (k + 1) ^ 2 = 1 + (k + 2) * k := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.add_mul]; omega
  rw [Nat.pow_mod, hx', h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- An odd power of `-1 (mod d)` is `-1 (mod d)`. -/
theorem neg_one_pow_odd_mod (d x o : Nat) (hd : 2 ≤ d) (hx : x % d = d - 1) (ho : o % 2 = 1) :
    x ^ o % d = d - 1 := by
  have ho' : o = 2 * (o / 2) + 1 := by omega
  rw [ho', Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2), neg_one_sq_mod d x hd hx,
    Nat.one_pow, hx]
  have h1 : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- If `b^(2^n) ≡ -1 (mod d)` and `d > 2`, then `b^e ≢ 1 (mod d)` for every `0 < e < 2^(n+1)`. -/
theorem no_small_order (d b n e : Nat) (hd : 3 ≤ d) (hb : b ^ (2 ^ n) % d = d - 1)
    (he0 : 0 < e) (he : e < 2 ^ (n + 1)) : b ^ e % d ≠ 1 := by
  intro h1
  rcases two_adic_decomp e e he0 (Nat.le_refl e) with ⟨s, o, hso, ho⟩
  have hopos : 0 < o := by omega
  have hs : s ≤ n := by
    have h2 : 2 ^ s ≤ e := by rw [hso]; exact Nat.le_mul_of_pos_right _ hopos
    rcases Nat.lt_or_ge n s with hlt | hge
    · have h3 : 2 ^ (n + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hlt
      omega
    · exact hge
  have hsplit : e * 2 ^ (n - s) = 2 ^ n * o := by
    rw [hso, Nat.mul_assoc, Nat.mul_comm o, ← Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have hA : b ^ (e * 2 ^ (n - s)) % d = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, h1, Nat.one_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hB : b ^ (2 ^ n * o) % d = d - 1 := by
    rw [Nat.pow_mul]
    exact neg_one_pow_odd_mod d _ o (by omega) hb ho
  rw [hsplit, hB] at hA
  omega

/-- Order-counting bound: if `b^(2^n) ≡ -1 (mod d)` with `d > 2`, the `2^(n+1)` powers of `b` are
    pairwise distinct modulo `d`, hence `2^(n+1) ≤ d`. -/
theorem order_forces_large_modulus (d b n : Nat) (hd : 3 ≤ d) (hb : b ^ (2 ^ n) % d = d - 1) :
    2 ^ (n + 1) ≤ d := by
  apply Nat.le_of_not_lt
  intro hlt
  rcases pigeonhole d (fun i => b ^ i % d) (fun i _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, hj, he⟩
  have he : b ^ i % d = b ^ j % d := he
  have hone : b ^ (2 ^ (n + 1)) % d = 1 := by
    rw [Nat.pow_succ, Nat.pow_mul]
    exact neg_one_sq_mod d _ (by omega) hb
  have hi : i < 2 ^ (n + 1) := by omega
  -- multiply `b^i ≡ b^j` by `b^(2^(n+1) - i)`
  have hmul : b ^ (j - i) % d = 1 := by
    have e1 : b ^ (2 ^ (n + 1)) * b ^ (j - i) = b ^ j * b ^ (2 ^ (n + 1) - i) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have e2 : b ^ (2 ^ (n + 1)) = b ^ i * b ^ (2 ^ (n + 1) - i) := by
      rw [← Nat.pow_add]; congr 1; omega
    have e3 : b ^ (2 ^ (n + 1)) * b ^ (j - i) % d = b ^ (2 ^ (n + 1)) % d := by
      rw [e1, Nat.mul_mod, ← he, ← Nat.mul_mod, ← e2]
    rw [Nat.mul_mod, hone, Nat.one_mul, Nat.mod_mod] at e3
    exact e3
  exact no_small_order d b n (j - i) hd hb (by omega) (by omega) hmul

/-- Repeated squaring modulo `N`: `sqChain b N k = b^(2^k) mod N`. -/
def sqChain (b N : Nat) : Nat → Nat
  | 0 => b % N
  | k + 1 => (sqChain b N k) ^ 2 % N

theorem sqChain_eq (b N : Nat) : ∀ k, sqChain b N k = b ^ (2 ^ k) % N
  | 0 => by simp [sqChain]
  | k + 1 => by
    rw [sqChain, sqChain_eq b N k, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_succ]

/-- If the squaring chain of `b` modulo `N` reaches `-1` after `n` squarings, every divisor
    `d > 2` of `N` is at least `2^(n+1)`. -/
theorem chain_forces_large_divisor (N b n d : Nat) (hN : 0 < N) (hdvd : d ∣ N) (hd : 3 ≤ d)
    (hchain : sqChain b N n = N - 1) : 2 ^ (n + 1) ≤ d := by
  rcases hdvd with ⟨e, he⟩
  apply order_forces_large_modulus d b n hd
  have hmm : b ^ (2 ^ n) % N % d = b ^ (2 ^ n) % d := Nat.mod_mod_of_dvd _ ⟨e, he⟩
  rw [← hmm, ← sqChain_eq, hchain, he]
  have epos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, Nat.mul_zero] at he; omega
    · exact h0
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have : d * (e' + 1) - 1 = (d - 1) + d * e' := by rw [Nat.mul_succ]; omega
  rw [this, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Proth witness for `p61 = 127 * 2^54 + 1`: 53 squarings of `3^127` reach `-1 (mod p61)`,
    i.e. `3^((p61 - 1) / 2) ≡ -1 (mod p61)`. -/
theorem p61_proth_witness : sqChain (3 ^ 127) p61 53 = p61 - 1 := by decide +kernel

theorem p61_divisor_large (d : Nat) (hdvd : d ∣ p61) (hd : 2 ≤ d) : 2 ^ 54 ≤ d := by
  have hd3 : 3 ≤ d := by
    rcases Nat.lt_or_ge d 3 with h | h
    · have h2 : d = 2 := by omega
      rw [h2] at hdvd
      have : p61 % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      exact absurd this (by decide)
    · exact h
  exact chain_forces_large_divisor p61 (3 ^ 127) 53 d (by decide) hdvd hd3 p61_proth_witness

/-- `p61` is prime: its only divisors are `1` and itself. -/
theorem p61_prime (d : Nat) (hdvd : d ∣ p61) : d = 1 ∨ d = p61 := by
  rcases hdvd with ⟨e, he⟩
  have hd0 : d ≠ 0 := by
    intro h; rw [h, Nat.zero_mul] at he; exact absurd he (by decide)
  have he0 : e ≠ 0 := by
    intro h; rw [h, Nat.mul_zero] at he; exact absurd he (by decide)
  rcases Nat.lt_or_ge d 2 with h | h
  · left; omega
  · right
    rcases Nat.lt_or_ge e 2 with h' | h'
    · have : e = 1 := by omega
      rw [this, Nat.mul_one] at he; exact he.symm
    · have h1 := p61_divisor_large d ⟨e, he⟩ h
      have h2 := p61_divisor_large e ⟨d, by rw [he, Nat.mul_comm]⟩ h'
      have h3 : 2 ^ 54 * 2 ^ 54 ≤ d * e := Nat.mul_le_mul h1 h2
      rw [← he] at h3
      exact absurd h3 (by decide)

/-- Euclid's lemma for `p61`. -/
theorem p61_dvd_mul (a b : Nat) (h : p61 ∣ a * b) : p61 ∣ a ∨ p61 ∣ b := by
  rcases p61_prime (Nat.gcd p61 a) (Nat.gcd_dvd_left _ _) with h1 | h1
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · exact .inl (h1 ▸ Nat.gcd_dvd_right p61 a)

/-- **Ternary zerocheck (Ternary Bonsai norm-1 weights).** For a canonical field element
    `w < p61` (`ColumnKind::Ternary`), the cubic
    `w · (w - 1) · (w + 1)` vanishes in `F_{p61}` exactly for `w ∈ {0, 1, -1}`. Stated over `Nat` on
    canonical representatives, with the field element `w - 1` written as `w + p61 - 1` (no truncated
    subtraction: `w + p61 - 1 ≥ p61 - 1 ≥ 0`), which is how a prover computes it on reduced limbs.
    The forward direction is Euclid's lemma for `p61`, i.e. primality. -/
theorem ternary_weight_cubic_zero_iff (w : Nat) (hw : w < p61) :
    (w * (w + p61 - 1) * (w + 1)) % p61 = 0 ↔ (w = 0 ∨ w = 1 ∨ w = p61 - 1) := by
  have hp : p61 = 2287828610704211969 := rfl
  constructor
  · intro h
    rcases p61_dvd_mul _ _ (Nat.dvd_of_mod_eq_zero h) with h1 | ⟨k, hk⟩
    · rcases p61_dvd_mul _ _ h1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hp] at hk hw; omega
      · right; left; rw [hp] at hk hw; omega
    · right; right; rw [hp] at hk hw ⊢; omega
  · rintro (rfl | rfl | rfl)
    · simp
    · decide
    · decide

/-- **Bit zerocheck.** For a canonical field element `b < p61`, `b · (1 - b)` vanishes in
    `F_{p61}` exactly for `b ∈ {0, 1}` (`ColumnKind::Bit`). Over `Nat`, with the field element
    `1 - b` written as `1 + p61 - b`, which involves no truncation because `b < p61`. -/
theorem bit_zerocheck_iff (b : Nat) (hb : b < p61) :
    (b * (1 + p61 - b)) % p61 = 0 ↔ (b = 0 ∨ b = 1) := by
  have hp : p61 = 2287828610704211969 := rfl
  constructor
  · intro h
    rcases p61_dvd_mul _ _ (Nat.dvd_of_mod_eq_zero h) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hp] at hk hb; omega
    · right; rw [hp] at hk hb; omega
  · rintro (rfl | rfl)
    · simp
    · decide

/-! ## Section 3: The Ring `Z[X]/(X^64 + 1)` and Monomial-Difference Cofactors -/

/-- Element of `Z[X]/(X^64 + 1)` represented as 64 integer coefficients. -/
abbrev RingZ := Fin 64 → Int

def ringAdd (a b : RingZ) : RingZ := fun i => a i + b i
def ringSub (a b : RingZ) : RingZ := fun i => a i - b i
def ringScale (s : Int) (a : RingZ) : RingZ := fun i => s * a i

/-- Finite integer sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, Int.mul_add]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => (finSum_zero n).symm
  | m + 1, n, f => by
    simp only [finSum, finSum_comm m n, finSum_add]

theorem finSum_abs_bound : ∀ (r : Nat) (f : Fin r → Int) (B : Int),
    (∀ i : Fin r, -B ≤ f i ∧ f i ≤ B) →
    -(Int.ofNat r * B) ≤ finSum r f ∧ finSum r f ≤ Int.ofNat r * B
  | 0, _, B, _ => by
    have h : Int.ofNat 0 * B = 0 := Int.zero_mul B
    rw [h]
    exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | r + 1, f, B, hf => by
    have ih := finSum_abs_bound r (fun i => f i.castSucc) B (fun i => hf i.castSucc)
    have hLast := hf (Fin.last r)
    simp only [finSum]
    have hExpand : Int.ofNat (r + 1) * B = Int.ofNat r * B + B := by
      have : Int.ofNat (r + 1) = Int.ofNat r + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
    rw [hExpand]
    exact ⟨by omega, by omega⟩

private theorem abs_mul_bound {a b Ba Bb : Int}
    (ha : -Ba ≤ a ∧ a ≤ Ba) (hb : -Bb ≤ b ∧ b ≤ Bb) :
    -(Ba * Bb) ≤ a * b ∧ a * b ≤ Ba * Bb := by
  have hBb : 0 ≤ Bb := by omega
  cases a with
  | ofNat n =>
    have ha0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have h1 : Int.ofNat n * (-Bb) ≤ Int.ofNat n * b := Int.mul_le_mul_of_nonneg_left hb.1 ha0
    have h2 : Int.ofNat n * b ≤ Int.ofNat n * Bb := Int.mul_le_mul_of_nonneg_left hb.2 ha0
    have h3 : Int.ofNat n * Bb ≤ Ba * Bb := Int.mul_le_mul_of_nonneg_right ha.2 hBb
    have h4 : -(Ba * Bb) ≤ Int.ofNat n * (-Bb) := by
      rw [Int.mul_neg]
      exact Int.neg_le_neg h3
    exact ⟨Int.le_trans h4 h1, Int.le_trans h2 h3⟩
  | negSucc n =>
    let aPos : Int := Int.ofNat (n + 1)
    have hNegEq : Int.negSucc n = -aPos := rfl
    rw [hNegEq] at ha ⊢
    have haNeg : 0 ≤ aPos := Int.natCast_nonneg (n + 1)
    have haLe : aPos ≤ Ba := by
      have := Int.neg_le_neg ha.1
      rw [Int.neg_neg, Int.neg_neg] at this
      exact this
    have h1 : aPos * (-Bb) ≤ aPos * b := Int.mul_le_mul_of_nonneg_left hb.1 haNeg
    have h2 : aPos * b ≤ aPos * Bb := Int.mul_le_mul_of_nonneg_left hb.2 haNeg
    have h3 : aPos * Bb ≤ Ba * Bb := Int.mul_le_mul_of_nonneg_right haLe hBb
    have hLo : -(Ba * Bb) ≤ (-aPos) * b := by
      have t := Int.neg_le_neg (Int.le_trans h2 h3)
      rw [← Int.neg_mul aPos b] at t
      exact t
    have hHi : (-aPos) * b ≤ Ba * Bb := by
      have t := Int.neg_le_neg h1
      rw [Int.mul_neg, Int.neg_neg, ← Int.neg_mul] at t
      exact Int.le_trans t h3
    exact ⟨hLo, hHi⟩

theorem finSum_neg (n : Nat) (f : Fin n → Int) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  have h : (fun i : Fin n => f i * c) = (fun i : Fin n => c * f i) := by
    funext i; exact Int.mul_comm _ _
  rw [h, finSum_mul_left, Int.mul_comm]

theorem finSum_le : ∀ (n : Nat) (f g : Fin n → Int), (∀ i, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h => by
    have ih := finSum_le n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have hl := h (Fin.last n)
    simp only [finSum]
    omega

/-- A sum with a single selected index. -/
theorem finSum_single : ∀ (n : Nat) (f : Fin n → Int) (k : Nat),
    finSum n (fun i => if i.val = k then f i else 0) = if h : k < n then f ⟨k, h⟩ else 0
  | 0, _, k => by simp [finSum]
  | n + 1, f, k => by
    have ih := finSum_single n (fun i => f i.castSucc) k
    simp only [finSum]
    have ih' : finSum n (fun i : Fin n => if i.castSucc.val = k then f i.castSucc else 0) =
        if h : k < n then f (Fin.castSucc ⟨k, h⟩) else 0 := ih
    rw [ih']
    rcases Nat.lt_trichotomy k n with h | h | h
    · have h1 : ¬ ((Fin.last n).val = k) := by simp only [Fin.val_last]; omega
      rw [dite_eq_left h, ite_eq_right h1, dite_eq_left (by omega), Int.add_zero]; rfl
    · have h1 : (Fin.last n).val = k := by simp only [Fin.val_last]; omega
      rw [dite_eq_right (by omega), ite_eq_left h1, dite_eq_left (by omega), Int.zero_add]
      exact congrArg f (Fin.ext h1)
    · have h1 : ¬ ((Fin.last n).val = k) := by simp only [Fin.val_last]; omega
      rw [dite_eq_right (by omega), ite_eq_right h1, dite_eq_right (by omega), Int.add_zero]

/-! ### The ring `Z[X]/(X^64 + 1)`: negacyclic multiplication -/

def ringNeg (a : RingZ) : RingZ := fun i => -a i

/-- The constant polynomial `c`. -/
def ringConst (c : Int) : RingZ := fun i => if i.val = 0 then c else 0

/-- Multiplication by `X` in `Z[X]/(X^64 + 1)`: coefficients move up one place and the top
    coefficient wraps to the constant term with a sign flip (`X · X^63 = -1`). -/
def mulX (a : RingZ) : RingZ := fun i =>
  if i.val = 0 then -a ⟨63, by decide⟩
  else a ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Multiplication by `X^k`. -/
def mulXPow : Nat → RingZ → RingZ
  | 0, a => a
  | k + 1, a => mulX (mulXPow k a)

/-- Negacyclic convolution: the product in `Z[X]/(X^64 + 1)`. The term `a_i X^i · b_l X^l` lands on
    coefficient `i + l` when `i + l < 64` and on coefficient `i + l - 64` with a sign flip otherwise. -/
def ringMul (a b : RingZ) : RingZ := fun k =>
  finSum 64 (fun i => a i *
    (if h : i.val ≤ k.val then b ⟨k.val - i.val, by omega⟩
     else -b ⟨k.val + 64 - i.val, by omega⟩))

def idx64 (n : Nat) : Fin 64 := ⟨n % 64, Nat.mod_lt n (by decide)⟩

/-- Antiperiodic extension of a coefficient vector to all of `Nat`: `nega a (n + 64) = -nega a n`. -/
def nega (a : RingZ) (n : Nat) : Int :=
  if n / 64 % 2 = 0 then a (idx64 n) else -a (idx64 n)

private theorem eq_idx64 (i : Fin 64) (n : Nat) (h : i.val = n % 64) : i = idx64 n := Fin.ext h

theorem nega_mulX (a : RingZ) (n : Nat) : nega (mulX a) n = nega a (n + 127) := by
  rcases Decidable.em (n % 64 = 0) with h0 | h0
  · have hi : (⟨63, by decide⟩ : Fin 64) = idx64 (n + 127) :=
      eq_idx64 _ _ (by show 63 = (n + 127) % 64; omega)
    have hm : mulX a (idx64 n) = -a (idx64 (n + 127)) := by
      show (if n % 64 = 0 then _ else _) = _
      rw [ite_eq_left h0, hi]
    rcases Nat.mod_two_eq_zero_or_one (n / 64) with hp | hp
    · have hp' : ¬ ((n + 127) / 64 % 2 = 0) := by omega
      simp only [nega, ite_eq_left hp, ite_eq_right hp', hm]
    · have hp1 : ¬ (n / 64 % 2 = 0) := by omega
      have hp' : (n + 127) / 64 % 2 = 0 := by omega
      simp only [nega, ite_eq_right hp1, ite_eq_left hp', hm, Int.neg_neg]
  · have hm : mulX a (idx64 n) = a (idx64 (n + 127)) := by
      show (if n % 64 = 0 then _ else _) = _
      rw [ite_eq_right h0]
      exact congrArg a (eq_idx64 _ _ (by show n % 64 - 1 = (n + 127) % 64; omega))
    rcases Nat.mod_two_eq_zero_or_one (n / 64) with hp | hp
    · have hp' : (n + 127) / 64 % 2 = 0 := by omega
      simp only [nega, ite_eq_left hp, ite_eq_left hp', hm]
    · have hp1 : ¬ (n / 64 % 2 = 0) := by omega
      have hp' : ¬ ((n + 127) / 64 % 2 = 0) := by omega
      simp only [nega, ite_eq_right hp1, ite_eq_right hp', hm]

theorem nega_mulXPow (a : RingZ) : ∀ (k n : Nat), nega (mulXPow k a) n = nega a (n + 127 * k)
  | 0, n => rfl
  | k + 1, n => by
    show nega (mulX (mulXPow k a)) n = _
    rw [nega_mulX, nega_mulXPow a k]
    exact congrArg (nega a) (by omega)

theorem nega_val (a : RingZ) (j : Fin 64) : nega a j.val = a j := by
  have h : j.val / 64 % 2 = 0 := by omega
  have hi : idx64 j.val = j := (eq_idx64 j j.val (by omega)).symm
  simp only [nega, ite_eq_left h, hi]

/-- Explicit coefficients of `X^k · a`, for every `k`. -/
theorem mulXPow_apply (k : Nat) (a : RingZ) (j : Fin 64) :
    mulXPow k a j = nega a (j.val + 127 * k) := by
  rw [← nega_mulXPow, nega_val]

theorem nega_congr (a : RingZ) (n n' : Nat) (h1 : n % 128 = n' % 128) : nega a n = nega a n' := by
  have hi : idx64 n = idx64 n' := eq_idx64 _ _ (by show n % 64 = n' % 64; omega)
  rcases Nat.mod_two_eq_zero_or_one (n / 64) with hp | hp
  · have hp' : n' / 64 % 2 = 0 := by omega
    simp only [nega, ite_eq_left hp, ite_eq_left hp', hi]
  · have hp1 : ¬ (n / 64 % 2 = 0) := by omega
    have hp' : ¬ (n' / 64 % 2 = 0) := by omega
    simp only [nega, ite_eq_right hp1, ite_eq_right hp', hi]

theorem mulXPow_add (i k : Nat) (a : RingZ) : mulXPow (i + k) a = mulXPow i (mulXPow k a) := by
  funext j
  rw [mulXPow_apply, mulXPow_apply, nega_mulXPow]
  exact congrArg (nega a) (by omega)

/-- `X^64 = -1`. -/
theorem mulXPow_64 (a : RingZ) : mulXPow 64 a = ringNeg a := by
  funext j
  rw [mulXPow_apply]
  have hp : ¬ ((j.val + 127 * 64) / 64 % 2 = 0) := by omega
  have hi : idx64 (j.val + 127 * 64) = j := (eq_idx64 j _ (by omega)).symm
  simp only [nega, ite_eq_right hp, hi, ringNeg]

/-- `X^n` depends only on `n mod 128`. -/
theorem mulXPow_mod (n : Nat) (a : RingZ) : mulXPow n a = mulXPow (n % 128) a := by
  funext j
  rw [mulXPow_apply, mulXPow_apply]
  exact nega_congr a _ _ (by omega)

theorem mulXPow_128 (a : RingZ) : mulXPow 128 a = a := mulXPow_mod 128 a

/-- The `X^i`-shift written with the same case split as `ringMul`. -/
theorem mulXPow_coeff (b : RingZ) (i k : Fin 64) :
    mulXPow i.val b k =
      (if h : i.val ≤ k.val then b ⟨k.val - i.val, by omega⟩
       else -b ⟨k.val + 64 - i.val, by omega⟩) := by
  rw [mulXPow_apply]
  rcases Nat.lt_or_ge k.val i.val with h | h
  · have hp : ¬ ((k.val + 127 * i.val) / 64 % 2 = 0) := by omega
    rw [dite_eq_right (by omega)]
    simp only [nega, ite_eq_right hp]
    exact congrArg (fun x => -b x) (eq_idx64 _ _ (by show k.val + 64 - i.val = _; omega)).symm
  · have hp : (k.val + 127 * i.val) / 64 % 2 = 0 := by omega
    rw [dite_eq_left h]
    simp only [nega, ite_eq_left hp]
    exact congrArg b (eq_idx64 _ _ (by show k.val - i.val = _; omega)).symm

/-- `a · b = Σ_i a_i · (X^i · b)`. -/
theorem ringMul_shift (a b : RingZ) (k : Fin 64) :
    ringMul a b k = finSum 64 (fun i => a i * mulXPow i.val b k) := by
  show finSum 64 _ = finSum 64 _
  congr 1
  funext i
  rw [mulXPow_coeff]

/-! ### Linearity, commutativity, associativity -/

theorem nega_add (a b : RingZ) (n : Nat) : nega (ringAdd a b) n = nega a n + nega b n := by
  simp only [nega, ringAdd]; split <;> omega

theorem nega_sub (a b : RingZ) (n : Nat) : nega (ringSub a b) n = nega a n - nega b n := by
  simp only [nega, ringSub]; split <;> omega

theorem nega_scale (s : Int) (a : RingZ) (n : Nat) : nega (ringScale s a) n = s * nega a n := by
  simp only [nega, ringScale]; split
  · rfl
  · rw [Int.mul_neg]

theorem mulXPow_ringAdd (k : Nat) (a b : RingZ) :
    mulXPow k (ringAdd a b) = ringAdd (mulXPow k a) (mulXPow k b) := by
  funext j; simp only [ringAdd, mulXPow_apply, nega_add]

theorem mulXPow_ringSub (k : Nat) (a b : RingZ) :
    mulXPow k (ringSub a b) = ringSub (mulXPow k a) (mulXPow k b) := by
  funext j; simp only [ringSub, mulXPow_apply, nega_sub]

theorem mulXPow_ringScale (k : Nat) (s : Int) (a : RingZ) :
    mulXPow k (ringScale s a) = ringScale s (mulXPow k a) := by
  funext j; simp only [ringScale, mulXPow_apply, nega_scale]

theorem ringMul_add_right (a b c : RingZ) :
    ringMul a (ringAdd b c) = ringAdd (ringMul a b) (ringMul a c) := by
  funext k
  simp only [ringAdd, ringMul_shift, mulXPow_ringAdd, Int.mul_add, finSum_add]

theorem ringMul_sub_right (a b c : RingZ) :
    ringMul a (ringSub b c) = ringSub (ringMul a b) (ringMul a c) := by
  funext k
  simp only [ringSub, ringMul_shift, mulXPow_ringSub, Int.mul_sub, finSum_sub]

theorem ringMul_scale_right (s : Int) (a b : RingZ) :
    ringMul a (ringScale s b) = ringScale s (ringMul a b) := by
  funext k
  simp only [ringScale, ringMul_shift, mulXPow_ringScale, ← finSum_mul_left]
  congr 1; funext i
  rw [← Int.mul_assoc, Int.mul_comm (a i) s, Int.mul_assoc]

theorem ringMul_sub_left (a b c : RingZ) :
    ringMul (ringSub a b) c = ringSub (ringMul a c) (ringMul b c) := by
  funext k
  simp only [ringSub, ringMul_shift, Int.sub_mul, finSum_sub]

theorem ringMul_scale_left (s : Int) (a b : RingZ) :
    ringMul (ringScale s a) b = ringScale s (ringMul a b) := by
  funext k
  simp only [ringScale, ringMul_shift, ← finSum_mul_left, Int.mul_assoc]

theorem ringMul_zero_right (a : RingZ) : ringMul a (fun _ => 0) = fun _ => 0 := by
  have h : (fun _ => 0 : RingZ) = ringScale 0 (fun _ => 0) := by
    funext i; simp only [ringScale, Int.mul_zero]
  rw [h, ringMul_scale_right]
  funext k; simp only [ringScale, Int.zero_mul]

/-- Right-distributivity over finite sums. -/
theorem ringMul_finSum_right (a : RingZ) : ∀ (n : Nat) (f : Fin n → RingZ),
    ringMul a (fun k => finSum n (fun i => f i k)) = fun k => finSum n (fun i => ringMul a (f i) k)
  | 0, _ => ringMul_zero_right a
  | n + 1, f => by
    have ih := ringMul_finSum_right a n (fun i => f i.castSucc)
    have h : (fun k => finSum (n + 1) (fun i => f i k)) =
        ringAdd (fun k => finSum n (fun i => f i.castSucc k)) (f (Fin.last n)) := rfl
    rw [h, ringMul_add_right, ih]
    rfl

theorem ringMul_mulXPow_right (n : Nat) (a b : RingZ) :
    ringMul a (mulXPow n b) = mulXPow n (ringMul a b) := by
  funext k
  have hfun : ringMul a b = fun k' => finSum 64 (fun i => a i * mulXPow i.val b k') :=
    funext (ringMul_shift a b)
  rw [ringMul_shift, mulXPow_apply n (ringMul a b), hfun]
  have hn : nega (fun k' => finSum 64 (fun i => a i * mulXPow i.val b k')) (k.val + 127 * n) =
      finSum 64 (fun i => a i * nega (mulXPow i.val b) (k.val + 127 * n)) := by
    simp only [nega]
    split
    · rfl
    · rw [← finSum_neg]; congr 1; funext i; rw [Int.mul_neg]
  rw [hn]
  congr 1; funext i
  rw [← mulXPow_add, Nat.add_comm, mulXPow_add, mulXPow_apply]

/-- `X^i · 1` is the `i`-th basis vector. -/
theorem mulXPow_one (i k : Fin 64) :
    mulXPow i.val (ringConst 1) k = if i.val = k.val then 1 else 0 := by
  rw [mulXPow_apply]
  simp only [nega, ringConst, idx64]
  rcases Decidable.em ((k.val + 127 * i.val) / 64 % 2 = 0) with hp | hp <;>
    rcases Decidable.em ((k.val + 127 * i.val) % 64 = 0) with hz | hz <;>
    rcases Decidable.em (i.val = k.val) with hik | hik <;>
    first | omega | simp only [hp, hz, hik, ↓reduceIte]

theorem ringMul_one_right (a : RingZ) : ringMul a (ringConst 1) = a := by
  funext k
  rw [ringMul_shift]
  have h : (fun i : Fin 64 => a i * mulXPow i.val (ringConst 1) k) =
      (fun i : Fin 64 => if i.val = k.val then a i else 0) := by
    funext i; rw [mulXPow_one]; split <;> omega
  rw [h, finSum_single, dite_eq_left k.isLt]

theorem ringMul_comm (a b : RingZ) : ringMul a b = ringMul b a := by
  have hb : ringMul b a = ringMul b (fun k => finSum 64 (fun i =>
      ringScale (a i) (mulXPow i.val (ringConst 1)) k)) := by
    have h : a = fun k => finSum 64 (fun i => ringScale (a i) (mulXPow i.val (ringConst 1)) k) := by
      have h1 := ringMul_one_right a
      funext k
      have h2 := congrFun h1 k
      rw [ringMul_shift] at h2
      exact h2.symm
    exact congrArg (ringMul b) h
  rw [hb, ringMul_finSum_right]
  funext k
  rw [ringMul_shift]
  congr 1; funext i
  rw [ringMul_scale_right, ringMul_mulXPow_right, ringMul_one_right]
  rfl

/-- `a · (g · z) = g · (a · z)`. -/
theorem ringMul_left_comm (a g z : RingZ) :
    ringMul a (ringMul g z) = ringMul g (ringMul a z) := by
  have hz : ringMul a z = fun k => finSum 64 (fun i => ringScale (a i) (mulXPow i.val z) k) :=
    funext (ringMul_shift a z)
  rw [hz, ringMul_finSum_right]
  funext k
  rw [ringMul_shift]
  congr 1; funext i
  rw [ringMul_scale_right, ringMul_mulXPow_right]
  rfl

theorem ringMul_assoc (a b c : RingZ) : ringMul (ringMul a b) c = ringMul a (ringMul b c) := by
  rw [ringMul_comm (ringMul a b) c, ringMul_left_comm c a b, ringMul_comm c b]

theorem ringMul_const_left (c : Int) (b : RingZ) : ringMul (ringConst c) b = ringScale c b := by
  have h : ringConst c = ringScale c (ringConst 1) := by
    funext i; simp only [ringConst, ringScale]; split <;> omega
  rw [h, ringMul_scale_left, ringMul_comm, ringMul_one_right]

/-! ### Signed monomials `±X^e` -/

/-- A signed monomial `±X^e` with `e < 64`: `challenge.rs` `SignedMonomial { sign, exp }` with
    `pos = true` for `sign = +1` and `e = exp`. -/
structure SignedMonomial where
  pos : Bool
  e : Fin 64
  deriving DecidableEq

namespace SignedMonomial

def sign (m : SignedMonomial) : Int := if m.pos then 1 else -1

/-- `±X^e = X^exp` in the cyclic group `⟨X⟩` of order 128 (`X^64 = -1`). -/
def exp (m : SignedMonomial) : Nat := if m.pos then m.e.val else m.e.val + 64

theorem exp_lt (m : SignedMonomial) : m.exp < 128 := by
  unfold exp; split <;> omega

theorem exp_injective {m1 m2 : SignedMonomial} (h : m1.exp = m2.exp) : m1 = m2 := by
  cases m1 with | mk p1 e1 => cases m2 with | mk p2 e2 =>
  have h' : (if p1 = true then e1.val else e1.val + 64) =
      (if p2 = true then e2.val else e2.val + 64) := h
  cases p1 <;> cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h'
  · have : e1 = e2 := Fin.ext (by omega)
    rw [this]
  · omega
  · omega
  · have : e1 = e2 := Fin.ext h'
    rw [this]

end SignedMonomial

/-- The ring element `±X^e`. -/
def monoElem (m : SignedMonomial) : RingZ := fun i => if i.val = m.e.val then m.sign else 0

/-- The action of `±X^e` on a ring element: a signed negacyclic shift. -/
def monoMul (m : SignedMonomial) (a : RingZ) : RingZ := ringScale m.sign (mulXPow m.e.val a)

/-- Multiplying by the element `±X^e` is the signed shift. -/
theorem ringMul_monoElem (m : SignedMonomial) (a : RingZ) :
    ringMul (monoElem m) a = monoMul m a := by
  funext k
  rw [ringMul_shift]
  have h : (fun i : Fin 64 => monoElem m i * mulXPow i.val a k) =
      (fun i : Fin 64 => if i.val = m.e.val then m.sign * mulXPow i.val a k else 0) := by
    funext i; simp only [monoElem]; split
    · rfl
    · exact Int.zero_mul _
  rw [h, finSum_single, dite_eq_left m.e.isLt]
  rfl

theorem monoMul_eq_mulXPow (m : SignedMonomial) (a : RingZ) : monoMul m a = mulXPow m.exp a := by
  cases m with | mk p e =>
  cases p
  · show ringScale (-1) (mulXPow e.val a) = mulXPow (e.val + 64) a
    rw [Nat.add_comm, mulXPow_add, mulXPow_64]
    funext k; simp only [ringScale, ringNeg]; omega
  · show ringScale 1 (mulXPow e.val a) = mulXPow e.val a
    funext k; simp only [ringScale]; omega

/-! ### The cofactor of a monomial difference: `(m1 - m2) · g = 2` -/

/-- `2^v₂(D)` for `0 < D < 128`. -/
def cofStep (D : Nat) : Nat :=
  if D % 2 = 1 then 1 else if D % 4 = 2 then 2 else if D % 8 = 4 then 4
  else if D % 16 = 8 then 8 else if D % 32 = 16 then 16 else if D % 64 = 32 then 32 else 64

/-- Coefficient `j` of `h_D = 1 + u + u^2 + … + u^(k-1)` for `u = X^D`, `k = 64 / 2^v₂(D)` (the
    least `k` with `u^k = -1`), in closed form. With `s = 2^v₂(D)` and `D = s·o`, the exponents
    `i·D mod 128` run over multiples of `s`; coefficient `j` is hit by the unique
    `i ≡ (j/s)·o⁻¹ (mod 128/s)`, with sign `+` when `i < k` and `-` when `i ≥ k` (then
    `X^((i-k)·D) = X^(j+64) = -X^j`). Here `o⁻¹ = o^31 mod 128`. The properties this module relies on
    are those checked in `geomCof_spec`, not this description. -/
def geomCoef (D j : Nat) : Int :=
  if j % cofStep D = 0 then
    (if ((j / cofStep D) * ((D / cofStep D) ^ 31 % 128)) % (128 / cofStep D) < 64 / cofStep D
     then 1 else -1)
  else 0

def geomCof (D : Nat) : RingZ := fun j => geomCoef D j.val

/-- Coefficient `j` of `X^D · h_D`, in the form given by `mulXPow_apply`. -/
def geomShiftCoef (D j : Nat) : Int :=
  if (j + 127 * D) / 64 % 2 = 0 then geomCoef D ((j + 127 * D) % 64)
  else -geomCoef D ((j + 127 * D) % 64)

/-- Coefficientwise check, for one `D`, of `(1 - X^D) · h_D = 2`, `h_D ∈ {-1,0,1}^64` and
    `h_D(0) = 1`. -/
def geomCofCheck (D : Nat) : Bool :=
  (List.range 64).all (fun j =>
    decide (geomCoef D j - geomShiftCoef D j = if j = 0 then 2 else 0) &&
    decide (geomCoef D j = -1 ∨ geomCoef D j = 0 ∨ geomCoef D j = 1)) &&
  decide (geomCoef D 0 = 1)

theorem geomCofCheck_all : (List.range 128).all (fun D => D == 0 || geomCofCheck D) = true := by
  decide +kernel

/-- For `0 < D < 128`: `(1 - X^D) · h_D = 2`, every coefficient of `h_D` is in `{-1, 0, 1}`, and
    the constant coefficient is `1`. -/
theorem geomCof_spec (D : Nat) (h0 : 0 < D) (h1 : D < 128) :
    ringSub (geomCof D) (mulXPow D (geomCof D)) = ringConst 2 ∧
    (∀ j, geomCof D j = -1 ∨ geomCof D j = 0 ∨ geomCof D j = 1) ∧
    geomCof D ⟨0, by decide⟩ = 1 := by
  have h := List.all_eq_true.mp geomCofCheck_all D (List.mem_range.mpr h1)
  have hD : (D == 0) = false := by
    cases D with
    | zero => exact absurd h0 (Nat.lt_irrefl 0)
    | succ n => rfl
  rw [hD, Bool.false_or] at h
  simp only [geomCofCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  refine ⟨?_, fun j => (h.1 j.val j.isLt).2, h.2⟩
  funext j
  have hj := (h.1 j.val j.isLt).1
  show geomCof D j - mulXPow D (geomCof D) j = _
  rw [mulXPow_apply]
  exact hj

/-- Cofactor of `m1 - m2`: with `u = m2 / m1 = X^D`, `g = m1⁻¹ · (1 + u + … + u^(k-1))`. This is
    the specification of `SignedMonomial::diff_cofactor_for_two` in `challenge.rs`; the Rust
    routine computes its `g` by a different loop and is not itself modelled here. -/
def monoCofactor (m1 m2 : SignedMonomial) : RingZ :=
  mulXPow (128 - m1.exp) (geomCof ((m2.exp + (128 - m1.exp)) % 128))

/-- `ℓ₁` norm of a ring element. -/
def ringL1 (a : RingZ) : Int := finSum 64 (fun i => ((a i).natAbs : Int))

/-- **Monomial-difference cofactor.** For distinct signed monomials `m1 ≠ m2`, the element
    `g = monoCofactor m1 m2` satisfies `(m1 - m2) · g = 2` in `Z[X]/(X^64 + 1)`, has all
    coefficients in `{-1, 0, 1}` with at least one nonzero (`‖g‖_∞ = 1`), and `‖g‖_1 ≤ 64`. -/
theorem monomial_diff_cofactor (m1 m2 : SignedMonomial) (hne : m1 ≠ m2) :
    ringMul (ringSub (monoElem m1) (monoElem m2)) (monoCofactor m1 m2) = ringConst 2 ∧
    (∀ i, monoCofactor m1 m2 i = -1 ∨ monoCofactor m1 m2 i = 0 ∨ monoCofactor m1 m2 i = 1) ∧
    (∃ i, monoCofactor m1 m2 i ≠ 0) ∧
    ringL1 (monoCofactor m1 m2) ≤ 64 := by
  have he1 := m1.exp_lt
  have he2 := m2.exp_lt
  have hexp : m1.exp ≠ m2.exp := fun h => hne (SignedMonomial.exp_injective h)
  have hD0 : 0 < (m2.exp + (128 - m1.exp)) % 128 := by omega
  have hD1 : (m2.exp + (128 - m1.exp)) % 128 < 128 := by omega
  obtain ⟨hmul, hcoef, hzero⟩ := geomCof_spec _ hD0 hD1
  have hgc : ∀ i, monoCofactor m1 m2 i = -1 ∨ monoCofactor m1 m2 i = 0 ∨
      monoCofactor m1 m2 i = 1 := by
    intro i
    show mulXPow _ _ i = -1 ∨ mulXPow _ _ i = 0 ∨ mulXPow _ _ i = 1
    rw [mulXPow_apply]
    simp only [nega]
    have := hcoef (idx64 (i.val + 127 * (128 - m1.exp)))
    split <;> omega
  refine ⟨?_, hgc, ?_, ?_⟩
  · rw [ringMul_sub_left, ringMul_monoElem, ringMul_monoElem, monoMul_eq_mulXPow,
      monoMul_eq_mulXPow]
    show ringSub (mulXPow m1.exp (mulXPow (128 - m1.exp) _))
      (mulXPow m2.exp (mulXPow (128 - m1.exp) _)) = _
    rw [← mulXPow_add, ← mulXPow_add, mulXPow_mod (m2.exp + (128 - m1.exp)),
      show m1.exp + (128 - m1.exp) = 128 by omega, mulXPow_128]
    exact hmul
  · refine ⟨idx64 (128 - m1.exp), ?_⟩
    show mulXPow _ _ _ ≠ 0
    rw [mulXPow_apply]
    have hi : idx64 ((idx64 (128 - m1.exp)).val + 127 * (128 - m1.exp)) = ⟨0, by decide⟩ :=
      (eq_idx64 _ _ (by show 0 = ((128 - m1.exp) % 64 + 127 * (128 - m1.exp)) % 64; omega)).symm
    simp only [nega, hi, hzero]
    split <;> omega
  · have hb := finSum_abs_bound 64 (fun i => ((monoCofactor m1 m2 i).natAbs : Int)) 1
      (fun i => by have := hgc i; exact ⟨by omega, by omega⟩)
    have h64 : Int.ofNat 64 * 1 = 64 := rfl
    rw [h64] at hb
    exact hb.2

/-! ## Section 4: Scalar (`Z`-Module) Folding and Relaxed Binding -/

/-- Scalar integer matrix `A : Fin κ → Fin m → Int`. This section is a `Z`-module model (one
    scalar per entry); the ring model with negacyclic multiplication is Section 5. -/
abbrev SlotMat (κ m : Nat) := Fin κ → Fin m → Int
abbrev SlotVec (m : Nat) := Fin m → Int

def matVec (κ m : Nat) (A : SlotMat κ m) (w : SlotVec m) : SlotVec κ :=
  fun r => finSum m (fun j => A r j * w j)

def vecAdd {m : Nat} (u v : SlotVec m) : SlotVec m := fun j => u j + v j
def vecSub {m : Nat} (u v : SlotVec m) : SlotVec m := fun j => u j - v j
def vecScale {m : Nat} (c : Int) (u : SlotVec m) : SlotVec m := fun j => c * u j

theorem matVec_scale (κ m : Nat) (A : SlotMat κ m) (c : Int) (w : SlotVec m) :
    matVec κ m A (vecScale c w) = vecScale c (matVec κ m A w) := by
  funext r
  simp only [matVec, vecScale]
  have h : (fun j : Fin m => A r j * (c * w j)) = (fun j : Fin m => c * (A r j * w j)) := by
    funext j; rw [← Int.mul_assoc, Int.mul_comm (A r j) c, Int.mul_assoc]
  rw [h, finSum_mul_left]

theorem matVec_add (κ m : Nat) (A : SlotMat κ m) (u v : SlotVec m) :
    matVec κ m A (vecAdd u v) = vecAdd (matVec κ m A u) (matVec κ m A v) := by
  funext r
  simp only [matVec, vecAdd, Int.mul_add, finSum_add]

theorem matVec_sub (κ m : Nat) (A : SlotMat κ m) (u v : SlotVec m) :
    matVec κ m A (vecSub u v) = vecSub (matVec κ m A u) (matVec κ m A v) := by
  funext r
  simp only [matVec, vecSub, Int.mul_sub, finSum_sub]

/-- Congruence of two integer vectors modulo `q`. -/
def VecModEq {m : Nat} (q : Int) (u v : SlotVec m) : Prop :=
  ∀ j : Fin m, (u j - v j) % q = 0

/-- Squared Euclidean `l_2` norm of an integer witness vector. -/
def vecNormSq {m : Nat} (w : SlotVec m) : Int :=
  finSum m (fun j => w j * w j)

/-- `l_∞` bound predicate `∀ j, |w j| ≤ B`. -/
def VecInfBounded {m : Nat} (B : Int) (w : SlotVec m) : Prop :=
  ∀ j : Fin m, -B ≤ w j ∧ w j ≤ B

/-- Scalar folding of `r` slices `w_0, ..., w_{r-1}` along challenges `c_0, ..., c_{r-1}`:
    `w* = ∑ c_i w_i`. `akitaFold_homomorphic` gives `A w* = ∑ c_i (A w_i)` and
    `akitaFold_norm_bound` gives `‖w*‖_∞ ≤ r · B_c · B_w`. -/
def foldSlices (r m : Nat) (c : Fin r → Int) (w : Fin r → SlotVec m) : SlotVec m :=
  fun j => finSum r (fun i => c i * w i j)

theorem akitaFold_homomorphic (κ r m : Nat) (A : SlotMat κ m)
    (c : Fin r → Int) (w : Fin r → SlotVec m) :
    matVec κ m A (foldSlices r m c w) =
      foldSlices r κ c (fun i => matVec κ m A (w i)) := by
  funext row
  simp only [matVec, foldSlices]
  have h1 : (fun j : Fin m => A row j * finSum r (fun i => c i * w i j)) =
      (fun j : Fin m => finSum r (fun i => c i * (A row j * w i j))) := by
    funext j
    rw [← finSum_mul_left]
    congr 1; funext i
    rw [← Int.mul_assoc, Int.mul_comm (A row j) (c i), Int.mul_assoc]
  have h2 : (fun i : Fin r => c i * finSum m (fun j => A row j * w i j)) =
      (fun i : Fin r => finSum m (fun j => c i * (A row j * w i j))) := by
    funext i; rw [finSum_mul_left]
  rw [h1, h2, finSum_comm]

theorem akitaFold_norm_bound (r m : Nat) (c : Fin r → Int) (w : Fin r → SlotVec m) (B_c B_w : Int)
    (hc : ∀ i, -B_c ≤ c i ∧ c i ≤ B_c) (hw : ∀ i, VecInfBounded B_w (w i)) :
    VecInfBounded (Int.ofNat r * (B_c * B_w)) (foldSlices r m c w) :=
  fun j => finSum_abs_bound r _ _ (fun i => abs_mul_bound (hc i) (hw i j))

/-- Scalar relaxed opening `(f, s)` of `t`: `A f ≡ s · t (mod q)` with `|f_j| ≤ B_f`, `0 < |s| ≤ B_s`. -/
structure RelaxedOpening (κ m : Nat) (q B_f B_s : Int) (A : SlotMat κ m) (t : SlotVec κ) where
  f : SlotVec m
  s : Int
  s_nonzero : s ≠ 0
  s_bounded : -B_s ≤ s ∧ s ≤ B_s
  f_bounded : VecInfBounded B_f f
  valid_eq : VecModEq q (matVec κ m A f) (vecScale s t)

/-- Scalar collision witness: `A x ≡ 0 (mod q)`, `x ≠ 0` over `Z`, `‖x‖_∞ ≤ B_sis`. -/
structure SisCollision (κ m : Nat) (q B_sis : Int) (A : SlotMat κ m) where
  x : SlotVec m
  idx_nonzero : Fin m
  coord_nonzero : x idx_nonzero ≠ 0
  short : VecInfBounded B_sis x
  kernel_mod_q : VecModEq q (matVec κ m A x) (fun _ => 0)

/-- Zero test on `Int` by constructor match. -/
def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

private theorem isZeroInt_true_iff : ∀ x : Int, isZeroInt x = true ↔ x = 0
  | .ofNat 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ofNat (_ + 1) => ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | .negSucc _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-- Search for a nonzero coordinate of an integer vector. -/
def findNonZeroCoord : (m : Nat) → (v : SlotVec m) →
    ({ j : Fin m // v j ≠ 0 } ⊕ { _u : Unit // ∀ j : Fin m, v j = 0 })
  | 0, _ => .inr ⟨(), fun j => Fin.elim0 j⟩
  | m + 1, v =>
    match h : isZeroInt (v (Fin.last m)) with
    | true =>
      match findNonZeroCoord m (fun i => v i.castSucc) with
      | .inl ⟨i, hi⟩ => .inl ⟨i.castSucc, hi⟩
      | .inr ⟨(), hAll⟩ =>
        .inr ⟨(), fun j => Fin.lastCases ((isZeroInt_true_iff _).mp h) hAll j⟩
    | false =>
      .inl ⟨Fin.last m, fun hz => by rw [(isZeroInt_true_iff _).mpr hz] at h; contradiction⟩

/-- Scalar relaxed binding: two relaxed openings `(f₁, s₁)`, `(f₂, s₂)` of `t` under a scalar
    matrix `A` either satisfy `s₂ · f₁ = s₁ · f₂` coordinatewise, or `x = s₂ f₁ - s₁ f₂` is nonzero
    over `Z` with `A x ≡ 0 (mod q)` and `‖x‖_∞ ≤ B_s2 · B_f1 + B_s1 · B_f2`. The ring version for
    slack-2 openings is `extractRingBinding`. -/
def extractRelaxedBinding {κ m : Nat} {q B_f1 B_s1 B_f2 B_s2 : Int}
    (A : SlotMat κ m) (t : SlotVec κ)
    (o₁ : RelaxedOpening κ m q B_f1 B_s1 A t)
    (o₂ : RelaxedOpening κ m q B_f2 B_s2 A t) :
    { _u : Unit // ∀ j : Fin m, o₂.s * o₁.f j = o₁.s * o₂.f j } ⊕
      SisCollision κ m q (B_s2 * B_f1 + B_s1 * B_f2) A :=
  let xSis : SlotVec m := vecSub (vecScale o₂.s o₁.f) (vecScale o₁.s o₂.f)
  match findNonZeroCoord m xSis with
  | .inr ⟨(), hZero⟩ =>
    .inl ⟨(), fun j => by
      have hj := hZero j
      simp only [xSis, vecSub, vecScale] at hj
      exact Int.eq_of_sub_eq_zero hj⟩
  | .inl ⟨j₀, hj₀⟩ =>
    .inr {
      x := xSis
      idx_nonzero := j₀
      coord_nonzero := hj₀
      short := fun j => by
        have b1 := abs_mul_bound o₂.s_bounded (o₁.f_bounded j)
        have b2 := abs_mul_bound o₁.s_bounded (o₂.f_bounded j)
        simp only [xSis, vecSub, vecScale]
        refine ⟨?_, ?_⟩
        · have nb2 : -(B_s1 * B_f2) ≤ -(o₁.s * o₂.f j) := Int.neg_le_neg b2.2
          have s := Int.add_le_add b1.1 nb2
          rwa [← Int.neg_add, ← Int.sub_eq_add_neg] at s
        · have nb2 : -(o₁.s * o₂.f j) ≤ B_s1 * B_f2 := by
            have t := Int.neg_le_neg b2.1; rwa [Int.neg_neg] at t
          have s := Int.add_le_add b1.2 nb2
          rwa [← Int.sub_eq_add_neg] at s
      kernel_mod_q := fun r => by
        have hLin : matVec κ m A xSis r - 0 =
            o₂.s * (matVec κ m A o₁.f r - (vecScale o₁.s t) r) -
            o₁.s * (matVec κ m A o₂.f r - (vecScale o₂.s t) r) := by
          have hMv := congrFun (matVec_sub κ m A (vecScale o₂.s o₁.f) (vecScale o₁.s o₂.f)) r
          have hS1 := congrFun (matVec_scale κ m A o₂.s o₁.f) r
          have hS2 := congrFun (matVec_scale κ m A o₁.s o₂.f) r
          simp only [xSis]
          rw [hMv]
          dsimp only [vecSub]
          rw [hS1, hS2]
          dsimp only [vecScale]
          rw [Int.mul_sub, Int.mul_sub]
          have hComm : o₂.s * (o₁.s * t r) = o₁.s * (o₂.s * t r) := by
            rw [← Int.mul_assoc, Int.mul_comm o₂.s o₁.s, Int.mul_assoc]
          rw [hComm]
          omega
        rw [hLin]
        have d1 : q ∣ (matVec κ m A o₁.f r - (vecScale o₁.s t) r) :=
          Int.dvd_of_emod_eq_zero (o₁.valid_eq r)
        have d2 : q ∣ (matVec κ m A o₂.f r - (vecScale o₂.s t) r) :=
          Int.dvd_of_emod_eq_zero (o₂.valid_eq r)
        rcases d1 with ⟨k1, hk1⟩
        rcases d2 with ⟨k2, hk2⟩
        rw [hk1, hk2]
        have hFactor : o₂.s * (q * k1) - o₁.s * (q * k2) = q * (o₂.s * k1 - o₁.s * k2) := by
          rw [← Int.mul_assoc o₂.s q k1, Int.mul_comm o₂.s q, Int.mul_assoc q o₂.s k1,
              ← Int.mul_assoc o₁.s q k2, Int.mul_comm o₁.s q, Int.mul_assoc q o₁.s k2,
              ← Int.mul_sub]
        rw [hFactor, Int.mul_emod_right]
    }

/-! ## Section 5: Two-Transcript Relaxed-SIS Extraction and Binding over `R = Z[X]/(X^64 + 1)` mod `p61` -/

/-- Commitment matrix over the ring, `κ` rows and `m` columns. -/
abbrev RMat (κ m : Nat) := Fin κ → Fin m → RingZ
/-- Vector of ring elements. -/
abbrev RVec (m : Nat) := Fin m → RingZ

/-- `A · z` with the negacyclic ring product: row `r` is `Σ_j A[r][j] · z[j]`. -/
def rMatVec {κ m : Nat} (A : RMat κ m) (z : RVec m) : RVec κ :=
  fun r k => finSum m (fun j => ringMul (A r j) (z j) k)

/-- Coefficientwise congruence modulo `q` of two ring vectors. -/
def RVecModEq {κ : Nat} (q : Int) (u v : RVec κ) : Prop :=
  ∀ r k, (u r k - v r k) % q = 0

/-- `‖z‖_∞ ≤ B` over all coefficients of all entries. -/
def RVecInfBounded {m : Nat} (B : Int) (z : RVec m) : Prop :=
  ∀ j k, -B ≤ z j k ∧ z j k ≤ B

/-- Module rank of the commitment matrix (`SIS_RANK = 12` in `params.rs`). The proofs
    below do not depend on its value; it fixes the shape of the headline statements. -/
def sisRank : Nat := 12

theorem rMatVec_ringMul {κ m : Nat} (A : RMat κ m) (g : RingZ) (z : RVec m) :
    rMatVec A (fun j => ringMul g (z j)) = fun r => ringMul g (rMatVec A z r) := by
  funext r
  show (fun k => finSum m (fun j => ringMul (A r j) (ringMul g (z j)) k)) =
    ringMul g (fun k => finSum m (fun j => ringMul (A r j) (z j) k))
  rw [ringMul_finSum_right]
  funext k; congr 1; funext j
  rw [ringMul_left_comm]

theorem rMatVec_sub {κ m : Nat} (A : RMat κ m) (z1 z2 : RVec m) :
    rMatVec A (fun j => ringSub (z1 j) (z2 j)) =
      fun r => ringSub (rMatVec A z1 r) (rMatVec A z2 r) := by
  funext r k
  simp only [rMatVec, ringMul_sub_right, ringSub, finSum_sub]

/-- Multiplication by a fixed ring element preserves coefficientwise congruence modulo `q`. -/
theorem ringMul_modEq (q : Int) (g u v : RingZ) (h : ∀ k, (u k - v k) % q = 0) (k : Fin 64) :
    (ringMul g u k - ringMul g v k) % q = 0 := by
  have hs : ringSub u v = ringScale q (fun i => (u i - v i) / q) := by
    funext i
    show u i - v i = q * ((u i - v i) / q)
    have hdiv := Int.mul_ediv_add_emod (u i - v i) q
    rw [h i, Int.add_zero] at hdiv
    exact hdiv.symm
  have he : ringMul g u k - ringMul g v k =
      q * ringMul g (fun i => (u i - v i) / q) k := by
    have h1 := congrFun (ringMul_sub_right g u v) k
    rw [hs, ringMul_scale_right] at h1
    exact h1.symm
  rw [he]
  exact Int.mul_emod_right _ _

/-- A signed shift preserves a coefficient bound. -/
theorem mulXPow_bounded (B : Int) (a : RingZ) (h : ∀ k, -B ≤ a k ∧ a k ≤ B) (n : Nat)
    (k : Fin 64) : -B ≤ mulXPow n a k ∧ mulXPow n a k ≤ B := by
  rw [mulXPow_apply]
  have := h (idx64 (k.val + 127 * n))
  simp only [nega]
  split <;> constructor <;> omega

/-- `‖g · z‖_∞ ≤ ‖g‖_1 · ‖z‖_∞`. -/
theorem ringMul_l1_bound (B : Int) (g z : RingZ) (h : ∀ k, -B ≤ z k ∧ z k ≤ B) (k : Fin 64) :
    -(ringL1 g * B) ≤ ringMul g z k ∧ ringMul g z k ≤ ringL1 g * B := by
  rw [ringMul_shift]
  have hterm : ∀ i : Fin 64,
      -(((g i).natAbs : Int) * B) ≤ g i * mulXPow i.val z k ∧
        g i * mulXPow i.val z k ≤ ((g i).natAbs : Int) * B :=
    fun i => abs_mul_bound ⟨by omega, by omega⟩ (mulXPow_bounded B z h i.val k)
  have hup := finSum_le 64 _ (fun i => ((g i).natAbs : Int) * B) (fun i => (hterm i).2)
  have hlo := finSum_le 64 (fun i => -(((g i).natAbs : Int) * B)) _ (fun i => (hterm i).1)
  rw [finSum_mul_right] at hup
  rw [finSum_neg, finSum_mul_right] at hlo
  exact ⟨hlo, hup⟩

/-- The action of a signed monomial preserves a coefficient bound (`‖m · a‖_∞ = ‖a‖_∞`). -/
theorem monoMul_bounded (B : Int) (m : SignedMonomial) (a : RingZ)
    (h : ∀ k, -B ≤ a k ∧ a k ≤ B) (k : Fin 64) : -B ≤ monoMul m a k ∧ monoMul m a k ≤ B := by
  rw [monoMul_eq_mulXPow]
  exact mulXPow_bounded B a h _ k

/-- `g · (m1 · t - m2 · t) = 2 · t` for the cofactor `g` of `m1 - m2`. -/
theorem monoCofactor_cancels (m1 m2 : SignedMonomial) (hne : m1 ≠ m2) (t : RingZ) :
    ringMul (monoCofactor m1 m2) (ringSub (monoMul m1 t) (monoMul m2 t)) = ringScale 2 t := by
  rw [← ringMul_monoElem, ← ringMul_monoElem, ← ringMul_sub_left, ringMul_left_comm,
    ← ringMul_assoc, (monomial_diff_cofactor m1 m2 hne).1, ringMul_const_left]

/-- The witness extracted from two transcripts: `f = g · (z1 - z2)`, entrywise, with `g` the
    cofactor of the challenge difference `m1 - m2`. -/
def extractOpening {m : Nat} (m1 m2 : SignedMonomial) (z1 z2 : RVec m) : RVec m :=
  fun j => ringMul (monoCofactor m1 m2) (ringSub (z1 j) (z2 j))

/-- **Two-transcript extraction, verification equation.** Two accepting transcripts with the same
    first message `w` and commitment `t`, distinct challenges `m1 ≠ m2` and responses `z1, z2`
    satisfying `A z_i ≡ m_i · t + w (mod p61)` give `A f ≡ 2 · t (mod p61)` for
    `f = extractOpening m1 m2 z1 z2`: a relaxed opening of `t` with slack `2`. -/
theorem extractOpening_valid {m : Nat} (A : RMat sisRank m) (t w : RVec sisRank)
    (m1 m2 : SignedMonomial) (hne : m1 ≠ m2) (z1 z2 : RVec m)
    (h1 : RVecModEq (p61 : Int) (rMatVec A z1) (fun r => ringAdd (monoMul m1 (t r)) (w r)))
    (h2 : RVecModEq (p61 : Int) (rMatVec A z2) (fun r => ringAdd (monoMul m2 (t r)) (w r))) :
    RVecModEq (p61 : Int) (rMatVec A (extractOpening m1 m2 z1 z2))
      (fun r => ringScale 2 (t r)) := by
  intro r k
  have hA : rMatVec A (extractOpening m1 m2 z1 z2) r =
      ringMul (monoCofactor m1 m2) (ringSub (rMatVec A z1 r) (rMatVec A z2 r)) :=
    (congrFun (rMatVec_ringMul A (monoCofactor m1 m2) (fun j => ringSub (z1 j) (z2 j))) r).trans
      (congrArg (ringMul (monoCofactor m1 m2)) (congrFun (rMatVec_sub A z1 z2) r))
  show (rMatVec A (extractOpening m1 m2 z1 z2) r k - ringScale 2 (t r) k) % (p61 : Int) = 0
  rw [hA, ← monoCofactor_cancels m1 m2 hne (t r)]
  apply ringMul_modEq
  intro k'
  have a1 : (rMatVec A z1 r k' - (monoMul m1 (t r) k' + w r k')) % (p61 : Int) = 0 := h1 r k'
  have a2 : (rMatVec A z2 r k' - (monoMul m2 (t r) k' + w r k')) % (p61 : Int) = 0 := h2 r k'
  have e : ringSub (rMatVec A z1 r) (rMatVec A z2 r) k' -
        ringSub (monoMul m1 (t r)) (monoMul m2 (t r)) k' =
      (rMatVec A z1 r k' - (monoMul m1 (t r) k' + w r k')) -
        (rMatVec A z2 r k' - (monoMul m2 (t r) k' + w r k')) := by
    simp only [ringSub]; omega
  rw [e]
  exact Int.emod_eq_zero_of_dvd
    (Int.dvd_sub (Int.dvd_of_emod_eq_zero a1) (Int.dvd_of_emod_eq_zero a2))

/-- **Two-transcript extraction, norm.** With `‖z_i‖_∞ ≤ β`, the extracted `f = g · (z1 - z2)`
    has `‖f‖_∞ ≤ ‖g‖_1 · 2β ≤ 2 · 64 · β`. -/
theorem extractOpening_bounded {m : Nat} (m1 m2 : SignedMonomial) (hne : m1 ≠ m2) (β : Int)
    (z1 z2 : RVec m) (hz1 : RVecInfBounded β z1) (hz2 : RVecInfBounded β z2) :
    RVecInfBounded (2 * 64 * β) (extractOpening m1 m2 z1 z2) := by
  intro j k
  have hl1 := (monomial_diff_cofactor m1 m2 hne).2.2.2
  have hb := ringMul_l1_bound (2 * β) (monoCofactor m1 m2) (ringSub (z1 j) (z2 j))
    (fun k' => by
      have := hz1 j k'
      have := hz2 j k'
      simp only [ringSub]
      exact ⟨by omega, by omega⟩) k
  have hβ : 0 ≤ 2 * β := by
    have := hz1 j k
    omega
  have hmul : ringL1 (monoCofactor m1 m2) * (2 * β) ≤ 64 * (2 * β) :=
    Int.mul_le_mul_of_nonneg_right hl1 hβ
  show -(2 * 64 * β) ≤ ringMul (monoCofactor m1 m2) (ringSub (z1 j) (z2 j)) k ∧
    ringMul (monoCofactor m1 m2) (ringSub (z1 j) (z2 j)) k ≤ 2 * 64 * β
  exact ⟨by omega, by omega⟩

/-- A relaxed opening of `t` with slack `2`: `A f ≡ 2 · t (mod q)` and `‖f‖_∞ ≤ B`. -/
structure RelaxedRingOpening {κ m : Nat} (q B : Int) (A : RMat κ m) (t : RVec κ) where
  f : RVec m
  bounded : RVecInfBounded B f
  valid : RVecModEq q (rMatVec A f) (fun r => ringScale 2 (t r))

/-- The relaxed opening produced by two accepting transcripts with distinct signed-monomial
    challenges: slack `2`, norm bound `2 · 64 · β`. -/
def twoTranscriptOpening {m : Nat} (A : RMat sisRank m) (t w : RVec sisRank)
    (m1 m2 : SignedMonomial) (hne : m1 ≠ m2) (β : Int) (z1 z2 : RVec m)
    (hz1 : RVecInfBounded β z1) (hz2 : RVecInfBounded β z2)
    (h1 : RVecModEq (p61 : Int) (rMatVec A z1) (fun r => ringAdd (monoMul m1 (t r)) (w r)))
    (h2 : RVecModEq (p61 : Int) (rMatVec A z2) (fun r => ringAdd (monoMul m2 (t r)) (w r))) :
    RelaxedRingOpening (p61 : Int) (2 * 64 * β) A t where
  f := extractOpening m1 m2 z1 z2
  bounded := extractOpening_bounded m1 m2 hne β z1 z2 hz1 hz2
  valid := extractOpening_valid A t w m1 m2 hne z1 z2 h1 h2

/-- A short nonzero (over `Z`) vector in the kernel of `A` modulo `q`, with a named nonzero
    coefficient. Whether it is nonzero modulo `q` is a separate matter: see
    `RingSisCollision.nonzero_mod` and `tooth_wrapped_kernel_vector_without_no_wrap`. -/
structure RingSisCollision {κ m : Nat} (q B : Int) (A : RMat κ m) where
  x : RVec m
  j : Fin m
  k : Fin 64
  coord_nonzero : x j k ≠ 0
  short : RVecInfBounded B x
  kernel_mod_q : RVecModEq q (rMatVec A x) (fun _ _ => 0)

/-- Search for a nonzero coefficient of a ring vector. -/
def findNonZeroRing : (m : Nat) → (v : RVec m) →
    ({ p : Fin m × Fin 64 // v p.1 p.2 ≠ 0 } ⊕ { _u : Unit // ∀ j k, v j k = 0 })
  | 0, _ => .inr ⟨(), fun j => Fin.elim0 j⟩
  | m + 1, v =>
    match findNonZeroCoord 64 (v (Fin.last m)) with
    | .inl ⟨k, hk⟩ => .inl ⟨(Fin.last m, k), hk⟩
    | .inr ⟨(), hLast⟩ =>
      match findNonZeroRing m (fun i => v i.castSucc) with
      | .inl ⟨p, hp⟩ => .inl ⟨(p.1.castSucc, p.2), hp⟩
      | .inr ⟨(), hAll⟩ => .inr ⟨(), fun j => Fin.lastCases hLast hAll j⟩

/-- The difference of two relaxed openings of the same `t`, packaged as a collision once a
    nonzero coefficient is named: `A (f - f') ≡ 2t - 2t = 0 (mod q)` and `‖f - f'‖_∞ ≤ 2B`. -/
def diffCollision {κ m : Nat} {q B : Int} (A : RMat κ m) (t : RVec κ)
    (o₁ o₂ : RelaxedRingOpening q B A t) (j : Fin m) (k : Fin 64)
    (hne : o₁.f j k - o₂.f j k ≠ 0) : RingSisCollision q (2 * B) A where
  x := fun j => ringSub (o₁.f j) (o₂.f j)
  j := j
  k := k
  coord_nonzero := hne
  short := fun j k => by
    have := o₁.bounded j k
    have := o₂.bounded j k
    show -(2 * B) ≤ o₁.f j k - o₂.f j k ∧ o₁.f j k - o₂.f j k ≤ 2 * B
    exact ⟨by omega, by omega⟩
  kernel_mod_q := fun r k => by
    have e := congrFun (congrFun (rMatVec_sub A o₁.f o₂.f) r) k
    have a1 : (rMatVec A o₁.f r k - ringScale 2 (t r) k) % q = 0 := o₁.valid r k
    have a2 : (rMatVec A o₂.f r k - ringScale 2 (t r) k) % q = 0 := o₂.valid r k
    show (rMatVec A (fun j => ringSub (o₁.f j) (o₂.f j)) r k - 0) % q = 0
    rw [e]
    have e' : ringSub (rMatVec A o₁.f r) (rMatVec A o₂.f r) k - 0 =
        (rMatVec A o₁.f r k - ringScale 2 (t r) k) -
          (rMatVec A o₂.f r k - ringScale 2 (t r) k) := by
      simp only [ringSub]; omega
    rw [e']
    exact Int.emod_eq_zero_of_dvd
      (Int.dvd_sub (Int.dvd_of_emod_eq_zero a1) (Int.dvd_of_emod_eq_zero a2))

/-- **Binding from relaxed openings, over `Z`.** Two relaxed openings `f, f'` of the same
    commitment `t` (slack `2`, norm `≤ B`) either agree coefficientwise, or `x = f - f'` is nonzero
    over `Z` with `A x ≡ 0 (mod q)` and `‖x‖_∞ ≤ 2B`. With `B = 2 · 64 · β` from
    `twoTranscriptOpening` the collision norm bound is `4 · 64 · β`. -/
def extractRingBinding {κ m : Nat} {q B : Int} (A : RMat κ m) (t : RVec κ)
    (o₁ o₂ : RelaxedRingOpening q B A t) :
    { _u : Unit // ∀ j k, o₁.f j k = o₂.f j k } ⊕ RingSisCollision q (2 * B) A :=
  match findNonZeroRing m (fun j => ringSub (o₁.f j) (o₂.f j)) with
  | .inr ⟨(), hZero⟩ => .inl ⟨(), fun j k => Int.eq_of_sub_eq_zero (hZero j k)⟩
  | .inl ⟨p, hp⟩ => .inr (diffCollision A t o₁ o₂ p.1 p.2 hp)

/-- **Binding from relaxed openings, modulo `q`.** Two relaxed openings of the same `t` either
    agree modulo `q` in every coefficient, or `x = f - f'` has a named coefficient that is nonzero
    modulo `q`, with `A x ≡ 0 (mod q)` and `‖x‖_∞ ≤ 2B`: a short kernel vector of `A` that is
    nontrivial over `Z_q`. No norm hypothesis is needed for this form. -/
def extractRingBindingMod {κ m : Nat} {q B : Int} (A : RMat κ m) (t : RVec κ)
    (o₁ o₂ : RelaxedRingOpening q B A t) :
    { _u : Unit // ∀ j k, (o₁.f j k - o₂.f j k) % q = 0 } ⊕
      { c : RingSisCollision q (2 * B) A // c.x c.j c.k % q ≠ 0 } :=
  match findNonZeroRing m (fun j k => (o₁.f j k - o₂.f j k) % q) with
  | .inr ⟨(), hZero⟩ => .inl ⟨(), hZero⟩
  | .inl ⟨p, hp⟩ =>
    .inr ⟨diffCollision A t o₁ o₂ p.1 p.2 (fun h0 => hp (by
      show (o₁.f p.1 p.2 - o₂.f p.1 p.2) % q = 0
      rw [h0]
      exact Int.zero_emod q)), hp⟩

/-- No wrap-around below the modulus: an integer with `|v| ≤ B < q` is `0 (mod q)` only if it
    is `0`. -/
theorem short_emod_eq_zero_iff (q B v : Int) (hv : -B ≤ v ∧ v ≤ B) (hB : B < q) :
    v % q = 0 ↔ v = 0 := by
  constructor
  · intro h
    rcases Int.dvd_of_emod_eq_zero h with ⟨c, hc⟩
    rcases Int.lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have hq : q * c ≤ q * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · rw [hc, hc0, Int.mul_zero]
    · have hq : q * 1 ≤ q * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  · intro h
    rw [h]
    exact Int.zero_emod q

/-- **No-wrap for the extracted opening.** Under the no-wrap condition `2 · 64 · β < p61`, a
    coefficient of the extracted `f` vanishes modulo `p61` exactly when it vanishes over `Z`:
    the reduction of `f` to `R_{p61}` loses no coefficient. -/
theorem extractOpening_no_wrap {m : Nat} (m1 m2 : SignedMonomial) (hne : m1 ≠ m2) (β : Int)
    (z1 z2 : RVec m) (hz1 : RVecInfBounded β z1) (hz2 : RVecInfBounded β z2)
    (hNoWrap : 2 * 64 * β < (p61 : Int)) (j : Fin m) (k : Fin 64) :
    extractOpening m1 m2 z1 z2 j k % (p61 : Int) = 0 ↔ extractOpening m1 m2 z1 z2 j k = 0 :=
  short_emod_eq_zero_iff _ _ _ (extractOpening_bounded m1 m2 hne β z1 z2 hz1 hz2 j k) hNoWrap

/-- **Agreement modulo `q` is agreement over `Z` below half the modulus.** If `2B < q`, two
    relaxed openings of norm `≤ B` that agree modulo `q` are equal. For openings from
    `twoTranscriptOpening` (`B = 2 · 64 · β`) the condition reads `4 · 64 · β < p61`; the weaker
    `2 · 64 · β < p61` does not suffice (`tooth_binding_difference_wraps_under_single_no_wrap`). -/
theorem RelaxedRingOpening.eq_of_modEq {κ m : Nat} {q B : Int} {A : RMat κ m} {t : RVec κ}
    (o₁ o₂ : RelaxedRingOpening q B A t) (hB : 2 * B < q)
    (h : ∀ j k, (o₁.f j k - o₂.f j k) % q = 0) (j : Fin m) (k : Fin 64) :
    o₁.f j k = o₂.f j k := by
  have b1 := o₁.bounded j k
  have b2 := o₂.bounded j k
  exact Int.eq_of_sub_eq_zero
    ((short_emod_eq_zero_iff q (2 * B) _ ⟨by omega, by omega⟩ hB).mp (h j k))

/-- **A collision below the modulus is a nontrivial kernel vector modulo `q`.** If the collision
    norm bound is below `q`, its named coefficient is nonzero modulo `q`. For the collisions of
    `extractRingBinding` at `B = 2 · 64 · β` this requires `4 · 64 · β < q`, twice the no-wrap
    bound that suffices for a single opening (`tooth_binding_difference_wraps_under_single_no_wrap`). -/
theorem RingSisCollision.nonzero_mod {κ m : Nat} {q B : Int} {A : RMat κ m}
    (c : RingSisCollision q B A) (hB : B < q) : c.x c.j c.k % q ≠ 0 :=
  fun h => c.coord_nonzero ((short_emod_eq_zero_iff q B _ (c.short c.j c.k) hB).mp h)

/-! ## Section 6: Pay-Per-Nonzero Sparsity, `Z -> Fp61` Bit-Dot Lifting, `#tooth` Falsifiers -/

/-- Pay-per-nonzero addition-only bit commitment (`0` muls on `1`s, `0` work on `0`s). -/
def sparseBitDot : (m : Nat) → (Fin m → Int) → (Fin m → Bool) → Int
  | 0, _, _ => 0
  | m + 1, col, bits =>
    sparseBitDot m (fun j => col j.castSucc) (fun j => bits j.castSucc) +
      (if bits (Fin.last m) then col (Fin.last m) else 0)

/-- **Pay-Per-Nonzero Equivalence Theorem (`sparseBitDot_eq_dense_dot`)**:
    Adding `A[r, j]` only at `bits j = true` (`0` multiplications!) equals the full matrix-vector
    product `∑_j A[r, j] * (bits j ? 1 : 0)`. -/
theorem sparseBitDot_eq_dense_dot : ∀ (m : Nat) (col : Fin m → Int) (bits : Fin m → Bool),
    sparseBitDot m col bits =
      finSum m (fun j => col j * (if bits j then 1 else 0))
  | 0, _, _ => rfl
  | m + 1, col, bits => by
    simp only [sparseBitDot, finSum, sparseBitDot_eq_dense_dot m]
    cases bits (Fin.last m) <;> simp

def b2n : Bool → Nat
  | false => 0
  | true => 1

/-- Boolean inner product over `Nat` (lifted into `Fp61` via `% p61`) vs `GF(2)` XOR inner product. -/
def natBitDot : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | e :: es, b :: bs => b2n (e && b) + natBitDot es bs

def gf2BitDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | e :: es, b :: bs => xor (e && b) (gf2BitDot es bs)

theorem natBitDot_le_length : ∀ (es bs : List Bool), natBitDot es bs ≤ es.length
  | [], _ => Nat.zero_le 0
  | _ :: es, [] => Nat.zero_le (es.length + 1)
  | e :: es, b :: bs => by
    simp only [natBitDot, List.length_cons]
    have ih := natBitDot_le_length es bs
    cases e <;> cases b <;> simp [b2n] <;> omega

private theorem add_b2n_mod2 (u v : Bool) (k : Nat) (hk : k % 2 = b2n v) :
    (b2n u + k) % 2 = b2n (xor u v) := by
  cases u <;> cases v <;> simp [b2n] at hk ⊢ <;> omega

theorem natBitDot_mod2_eq_gf2 : ∀ (es bs : List Bool),
    natBitDot es bs % 2 = b2n (gf2BitDot es bs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | e :: es, b :: bs => by
    simp only [natBitDot, gf2BitDot]
    exact add_b2n_mod2 (e && b) (gf2BitDot es bs) (natBitDot es bs) (natBitDot_mod2_eq_gf2 es bs)

/-- **Exact `Z -> Fp61` No-Wraparound Bit-Lifting Theorem (`z_to_fp61_bit_dot_no_wraparound`)**:
    Whenever `es.length < p61` (`N < p61`), the canonical `Fp61` inner product `(⟨e, b⟩ mod p61)`
    suffers ZERO modular wrap-around and its parity `% 2` equals the exact `GF(2)` inner product! -/
theorem z_to_fp61_bit_dot_no_wraparound (es bs : List Bool) (hNoWrap : es.length < p61) :
    ((natBitDot es bs) % p61) % 2 = b2n (gf2BitDot es bs) := by
  have hLt : natBitDot es bs < p61 := Nat.lt_of_le_of_lt (natBitDot_le_length es bs) hNoWrap
  rw [Nat.mod_eq_of_lt hLt]
  exact natBitDot_mod2_eq_gf2 es bs

/-- `#tooth` **1 (`tooth_nonboolean_minus_one_passes_norm_fails_zerocheck`)**:
    The non-boolean `{0, 1, -1}` witness `b = -1` satisfies `|b| ≤ 1` AND `b^2 ≤ 1` (passing both
    `l_∞` and `l_2` norm bounds!), yet evaluates `b * (1 - b) = -2 ≢ 0 (mod p61)`, proving that the
    degree-2 booleanity zerocheck `b(1 - b) = 0` is strictly load-bearing alongside norm checks! -/
#tooth tooth_nonboolean_minus_one_passes_norm_fails_zerocheck :
    ∃ b : Int, (-1 ≤ b ∧ b ≤ 1) ∧ (b * b ≤ 1) ∧ ((b * (1 - b)) % Int.ofNat p61 ≠ 0) :=
  ⟨-1, by decide⟩

/-- `#tooth` **2 (`tooth_nonboolean_bit_forgery`)**:
    Omitting the booleanity constraint `b_i * (1 - b_i) = 0` admits `b_0 = 2`, which has short squared
    norm `2^2 = 4 ≤ 16`, satisfies `(1 * 2) = 0 + 2 * 1` (forging parity `0` on a `1`-weight query!),
    despite `b_0 ≠ 0` and `b_0 ≠ 1`! -/
#tooth tooth_nonboolean_bit_forgery :
    ∃ (b q : Nat), b ≠ 0 ∧ b ≠ 1 ∧ b * b ≤ 16 ∧ (1 * b) % p61 = (0 + 2 * q) % p61 :=
  ⟨2, 1, by decide⟩

/-- `#tooth` **3 (`tooth_unmasked_quotient_leaks_hamming_weight`)**:
    Revealing the unmasked quotient `q = natBitDot e b / 2` in the clear breaks zero-knowledge:
    two private boolean witnesses `b₀ = [true, false, false, false]` and `b₁ = [true, true, true, false]`
    produce the EXACT same `GF(2)` evaluation (`true`) against `e = [true, true, true, true]`, yet
    leak distinct quotients `q₀ = 0 ≠ 1 = q₁`! -/
#tooth tooth_unmasked_quotient_leaks_hamming_weight :
    let e := [true, true, true, true]
    let b₀ := [true, false, false, false]
    let b₁ := [true, true, true, false]
    gf2BitDot e b₀ = gf2BitDot e b₁ ∧ (natBitDot e b₀ / 2) ≠ (natBitDot e b₁ / 2) := by
  decide

/-- `#tooth` **4 (`tooth_rademacher_two_spike_wraps_mod_p61`)**:
    Against pure Rademacher `{±1}^2` without zeros, the huge-norm two-spike vector
    `v = ((p61 - 1)/2, (p61 - 1)/2)` maps into `{-1, 0, +1} (mod p61)` under ALL FOUR `{±1}^2` signs,
    whereas ternary `{0, ±1}^2` (`(1, 0)`) catches `(p61 - 1)/2` cleanly! -/
#tooth tooth_rademacher_two_spike_wraps_mod_p61 :
    let P : Int := Int.ofNat p61
    let half : Int := (P - 1) / 2
    ((1 * half + 1 * half) % P = P - 1) ∧
    ((1 * half + (-1) * half) % P = 0) ∧
    (((-1) * half + 1 * half) % P = 0) ∧
    (((-1) * half + (-1) * half) % P = 1) ∧
    ((1 * half + 0 * half) % P = half) := by
  decide

/-- `#tooth` **5 (`tooth_wrapped_kernel_vector_without_no_wrap`)**:
    Without a norm bound below the modulus the collision structure carries no information: at
    bound `B = p61`, for every rank-12 matrix `A` the vector with single entry the constant
    polynomial `p61` is a "collision" (nonzero over `Z`, `A x ≡ 0`), yet every coefficient of it
    is `0 (mod p61)`. -/
#tooth tooth_wrapped_kernel_vector_without_no_wrap :
    ∀ A : RMat sisRank 1, ∃ c : RingSisCollision (p61 : Int) (p61 : Int) A,
      ∀ j k, c.x j k % (p61 : Int) = 0 :=
  fun A =>
    ⟨{ x := fun _ => ringConst (p61 : Int)
       j := ⟨0, by decide⟩
       k := ⟨0, by decide⟩
       coord_nonzero := by decide
       short := fun _ k => by
         show -(p61 : Int) ≤ (if k.val = 0 then (p61 : Int) else 0) ∧
           (if k.val = 0 then (p61 : Int) else 0) ≤ (p61 : Int)
         split <;> constructor <;> omega
       kernel_mod_q := fun r k => by
         have hc : ringConst (p61 : Int) = ringScale (p61 : Int) (ringConst 1) := by
           funext i; simp only [ringConst, ringScale]; split <;> omega
         show (finSum 1 (fun j => ringMul (A r j) (ringConst (p61 : Int)) k) - 0) % (p61 : Int) = 0
         rw [hc]
         simp only [ringMul_scale_right, ringScale, finSum, Int.zero_add, Int.sub_zero]
         exact Int.mul_emod_right _ _ },
     fun _ k => by
       show (if k.val = 0 then (p61 : Int) else 0) % (p61 : Int) = 0
       split
       · exact Int.emod_self
       · exact Int.zero_emod _⟩

/-- `#tooth` **6 (`tooth_binding_difference_wraps_under_single_no_wrap`)**:
    The single-opening no-wrap condition `2 · 64 · β < p61` does not keep the DIFFERENCE of two
    openings from wrapping: with `β = 127 · 2^47` (so `2 · 64 · β = p61 - 1`) the coefficients
    `f = (p61 + 1)/2` and `f' = -(p61 - 1)/2` both satisfy `|·| ≤ 2 · 64 · β`, differ over `Z`, and
    have `f - f' = p61 ≡ 0 (mod p61)`. A nontrivial collision needs `4 · 64 · β < p61`. -/
#tooth tooth_binding_difference_wraps_under_single_no_wrap :
    ∃ β f f' : Int, 2 * 64 * β < (p61 : Int) ∧
      (-(2 * 64 * β) ≤ f ∧ f ≤ 2 * 64 * β) ∧ (-(2 * 64 * β) ≤ f' ∧ f' ≤ 2 * 64 * β) ∧
      f ≠ f' ∧ (f - f') % (p61 : Int) = 0 :=
  ⟨17873661021126656, 1143914305352105985, -1143914305352105984, by decide⟩

/-! ## Section 7: Axiom Footprint -/

/-- info: 'Dsig.Crypto.AkitaLatticePcs.r_p61_splits_into_64_distinct_linear_slots' does not depend on any axioms -/
#guard_msgs in
#print axioms r_p61_splits_into_64_distinct_linear_slots

/-- info: 'Dsig.Crypto.AkitaLatticePcs.p61_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms p61_prime

/-- info: 'Dsig.Crypto.AkitaLatticePcs.p61_dvd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms p61_dvd_mul

/-- info: 'Dsig.Crypto.AkitaLatticePcs.ternary_weight_cubic_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ternary_weight_cubic_zero_iff

/-- info: 'Dsig.Crypto.AkitaLatticePcs.bit_zerocheck_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bit_zerocheck_iff

/-- info: 'Dsig.Crypto.AkitaLatticePcs.subring4_ratProb_soundness_128bit' does not depend on any axioms -/
#guard_msgs in
#print axioms subring4_ratProb_soundness_128bit

/-- info: 'Dsig.Crypto.AkitaLatticePcs.ringMul_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ringMul_comm

/-- info: 'Dsig.Crypto.AkitaLatticePcs.ringMul_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ringMul_assoc

/-- info: 'Dsig.Crypto.AkitaLatticePcs.monomial_diff_cofactor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms monomial_diff_cofactor

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractOpening_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractOpening_valid

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractOpening_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractOpening_bounded

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractOpening_no_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractOpening_no_wrap

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractRingBinding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractRingBinding

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractRingBindingMod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractRingBindingMod

/-- info: 'Dsig.Crypto.AkitaLatticePcs.RelaxedRingOpening.eq_of_modEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RelaxedRingOpening.eq_of_modEq

/-- info: 'Dsig.Crypto.AkitaLatticePcs.RingSisCollision.nonzero_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RingSisCollision.nonzero_mod

/-- info: 'Dsig.Crypto.AkitaLatticePcs.akitaFold_homomorphic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms akitaFold_homomorphic

/-- info: 'Dsig.Crypto.AkitaLatticePcs.akitaFold_norm_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms akitaFold_norm_bound

/-- info: 'Dsig.Crypto.AkitaLatticePcs.extractRelaxedBinding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractRelaxedBinding

/-- info: 'Dsig.Crypto.AkitaLatticePcs.z_to_fp61_bit_dot_no_wraparound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms z_to_fp61_bit_dot_no_wraparound

end Dsig.Crypto.AkitaLatticePcs
