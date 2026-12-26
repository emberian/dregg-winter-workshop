import Dsig.Piop.Core
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Bushel.SparseDealing` — Radix-2 NTT Shamir Evaluation, Lemma X Zero-Erasure Exchangeability & Exact Hypergeometric Survivor Bounds

Standalone mechanized security and algebraic correctness module for sub-quadratic sparse
self-selected dealing (`pqtr-sparse`):

1. **Exact Radix-2 NTT & Iterative Bit-Reversed FFT = Shamir / Horner Evaluation**
   (`ntt_eval_eq_shamir_eval`, `ntt_eval_eq_horner_eval`, `iterative_fft_eq_shamir_eval`,
   `coset_ntt_eval_eq_shamir_eval`):
   Over any `LawfulCommRing R` with a principal `2^k`-th root of unity `ω` (`ω^(2^(k-1)) = -1`),
   both recursive Cooley-Tukey `radix2Ntt` and the exact bit-reversed layer-by-layer `iterativeFft`
   evaluate every polynomial `c_0 + c_1 X + ... + c_{N-1} X^{N-1}` (`N = 2^k`) to exact Shamir /
   Horner evaluation `∑_{j < N} c_j · (ω^i)^j` at every seat `i < N`, and coefficient scaling
   `c_j ↦ c_j · shift^j` evaluates on the shifted coset `shift · ω^i` (covering 3-coset domains
   up to `n = 196,608` over `q = 268,369,921`).
2. **Concrete `Z_{268369921}` Instantiation & Non-Vacuous Witnesses**
   (`ZqSign`, `qSign_factorizations`, `omega32768_isRadix2Root`, `omega65536_isRadix2Root`,
   `witness_ntt8_eq_horner`):
   Kernel-verified `LawfulCommRing` instance for `q = 268,369,921 = 4095 · 2^16 + 1 = 8190 · 2^15 + 1`,
   exact primitive `2^15`-th and `2^16`-th roots of unity, and concrete 8-point evaluation witness.
3. **Lemma X Zero-Erasure Exchangeability Given Public Aggregate Sum**
   (`aggSum_perm_eq`, `jointWeight_perm_eq`, `sparse_sum_pointwise_exchangeable`,
   `sparse_sum_exchangeable`, `lazy_designation_survivor_absorbs`):
   Whenever an adaptive corruption mask `C` leaves uncorrupted honest dealers inside the qualified
   cohort `Qual`, permuting the uncorrupted honest dealers preserves both the public aggregate sum
   `S = ∑_{j ∈ Qual} φ_j` and exact i.i.d. probability weight. Summing over all finite-support
   assignments yields exact conditional-law equality (`condWeight ... u₁ val = condWeight ... u₂ val`)
   between any two uncorrupted honest dealers `u₁, u₂`, together with exact remainder absorption by
   any surviving uncorrupted dealer `u*` (zero randomness erasure).
4. **Exact Combinatorial & Rational Hypergeometric Survivor Bounds at `f < n / 3`**
   (`vandermonde_identity`, `anonymous_sortition_honest_survivor_bound`,
   `anonymous_sortition_128bit_survivor_bound`, `sparse_dealing_adaptive_zero_erasure_soundness`):
   Exact binomial coefficients, Vandermonde normalization `∑_j C(n - f, j) C(f, m - j) = C(n, m)`,
   exact exponential decay `3^m · C(f, m) ≤ C(n, m)` for every BFT committee `3 * f < n`,
   universal 128-bit security `2^128 · C(f, m) ≤ C(n, m)` for every `m ≥ 81`, and concrete
   non-vacuous witnesses at `(10, 4, 5)` and `(100000, 33333, 81)`.
5. **`Fft32` Table Conformance** (`fftLayer_twiddle_eq_fft32_table`, `witness_fft8_known_answer`):
   the twiddle `iterativeFft` uses at layer `len = 2^s`, butterfly `j`, is the table entry
   `ω^(j · n / (2 · len))` that `Fft32::new` stores at index `len + j`, and the 8-point transform
   of `samplePoly8` is fixed to the values the Rust test
   `fft32_matches_the_mechanized_transform_on_the_shared_known_answer` checks on both code paths.
6. **Censored Inclusion** (`censored_inclusion_honest_survivors`,
   `censored_inclusion_zero_erasure_soundness`): whichever tickets an adversarial proposer admits,
   `mMin` admitted with at most `c` corrupt eligible holders leaves `mMin - c` honest dealers,
   and with `c < mMin` one of them absorbs the aggregate with zero erasure.
7. **Rank-Prefix Closed Cuts** (`certified_cut_rank_closed`,
   `rank_prefix_cut_contains_lowest_honest`, `rank_closed_cut_128bit_survivor`): a cut voted by
   more than `f` validators, each refusing a cut that omits a seen ticket ranking below one of its
   members, contains every disseminated honest ticket below its highest member; such a cut of
   size at least `m` contains every honest seat among the `m` lowest-ranked seats; and the
   `m`-subsets of seats lying inside a corrupt set of size at most `f` are exactly `C(|corrupt|, m)`
   of `C(n, m)` (`countMasks_subset_card`, `countMasks_card`), at most a `2^-128` fraction for
   `m ≥ 81`. The cohort floor against a censoring proposer is therefore the uncensored `81`.
8. **Exact Binomial Tail** (`binTailW_chernoff`): the moment-generating bound
   `Pr[Bin(f, a/b) ≥ k] · θ^k ≤ ((b - a)/b + (a/b) θ)^f` in natural-number arithmetic, with
   kernel-checked `2^-123` certificates at the exact `n = 100,000` sortition thresholds
   (`p_sort = threshold_u128 / 2^128`) for the dealer cap (`witness_dealer_cap_tail_100k`) and for
   the corrupt winners of the censored-leader fallback
   (`witness_censored_leader_corrupt_tail_100k`).
9. **Exact Point Masses** (`binTailW_geometric`, `binTailW_tail_of_point_certificate`,
   `binTailW_lower_of_certificate`): the tail from `k` is at most `t / (t - s)` times the point
   mass at `k` when consecutive point masses there have ratio at most `s / t < 1`, and the lower
   tail is the exact sum of its point masses. With them the three tails at `n = 100,000` are
   kernel-checked to the full `2^-128` at the exact thresholds: more than `674` winners
   (`witness_dealer_cap_tail_100k_128bit`), fewer than `81` winners among the `66,667` honest
   seats (`witness_honest_floor_tail_100k_128bit`), and `1,389` or more corrupt winners in the
   censored-leader fallback (`witness_censored_leader_corrupt_tail_100k_128bit`).
-/

namespace PanZk.Bushel.SparseDealing

open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Ring Powers, Finite Sums, Horner & Shamir Evaluation -/

section RingAlgebra

variable {R : Type} [CommRingOps R]

/-- Nonnegative integer power `a^k` in any ring. -/
def rpow (a : R) : Nat → R
  | 0 => one
  | k + 1 => mul (rpow a k) a

/-- Structurally recursive binary exponentiation `a^k` (for instant kernel reduction on `2^14`, `2^15`). -/
def rpowBin (a : R) : Nat → Nat → R
  | 0, _ => one
  | _ + 1, 0 => one
  | f + 1, k =>
    let half := rpowBin a f (k / 2)
    let sq := mul half half
    if k % 2 = 0 then sq else mul sq a

/-- Finite sum `∑_{i < n} f i` over `Fin n`. -/
def rsum : (n : Nat) → (Fin n → R) → R
  | 0, _ => zero
  | n + 1, f => add (rsum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Horner evaluation of a lowest-degree-first coefficient list `[c_0, c_1, ..., c_{d}]` at `x`:
`c_0 + x * (c_1 + x * (...))`. -/
def hornerEval : List R → R → R
  | [], _ => zero
  | c :: cs, x => add c (mul x (hornerEval cs x))

/-- Direct Shamir polynomial evaluation `∑_{j < n} c_j * x^j`. -/
def shamirEval (n : Nat) (c : Fin n → R) (x : R) : R :=
  rsum n (fun j => mul (c j) (rpow x j.val))

end RingAlgebra

section RingLaws

variable {R : Type} [LawfulCommRing R]

@[simp] theorem rpow_zero (a : R) : rpow a 0 = one := rfl

@[simp] theorem rpow_succ (a : R) (k : Nat) : rpow a (k + 1) = mul (rpow a k) a := rfl

@[simp] theorem rpow_one (a : R) : rpow a 1 = a := one_mul a

theorem rpow_add (a : R) (m n : Nat) : rpow a (m + n) = mul (rpow a m) (rpow a n) := by
  induction n with
  | zero => rw [Nat.add_zero, rpow_zero, mul_one]
  | succ n ih =>
    rw [Nat.add_succ, rpow_succ, rpow_succ, ih, mul_assoc]

theorem rpow_mul (a : R) (m n : Nat) : rpow a (m * n) = rpow (rpow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, rpow_zero, rpow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow_succ]

theorem rpow_mul_distrib (a b : R) (k : Nat) :
    rpow (mul a b) k = mul (rpow a k) (rpow b k) := by
  induction k with
  | zero => simp [rpow_zero, one_mul]
  | succ k ih =>
    rw [rpow_succ, rpow_succ, rpow_succ, ih]
    field_alg

theorem rpow_two (a : R) : rpow a 2 = mul a a := by
  rw [show (2 : Nat) = 1 + 1 from rfl, rpow_succ, rpow_one]

theorem neg_one_mul_neg_one : mul (neg (one : R)) (neg one) = one := by
  field_alg

theorem rpowBin_eq_rpow (a : R) : ∀ (f k : Nat), k < 2 ^ f → rpowBin a f k = rpow a k := by
  intro f
  induction f with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  | succ f ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ m =>
      simp only [rpowBin]
      have hhalf : (m + 1) / 2 < 2 ^ f := by rw [Nat.pow_succ] at hk; omega
      rw [ih ((m + 1) / 2) hhalf]
      by_cases heven : (m + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hdecomp : m + 1 = (m + 1) / 2 + (m + 1) / 2 := by omega
        conv => rhs; rw [hdecomp]
        rw [rpow_add]
      · simp only [heven, ↓reduceIte]
        have hdecomp : m + 1 = ((m + 1) / 2 + (m + 1) / 2) + 1 := by omega
        conv => rhs; rw [hdecomp]
        rw [rpow_succ, rpow_add]

@[simp] theorem rsum_zero (f : Fin 0 → R) : rsum 0 f = zero := rfl

theorem rsum_succ (n : Nat) (f : Fin (n + 1) → R) :
    rsum (n + 1) f = add (rsum n (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

theorem rsum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rsum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem rsum_add (n : Nat) (f g : Fin n → R) :
    rsum n (fun i => add (f i) (g i)) = add (rsum n f) (rsum n g) := by
  induction n with
  | zero => exact (add_zero zero).symm
  | succ n ih =>
    simp only [rsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    field_alg

theorem rsum_mul_left (n : Nat) (a : R) (f : Fin n → R) :
    mul a (rsum n f) = rsum n (fun i => mul a (f i)) := by
  induction n with
  | zero => exact mul_zero a
  | succ n ih =>
    simp only [rsum, left_distrib, ih (fun i => f i.castSucc)]

theorem rsum_succ_zero (n : Nat) (f : Fin (n + 1) → R) :
    rsum (n + 1) f = add (f ⟨0, Nat.succ_pos n⟩) (rsum n (fun i => f i.succ)) := by
  induction n with
  | zero =>
    simp only [rsum, zero_add, add_zero]
    rfl
  | succ n ih =>
    rw [rsum_succ]
    rw [ih (fun i => f i.castSucc)]
    rw [rsum_succ]
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc = ⟨0, Nat.succ_pos (n + 1)⟩ := rfl
    have hlast : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := by
      ext; simp [Fin.last]
    have htail : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := by
      intro i; ext; simp
    rw [h0, hlast]
    have hcongr : rsum n (fun i => f i.succ.castSucc) = rsum n (fun i => f i.castSucc.succ) :=
      rsum_congr (fun i => congrArg f (htail i))
    rw [hcongr, add_assoc]

/-- Even/odd index split of a length-`2m` finite sum (the algebraic core of Cooley-Tukey). -/
theorem rsum_split_even_odd (m : Nat) (f : Fin (2 * m) → R) :
    rsum (2 * m) f =
      add (rsum m (fun j => f ⟨2 * j.val, by omega⟩))
          (rsum m (fun j => f ⟨2 * j.val + 1, by omega⟩)) := by
  induction m with
  | zero => exact (add_zero zero).symm
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    -- Peel the last two entries `2 * m` and `2 * m + 1`.
    have hstep : rsum (2 * (m + 1)) f =
        add (add (rsum (2 * m) (fun i => f ⟨i.val, by omega⟩))
                 (f ⟨2 * m, by omega⟩))
            (f ⟨2 * m + 1, by omega⟩) := by
      rfl
    rw [hstep, ih (fun i => f ⟨i.val, by omega⟩)]
    simp only [rsum_succ, Fin.val_last]
    field_alg

/-- Reindex a finite sum across a definitional/propositional length equality. -/
theorem rsum_cast {n m : Nat} (h : n = m) (f : Fin n → R) :
    rsum n f = rsum m (fun j => f ⟨j.val, h ▸ j.isLt⟩) := by
  cases h
  rfl

/-- Exact equality between Horner evaluation and direct Shamir power-sum evaluation. -/
theorem hornerEval_eq_shamirEval (n : Nat) (c : Fin n → R) (x : R) :
    hornerEval (List.ofFn c) x = shamirEval n c x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, hornerEval, ih (fun i => c i.succ)]
    unfold shamirEval
    rw [rsum_succ_zero, rpow_zero, mul_one, rsum_mul_left]
    congr 1
    apply rsum_congr
    intro i
    simp only [Fin.val_succ, rpow_succ]
    field_alg

/-- Polynomial even/odd decomposition: `P(x) = P_even(x²) + x · P_odd(x²)`. -/
theorem shamirEval_split_even_odd (m : Nat) (c : Fin (2 * m) → R) (x : R) :
    shamirEval (2 * m) c x =
      add (shamirEval m (fun j => c ⟨2 * j.val, by omega⟩) (mul x x))
          (mul x (shamirEval m (fun j => c ⟨2 * j.val + 1, by omega⟩) (mul x x))) := by
  unfold shamirEval
  rw [rsum_split_even_odd, rsum_mul_left]
  congr 1
  · apply rsum_congr
    intro j
    rw [rpow_mul, rpow_two]
  · apply rsum_congr
    intro j
    rw [rpow_succ, rpow_mul, rpow_two]
    field_alg

end RingLaws

/-! ## 2. Radix-2 NTT, Iterative Bit-Reversed FFT & `ntt_eval_eq_shamir_eval` -/

section Radix2Ntt

variable {R : Type} [CommRingOps R]

/-- Principal `2^k`-th root of unity condition (matching `Fft32::new`: `ω^(2^(k-1)) = -1`). -/
def IsRadix2Root : Nat → R → Prop
  | 0, ω => ω = one
  | m + 1, ω => rpow ω (2 ^ m) = neg one

/-- Recursive radix-2 Cooley-Tukey NTT over `Fin (2^k) → R`. -/
def radix2Ntt : (k : Nat) → R → (Fin (2 ^ k) → R) → (Fin (2 ^ k) → R)
  | 0, _, c => fun _ => c ⟨0, by decide⟩
  | m + 1, ω, c =>
    let half := 2 ^ m
    let ev := radix2Ntt m (mul ω ω) (fun j => c ⟨2 * j.val, by have := j.isLt; omega⟩)
    let od := radix2Ntt m (mul ω ω) (fun j => c ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
    fun i =>
      if h : i.val < half then
        add (ev ⟨i.val, h⟩) (mul (rpow ω i.val) (od ⟨i.val, h⟩))
      else
        sub (ev ⟨i.val - half, by have := i.isLt; simp only [Nat.pow_succ] at this; omega⟩)
            (mul (rpow ω (i.val - half))
                 (od ⟨i.val - half, by have := i.isLt; simp only [Nat.pow_succ] at this; omega⟩))

/-- Reverse the lowest `k` bits of `x` (matching `pqtr_arith::zq32::bit_reverse`). -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRev k (x / 2)

theorem bitRev_lt (k x : Nat) : bitRev k x < 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bitRev]
  | succ k ih =>
    unfold bitRev
    have h1 := ih (x / 2)
    have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hmod : x % 2 = 0
    · simp only [hmod, Nat.zero_mul, Nat.zero_add]; omega
    · have hmod1 : x % 2 = 1 := by omega
      simp only [hmod1, Nat.one_mul]; omega

theorem bitRev_two_mul (k b : Nat) : bitRev (k + 1) (2 * b) = bitRev k b := by
  have hmod : (2 * b) % 2 = 0 := by omega
  have hdiv : (2 * b) / 2 = b := by omega
  simp [bitRev, hmod, hdiv]

theorem bitRev_two_mul_add_one (k b : Nat) :
    bitRev (k + 1) (2 * b + 1) = 2 ^ k + bitRev k b := by
  have hmod : (2 * b + 1) % 2 = 1 := by omega
  have hdiv : (2 * b + 1) / 2 = b := by omega
  simp [bitRev, hmod, hdiv]

/-- One in-place butterfly layer `s` (`len = 2^s`, `2*len = 2^(s+1)`) of `Fft32::layers_portable`. -/
def fftLayer (k s : Nat) (hs : s < k) (ω : R) (a : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  fun idx =>
    let half := 2 ^ s
    let stride := 2 ^ (s + 1)
    let blk := idx.val / stride
    let pos := idx.val % stride
    let base := blk * stride
    let w_s := rpow ω (2 ^ (k - (s + 1)))
    have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
    have hpow_div : stride ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hs)
    have hblk_bound : base + stride ≤ 2 ^ k := by
      have hmul : (idx.val / stride + 1) * stride ≤ 2 ^ k := by
        rcases hpow_div with ⟨q, hq⟩
        have hlt_q : idx.val / stride < q := by
          have : idx.val < stride * q := by rw [← hq]; exact idx.isLt
          exact Nat.div_lt_of_lt_mul this
        have hle_q : idx.val / stride + 1 ≤ q := Nat.succ_le_of_lt hlt_q
        calc (idx.val / stride + 1) * stride
            ≤ q * stride := Nat.mul_le_mul_right stride hle_q
          _ = stride * q := Nat.mul_comm q stride
          _ = 2 ^ k := hq.symm
      simpa [base, Nat.add_mul] using hmul
    if hpos : pos < half then
      let x := a ⟨base + pos, by omega⟩
      let y := a ⟨base + pos + half, by
        have : stride = half + half := by simp only [stride, half, Nat.pow_succ]; omega
        omega⟩
      add x (mul (rpow w_s pos) y)
    else
      let j := pos - half
      have hj : j < half := by
        have hmod : pos < stride := Nat.mod_lt idx.val hstride_pos
        have : stride = half + half := by simp only [stride, half, Nat.pow_succ]; omega
        omega
      let x := a ⟨base + j, by omega⟩
      let y := a ⟨base + j + half, by
        have : stride = half + half := by simp only [stride, half, Nat.pow_succ]; omega
        omega⟩
      sub x (mul (rpow w_s j) y)

/-- State of the iterative bit-reversed FFT after executing stages `0, 1, ..., s - 1`. -/
def fftAfterStage (k : Nat) (ω : R) (c : Fin (2 ^ k) → R) :
    (s : Nat) → s ≤ k → (Fin (2 ^ k) → R)
  | 0, _ => fun i => c ⟨bitRev k i.val, bitRev_lt k i.val⟩
  | s + 1, hs =>
    fftLayer k s (Nat.lt_of_succ_le hs) ω (fftAfterStage k ω c s (Nat.le_of_succ_le hs))

/-- Complete iterative bit-reversed radix-2 FFT matching `pqtr_arith::zq32::Fft32::evaluate`. -/
def iterativeFft (k : Nat) (ω : R) (c : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  fftAfterStage k ω c k (Nat.le_refl k)

end Radix2Ntt

section Radix2NttProofs

variable {R : Type} [LawfulCommRing R]

theorem isRadix2Root_sq {m : Nat} {ω : R} (hω : IsRadix2Root (m + 1) ω) :
    IsRadix2Root m (mul ω ω) := by
  cases m with
  | zero =>
    simp only [IsRadix2Root] at hω ⊢
    rw [Nat.pow_zero, rpow_one] at hω
    rw [hω]
    exact neg_one_mul_neg_one
  | succ m' =>
    simp only [IsRadix2Root] at hω ⊢
    rw [← rpow_two, ← rpow_mul]
    have hexp : 2 * 2 ^ m' = 2 ^ (m' + 1) := by rw [Nat.pow_succ]; omega
    rw [hexp]
    exact hω

/-- **Theorem 1 (`ntt_eval_eq_shamir_eval`)**:
Over any `LawfulCommRing R` with a principal `2^k`-th root of unity `ω`, radix-2 NTT DFT
evaluation equals exact Shamir polynomial evaluation `∑_{j < 2^k} c_j · (ω^i)^j` at every seat
`i < 2^k`. -/
theorem ntt_eval_eq_shamir_eval (k : Nat) (ω : R) (hω : IsRadix2Root k ω)
    (c : Fin (2 ^ k) → R) (i : Fin (2 ^ k)) :
    radix2Ntt k ω c i = shamirEval (2 ^ k) c (rpow ω i.val) := by
  induction k generalizing ω with
  | zero =>
    simp only [radix2Ntt, shamirEval, Nat.pow_zero, rsum, zero_add, Fin.val_last,
      rpow_zero, mul_one]
    rfl
  | succ m ih =>
    have hω2 : IsRadix2Root m (mul ω ω) := isRadix2Root_sq hω
    have hpow_eq : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    -- Rewrite RHS using the even/odd Shamir polynomial split at `x = ω^i`.
    have hsplit : shamirEval (2 ^ (m + 1)) c (rpow ω i.val) =
        add (shamirEval (2 ^ m) (fun j => c ⟨2 * j.val, by have := j.isLt; omega⟩)
              (mul (rpow ω i.val) (rpow ω i.val)))
            (mul (rpow ω i.val)
              (shamirEval (2 ^ m) (fun j => c ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
                (mul (rpow ω i.val) (rpow ω i.val)))) := by
      let c' : Fin (2 * 2 ^ m) → R := fun j => c ⟨j.val, by omega⟩
      have hcast : shamirEval (2 ^ (m + 1)) c (rpow ω i.val) =
          shamirEval (2 * 2 ^ m) c' (rpow ω i.val) := by
        unfold shamirEval
        rw [rsum_cast hpow_eq]
      rw [hcast, shamirEval_split_even_odd]
    rw [hsplit]
    unfold radix2Ntt
    dsimp only
    by_cases hlt : i.val < 2 ^ m
    · simp only [hlt, ↓reduceDIte]
      have hsq : mul (rpow ω i.val) (rpow ω i.val) = rpow (mul ω ω) i.val := by
        rw [rpow_mul_distrib]
      rw [hsq]
      rw [ih (mul ω ω) hω2 (fun j => c ⟨2 * j.val, by have := j.isLt; omega⟩) ⟨i.val, hlt⟩]
      rw [ih (mul ω ω) hω2 (fun j => c ⟨2 * j.val + 1, by have := j.isLt; omega⟩) ⟨i.val, hlt⟩]
    · simp only [hlt, ↓reduceDIte]
      let j := i.val - 2 ^ m
      have hj_lt : j < 2 ^ m := by have := i.isLt; simp only [Nat.pow_succ] at this; omega
      have hi_eq : i.val = j + 2 ^ m := by omega
      have hneg : rpow ω i.val = neg (rpow ω j) := by
        rw [hi_eq, rpow_add, hω]
        field_alg
      have hsq : mul (rpow ω i.val) (rpow ω i.val) = rpow (mul ω ω) j := by
        rw [hneg, rpow_mul_distrib]
        field_alg
      rw [hsq, hneg]
      rw [ih (mul ω ω) hω2 (fun t => c ⟨2 * t.val, by have := t.isLt; omega⟩) ⟨j, hj_lt⟩]
      rw [ih (mul ω ω) hω2 (fun t => c ⟨2 * t.val + 1, by have := t.isLt; omega⟩) ⟨j, hj_lt⟩]
      field_alg

/-- Corollary: radix-2 NTT equals exact Horner evaluation at every seat `i < 2^k`. -/
theorem ntt_eval_eq_horner_eval (k : Nat) (ω : R) (hω : IsRadix2Root k ω)
    (c : Fin (2 ^ k) → R) (i : Fin (2 ^ k)) :
    radix2Ntt k ω c i = hornerEval (List.ofFn c) (rpow ω i.val) := by
  rw [hornerEval_eq_shamirEval]
  exact ntt_eval_eq_shamir_eval k ω hω c i

/-- Corollary (Multi-Coset NTT Shamir Evaluation for `n > 65,536`, e.g. `n = 100,000`..`196,608`):
Pre-scaling coefficients by `shift^j` evaluates `P(X)` on the multiplicative coset `shift · ω^i`. -/
theorem coset_ntt_eval_eq_shamir_eval (k : Nat) (ω shift : R) (hω : IsRadix2Root k ω)
    (c : Fin (2 ^ k) → R) (i : Fin (2 ^ k)) :
    radix2Ntt k ω (fun j => mul (c j) (rpow shift j.val)) i =
      shamirEval (2 ^ k) c (mul shift (rpow ω i.val)) := by
  rw [ntt_eval_eq_shamir_eval k ω hω]
  unfold shamirEval
  apply rsum_congr
  intro j
  dsimp only
  rw [rpow_mul_distrib]
  field_alg

/-- Stage-by-stage loop invariant connecting iterative `Fft32`-style butterflies to `radix2Ntt`. -/
theorem fftAfterStage_eq_radix2Ntt (k : Nat) (ω : R) (c : Fin (2 ^ k) → R) :
    ∀ (s : Nat) (hs : s ≤ k) (b : Nat) (hb : b < 2 ^ (k - s)) (j : Nat) (hj : j < 2 ^ s),
      fftAfterStage k ω c s hs ⟨b * 2 ^ s + j, by
        have h1 : (b + 1) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
        have h2 : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega⟩ =
      radix2Ntt s (rpow ω (2 ^ (k - s)))
        (fun t => c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) b, by
          have ht := t.isLt
          have hbr := bitRev_lt (k - s) b
          have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
          have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs]
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega⟩)
        ⟨j, hj⟩ := by
  intro s
  induction s with
  | zero =>
    intro hs b hb j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp only [fftAfterStage, radix2Ntt, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.sub_zero,
      Nat.zero_mul]
    congr 1; ext; simp
  | succ s ih =>
    intro hs b hb j hj
    have hs_lt : s < k := Nat.lt_of_succ_le hs
    have hs_le : s ≤ k := Nat.le_of_succ_le hs
    have hksub : k - s = (k - (s + 1)) + 1 := by omega
    have hstride_pos : 0 < 2 ^ (s + 1) := Nat.pow_pos (by decide)
    have hdiv : (b * 2 ^ (s + 1) + j) / 2 ^ (s + 1) = b := by
      rw [Nat.mul_comm b (2 ^ (s + 1)), Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (b * 2 ^ (s + 1) + j) % 2 ^ (s + 1) = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    have hsq_root : mul (rpow ω (2 ^ (k - (s + 1)))) (rpow ω (2 ^ (k - (s + 1)))) =
        rpow ω (2 ^ (k - s)) := by
      rw [← rpow_add, hksub, Nat.pow_succ]
      congr 1; omega
    have hb_even : 2 * b < 2 ^ (k - s) := by
      rw [hksub, Nat.pow_succ]; omega
    have hb_odd : 2 * b + 1 < 2 ^ (k - s) := by
      rw [hksub, Nat.pow_succ]; omega
    -- Sub-block evaluation helper: rewrite `even` and `odd` recursive inputs via `bitRev`.
    have heven_fn :
        (fun t : Fin (2 ^ s) =>
          c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) (2 * b), by
            have ht := t.isLt
            have hbr := bitRev_lt (k - s) (2 * b)
            have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
            have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) =
        (fun t : Fin (2 ^ s) =>
          c ⟨(2 * t.val) * 2 ^ (k - (s + 1)) + bitRev (k - (s + 1)) b, by
            have ht := t.isLt
            have hbr := bitRev_lt (k - (s + 1)) b
            have h1 : (2 * t.val + 1) * 2 ^ (k - (s + 1)) ≤ 2 ^ (s + 1) * 2 ^ (k - (s + 1)) :=
              Nat.mul_le_mul_right _ (by rw [Nat.pow_succ]; omega)
            have h2 : 2 ^ (s + 1) * 2 ^ (k - (s + 1)) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hs]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) := by
      funext t
      congr 1; apply Fin.ext; dsimp only
      rw [hksub, bitRev_two_mul, Nat.pow_succ]
      have hmul : t.val * (2 ^ (k - (s + 1)) * 2) = 2 * t.val * 2 ^ (k - (s + 1)) := by
        rw [Nat.mul_comm (2 ^ (k - (s + 1))) 2, ← Nat.mul_assoc, Nat.mul_comm t.val 2]
      omega
    have hodd_fn :
        (fun t : Fin (2 ^ s) =>
          c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) (2 * b + 1), by
            have ht := t.isLt
            have hbr := bitRev_lt (k - s) (2 * b + 1)
            have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
            have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) =
        (fun t : Fin (2 ^ s) =>
          c ⟨(2 * t.val + 1) * 2 ^ (k - (s + 1)) + bitRev (k - (s + 1)) b, by
            have ht := t.isLt
            have hbr := bitRev_lt (k - (s + 1)) b
            have h1 : (2 * t.val + 1 + 1) * 2 ^ (k - (s + 1)) ≤ 2 ^ (s + 1) * 2 ^ (k - (s + 1)) :=
              Nat.mul_le_mul_right _ (by rw [Nat.pow_succ]; omega)
            have h2 : 2 ^ (s + 1) * 2 ^ (k - (s + 1)) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hs]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) := by
      funext t
      congr 1; apply Fin.ext; dsimp only
      rw [hksub, bitRev_two_mul_add_one, Nat.pow_succ]
      have hmul : (2 * t.val + 1) * 2 ^ (k - (s + 1)) =
          t.val * (2 ^ (k - (s + 1)) * 2) + 2 ^ (k - (s + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
        have : 2 * t.val * 2 ^ (k - (s + 1)) = t.val * (2 ^ (k - (s + 1)) * 2) := by
          rw [Nat.mul_comm 2 t.val, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (k - (s + 1)))]
        omega
      omega
    -- Unfold one layer on LHS and one recursion step on RHS.
    simp only [fftAfterStage, fftLayer, hdiv, hmod]
    unfold radix2Ntt
    dsimp only
    by_cases hj_half : j < 2 ^ s
    · simp only [hj_half, ↓reduceDIte]
      have idx_lo : b * 2 ^ (s + 1) + j = (2 * b) * 2 ^ s + j := by
        rw [Nat.pow_succ]; have : b * (2 ^ s * 2) = 2 * b * 2 ^ s := by
          rw [Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm b 2]
        omega
      have idx_hi : b * 2 ^ (s + 1) + j + 2 ^ s = (2 * b + 1) * 2 ^ s + j := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have : b * (2 ^ s * 2) = 2 * b * 2 ^ s := by
          rw [Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm b 2]
        omega
      have hlo := ih hs_le (2 * b) hb_even j hj_half
      have hhi := ih hs_le (2 * b + 1) hb_odd j hj_half
      have hlo_arg :
          (⟨b * 2 ^ (s + 1) + j, by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (2 ^ k)) =
          ⟨(2 * b) * 2 ^ s + j, by
            have h1 : (2 * b + 1) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_even)
            have h2 : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ := Fin.ext idx_lo
      have hhi_arg :
          (⟨b * 2 ^ (s + 1) + j + 2 ^ s, by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1
            have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
            omega⟩ : Fin (2 ^ k)) =
          ⟨(2 * b + 1) * 2 ^ s + j, by
            have h1 : (2 * b + 1 + 1) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_odd)
            have h2 : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ := Fin.ext idx_hi
      have hlo_eq :
          fftAfterStage k ω c s hs_le ⟨b * 2 ^ (s + 1) + j, by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ =
          radix2Ntt s (rpow ω (2 ^ (k - s)))
            (fun t => c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) (2 * b), by
              have ht := t.isLt; have hbr := bitRev_lt (k - s) (2 * b)
              have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
              have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) ⟨j, hj_half⟩ := by
        rw [hlo_arg]; exact hlo
      have hhi_eq :
          fftAfterStage k ω c s hs_le ⟨b * 2 ^ (s + 1) + j + 2 ^ s, by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1
            have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
            omega⟩ =
          radix2Ntt s (rpow ω (2 ^ (k - s)))
            (fun t => c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) (2 * b + 1), by
              have ht := t.isLt; have hbr := bitRev_lt (k - s) (2 * b + 1)
              have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
              have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) ⟨j, hj_half⟩ := by
        rw [hhi_arg]; exact hhi
      rw [hlo_eq, hhi_eq, hsq_root, heven_fn, hodd_fn]
    · simp only [hj_half, ↓reduceDIte]
      let j' := j - 2 ^ s
      have hj'_lt : j' < 2 ^ s := by simp only [Nat.pow_succ] at hj; omega
      have idx_lo : b * 2 ^ (s + 1) + j' = (2 * b) * 2 ^ s + j' := by
        rw [Nat.pow_succ]; have : b * (2 ^ s * 2) = 2 * b * 2 ^ s := by
          rw [Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm b 2]
        omega
      have idx_hi : b * 2 ^ (s + 1) + j' + 2 ^ s = (2 * b + 1) * 2 ^ s + j' := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have : b * (2 ^ s * 2) = 2 * b * 2 ^ s := by
          rw [Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm b 2]
        omega
      have hlo := ih hs_le (2 * b) hb_even j' hj'_lt
      have hhi := ih hs_le (2 * b + 1) hb_odd j' hj'_lt
      have hlo_arg :
          (⟨b * 2 ^ (s + 1) + j', by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (2 ^ k)) =
          ⟨(2 * b) * 2 ^ s + j', by
            have h1 : (2 * b + 1) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_even)
            have h2 : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ := Fin.ext idx_lo
      have hhi_arg :
          (⟨b * 2 ^ (s + 1) + j' + 2 ^ s, by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1
            have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
            omega⟩ : Fin (2 ^ k)) =
          ⟨(2 * b + 1) * 2 ^ s + j', by
            have h1 : (2 * b + 1 + 1) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_odd)
            have h2 : 2 ^ (k - s) * 2 ^ s = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ := Fin.ext idx_hi
      have hlo_eq :
          fftAfterStage k ω c s hs_le ⟨b * 2 ^ (s + 1) + j', by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ =
          radix2Ntt s (rpow ω (2 ^ (k - s)))
            (fun t => c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) (2 * b), by
              have ht := t.isLt; have hbr := bitRev_lt (k - s) (2 * b)
              have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
              have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) ⟨j', hj'_lt⟩ := by
        rw [hlo_arg]; exact hlo
      have hhi_eq :
          fftAfterStage k ω c s hs_le ⟨b * 2 ^ (s + 1) + j' + 2 ^ s, by
            have h1 : (b + 1) * 2 ^ (s + 1) ≤ 2 ^ (k - (s + 1)) * 2 ^ (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
            have h2 : 2 ^ (k - (s + 1)) * 2 ^ (s + 1) = 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hs]
            rw [Nat.add_mul, Nat.one_mul] at h1
            have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
            omega⟩ =
          radix2Ntt s (rpow ω (2 ^ (k - s)))
            (fun t => c ⟨t.val * 2 ^ (k - s) + bitRev (k - s) (2 * b + 1), by
              have ht := t.isLt; have hbr := bitRev_lt (k - s) (2 * b + 1)
              have h1 : (t.val + 1) * 2 ^ (k - s) ≤ 2 ^ s * 2 ^ (k - s) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
              have h2 : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) ⟨j', hj'_lt⟩ := by
        rw [hhi_arg]; exact hhi
      rw [hlo_eq, hhi_eq, hsq_root, heven_fn, hodd_fn]

/-- Exact equivalence between the iterative bit-reversed `Fft32` algorithm and exact Shamir /
Horner polynomial evaluation at every seat `i < 2^k`. -/
theorem iterative_fft_eq_shamir_eval (k : Nat) (ω : R) (hω : IsRadix2Root k ω)
    (c : Fin (2 ^ k) → R) (i : Fin (2 ^ k)) :
    iterativeFft k ω c i = shamirEval (2 ^ k) c (rpow ω i.val) := by
  have h := fftAfterStage_eq_radix2Ntt k ω c k (Nat.le_refl k) 0 (by simp) i.val i.isLt
  have hlhs : iterativeFft k ω c i = fftAfterStage k ω c k (Nat.le_refl k) ⟨0 * 2 ^ k + i.val, by
      simp [i.isLt]⟩ := by
    unfold iterativeFft
    congr 1; ext; simp
  rw [hlhs, h]
  have hsub : k - k = 0 := Nat.sub_self k
  simp only [hsub, Nat.pow_zero, rpow_one, Nat.mul_one, bitRev, Nat.add_zero]
  exact ntt_eval_eq_shamir_eval k ω hω c i

end Radix2NttProofs

/-! ## 3. Concrete `Z_{268369921}` Instantiation & Non-Vacuous NTT Witnesses -/

/-- The `pqtr-sign` prime modulus `q = 268,369,921 = 4095 · 2^16 + 1 = 8190 · 2^15 + 1`. -/
def qSign : Nat := 268369921

theorem qSign_factorizations :
    qSign = 4095 * 2 ^ 16 + 1 ∧
    qSign = 8190 * 2 ^ 15 + 1 ∧
    qSign = 1365 * (3 * 2 ^ 16) + 1 := by
  decide

/-- Concrete modular ring `Z_{268369921}`. -/
abbrev ZqSign := Fin qSign

instance instCommRingOpsZqSign : CommRingOps ZqSign where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % qSign, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % qSign, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(qSign - a.val) % qSign, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + (qSign - b.val)) % qSign, Nat.mod_lt _ (by decide)⟩

instance instLawfulCommRingZqSign : LawfulCommRing ZqSign where
  add_assoc a b c := by
    apply Fin.ext; show ((a.val + b.val) % qSign + c.val) % qSign = (a.val + (b.val + c.val) % qSign) % qSign
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; show (a.val + b.val) % qSign = (b.val + a.val) % qSign
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; show (0 + a.val) % qSign = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; show (a.val + 0) % qSign = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; show ((qSign - a.val) % qSign + a.val) % qSign = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  sub_eq_add_neg a b := by
    apply Fin.ext; show (a.val + (qSign - b.val)) % qSign = (a.val + (qSign - b.val) % qSign) % qSign
    rw [Nat.add_mod_mod]
  mul_assoc a b c := by
    apply Fin.ext; show ((a.val * b.val) % qSign * c.val) % qSign = (a.val * ((b.val * c.val) % qSign)) % qSign
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; show (a.val * b.val) % qSign = (b.val * a.val) % qSign
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; show (1 * a.val) % qSign = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext; show (a.val * 1) % qSign = a.val
    rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext
    show (a.val * ((b.val + c.val) % qSign)) % qSign =
         ((a.val * b.val) % qSign + (a.val * c.val) % qSign) % qSign
    rw [Nat.mul_mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add]
  right_distrib a b c := by
    apply Fin.ext
    show (((a.val + b.val) % qSign) * c.val) % qSign =
         ((a.val * c.val) % qSign + (b.val * c.val) % qSign) % qSign
    rw [Nat.mod_mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul]

/-- Canonical primitive `2^15 = 32,768`-th root of unity in `Z_{268369921}` (`11^8190 mod q`). -/
def omega32768 : ZqSign := ⟨189877126, by decide⟩

/-- Canonical primitive `2^16 = 65,536`-th root of unity in `Z_{268369921}` (`11^4095 mod q`). -/
def omega65536 : ZqSign := ⟨234155630, by decide⟩

/-- Canonical primitive `8`-th root of unity in `Z_{268369921}` (`11^33546240 mod q`). -/
def omega8 : ZqSign := ⟨183496802, by decide⟩

theorem omega32768_isRadix2Root : IsRadix2Root 15 omega32768 := by
  simp only [IsRadix2Root]
  rw [← rpowBin_eq_rpow omega32768 15 (2 ^ 14) (by decide)]
  decide

theorem omega65536_isRadix2Root : IsRadix2Root 16 omega65536 := by
  simp only [IsRadix2Root]
  rw [← rpowBin_eq_rpow omega65536 16 (2 ^ 15) (by decide)]
  decide

theorem omega8_isRadix2Root : IsRadix2Root 3 omega8 := by
  simp only [IsRadix2Root]
  rw [← rpowBin_eq_rpow omega8 4 (2 ^ 2) (by decide)]
  decide

/-- Concrete 32,768-point NTT Shamir correctness over `Z_{268369921}` (non-vacuous instantiation). -/
theorem ntt32768_zqSign_eq_horner (c : Fin (2 ^ 15) → ZqSign) (i : Fin (2 ^ 15)) :
    iterativeFft 15 omega32768 c i = hornerEval (List.ofFn c) (rpow omega32768 i.val) := by
  rw [hornerEval_eq_shamirEval]
  exact iterative_fft_eq_shamir_eval 15 omega32768 omega32768_isRadix2Root c i

/-- Concrete 8-seat polynomial witness over `Z_{268369921}` checked directly by kernel reduction. -/
def samplePoly8 : Fin (2 ^ 3) → ZqSign := fun j =>
  ⟨(j.val * 7919 + 42) % qSign, Nat.mod_lt _ (by decide)⟩

theorem witness_ntt8_eq_horner :
    ∀ i : Fin (2 ^ 3),
      iterativeFft 3 omega8 samplePoly8 i =
        hornerEval (List.ofFn samplePoly8) (rpow omega8 i.val) ∧
      radix2Ntt 3 omega8 samplePoly8 i =
        shamirEval (2 ^ 3) samplePoly8 (rpow omega8 i.val) := by
  intro i
  constructor
  · rw [hornerEval_eq_shamirEval]
    exact iterative_fft_eq_shamir_eval 3 omega8 omega8_isRadix2Root samplePoly8 i
  · exact ntt_eval_eq_shamir_eval 3 omega8 omega8_isRadix2Root samplePoly8 i

/-! ## 4. Lemma X Zero-Erasure Exchangeability (`sparse_sum_exchangeable`) -/

section Exchangeability

/-- Finite natural-number sum `∑_{i < n} f i`. -/
def nsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => nsum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Finite natural-number product `∏_{i < n} f i` (exact unnormalized i.i.d. joint weight). -/
def nprod : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => nprod n (fun i => f i.castSucc) * f (Fin.last n)

theorem nsum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    nsum n f = nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nsum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem nsum_add (n : Nat) (f g : Fin n → Nat) :
    nsum n (fun i => f i + g i) = nsum n f + nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem nsum_zero_fn (b : Nat) : nsum b (fun _ => 0) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [nsum, ih]

theorem nsum_comm (a b : Nat) (f : Fin a → Fin b → Nat) :
    nsum a (fun i => nsum b (fun j => f i j)) =
      nsum b (fun j => nsum a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [nsum]
    exact (nsum_zero_fn b).symm
  | succ a iha =>
    simp only [nsum]
    rw [iha (fun i j => f i.castSucc j)]
    rw [← nsum_add]

theorem nprod_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    nprod n f = nprod n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nprod, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem nprod_succ_zero (n : Nat) (f : Fin (n + 1) → Nat) :
    nprod (n + 1) f = f ⟨0, Nat.succ_pos n⟩ * nprod n (fun i => f i.succ) := by
  induction n with
  | zero =>
    simp only [nprod, Nat.one_mul, Nat.mul_one]
    rfl
  | succ n ih =>
    rw [nprod, ih (fun i => f i.castSucc), nprod]
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc = ⟨0, Nat.succ_pos (n + 1)⟩ := rfl
    have hlast : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := by ext; simp [Fin.last]
    have htail : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := by intro i; ext; simp
    rw [h0, hlast, nprod_congr (fun i => congrArg f (htail i)), Nat.mul_assoc]

/-- Transposition swapping indices `u₁` and `u₂` in `Fin m`. -/
def swapFin {m : Nat} (u₁ u₂ : Fin m) (j : Fin m) : Fin m :=
  if j = u₁ then u₂ else if j = u₂ then u₁ else j

theorem swapFin_self {m : Nat} (u j : Fin m) : swapFin u u j = j := by
  unfold swapFin
  by_cases h : j = u
  · subst h; simp
  · simp [h]

theorem swapFin_comm {m : Nat} (u₁ u₂ j : Fin m) : swapFin u₁ u₂ j = swapFin u₂ u₁ j := by
  unfold swapFin
  by_cases h1 : j = u₁
  · subst h1; by_cases h2 : j = u₂ <;> simp [h2]
  · by_cases h2 : j = u₂ <;> simp [h1, h2]

theorem swapFin_invol {m : Nat} (u₁ u₂ j : Fin m) :
    swapFin u₁ u₂ (swapFin u₁ u₂ j) = j := by
  unfold swapFin
  by_cases h1 : j = u₁
  · subst h1
    by_cases h12 : u₂ = j <;> simp [h12]
  · by_cases h2 : j = u₂
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapFin_left {m : Nat} (u₁ u₂ : Fin m) : swapFin u₁ u₂ u₁ = u₂ := by
  simp [swapFin]

theorem swapFin_right {m : Nat} (u₁ u₂ : Fin m) : swapFin u₁ u₂ u₂ = u₁ := by
  rw [swapFin_comm]; exact swapFin_left u₂ u₁

theorem swapFin_ne {m : Nat} {u₁ u₂ j : Fin m} (h1 : j ≠ u₁) (h2 : j ≠ u₂) :
    swapFin u₁ u₂ j = j := by
  simp [swapFin, h1, h2]

theorem fin_succ_inj {m : Nat} {a b : Fin m} (h : a.succ = b.succ) : a = b := by
  ext
  have := congrArg Fin.val h
  simp at this
  exact this

theorem swapFin_succ_succ {m : Nat} (a b : Fin m) (j : Fin m) :
    swapFin a.succ b.succ j.succ = (swapFin a b j).succ := by
  unfold swapFin
  by_cases h1 : j = a
  · subst h1; simp
  · by_cases h2 : j = b
    · subst h2
      have h1' : j.succ ≠ a.succ := fun h => h1 (fin_succ_inj h)
      simp [h1, h1']
    · have h1' : j.succ ≠ a.succ := fun h => h1 (fin_succ_inj h)
      have h2' : j.succ ≠ b.succ := fun h => h2 (fin_succ_inj h)
      simp [h1, h2, h1', h2']

theorem swapFin_succ_zero {m : Nat} (a b : Fin m) :
    swapFin a.succ b.succ 0 = 0 := by
  have h1 : (0 : Fin (m + 1)) ≠ a.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h2 : (0 : Fin (m + 1)) ≠ b.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  exact swapFin_ne h1 h2

/-- Decomposition of `swapFin 0 (k + 1)` into inner swap `1 ↔ k + 1` and adjacent swap `0 ↔ 1`. -/
theorem swapFin_zero_succ_decomp {m : Nat} (k : Fin (m + 1)) (j : Fin (m + 2)) :
    swapFin ⟨0, by omega⟩ k.succ j =
      swapFin ⟨1, by omega⟩ k.succ
        (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩
          (swapFin ⟨1, by omega⟩ k.succ j)) := by
  by_cases hk : k = ⟨0, by omega⟩
  · subst hk
    have h1 : (⟨0, by omega⟩ : Fin (m + 1)).succ = ⟨1, by omega⟩ := by ext; simp
    rw [h1, swapFin_self, swapFin_self]
  · have hk1 : k.succ ≠ ⟨1, by omega⟩ := by
      intro h; apply hk; ext; have := congrArg Fin.val h; simp at this; simpa using this
    have hk0 : k.succ ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have h01 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0
      rw [swapFin_left, swapFin_ne h01 hk0.symm, swapFin_left, swapFin_left]
    · by_cases hj1 : j = ⟨1, by omega⟩
      · subst hj1
        rw [swapFin_ne h01.symm hk1.symm, swapFin_left, swapFin_ne hk0 hk1, swapFin_right]
      · by_cases hjk : j = k.succ
        · subst hjk
          rw [swapFin_right, swapFin_right, swapFin_right, swapFin_ne h01 hk0.symm]
        · rw [swapFin_ne hj0 hjk, swapFin_ne hj1 hjk, swapFin_ne hj0 hj1, swapFin_ne hj1 hjk]

/-- Finite bijection (permutation) of `Fin m`. -/
structure FinPerm (m : Nat) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Swapping `u₁` and `u₂` as a `FinPerm m`. -/
def FinPerm.swap {m : Nat} (u₁ u₂ : Fin m) : FinPerm m where
  toFun := swapFin u₁ u₂
  invFun := swapFin u₁ u₂
  left_inv := swapFin_invol u₁ u₂
  right_inv := swapFin_invol u₁ u₂

/-- Any permutation of `Fin (m + 1)` fixing `0` restricts to a permutation of `Fin m`. -/
private def FinPerm.restrictSucc {m : Nat} (σ : FinPerm (m + 1))
    (h0 : σ.toFun ⟨0, Nat.succ_pos m⟩ = ⟨0, Nat.succ_pos m⟩) : FinPerm m :=
  have hinv0 : σ.invFun ⟨0, Nat.succ_pos m⟩ = ⟨0, Nat.succ_pos m⟩ := by
    have := congrArg σ.invFun h0; rw [σ.left_inv] at this; exact this.symm
  have hpos : ∀ i : Fin m, (σ.toFun i.succ).val ≠ 0 := by
    intro i h
    have heq : σ.toFun i.succ = σ.toFun ⟨0, Nat.succ_pos m⟩ := by rw [h0]; ext; exact h
    have hinj := congrArg σ.invFun heq
    rw [σ.left_inv, σ.left_inv] at hinj
    have := congrArg Fin.val hinj; simp at this
  have hposInv : ∀ i : Fin m, (σ.invFun i.succ).val ≠ 0 := by
    intro i h
    have heq : σ.invFun i.succ = σ.invFun ⟨0, Nat.succ_pos m⟩ := by rw [hinv0]; ext; exact h
    have hinj := congrArg σ.toFun heq
    rw [σ.right_inv, σ.right_inv] at hinj
    have := congrArg Fin.val hinj; simp at this
  { toFun := fun i => ⟨(σ.toFun i.succ).val - 1, by
      have hlt := (σ.toFun i.succ).isLt; have hnz := hpos i; omega⟩
    invFun := fun i => ⟨(σ.invFun i.succ).val - 1, by
      have hlt := (σ.invFun i.succ).isLt; have hnz := hposInv i; omega⟩
    left_inv := fun i => by
      ext
      have hnz := hpos i
      have hsucc : (⟨(σ.toFun i.succ).val - 1, by
          have hlt := (σ.toFun i.succ).isLt; omega⟩ : Fin m).succ = σ.toFun i.succ := by
        ext; simp; omega
      simp [hsucc, σ.left_inv]
    right_inv := fun i => by
      ext
      have hnz := hposInv i
      have hsucc : (⟨(σ.invFun i.succ).val - 1, by
          have hlt := (σ.invFun i.succ).isLt; omega⟩ : Fin m).succ = σ.invFun i.succ := by
        ext; simp; omega
      simp [hsucc, σ.right_inv] }

/-- Composing a permutation with a transposition on the left. -/
private def FinPerm.compSwap {m : Nat} (u₁ u₂ : Fin m) (σ : FinPerm m) : FinPerm m where
  toFun := fun i => swapFin u₁ u₂ (σ.toFun i)
  invFun := fun i => σ.invFun (swapFin u₁ u₂ i)
  left_inv := fun i => by simp [swapFin_invol, σ.left_inv]
  right_inv := fun i => by simp [σ.right_inv, swapFin_invol]

/-- Helper: invariant under swapping `0 ↔ 1` and under inner `Fin m` swaps implies invariant under all swaps. -/
private theorem inv_of_swap01_and_succ {α β : Type} {P : (m : Nat) → ((Fin m → α) → β) → Prop}
    (hstep01 : ∀ {m : Nat} (F : (Fin (m + 2) → α) → β),
      P (m + 2) F → ∀ f, F (fun j => f (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩ j)) = F f)
    (hsucc : ∀ {m : Nat} (F : (Fin (m + 1) → α) → β) (g : Fin m → Fin m),
      P (m + 1) F →
      (∀ (G : (Fin m → α) → β), P m G → ∀ f, G (fun j => f (g j)) = G f) →
      ∀ f, F (fun j => f (Fin.cases (0 : Fin (m + 1)) (fun i => (g i).succ) j)) = F f) :
    ∀ {m : Nat} (F : (Fin m → α) → β), P m F →
      ∀ (u₁ u₂ : Fin m) (f : Fin m → α), F (fun j => f (swapFin u₁ u₂ j)) = F f := by
  intro m
  induction m with
  | zero => intro _ _ u₁; exact Fin.elim0 u₁
  | succ m ih =>
    -- First show invariance under any swap fixing 0 (`swapFin a.succ b.succ`).
    have hswap_succ : ∀ (F : (Fin (m + 1) → α) → β), P (m + 1) F →
        ∀ (a b : Fin m) (f : Fin (m + 1) → α),
          F (fun j => f (swapFin a.succ b.succ j)) = F f := by
      intro F hF a b f
      have h := hsucc F (swapFin a b) hF (fun G hG f' => ih G hG a b f') f
      have heq : (fun j : Fin (m + 1) => f (swapFin a.succ b.succ j)) =
          (fun j : Fin (m + 1) => f (Fin.cases (0 : Fin (m + 1)) (fun i => (swapFin a b i).succ) j)) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [swapFin_succ_zero]
        · intro i; simp [swapFin_succ_succ]
      rw [heq]; exact h
    -- Next show invariance under `swapFin 0 k` for every `k : Fin (m + 1)`.
    have hswap_zero : ∀ (F : (Fin (m + 1) → α) → β), P (m + 1) F →
        ∀ (k : Fin (m + 1)) (f : Fin (m + 1) → α),
          F (fun j => f (swapFin 0 k j)) = F f := by
      intro F hF k f
      refine Fin.cases ?_ ?_ k
      · have : (fun j => f (swapFin (0 : Fin (m + 1)) 0 j)) = f := by
          funext j; rw [swapFin_self]
        rw [this]
      · intro k'
        cases m with
        | zero => exact Fin.elim0 k'
        | succ m' =>
          have h1 : (fun j : Fin (m' + 2) => f (swapFin 0 k'.succ j)) =
              (fun j => f (swapFin ⟨1, by omega⟩ k'.succ
                (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩
                  (swapFin ⟨1, by omega⟩ k'.succ j)))) := by
            funext j; exact congrArg f (swapFin_zero_succ_decomp k' j)
          rw [h1]
          let f1 : Fin (m' + 2) → α := fun j => f (swapFin ⟨1, by omega⟩ k'.succ j)
          let f2 : Fin (m' + 2) → α := fun j => f1 (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩ j)
          have h1' : (⟨1, by omega⟩ : Fin (m' + 2)) = (⟨0, by omega⟩ : Fin (m' + 1)).succ := by ext; simp
          calc F (fun j => f2 (swapFin ⟨1, by omega⟩ k'.succ j))
              = F f2 := by rw [h1']; exact hswap_succ F hF ⟨0, by omega⟩ k' f2
            _ = F f1 := hstep01 F hF f1
            _ = F f := by
                show F (fun j => f (swapFin ⟨1, by omega⟩ k'.succ j)) = F f
                rw [h1']; exact hswap_succ F hF ⟨0, by omega⟩ k' f
    -- Finally combine all cases of `(u₁, u₂)`.
    intro F hF u₁ u₂ f
    refine Fin.cases ?_ ?_ u₁
    · exact hswap_zero F hF u₂ f
    · intro a
      refine Fin.cases ?_ ?_ u₂
      · have : (fun j => f (swapFin a.succ 0 j)) = (fun j => f (swapFin 0 a.succ j)) := by
          funext j; rw [swapFin_comm]
        rw [this]; exact hswap_zero F hF a.succ f
      · intro b
        exact hswap_succ F hF a b f

/-- Ring aggregate sum `rsum` is invariant under any transposition. -/
theorem rsum_swap {R : Type} [LawfulCommRing R] {m : Nat} (u₁ u₂ : Fin m) (f : Fin m → R) :
    rsum m (fun j => f (swapFin u₁ u₂ j)) = rsum m f := by
  have h := @inv_of_swap01_and_succ R R (fun m F => F = rsum m)
    (by
      intro m F hF f; subst hF
      rw [rsum_succ_zero, rsum_succ_zero, rsum_succ_zero, rsum_succ_zero]
      have h0 : swapFin (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        swapFin_left _ _
      have h1 : swapFin (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ (⟨0, by omega⟩ : Fin (m + 1)).succ =
          ⟨0, by omega⟩ := swapFin_right _ _
      have htail : ∀ i : Fin m,
          swapFin (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ i.succ.succ = i.succ.succ := by
        intro i
        apply swapFin_ne
        · intro he; have := congrArg Fin.val he; simp at this
        · intro he; have := congrArg Fin.val he; simp at this
      rw [h0, h1, rsum_congr (fun i => congrArg f (htail i))]
      field_alg)
    (by
      intro m F g hF hih f; subst hF
      rw [rsum_succ_zero, rsum_succ_zero]
      simp only [Fin.cases_succ]
      congr 1
      exact hih (rsum m) rfl (fun i => f i.succ))
  exact h (rsum m) rfl u₁ u₂ f

/-- **Aggregate Sum Permutation Invariance (`aggSum_perm_eq`)**:
Permuting qualified dealer contributions by ANY bijection `σ : FinPerm m` leaves their public
aggregate sum `S = ∑_{j < m} φ_j` unchanged! -/
theorem aggSum_perm_eq {R : Type} [LawfulCommRing R] {m : Nat} (σ : FinPerm m) (φ : Fin m → R) :
    rsum m (fun j => φ (σ.toFun j)) = rsum m φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let k := σ.toFun ⟨0, Nat.succ_pos m⟩
    let τ := σ.compSwap ⟨0, Nat.succ_pos m⟩ k
    have hτ0 : τ.toFun ⟨0, Nat.succ_pos m⟩ = ⟨0, Nat.succ_pos m⟩ := by
      simp [τ, FinPerm.compSwap, k, swapFin_right]
    let τ' := τ.restrictSucc hτ0
    have hdecomp : ∀ j : Fin (m + 1), σ.toFun j = swapFin ⟨0, Nat.succ_pos m⟩ k (τ.toFun j) := by
      intro j; simp [τ, FinPerm.compSwap, swapFin_invol]
    have hstep1 : rsum (m + 1) (fun j => φ (σ.toFun j)) =
        rsum (m + 1) (fun j => φ (swapFin ⟨0, Nat.succ_pos m⟩ k (τ.toFun j))) :=
      rsum_congr (fun j => congrArg φ (hdecomp j))
    rw [hstep1]
    let ψ : Fin (m + 1) → R := fun j => φ (swapFin ⟨0, Nat.succ_pos m⟩ k j)
    have hstep2 : rsum (m + 1) (fun j => ψ (τ.toFun j)) = rsum (m + 1) ψ := by
      rw [rsum_succ_zero, rsum_succ_zero, hτ0]
      congr 1
      have hsucc_eq : ∀ i : Fin m, τ.toFun i.succ = (τ'.toFun i).succ := by
        intro i
        have hnz : (τ.toFun i.succ).val ≠ 0 := by
          intro h
          have heq : τ.toFun i.succ = τ.toFun ⟨0, Nat.succ_pos m⟩ := by rw [hτ0]; ext; exact h
          have hinj := congrArg τ.invFun heq
          rw [τ.left_inv, τ.left_inv] at hinj
          have := congrArg Fin.val hinj; simp at this
        ext; simp [τ', FinPerm.restrictSucc]; omega
      rw [rsum_congr (fun i => congrArg ψ (hsucc_eq i))]
      exact ih τ' (fun i => ψ i.succ)
    rw [hstep2]
    exact rsum_swap ⟨0, Nat.succ_pos m⟩ k φ

/-- Product `nprod` is invariant under any transposition. -/
theorem nprod_swap {m : Nat} (u₁ u₂ : Fin m) (f : Fin m → Nat) :
    nprod m (fun j => f (swapFin u₁ u₂ j)) = nprod m f := by
  have h := @inv_of_swap01_and_succ Nat Nat (fun m F => F = nprod m)
    (by
      intro m F hF f; subst hF
      rw [nprod_succ_zero, nprod_succ_zero, nprod_succ_zero, nprod_succ_zero]
      have h0 : swapFin (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        swapFin_left _ _
      have h1 : swapFin (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ (⟨0, by omega⟩ : Fin (m + 1)).succ =
          ⟨0, by omega⟩ := swapFin_right _ _
      have htail : ∀ i : Fin m,
          swapFin (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ i.succ.succ = i.succ.succ := by
        intro i
        apply swapFin_ne
        · intro he; have := congrArg Fin.val he; simp at this
        · intro he; have := congrArg Fin.val he; simp at this
      have h1eq : (⟨1, by omega⟩ : Fin (m + 2)) = (⟨0, by omega⟩ : Fin (m + 1)).succ := by ext; simp
      rw [h0, h1, nprod_congr (fun i => congrArg f (htail i)), h1eq]
      rw [← Nat.mul_assoc, Nat.mul_comm (f (⟨0, by omega⟩ : Fin (m + 1)).succ) (f ⟨0, by omega⟩), Nat.mul_assoc])
    (by
      intro m F g hF hih f; subst hF
      rw [nprod_succ_zero, nprod_succ_zero]
      simp only [Fin.cases_succ]
      congr 1
      exact hih (nprod m) rfl (fun i => f i.succ))
  exact h (nprod m) rfl u₁ u₂ f

/-- Joint i.i.d. probability weight of a vector `φ : Fin m → G` under discrete weights `w : G → Nat`. -/
def jointWeight {G : Type} {m : Nat} (w : G → Nat) (φ : Fin m → G) : Nat :=
  nprod m (fun j => w (φ j))

/-- **Joint i.i.d. Weight Permutation Invariance (`jointWeight_perm_eq`)**:
Any permutation `σ : FinPerm m` preserves the exact i.i.d. joint weight `∏_{j < m} w (φ j)`. -/
theorem jointWeight_perm_eq {G : Type} {m : Nat} (w : G → Nat) (σ : FinPerm m) (φ : Fin m → G) :
    jointWeight w (fun j => φ (σ.toFun j)) = jointWeight w φ := by
  unfold jointWeight
  induction m with
  | zero => rfl
  | succ m ih =>
    let k := σ.toFun ⟨0, Nat.succ_pos m⟩
    let τ := σ.compSwap ⟨0, Nat.succ_pos m⟩ k
    have hτ0 : τ.toFun ⟨0, Nat.succ_pos m⟩ = ⟨0, Nat.succ_pos m⟩ := by
      simp [τ, FinPerm.compSwap, k, swapFin_right]
    let τ' := τ.restrictSucc hτ0
    have hdecomp : ∀ j : Fin (m + 1), σ.toFun j = swapFin ⟨0, Nat.succ_pos m⟩ k (τ.toFun j) := by
      intro j; simp [τ, FinPerm.compSwap, swapFin_invol]
    rw [nprod_congr (fun j => congrArg (fun x => w (φ x)) (hdecomp j))]
    let ψ : Fin (m + 1) → Nat := fun j => w (φ (swapFin ⟨0, Nat.succ_pos m⟩ k j))
    have hstep2 : nprod (m + 1) (fun j => ψ (τ.toFun j)) = nprod (m + 1) ψ := by
      rw [nprod_succ_zero, nprod_succ_zero, hτ0]
      congr 1
      have hsucc_eq : ∀ i : Fin m, τ.toFun i.succ = (τ'.toFun i).succ := by
        intro i
        have hnz : (τ.toFun i.succ).val ≠ 0 := by
          intro h
          have heq : τ.toFun i.succ = τ.toFun ⟨0, Nat.succ_pos m⟩ := by rw [hτ0]; ext; exact h
          have hinj := congrArg τ.invFun heq
          rw [τ.left_inv, τ.left_inv] at hinj
          have := congrArg Fin.val hinj; simp at this
        ext; simp [τ', FinPerm.restrictSucc]; omega
      rw [nprod_congr (fun i => congrArg ψ (hsucc_eq i))]
      exact ih τ' (fun i => φ (swapFin ⟨0, Nat.succ_pos m⟩ k i.succ))
    rw [hstep2]
    exact nprod_swap ⟨0, Nat.succ_pos m⟩ k (fun j => w (φ j))

/-- Consistency of a dealer contribution vector `φ : Fin m → G` with:
(a) public aggregate sum `S = ∑_{j < m} φ_j`, and
(b) every adaptively corrupted dealer's opening `φ j = rev j` for `C j = true`. -/
def ConsistentWithView {G : Type} [CommRingOps G] {m : Nat}
    (C : Fin m → Bool) (rev : Fin m → G) (S : G) (φ : Fin m → G) : Prop :=
  rsum m φ = S ∧ ∀ j : Fin m, C j = true → φ j = rev j

/-- **Pointwise Lemma X Exchangeability (`sparse_sum_pointwise_exchangeable`)**:
Any permutation `σ` that fixes every corrupted dealer (`∀ j, C j = true → σ j = j`) preserves
BOTH consistency with `(S, {φ_j}_{j ∈ C})` AND exact i.i.d. joint weight! -/
theorem sparse_sum_pointwise_exchangeable {G : Type} [LawfulCommRing G] {m : Nat}
    (w : G → Nat) (C : Fin m → Bool) (rev : Fin m → G) (S : G)
    (σ : FinPerm m) (hfix : ∀ j, C j = true → σ.toFun j = j) (φ : Fin m → G) :
    (ConsistentWithView C rev S (fun j => φ (σ.toFun j)) ↔ ConsistentWithView C rev S φ) ∧
    jointWeight w (fun j => φ (σ.toFun j)) = jointWeight w φ := by
  constructor
  · constructor
    · rintro ⟨hsum, hrev⟩
      refine ⟨?_, ?_⟩
      · rw [← aggSum_perm_eq σ φ]; exact hsum
      · intro j hj
        have h := hrev j hj
        dsimp only at h
        rw [hfix j hj] at h
        exact h
    · rintro ⟨hsum, hrev⟩
      refine ⟨?_, ?_⟩
      · rw [aggSum_perm_eq σ φ]; exact hsum
      · intro j hj
        dsimp only
        rw [hfix j hj]
        exact hrev j hj
  · exact jointWeight_perm_eq w σ φ

/-- Prepend a head element `x` to a `Fin m → α` tuple, yielding `Fin (m + 1) → α`. -/
def finCons {m : Nat} {α : Type} (x : α) (tail : Fin m → α) : Fin (m + 1) → α :=
  Fin.cases x tail

/-- Sum of `F : (Fin m → Fin s) → Nat` over all `s^m` tuples in `(Fin s)^m`. -/
def tupleSum : (m s : Nat) → ((Fin m → Fin s) → Nat) → Nat
  | 0, _, F => F (fun i => Fin.elim0 i)
  | m + 1, s, F => nsum s (fun x => tupleSum m s (fun tail => F (finCons x tail)))

theorem tupleSum_congr {m s : Nat} {F G : (Fin m → Fin s) → Nat} (h : ∀ φ, F φ = G φ) :
    tupleSum m s F = tupleSum m s G := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    simp only [tupleSum]
    apply nsum_congr
    intro x
    exact ih (fun tail => h (finCons x tail))

/-- `tupleSum` is invariant under swapping ANY two coordinates `u₁, u₂ : Fin m` of the tuple. -/
theorem tupleSum_swap {m s : Nat} (u₁ u₂ : Fin m) (F : (Fin m → Fin s) → Nat) :
    tupleSum m s (fun φ => F (fun j => φ (swapFin u₁ u₂ j))) = tupleSum m s F := by
  induction m with
  | zero => exact Fin.elim0 u₁
  | succ m ih =>
    have hswap_succ : ∀ (a b : Fin m) (G : (Fin (m + 1) → Fin s) → Nat),
        tupleSum (m + 1) s (fun φ => G (fun j => φ (swapFin a.succ b.succ j))) =
        tupleSum (m + 1) s G := by
      intro a b G
      simp only [tupleSum]
      apply nsum_congr; intro x
      have hinner : (fun tail : Fin m → Fin s =>
            G (fun j => (finCons x tail) (swapFin a.succ b.succ j))) =
          (fun tail : Fin m → Fin s =>
            G (finCons x (fun i => tail (swapFin a b i)))) := by
        funext tail; congr 1; funext j
        refine Fin.cases ?_ ?_ j
        · simp [finCons, swapFin_succ_zero]
        · intro i; simp [finCons, swapFin_succ_succ]
      rw [hinner]
      exact ih a b (fun tail => G (finCons x tail))
    have hswap01 : ∀ {m' : Nat} (G : (Fin (m' + 2) → Fin s) → Nat),
        tupleSum (m' + 2) s
          (fun φ => G (fun j => φ (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩ j))) =
        tupleSum (m' + 2) s G := by
      intro m' G
      simp only [tupleSum]
      rw [nsum_comm]
      apply nsum_congr; intro x0
      apply nsum_congr; intro x1
      apply tupleSum_congr; intro tail
      congr 1; funext j
      refine Fin.cases ?_ ?_ j
      · have h0 : swapFin (⟨0, by omega⟩ : Fin (m' + 2)) ⟨1, by omega⟩ 0 = ⟨1, by omega⟩ :=
          swapFin_left _ _
        rw [h0]; rfl
      · intro j'
        refine Fin.cases ?_ ?_ j'
        · have h1 : swapFin (⟨0, by omega⟩ : Fin (m' + 2)) ⟨1, by omega⟩
              (0 : Fin (m' + 1)).succ = ⟨0, by omega⟩ := swapFin_right _ _
          rw [h1]; rfl
        · intro i
          have htail : swapFin (⟨0, by omega⟩ : Fin (m' + 2)) ⟨1, by omega⟩ i.succ.succ = i.succ.succ := by
            apply swapFin_ne
            · intro he; have := congrArg Fin.val he; simp at this
            · intro he; have := congrArg Fin.val he; simp at this
          rw [htail]; rfl
    have hswap_zero : ∀ (k : Fin (m + 1)) (G : (Fin (m + 1) → Fin s) → Nat),
        tupleSum (m + 1) s (fun φ => G (fun j => φ (swapFin 0 k j))) =
        tupleSum (m + 1) s G := by
      intro k G
      refine Fin.cases ?_ ?_ k
      · apply tupleSum_congr; intro φ; congr 1; funext j; rw [swapFin_self]
      · intro k'
        cases m with
        | zero => exact Fin.elim0 k'
        | succ m' =>
          have hcomp :
              (fun φ : Fin (m' + 2) → Fin s => G (fun j => φ (swapFin 0 k'.succ j))) =
              (fun φ : Fin (m' + 2) → Fin s =>
                G (fun j => φ (swapFin ⟨1, by omega⟩ k'.succ
                  (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩
                    (swapFin ⟨1, by omega⟩ k'.succ j))))) := by
            funext φ; congr 1; funext j; exact congrArg φ (swapFin_zero_succ_decomp k' j)
          rw [hcomp]
          have h1' : (⟨1, by omega⟩ : Fin (m' + 2)) = (⟨0, by omega⟩ : Fin (m' + 1)).succ := by ext; simp
          let G1 : (Fin (m' + 2) → Fin s) → Nat :=
            fun φ => G (fun j => φ (swapFin ⟨1, by omega⟩ k'.succ j))
          let G2 : (Fin (m' + 2) → Fin s) → Nat :=
            fun φ => G1 (fun j => φ (swapFin ⟨0, by omega⟩ ⟨1, by omega⟩ j))
          calc tupleSum (m' + 2) s (fun φ => G2 (fun j => φ (swapFin ⟨1, by omega⟩ k'.succ j)))
              = tupleSum (m' + 2) s G2 := by rw [h1']; exact hswap_succ ⟨0, by omega⟩ k' G2
            _ = tupleSum (m' + 2) s G1 := hswap01 G1
            _ = tupleSum (m' + 2) s G := by
                show tupleSum (m' + 2) s (fun φ => G (fun j => φ (swapFin ⟨1, by omega⟩ k'.succ j))) = _
                rw [h1']; exact hswap_succ ⟨0, by omega⟩ k' G
    refine Fin.cases ?_ ?_ u₁
    · exact hswap_zero u₂ F
    · intro a
      refine Fin.cases ?_ ?_ u₂
      · have hcomm : (fun φ : Fin (m + 1) → Fin s => F (fun j => φ (swapFin a.succ 0 j))) =
            (fun φ => F (fun j => φ (swapFin 0 a.succ j))) := by
          funext φ; congr 1; funext j; rw [swapFin_comm]
        rw [hcomm]; exact hswap_zero a.succ F
      · intro b
        exact hswap_succ a b F

/-- Decidable view-consistency check for a finite-support contribution tuple `φ : Fin m → G`. -/
def viewConsistentBool {G : Type} [CommRingOps G] [DecidableEq G] {m : Nat}
    (C : Fin m → Bool) (rev : Fin m → G) (S : G) (φ : Fin m → G) : Bool :=
  decide (rsum m φ = S ∧ ∀ j : Fin m, C j = true → φ j = rev j)

/-- Unnormalized conditional probability mass that uncorrupted honest dealer `u` contributed `val`,
given public aggregate sum `S = ∑_{j < m} φ_j` and corrupted openings `{φ_j}_{j ∈ C}`, summed over
all finite-support tuples in `(Fin s)^m` mapped via `supp : Fin s → G`. -/
def condWeight {G : Type} [CommRingOps G] [DecidableEq G] (m s : Nat)
    (supp : Fin s → G) (w : G → Nat) (C : Fin m → Bool) (rev : Fin m → G)
    (S : G) (u : Fin m) (val : G) : Nat :=
  tupleSum m s (fun idx =>
    let φ : Fin m → G := fun j => supp (idx j)
    if viewConsistentBool C rev S φ && decide (φ u = val) then jointWeight w φ else 0)

/-- **Theorem 2 (`sparse_sum_exchangeable` — Exact Lemma X Zero-Erasure Exchangeability)**:
For ANY `LawfulCommRing G`, ANY finite-support distribution `(supp, w)`, ANY adaptive corruption
mask `C : Fin m → Bool`, ANY revealed corrupt openings `rev`, ANY public aggregate sum `S`, and
ANY two uncorrupted honest dealers `u₁, u₂ ∈ Qual \ C` (`C u₁ = false`, `C u₂ = false`), the exact
conditional distribution of `φ_{u₁}` given `(S, {φ_j}_{j ∈ C})` is **identically equal** to the
exact conditional distribution of `φ_{u₂}` given `(S, {φ_j}_{j ∈ C})`.

Consequently, a zero-erasure simulator that designates an unknown surviving honest dealer lazily
induces the EXACT same joint distribution as the real protocol! -/
theorem sparse_sum_exchangeable {G : Type} [LawfulCommRing G] [DecidableEq G]
    (m s : Nat) (supp : Fin s → G) (w : G → Nat)
    (C : Fin m → Bool) (rev : Fin m → G) (S : G)
    (u₁ u₂ : Fin m) (hu₁ : C u₁ = false) (hu₂ : C u₂ = false) (val : G) :
    condWeight m s supp w C rev S u₁ val = condWeight m s supp w C rev S u₂ val := by
  unfold condWeight
  rw [← tupleSum_swap u₁ u₂]
  apply tupleSum_congr
  intro idx
  let φ : Fin m → G := fun j => supp (idx j)
  let σ : FinPerm m := FinPerm.swap u₁ u₂
  have hfix : ∀ j, C j = true → σ.toFun j = j := by
    intro j hj
    have hne1 : j ≠ u₁ := by intro h; subst h; rw [hu₁] at hj; cases hj
    have hne2 : j ≠ u₂ := by intro h; subst h; rw [hu₂] at hj; cases hj
    exact swapFin_ne hne1 hne2
  have hex := sparse_sum_pointwise_exchangeable w C rev S σ hfix φ
  have hview : viewConsistentBool C rev S (fun j => φ (σ.toFun j)) =
      viewConsistentBool C rev S φ := by
    unfold viewConsistentBool
    exact decide_eq_decide.mpr hex.1
  have hval : (fun j => φ (σ.toFun j)) u₁ = φ u₂ := by
    show φ (swapFin u₁ u₂ u₁) = φ u₂
    rw [swapFin_left]
  show (if viewConsistentBool C rev S (fun j => φ (σ.toFun j)) &&
           decide ((fun j => φ (σ.toFun j)) u₁ = val)
        then jointWeight w (fun j => φ (σ.toFun j)) else 0) =
       (if viewConsistentBool C rev S φ && decide (φ u₂ = val)
        then jointWeight w φ else 0)
  rw [hview, hval, hex.2]

/-- Count of corrupted (`true`) indices in a Boolean corruption mask `C : Fin m → Bool`. -/
def countCorrupted : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, C => countCorrupted (fun i : Fin m => C i.castSucc) + if C (Fin.last m) then 1 else 0

/-- If `countCorrupted C < m`, there constructively exists an uncorrupted honest dealer `u* : Fin m`. -/
theorem exists_uncorrupted_of_count_lt {m : Nat} (C : Fin m → Bool) (h : countCorrupted C < m) :
    ∃ u : Fin m, C u = false := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold countCorrupted at h
    cases hlast : C (Fin.last m) with
    | false => exact ⟨Fin.last m, hlast⟩
    | true =>
      rw [hlast] at h
      simp only [↓reduceIte] at h
      obtain ⟨u, hu⟩ := ih (fun i => C i.castSucc) (by omega)
      exact ⟨u.castSucc, hu⟩

/-- Sum of a single-coordinate impulse `j ↦ if j = u then x else 0` equals `x`. -/
theorem rsum_impulse {G : Type} [LawfulCommRing G] :
    ∀ {m : Nat} (u : Fin m) (x : G), rsum m (fun j => if j = u then x else zero) = x
  | 0, u, _ => Fin.elim0 u
  | m + 1, u, x => by
    rw [rsum_succ]
    by_cases hlu : u = Fin.last m
    · subst hlu
      have hzero : rsum m (fun i : Fin m => if i.castSucc = Fin.last m then x else zero) = zero := by
        have hfn : (fun i : Fin m => if i.castSucc = Fin.last m then x else zero) =
            (fun _ => zero) := by
          funext i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp [Fin.last] at this; have := i.isLt; omega
          simp [hne]
        rw [hfn]
        clear hfn
        induction m with
        | zero => rfl
        | succ m' ihm' => rw [rsum_succ, ihm', add_zero]
      rw [hzero]
      simp only [↓reduceIte, zero_add]
    · have hu_lt : u.val < m := by
        have := u.isLt
        have hne : u.val ≠ m := fun hv => hlu (by ext; exact hv)
        omega
      let u' : Fin m := ⟨u.val, hu_lt⟩
      have hcast : ∀ i : Fin m, (i.castSucc = u) ↔ (i = u') := by
        intro i; constructor
        · intro h; ext; simpa [u'] using congrArg Fin.val h
        · intro h; ext; simpa [u'] using congrArg Fin.val h
      have hcongr : rsum m (fun i : Fin m => if i.castSucc = u then x else zero) =
          rsum m (fun i : Fin m => if i = u' then x else zero) := by
        apply rsum_congr; intro i
        by_cases hi : i = u'
        · have hi' : i.castSucc = u := (hcast i).mpr hi
          subst hi
          simp only [hi', ↓reduceIte]
        · have hi' : i.castSucc ≠ u := fun h => hi ((hcast i).mp h)
          simp only [hi, hi', ↓reduceIte]
      have hlast_ne : Fin.last m ≠ u := fun h => hlu h.symm
      rw [hcongr, rsum_impulse u' x]
      simp only [hlast_ne, ↓reduceIte, add_zero]

/-- Updating a single coordinate `u` in `rsum m` shifts the sum by `x` relative to zeroing `u`. -/
theorem rsum_update_eq {G : Type} [LawfulCommRing G] {m : Nat}
    (u : Fin m) (v : Fin m → G) (x : G) :
    rsum m (fun j => if j = u then x else v j) =
      add x (rsum m (fun j => if j = u then zero else v j)) := by
  have hsplit : (fun j : Fin m => if j = u then x else v j) =
      (fun j => add (if j = u then x else zero) (if j = u then zero else v j)) := by
    funext j
    by_cases hj : j = u
    · subst hj; simp [add_zero]
    · simp [hj, zero_add]
  rw [hsplit, rsum_add, rsum_impulse]

/-- **Zero-Erasure Lazy-Designation Absorption (`lazy_designation_survivor_absorbs`)**:
Whenever at least one dealer `u* ∈ Qual` remains uncorrupted (`C u* = false`, guaranteed whenever
`countCorrupted C < m`), for ANY public aggregate target `S` and ANY pre-sampled vector `v` for all
other dealers `j ≠ u*`, there exists a UNIQUE contribution `δ` at seat `u*` realizing the exact
aggregate sum `S` while leaving every `j ≠ u*` (including every corrupted dealer `j ∈ C`) untouched! -/
theorem lazy_designation_survivor_absorbs {G : Type} [LawfulCommRing G] {m : Nat}
    (C : Fin m → Bool) (hsurv : countCorrupted C < m)
    (v : Fin m → G) (S : G) :
    ∃ u : Fin m, C u = false ∧
      ∃ δ : G,
        let φ : Fin m → G := fun j => if j = u then δ else v j
        rsum m φ = S ∧ (∀ j, j ≠ u → φ j = v j) ∧
        (∀ δ' : G, rsum m (fun j => if j = u then δ' else v j) = S → δ' = δ) := by
  obtain ⟨u, hu⟩ := exists_uncorrupted_of_count_lt C hsurv
  let rest := rsum m (fun j => if j = u then zero else v j)
  refine ⟨u, hu, sub S rest, ?_, ?_, ?_⟩
  · rw [rsum_update_eq]
    exact sub_add_cancel S rest
  · intro j hj; simp [hj]
  · intro δ' hδ'
    rw [rsum_update_eq] at hδ'
    apply add_right_cancel (c := rest)
    rw [hδ', sub_add_cancel]

/-- Non-vacuous witness: 3 dealers over `ZqSign` with a lopsided 3-point distribution (`w = [1, 3, 7]`),
corrupted dealer `0` opened to `2`, public aggregate `S = 5`, checking uncorrupted dealers `1` and `2`
have identical conditional weight at `val = 1`. -/
def lopsidedSupp : Fin 3 → ZqSign
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩

def lopsidedW (x : ZqSign) : Nat :=
  if x.val = 1 then 1 else if x.val = 2 then 3 else 7

theorem witness_sparse_sum_exchangeable_lopsided :
    let C : Fin 3 → Bool := fun j => decide (j.val = 0)
    let rev : Fin 3 → ZqSign := fun _ => ⟨2, by decide⟩
    let S : ZqSign := ⟨5, by decide⟩
    let u₁ : Fin 3 := ⟨1, by decide⟩
    let u₂ : Fin 3 := ⟨2, by decide⟩
    condWeight 3 3 lopsidedSupp lopsidedW C rev S u₁ ⟨1, by decide⟩ =
      condWeight 3 3 lopsidedSupp lopsidedW C rev S u₂ ⟨1, by decide⟩ ∧
    condWeight 3 3 lopsidedSupp lopsidedW C rev S u₁ ⟨1, by decide⟩ = 9 := by
  constructor
  · exact sparse_sum_exchangeable 3 3 lopsidedSupp lopsidedW
      (fun j => decide (j.val = 0)) (fun _ => ⟨2, by decide⟩) ⟨5, by decide⟩
      ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) ⟨1, by decide⟩
  · decide

end Exchangeability

/-! ## 5. Exact Combinatorial & Rational Hypergeometric Survivor Bounds (`anonymous_sortition_honest_survivor_bound`) -/

section HypergeometricBounds

/-- Exact binomial coefficient `C(n, k)` defined via Pascal's recurrence. -/
def nChooseK : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChooseK n k + nChooseK n (k + 1)

@[simp] theorem nChooseK_zero_right (n : Nat) : nChooseK n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem nChooseK_zero_succ (k : Nat) : nChooseK 0 (k + 1) = 0 := rfl

theorem nChooseK_succ_succ (n k : Nat) :
    nChooseK (n + 1) (k + 1) = nChooseK n k + nChooseK n (k + 1) := rfl

theorem nChooseK_eq_zero_of_lt {n k : Nat} (h : n < k) : nChooseK n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [nChooseK_succ_succ, ih (by omega), ih (by omega)]

@[simp] theorem nChooseK_self (n : Nat) : nChooseK n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nChooseK_succ_succ, ih, nChooseK_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem nChooseK_pos {n k : Nat} (h : k ≤ n) : 0 < nChooseK n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ n ih =>
    cases k with
    | zero => simp [nChooseK]
    | succ k' =>
      rw [nChooseK_succ_succ]
      have h1 := ih (k := k') (by omega)
      omega

/-- Exact binomial stepping identity `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)`. -/
theorem succ_mul_nChooseK (n k : Nat) :
    (k + 1) * nChooseK n (k + 1) = (n - k) * nChooseK n k := by
  induction n generalizing k with
  | zero => simp [nChooseK]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, nChooseK_zero_right, Nat.mul_one]
      clear ih
      induction n with
      | zero => rfl
      | succ n' ihn' => rw [nChooseK_succ_succ, nChooseK_zero_right, ihn']; omega
    | succ k' =>
      rw [nChooseK_succ_succ, Nat.mul_add]
      have h1 := ih (k' + 1)
      have h2 := ih k'
      by_cases hle : k' + 1 ≤ n
      · have hmul : (k' + 2) * nChooseK n (k' + 1) =
            (k' + 1) * nChooseK n (k' + 1) + nChooseK n (k' + 1) := by
          rw [show k' + 2 = (k' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [hmul, h1, h2]
        have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
        have hstep :
            (n - k') * nChooseK n k' + nChooseK n (k' + 1) +
              (n - (k' + 1)) * nChooseK n (k' + 1) =
            (n - k') * (nChooseK n k' + nChooseK n (k' + 1)) := by
          rw [Nat.mul_add, hsub, Nat.add_mul, Nat.one_mul]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        simpa [Nat.succ_sub_succ, nChooseK_succ_succ, Nat.add_assoc] using hstep
      · have hzero1 : nChooseK n (k' + 1) = 0 := nChooseK_eq_zero_of_lt (by omega)
        have hzero2 : nChooseK n (k' + 2) = 0 := nChooseK_eq_zero_of_lt (by omega)
        have hsub0 : n + 1 - (k' + 1) = 0 := by omega
        rw [hzero1, hzero2, hsub0]
        simp

/-- Hypergeometric PMF numerator: number of `m`-cohorts from `(n - f)` honest and `f` corrupt seats
containing exactly `j` honest seats. -/
def hypergeomCount (n f m j : Nat) : Nat :=
  nChooseK (n - f) j * nChooseK f (m - j)

/-- Sum of `g 0 + g 1 + ... + g m` (`m + 1` terms). -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, g => g 0
  | m + 1, g => sumRange m g + g (m + 1)

theorem sumRange_congr {m : Nat} {g₁ g₂ : Nat → Nat} (h : ∀ j ≤ m, g₁ j = g₂ j) :
    sumRange m g₁ = sumRange m g₂ := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRange, ih (fun j hj => h j (Nat.le_trans hj (Nat.le_succ m))), h (m + 1) (Nat.le_refl _)]

theorem sumRange_add (m : Nat) (g₁ g₂ : Nat → Nat) :
    sumRange m (fun j => g₁ j + g₂ j) = sumRange m g₁ + sumRange m g₂ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]; omega

theorem sumRange_zero_ite (m c : Nat) :
    sumRange m (fun j => if j = 0 then c else 0) = c := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih]

theorem sumRange_shift (k : Nat) (g : Nat → Nat) :
    sumRange (k + 1) g = g 0 + sumRange k (fun j => g (j + 1)) := by
  induction k with
  | zero => rfl
  | succ k' ihk =>
    show sumRange (k' + 1) g + g (k' + 2) = g 0 + (sumRange k' (fun j => g (j + 1)) + g (k' + 2))
    rw [ihk, Nat.add_assoc]

/-- **Exact Vandermonde's Identity**:
`∑_{j = 0}^m C(a, j) · C(b, m - j) = C(a + b, m)` — proving the exact hypergeometric counts sum
identically to the total number of `m`-cohorts `C(n, m)`! -/
theorem vandermonde_identity (a b m : Nat) :
    sumRange m (fun j => nChooseK a j * nChooseK b (m - j)) = nChooseK (a + b) m := by
  induction a generalizing m with
  | zero =>
    rw [Nat.zero_add]
    have htail : ∀ j ≤ m, nChooseK 0 j * nChooseK b (m - j) =
        if j = 0 then nChooseK b m else 0 := by
      intro j _
      cases j with
      | zero => simp [nChooseK]
      | succ j' => simp [nChooseK]
    rw [sumRange_congr htail, sumRange_zero_ite]
  | succ a iha =>
    cases m with
    | zero => simp [sumRange, nChooseK]
    | succ m =>
      rw [Nat.succ_add, nChooseK_succ_succ]
      rw [← iha m, ← iha (m + 1)]
      rw [sumRange_shift m]
      have hexp : sumRange m (fun j => nChooseK (a + 1) (j + 1) * nChooseK b (m + 1 - (j + 1))) =
          sumRange m (fun j => nChooseK a j * nChooseK b (m - j)) +
          sumRange m (fun j => nChooseK a (j + 1) * nChooseK b (m - j)) := by
        rw [← sumRange_add]
        apply sumRange_congr
        intro j _
        simp only [Nat.succ_sub_succ, nChooseK_succ_succ, Nat.add_mul]
      rw [hexp]
      have hrhs_split : sumRange (m + 1) (fun j => nChooseK a j * nChooseK b (m + 1 - j)) =
          nChooseK a 0 * nChooseK b (m + 1) +
          sumRange m (fun j => nChooseK a (j + 1) * nChooseK b (m - j)) := by
        rw [sumRange_shift m]
        congr 1
        apply sumRange_congr
        intro j _; simp only [Nat.succ_sub_succ]
      rw [hrhs_split]
      simp only [nChooseK_zero_right, Nat.sub_zero]
      omega

/-- Exact hypergeometric normalization for any committee `(n, f, m)` with `f ≤ n`. -/
theorem hypergeom_sum_eq_choose (n f m : Nat) (hf : f ≤ n) :
    sumRange m (fun j => hypergeomCount n f m j) = nChooseK n m := by
  unfold hypergeomCount
  rw [vandermonde_identity (n - f) f m, Nat.sub_add_cancel hf]

/-- Count of `m`-cohorts containing at most `max_honest` uncorrupted honest dealers. -/
def hypergeomBadCount (n f m max_honest : Nat) : Nat :=
  sumRange max_honest (fun j => hypergeomCount n f m j)

/-- Exact count of `m`-cohorts containing `0` uncorrupted honest dealers equals `C(f, m)`. -/
theorem hypergeom_zero_honest_count (n f m : Nat) :
    hypergeomBadCount n f m 0 = nChooseK f m := by
  simp [hypergeomBadCount, sumRange, hypergeomCount, nChooseK_zero_right, Nat.one_mul]

/-- **Theorem 3 (`anonymous_sortition_honest_survivor_bound`)**:
For EVERY BFT committee `(n, f)` satisfying `3 * f < n` (`f < n / 3`) and EVERY cohort size `m ≤ n`:
1. The exact number of `m`-cohorts leaving `0` uncorrupted honest dealers (`C(f, m)`) satisfies the
   exact rational exponential bound:
   `3 ^ m * nChooseK f m ≤ nChooseK n m`  (i.e. `Pr[0 honest survivors] ≤ 1 / 3^m`).
2. Whenever `f < m`, zero-honest-survivor failure is deterministically impossible (`nChooseK f m = 0`).
3. The total cohort space `nChooseK n m` is strictly positive (`0 < nChooseK n m`), making the
   rational bound non-vacuous. -/
theorem anonymous_sortition_honest_survivor_bound (n f m : Nat) (hbft : 3 * f < n) (hm : m ≤ n) :
    3 ^ m * nChooseK f m ≤ nChooseK n m ∧
    (f < m → nChooseK f m = 0) ∧
    0 < nChooseK n m := by
  refine ⟨?_, fun hlt => nChooseK_eq_zero_of_lt hlt, nChooseK_pos hm⟩
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hlt : f < m + 1
    · rw [nChooseK_eq_zero_of_lt hlt, Nat.mul_zero]
      exact Nat.zero_le _
    · have hm_lt_f : m < f := by omega
      have hprev : 3 ^ m * nChooseK f m ≤ nChooseK n m := ih (by omega)
      -- Multiply both sides by `(m + 1) > 0` and apply `succ_mul_nChooseK`.
      have hmul : (m + 1) * (3 ^ (m + 1) * nChooseK f (m + 1)) ≤
          (m + 1) * nChooseK n (m + 1) := by
        have hstep_f := succ_mul_nChooseK f m
        have hstep_n := succ_mul_nChooseK n m
        have h3_le : 3 * (f - m) ≤ n - m := by omega
        calc (m + 1) * (3 ^ (m + 1) * nChooseK f (m + 1))
            = 3 ^ (m + 1) * ((m + 1) * nChooseK f (m + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) (3 ^ (m + 1)), Nat.mul_assoc]
          _ = 3 ^ (m + 1) * ((f - m) * nChooseK f m) := by rw [hstep_f]
          _ = (3 * (f - m)) * (3 ^ m * nChooseK f m) := by
              rw [Nat.pow_succ]
              have : 3 ^ m * 3 * ((f - m) * nChooseK f m) =
                  (3 * (f - m)) * (3 ^ m * nChooseK f m) := by
                calc 3 ^ m * 3 * ((f - m) * nChooseK f m)
                    = 3 ^ m * (3 * (f - m) * nChooseK f m) := by rw [Nat.mul_assoc, Nat.mul_assoc]
                  _ = 3 ^ m * (nChooseK f m * (3 * (f - m))) := by
                      rw [Nat.mul_comm (3 * (f - m)) (nChooseK f m)]
                  _ = (3 ^ m * nChooseK f m) * (3 * (f - m)) := by rw [← Nat.mul_assoc]
                  _ = (3 * (f - m)) * (3 ^ m * nChooseK f m) := by rw [Nat.mul_comm]
              exact this
          _ ≤ (n - m) * nChooseK n m := Nat.mul_le_mul h3_le hprev
          _ = (m + 1) * nChooseK n (m + 1) := hstep_n.symm
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)

/-- Kernel-verified arithmetic milestone: `2^128 ≤ 3^81` (`81 · log2(3) ≈ 128.38 > 128`). -/
theorem pow2_128_le_pow3_81 : 2 ^ 128 ≤ 3 ^ 81 := by decide

/-- **Universal 128-Bit Hypergeometric Survivor Bound (`anonymous_sortition_128bit_survivor_bound`)**:
For EVERY BFT committee `(n, f)` with `3 * f < n` (including `n = 16,384`, `32,768`, `100,000`, and
arbitrarily large `n`) and EVERY cohort size `81 ≤ m ≤ n`:
`2 ^ 128 * C(f, m) ≤ C(n, m)`, i.e. `Pr[Hypergeom(n, n - f, m) = 0] ≤ 2^-128`! -/
theorem anonymous_sortition_128bit_survivor_bound (n f m : Nat)
    (hbft : 3 * f < n) (hm81 : 81 ≤ m) (hmn : m ≤ n) :
    2 ^ 128 * nChooseK f m ≤ nChooseK n m := by
  have h1 : 2 ^ 128 ≤ 3 ^ m :=
    Nat.le_trans pow2_128_le_pow3_81 (Nat.pow_le_pow_right (by decide) hm81)
  have h2 := (anonymous_sortition_honest_survivor_bound n f m hbft hmn).1
  exact Nat.le_trans (Nat.mul_le_mul_right (nChooseK f m) h1) h2

/-- **End-to-End Composition (`sparse_dealing_adaptive_zero_erasure_soundness`)**:
Combining `anonymous_sortition_128bit_survivor_bound`, `sparse_sum_exchangeable`, and
`lazy_designation_survivor_absorbs`:
1. At `3 * f < n` and `81 ≤ m ≤ n`, at most a `2^-128` fraction of anonymous `m`-cohorts can be
   exhausted by any `|C| ≤ f` adaptive corruption set (`2^128 · C(f, m) ≤ C(n, m)`).
2. On EVERY surviving cohort (`countCorrupted C < m`), at least one uncorrupted honest dealer
   absorbs any public aggregate `S = ∑_{j ∈ Qual} φ_j`, and every pair of uncorrupted honest
   dealers `u₁, u₂ ∈ Qual \ C` has identically equal conditional distribution given `(S, {φ_j}_{j ∈ C})`
   with **zero randomness erasure**. -/
theorem sparse_dealing_adaptive_zero_erasure_soundness {G : Type} [LawfulCommRing G] [DecidableEq G]
    (n f m s : Nat) (hbft : 3 * f < n) (hm81 : 81 ≤ m) (hmn : m ≤ n)
    (supp : Fin s → G) (w : G → Nat)
    (C : Fin m → Bool) (hsurv : countCorrupted C < m)
    (rev : Fin m → G) (S : G) :
    (2 ^ 128 * nChooseK f m ≤ nChooseK n m) ∧
    (∃ u : Fin m, C u = false ∧
      ∀ v : Fin m → G, ∃ δ : G,
        rsum m (fun j => if j = u then δ else v j) = S) ∧
    (∀ u₁ u₂ : Fin m, C u₁ = false → C u₂ = false → ∀ val : G,
      condWeight m s supp w C rev S u₁ val = condWeight m s supp w C rev S u₂ val) := by
  refine ⟨anonymous_sortition_128bit_survivor_bound n f m hbft hm81 hmn, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_uncorrupted_of_count_lt C hsurv
    refine ⟨u, hu, fun v => ?_⟩
    let rest := rsum m (fun j => if j = u then zero else v j)
    refine ⟨sub S rest, ?_⟩
    rw [rsum_update_eq]
    exact sub_add_cancel S rest
  · intro u₁ u₂ hu₁ hu₂ val
    exact sparse_sum_exchangeable m s supp w C rev S u₁ u₂ hu₁ hu₂ val

/-- Concrete exact hypergeometric witness matching `sortition.rs`:
`Pr[Hypergeom(10, 6, 5) <= 1] = 6 / 252`. -/
theorem witness_hypergeom_10_6_5 :
    hypergeomBadCount 10 4 5 1 = 6 ∧ nChooseK 10 5 = 252 := by
  decide

/-- Concrete 128-bit survivor witness at `n = 100,000`, `f = 33,333`, `m = 81`:
`2^128 · C(33333, 81) ≤ C(100000, 81)` (zero floating-point approximation). -/
theorem witness_128bit_cohort_100k :
    2 ^ 128 * nChooseK 33333 81 ≤ nChooseK 100000 81 ∧
    0 < nChooseK 100000 81 :=
  ⟨anonymous_sortition_128bit_survivor_bound 100000 33333 81 (by decide) (by decide) (by decide),
   nChooseK_pos (by decide)⟩

end HypergeometricBounds

/-! ## 6. `Fft32` Table Conformance and Shared Known Answer -/

section TwiddleConformance

variable {R : Type} [LawfulCommRing R]

/-- Entry `len + j` (`len = 2^s`) of the twiddle table built by `Fft32::new` for a size-`2^k`
transform: `ω^(j * (n / (2 * len)))`. -/
def fft32Twiddle (k s j : Nat) (ω : R) : R :=
  rpow ω (j * (2 ^ k / (2 * 2 ^ s)))

theorem fftLayer_twiddle_eq_fft32_table (k s j : Nat) (hs : s < k) (ω : R) :
    rpow (rpow ω (2 ^ (k - (s + 1)))) j = fft32Twiddle k s j ω := by
  unfold fft32Twiddle
  have h2 : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2, Nat.pow_div (Nat.succ_le_of_lt hs) (by decide), Nat.mul_comm, rpow_mul]

end TwiddleConformance

theorem witness_fft8_known_answer :
    (List.ofFn fun i : Fin (2 ^ 3) => (iterativeFft 3 omega8 samplePoly8 i).val) =
      [222068, 2842751, 42227779, 186693762, 268338245, 81612807, 226078790, 265463818] := by
  decide +kernel

/-! ## 7. Censored Inclusion: Honest Survivors Under an Adversarial Proposer -/

section CensoredInclusion

/-- Number of `true` entries of a Boolean mask over `Fin n`. -/
abbrev maskCard {n : Nat} (S : Fin n → Bool) : Nat := countCorrupted S

theorem maskCard_succ {n : Nat} (S : Fin (n + 1) → Bool) :
    maskCard S =
      maskCard (fun i : Fin n => S i.castSucc) + (if S (Fin.last n) then 1 else 0) := rfl

theorem maskCard_le_of_subset {n : Nat} (S T : Fin n → Bool)
    (h : ∀ i, S i = true → T i = true) : maskCard S ≤ maskCard T := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [maskCard_succ, maskCard_succ]
    have h1 := ih (fun i => S i.castSucc) (fun i => T i.castSucc) (fun i hi => h i.castSucc hi)
    cases hS : S (Fin.last n) with
    | false =>
      cases hT : T (Fin.last n) <;> simp <;> omega
    | true =>
      rw [h _ hS]; simp; omega

theorem maskCard_lt_of_ssubset {n : Nat} (S T : Fin n → Bool)
    (h : ∀ j, S j = true → T j = true) (i : Fin n) (hT : T i = true) (hS : S i = false) :
    maskCard S < maskCard T := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [maskCard_succ, maskCard_succ]
    have hsub : ∀ j : Fin n, S j.castSucc = true → T j.castSucc = true := fun j hj => h j.castSucc hj
    have hle := maskCard_le_of_subset (fun j => S j.castSucc) (fun j => T j.castSucc) hsub
    by_cases hi : i = Fin.last n
    · subst hi
      rw [hT, hS]; simp; omega
    · have hilt : i.val < n := by
        have := i.isLt
        have hne : i.val ≠ n := fun hv => hi (by ext; exact hv)
        omega
      have hcast : (⟨i.val, hilt⟩ : Fin n).castSucc = i := by ext; rfl
      have hlt := ih (fun j => S j.castSucc) (fun j => T j.castSucc) hsub ⟨i.val, hilt⟩
        (by show T (Fin.castSucc ⟨i.val, hilt⟩) = true; rw [hcast]; exact hT)
        (by show S (Fin.castSucc ⟨i.val, hilt⟩) = false; rw [hcast]; exact hS)
      cases hSl : S (Fin.last n) with
      | false => cases hTl : T (Fin.last n) <;> simp <;> omega
      | true => rw [h _ hSl]; simp; omega

theorem maskCard_split {n : Nat} (S P : Fin n → Bool) :
    maskCard S = maskCard (fun i => S i && P i) + maskCard (fun i => S i && !P i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maskCard_succ, maskCard_succ (fun i => S i && P i), maskCard_succ (fun i => S i && !P i)]
    rw [ih (fun i => S i.castSucc) (fun i => P i.castSucc)]
    cases S (Fin.last n) <;> cases P (Fin.last n) <;> simp <;> omega

theorem exists_of_maskCard_pos {n : Nat} (S : Fin n → Bool) (h : 0 < maskCard S) :
    ∃ i, S i = true := by
  induction n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    rw [maskCard_succ] at h
    cases hS : S (Fin.last n) with
    | true => exact ⟨Fin.last n, hS⟩
    | false =>
      rw [hS] at h
      simp at h
      obtain ⟨i, hi⟩ := ih (fun i => S i.castSucc) h
      exact ⟨i.castSucc, hi⟩

/-- **Censored-inclusion survivor theorem.** Whatever set of tickets an adversarial proposer
admits, if it admits at least `mMin` of them and at most `c` eligible ticket holders are corrupt,
then at least `mMin - c` admitted dealers are honest. -/
theorem censored_inclusion_honest_survivors {n : Nat}
    (corrupt eligible admitted : Fin n → Bool) (c mMin : Nat)
    (hadm : ∀ i, admitted i = true → eligible i = true)
    (hc : maskCard (fun i => eligible i && corrupt i) ≤ c)
    (hmin : mMin ≤ maskCard admitted) :
    mMin - c ≤ maskCard (fun i => admitted i && !corrupt i) := by
  have hsplit := maskCard_split admitted corrupt
  have hsub : maskCard (fun i => admitted i && corrupt i) ≤
      maskCard (fun i => eligible i && corrupt i) := by
    apply maskCard_le_of_subset
    intro i hi
    simp only [Bool.and_eq_true] at hi ⊢
    exact ⟨hadm i hi.1, hi.2⟩
  omega

theorem censored_inclusion_exists_honest {n : Nat}
    (corrupt eligible admitted : Fin n → Bool) (c mMin : Nat)
    (hadm : ∀ i, admitted i = true → eligible i = true)
    (hc : maskCard (fun i => eligible i && corrupt i) ≤ c)
    (hmin : mMin ≤ maskCard admitted) (hgt : c < mMin) :
    ∃ i, admitted i = true ∧ corrupt i = false := by
  have h := censored_inclusion_honest_survivors corrupt eligible admitted c mMin hadm hc hmin
  obtain ⟨i, hi⟩ := exists_of_maskCard_pos (fun i => admitted i && !corrupt i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact ⟨i, hi.1, hi.2⟩

end CensoredInclusion

/-! ## 8. Rank-Prefix Closed Cuts -/

section RankPrefixCut

/-- **Quorum intersection.** A vote set larger than the corruption bound contains an honest voter. -/
theorem quorum_has_honest_voter {n : Nat} (f : Nat) (corruptV voted : Fin n → Bool)
    (hf : maskCard corruptV ≤ f) (hq : f < maskCard voted) :
    ∃ v, voted v = true ∧ corruptV v = false := by
  have hsplit := maskCard_split voted corruptV
  have hsub : maskCard (fun i => voted i && corruptV i) ≤ maskCard corruptV := by
    apply maskCard_le_of_subset
    intro i hi
    simp only [Bool.and_eq_true] at hi
    exact hi.2
  obtain ⟨v, hv⟩ := exists_of_maskCard_pos (fun i => voted i && !corruptV i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
  exact ⟨v, hv.1, hv.2⟩

/-- **A certified cut is rank-prefix closed over disseminated tickets.** Each honest voter accepts
a cut only if every ticket it has seen that ranks below some member of the cut is itself in the
cut. If more than `f` validators voted and at most `f` are corrupt, every ticket seen by all
honest validators that ranks below a member of the cut is in the cut. -/
theorem certified_cut_rank_closed {n : Nat} {T : Type} (f : Nat)
    (corruptV voted : Fin n → Bool)
    (hf : maskCard corruptV ≤ f) (hq : f < maskCard voted)
    (cutT : T → Bool) (rankT : T → Nat) (seen : Fin n → T → Bool)
    (hvote : ∀ v, voted v = true → corruptV v = false →
      ∀ t u, cutT u = true → seen v t = true → rankT t < rankT u → cutT t = true)
    (t u : T) (hdiss : ∀ v, corruptV v = false → seen v t = true)
    (hu : cutT u = true) (hlt : rankT t < rankT u) : cutT t = true := by
  obtain ⟨v, hv, hhon⟩ := quorum_has_honest_voter f corruptV voted hf hq
  exact hvote v hv hhon t u hu (hdiss v hhon) hlt

/-- **Rank-prefix cut contains the lowest honest dealers.** Let `L` be a set of seats closed
downward in rank (the `|L|` lowest-ranked seats). If a cut of winning tickets is at least as large
as `L` and never omits an honest winner ranked below one of its members, then every honest seat of
`L` is in the cut, whichever cut the proposer chose. -/
theorem rank_prefix_cut_contains_lowest_honest {n : Nat} (rank : Fin n → Nat)
    (hinj : ∀ i j, rank i = rank j → i = j)
    (wins corrupt cut L : Fin n → Bool)
    (hwinsDown : ∀ i j, wins j = true → rank i < rank j → wins i = true)
    (hcutWins : ∀ j, cut j = true → wins j = true)
    (hclosed : ∀ i j, cut j = true → wins i = true → corrupt i = false →
      rank i < rank j → cut i = true)
    (hLdown : ∀ i j, L i = true → rank j < rank i → L j = true)
    (hsize : maskCard L ≤ maskCard cut)
    (i : Fin n) (hiL : L i = true) (hhon : corrupt i = false) : cut i = true := by
  cases hci : cut i with
  | true => rfl
  | false =>
    exfalso
    have hsub : ∀ j, cut j = true → L j = true := by
      intro j hj
      rcases Nat.lt_trichotomy (rank i) (rank j) with hlt | heq | hgt
      · have hcut := hclosed i j hj (hwinsDown i j (hcutWins j hj) hlt) hhon hlt
        rw [hci] at hcut; cases hcut
      · have hij := hinj i j heq
        subst hij
        rw [hci] at hj; cases hj
      · exact hLdown i j hiL hgt
    have hlt := maskCard_lt_of_ssubset cut L hsub i hiL hci
    omega

/-- The honest members of the lowest-ranked set are a lower bound on the honest members of any
rank-prefix closed cut of at least the same size. -/
theorem rank_prefix_cut_honest_dominates {n : Nat} (rank : Fin n → Nat)
    (hinj : ∀ i j, rank i = rank j → i = j)
    (wins corrupt cut L : Fin n → Bool)
    (hwinsDown : ∀ i j, wins j = true → rank i < rank j → wins i = true)
    (hcutWins : ∀ j, cut j = true → wins j = true)
    (hclosed : ∀ i j, cut j = true → wins i = true → corrupt i = false →
      rank i < rank j → cut i = true)
    (hLdown : ∀ i j, L i = true → rank j < rank i → L j = true)
    (hsize : maskCard L ≤ maskCard cut) :
    maskCard (fun i => L i && !corrupt i) ≤ maskCard (fun i => cut i && !corrupt i) := by
  apply maskCard_le_of_subset
  intro i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi ⊢
  exact ⟨rank_prefix_cut_contains_lowest_honest rank hinj wins corrupt cut L hwinsDown hcutWins
    hclosed hLdown hsize i hi.1 hi.2, hi.2⟩

end RankPrefixCut

/-! ## 9. Exact Subset Counting -/

section SubsetCounting

/-- Append one entry to a tuple over `Fin n`. -/
def finSnoc {n : Nat} {α : Type} (init : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then init ⟨i.val, h⟩ else x

theorem finSnoc_castSucc {n : Nat} {α : Type} (init : Fin n → α) (x : α) (i : Fin n) :
    finSnoc init x i.castSucc = init i := by
  simp [finSnoc]

theorem finSnoc_last {n : Nat} {α : Type} (init : Fin n → α) (x : α) :
    finSnoc init x (Fin.last n) = x := by
  simp [finSnoc]

/-- Number of Boolean masks over `Fin n` (subsets of the `n` seats) satisfying `P`. -/
def countMasks : (n : Nat) → ((Fin n → Bool) → Bool) → Nat
  | 0, P => if P (fun i => Fin.elim0 i) then 1 else 0
  | n + 1, P =>
    countMasks n (fun S => P (finSnoc S false)) + countMasks n (fun S => P (finSnoc S true))

theorem countMasks_congr {n : Nat} {P Q : (Fin n → Bool) → Bool} (h : ∀ S, P S = Q S) :
    countMasks n P = countMasks n Q := by
  induction n with
  | zero => simp only [countMasks, h]
  | succ n ih =>
    simp only [countMasks]
    rw [ih (fun S => h (finSnoc S false)), ih (fun S => h (finSnoc S true))]

theorem countMasks_false (n : Nat) : countMasks n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countMasks, ih]

/-- `S ⊆ C` as a Boolean, by recursion on the last seat. -/
def maskSubset : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, S, C =>
    maskSubset (fun i : Fin n => S i.castSucc) (fun i => C i.castSucc) &&
      (!S (Fin.last n) || C (Fin.last n))

theorem maskSubset_iff {n : Nat} (S C : Fin n → Bool) :
    maskSubset S C = true ↔ ∀ i, S i = true → C i = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    simp only [maskSubset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    rw [ih]
    constructor
    · rintro ⟨hinit, hlast⟩ i hi
      by_cases hlt : i.val < n
      · have hcast : (⟨i.val, hlt⟩ : Fin n).castSucc = i := by ext; rfl
        have := hinit ⟨i.val, hlt⟩ (by rw [hcast]; exact hi)
        rw [hcast] at this; exact this
      · have hil : i = Fin.last n := by
          ext; have := i.isLt; simp [Fin.last]; omega
        subst hil
        rcases hlast with h | h
        · rw [h] at hi; cases hi
        · exact h
    · intro h
      refine ⟨fun i hi => h i.castSucc hi, ?_⟩
      cases hS : S (Fin.last n) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h _ hS)

theorem maskCard_finSnoc {n : Nat} (S : Fin n → Bool) (b : Bool) :
    maskCard (finSnoc S b) = maskCard S + (if b then 1 else 0) := by
  rw [maskCard_succ, finSnoc_last]
  have : (fun i : Fin n => finSnoc S b i.castSucc) = S := by
    funext i; exact finSnoc_castSucc S b i
  rw [this]

theorem maskSubset_finSnoc {n : Nat} (S : Fin n → Bool) (b : Bool) (C : Fin (n + 1) → Bool) :
    maskSubset (finSnoc S b) C =
      (maskSubset S (fun i => C i.castSucc) && (!b || C (Fin.last n))) := by
  have : (fun i : Fin n => finSnoc S b i.castSucc) = S := by
    funext i; exact finSnoc_castSucc S b i
  simp only [maskSubset, finSnoc_last, this]

/-- **Exact subset count.** The number of `m`-element subsets of the seats that lie inside a set
`C` is `C(|C|, m)`. -/
theorem countMasks_subset_card (n : Nat) (C : Fin n → Bool) (m : Nat) :
    countMasks n (fun S => maskSubset S C && decide (maskCard S = m)) =
      nChooseK (maskCard C) m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => rfl
  | succ n ih =>
    simp only [countMasks]
    rw [maskCard_succ C]
    have hfalse : countMasks n
        (fun S => maskSubset (finSnoc S false) C && decide (maskCard (finSnoc S false) = m)) =
        nChooseK (maskCard (fun i : Fin n => C i.castSucc)) m := by
      rw [← ih (fun i => C i.castSucc) m]
      apply countMasks_congr
      intro S
      rw [maskSubset_finSnoc, maskCard_finSnoc]
      simp
    rw [hfalse]
    cases hC : C (Fin.last n) with
    | false =>
      have htrue : countMasks n
          (fun S => maskSubset (finSnoc S true) C && decide (maskCard (finSnoc S true) = m)) = 0 := by
        refine Eq.trans (countMasks_congr ?_) (countMasks_false n)
        intro S
        rw [maskSubset_finSnoc, hC]
        simp
      rw [htrue]
      simp
    | true =>
      cases m with
      | zero =>
        have htrue : countMasks n
            (fun S => maskSubset (finSnoc S true) C && decide (maskCard (finSnoc S true) = 0)) = 0 := by
          refine Eq.trans (countMasks_congr ?_) (countMasks_false n)
          intro S
          rw [maskCard_finSnoc]
          simp
        rw [htrue]
        simp
      | succ m' =>
        have htrue : countMasks n
            (fun S => maskSubset (finSnoc S true) C && decide (maskCard (finSnoc S true) = m' + 1)) =
            nChooseK (maskCard (fun i : Fin n => C i.castSucc)) m' := by
          rw [← ih (fun i => C i.castSucc) m']
          apply countMasks_congr
          intro S
          rw [maskSubset_finSnoc, maskCard_finSnoc, hC]
          simp
        rw [htrue]
        simp only [↓reduceIte]
        rw [nChooseK_succ_succ]
        omega

theorem maskCard_const_true (n : Nat) : maskCard (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [maskCard_succ, ih]; simp

/-- The number of `m`-element subsets of `n` seats is `C(n, m)`. -/
theorem countMasks_card (n m : Nat) :
    countMasks n (fun S => decide (maskCard S = m)) = nChooseK n m := by
  have h := countMasks_subset_card n (fun _ => true) m
  rw [maskCard_const_true] at h
  rw [← h]
  apply countMasks_congr
  intro S
  have : maskSubset S (fun _ => true) = true := (maskSubset_iff S _).mpr (fun _ _ => rfl)
  rw [this]; simp

end SubsetCounting

/-! ## 10. Exact Binomial Tail (Moment-Generating Bound) -/

section BinomialTail

/-- Unnormalized weight of at least `k` successes among `f` independent trials, each succeeding
with weight `a` and failing with weight `b - a` (success probability `a / b`), by conditioning on
the last trial. `binTailW a b f k / b ^ f = Pr[Bin(f, a / b) ≥ k]`. -/
def binTailW (a b : Nat) : Nat → Nat → Nat
  | f, 0 => b ^ f
  | 0, _ + 1 => 0
  | f + 1, k + 1 => a * binTailW a b f k + (b - a) * binTailW a b f (k + 1)

theorem binTailW_zero_right (a b f : Nat) : binTailW a b f 0 = b ^ f := by
  cases f <;> rfl

theorem binTailW_succ_succ (a b f k : Nat) :
    binTailW a b (f + 1) (k + 1) = a * binTailW a b f k + (b - a) * binTailW a b f (k + 1) := rfl

/-- **Exact moment-generating (Chernoff) tail bound in natural-number arithmetic.** For every
tilt `s / t ≥ 1`: `Pr[Bin(f, a / b) ≥ k] · (s / t)^k ≤ ((b - a) / b + (a / b)(s / t))^f`, stated
with all denominators cleared. -/
theorem binTailW_chernoff (a b s t : Nat) (hab : a ≤ b) (hts : t ≤ s) :
    ∀ f k : Nat,
      binTailW a b f k * s ^ k * t ^ f ≤ ((b - a) * t + a * s) ^ f * t ^ k := by
  have hM : b * t ≤ (b - a) * t + a * s := by
    have h1 : a * t ≤ a * s := Nat.mul_le_mul_left a hts
    have h2 : b * t = (b - a) * t + a * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hab]
    omega
  intro f
  induction f with
  | zero =>
    intro k
    cases k with
    | zero => simp [binTailW]
    | succ k => simp [binTailW]
  | succ f ih =>
    intro k
    cases k with
    | zero =>
      rw [binTailW_zero_right, Nat.pow_zero, Nat.mul_one, Nat.pow_zero, Nat.mul_one,
        ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hM (f + 1)
    | succ k =>
      rw [binTailW_succ_succ]
      have ih1 := ih k
      have ih2 := ih (k + 1)
      -- Abbreviate the non-linear atoms.
      generalize binTailW a b f k = T1 at ih1 ⊢
      generalize binTailW a b f (k + 1) = T2 at ih2 ⊢
      generalize hMdef : (b - a) * t + a * s = M at ih1 ih2 ⊢
      have e1 : a * T1 * s ^ (k + 1) * t ^ (f + 1) = (a * s * t) * (T1 * s ^ k * t ^ f) := by
        simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have e2 : (b - a) * T2 * s ^ (k + 1) * t ^ (f + 1) =
          ((b - a) * t) * (T2 * s ^ (k + 1) * t ^ f) := by
        simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have b1 : (a * s * t) * (T1 * s ^ k * t ^ f) ≤ (a * s * t) * (M ^ f * t ^ k) :=
        Nat.mul_le_mul_left _ ih1
      have b2 : ((b - a) * t) * (T2 * s ^ (k + 1) * t ^ f) ≤ ((b - a) * t) * (M ^ f * t ^ (k + 1)) :=
        Nat.mul_le_mul_left _ ih2
      have e3 : (a * s * t) * (M ^ f * t ^ k) + ((b - a) * t) * (M ^ f * t ^ (k + 1)) =
          M ^ (f + 1) * t ^ (k + 1) := by
        rw [← hMdef]
        simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm, Nat.add_comm]
      calc (a * T1 + (b - a) * T2) * s ^ (k + 1) * t ^ (f + 1)
          = a * T1 * s ^ (k + 1) * t ^ (f + 1) + (b - a) * T2 * s ^ (k + 1) * t ^ (f + 1) := by
            rw [Nat.add_mul, Nat.add_mul]
        _ = (a * s * t) * (T1 * s ^ k * t ^ f) + ((b - a) * t) * (T2 * s ^ (k + 1) * t ^ f) := by
            rw [e1, e2]
        _ ≤ (a * s * t) * (M ^ f * t ^ k) + ((b - a) * t) * (M ^ f * t ^ (k + 1)) :=
            Nat.add_le_add b1 b2
        _ = M ^ (f + 1) * t ^ (k + 1) := e3

/-- `Pr[Bin(10, 1/2) ≥ 3] = 968 / 1024`, the complement of the `56 / 1024` lower tail checked in
`sortition.rs`. -/
theorem witness_binTail_10_half_3 : binTailW 1 2 10 3 = 968 ∧ 2 ^ 10 - 968 = 56 := by decide

/-- A checked moment-generating certificate gives a tail bound: if the tilt `s / t ≥ 1` satisfies
`2^B · ((b - a) t + a s)^f · t^k ≤ b^f · s^k · t^f`, then `Pr[Bin(f, a / b) ≥ k] ≤ 2^-B`. -/
theorem binTailW_tail_of_certificate (a b s t f k B : Nat) (hab : a ≤ b) (hts : t ≤ s) (ht : 0 < t)
    (hcert : 2 ^ B * (((b - a) * t + a * s) ^ f * t ^ k) ≤ b ^ f * (s ^ k * t ^ f)) :
    2 ^ B * binTailW a b f k ≤ b ^ f := by
  have h1 := binTailW_chernoff a b s t hab hts f k
  have hpos : 0 < s ^ k * t ^ f :=
    Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le ht hts)) (Nat.pow_pos ht)
  have h3 : (2 ^ B * binTailW a b f k) * (s ^ k * t ^ f) ≤ b ^ f * (s ^ k * t ^ f) := by
    calc (2 ^ B * binTailW a b f k) * (s ^ k * t ^ f)
        = 2 ^ B * (binTailW a b f k * s ^ k * t ^ f) := by
          simp only [Nat.mul_assoc]
      _ ≤ 2 ^ B * (((b - a) * t + a * s) ^ f * t ^ k) := Nat.mul_le_mul_left _ h1
      _ ≤ b ^ f * (s ^ k * t ^ f) := hcert
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-- `threshold_u128` of `cohort_params(100000, 33333, 128)`: `p_sort = thr / 2^128`. -/
def thrRankClosed100k : Nat := 1327279367951085179797203635622903808

/-- `threshold_u128` of `cohort_params_censored_leader(100000, 33333, 1, 128)`. -/
def thrCensored100k : Nat := 9828943196090614893815783507638616064

set_option exponentiation.threshold 100000 in
/-- At `n = 100,000` with the rank-closed sortition threshold, more than `m_qual_max = 674`
winners among all seats has probability at most `2^-123` (tilt `7/4`). -/
theorem witness_dealer_cap_tail_100k :
    2 ^ 123 * binTailW thrRankClosed100k (2 ^ 128) 100000 675 ≤ (2 ^ 128) ^ 100000 :=
  binTailW_tail_of_certificate thrRankClosed100k (2 ^ 128) 7 4 100000 675 123
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option exponentiation.threshold 100000 in
/-- At `n = 100,000`, `f = 33,333` with the censored-leader threshold, `1,389` or more corrupt
winners (enough to fill the floor `m_qual_min = 1,389` with no honest dealer) has probability at
most `2^-123` (tilt `13/9`). -/
theorem witness_censored_leader_corrupt_tail_100k :
    2 ^ 123 * binTailW thrCensored100k (2 ^ 128) 33333 1389 ≤ (2 ^ 128) ^ 33333 :=
  binTailW_tail_of_certificate thrCensored100k (2 ^ 128) 13 9 33333 1389 123
    (by decide) (by decide) (by decide) (by decide +kernel)

end BinomialTail

/-! ## 10b. Exact Point Masses: Geometric Upper Tail and Exact Lower Tail -/

section BinomialPoint

/-- Unnormalized weight of exactly `k` successes among `f` independent trials, by the recurrence
of `binTailW`: `binPointW a b f k = C(f, k) a^k (b - a)^(f - k)` (`binPointW_eq`), so that
`binPointW a b f k / b ^ f = Pr[Bin(f, a / b) = k]`. -/
def binPointW (a b : Nat) : Nat → Nat → Nat
  | f, 0 => (b - a) ^ f
  | 0, _ + 1 => 0
  | f + 1, k + 1 => a * binPointW a b f k + (b - a) * binPointW a b f (k + 1)

theorem binPointW_zero_right (a b f : Nat) : binPointW a b f 0 = (b - a) ^ f := by
  cases f <;> rfl

theorem binPointW_succ_succ (a b f k : Nat) :
    binPointW a b (f + 1) (k + 1) = a * binPointW a b f k + (b - a) * binPointW a b f (k + 1) := rfl

theorem binPointW_eq (a b : Nat) : ∀ f k : Nat,
    binPointW a b f k = nChooseK f k * a ^ k * (b - a) ^ (f - k) := by
  intro f
  induction f with
  | zero =>
    intro k
    cases k with
    | zero => simp [binPointW]
    | succ k => simp [binPointW]
  | succ f ih =>
    intro k
    cases k with
    | zero => simp [binPointW_zero_right]
    | succ k =>
      rw [binPointW_succ_succ, ih k, ih (k + 1), nChooseK_succ_succ, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ f
      · rw [show f - k = (f - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
        generalize nChooseK f k = C1
        generalize nChooseK f (k + 1) = C2
        generalize a ^ k = A
        generalize (b - a) ^ (f - (k + 1)) = E
        generalize b - a = c
        rw [Nat.add_mul, Nat.add_mul]
        congr 1 <;> simp only [Nat.mul_comm, Nat.mul_left_comm]
      · have hz : nChooseK f (k + 1) = 0 := nChooseK_eq_zero_of_lt (by omega)
        have hfk : f - k = 0 := by omega
        rw [hz, hfk]
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The tail from `k` is the point mass at `k` plus the tail from `k + 1`. -/
theorem binTailW_eq_point_add (a b : Nat) (hab : a ≤ b) : ∀ f k : Nat,
    binTailW a b f k = binPointW a b f k + binTailW a b f (k + 1) := by
  intro f
  induction f with
  | zero =>
    intro k
    cases k with
    | zero => simp [binTailW, binPointW]
    | succ k => simp [binTailW, binPointW]
  | succ f ih =>
    intro k
    cases k with
    | zero =>
      have h0 := ih 0
      rw [binTailW_zero_right, binPointW_zero_right] at h0
      rw [binTailW_zero_right, binPointW_zero_right, binTailW_succ_succ a b f 0,
        binTailW_zero_right]
      generalize binTailW a b f (0 + 1) = T at h0 ⊢
      rw [Nat.pow_succ, Nat.pow_succ]
      calc b ^ f * b = (b - a) * b ^ f + a * b ^ f := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hab, Nat.mul_comm]
        _ = (b - a) * ((b - a) ^ f + T) + a * b ^ f := by rw [← h0]
        _ = (b - a) ^ f * (b - a) + (a * b ^ f + (b - a) * T) := by
              rw [Nat.mul_add, Nat.mul_comm (b - a) ((b - a) ^ f)]; omega
    | succ k =>
      rw [binTailW_succ_succ a b f k, binPointW_succ_succ a b f k,
        binTailW_succ_succ a b f (k + 1)]
      have h1 := ih k
      have h2 := ih (k + 1)
      generalize binTailW a b f k = W0 at h1 ⊢
      generalize binTailW a b f (k + 1) = W1 at h1 h2 ⊢
      generalize binTailW a b f (k + 1 + 1) = W2 at h2 ⊢
      generalize binPointW a b f k = P0 at h1 ⊢
      generalize binPointW a b f (k + 1) = P1 at h2 ⊢
      subst h1 h2
      simp only [Nat.mul_add]; omega

theorem binTailW_eq_zero_of_lt (a b : Nat) : ∀ f k : Nat, f < k → binTailW a b f k = 0 := by
  intro f
  induction f with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ f ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [binTailW_succ_succ, ih k (by omega), ih (k + 1) (by omega)]; simp

/-- Consecutive point masses: `(k + 1) (b - a) P(f, k + 1) = (f - k) a P(f, k)`. -/
theorem binPointW_step (a b f k : Nat) :
    (k + 1) * ((b - a) * binPointW a b f (k + 1)) = (f - k) * (a * binPointW a b f k) := by
  rw [binPointW_eq, binPointW_eq]
  by_cases hk : k < f
  · have hC := succ_mul_nChooseK f k
    calc (k + 1) * ((b - a) * (nChooseK f (k + 1) * a ^ (k + 1) * (b - a) ^ (f - (k + 1))))
        = ((k + 1) * nChooseK f (k + 1)) * (a ^ (k + 1) * ((b - a) ^ (f - (k + 1)) * (b - a))) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = ((f - k) * nChooseK f k) * (a ^ k * a * (b - a) ^ (f - k)) := by
          rw [hC, show f - k = (f - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      _ = (f - k) * (a * (nChooseK f k * a ^ k * (b - a) ^ (f - k))) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · have hz : nChooseK f (k + 1) = 0 := nChooseK_eq_zero_of_lt (by omega)
    have hfk : f - k = 0 := by omega
    rw [hz, hfk]; simp

/-- **Geometric bound on the upper tail.** If the ratio of consecutive point masses at `k` is at
most `s / t ≤ 1`, that is `(f - k) a t ≤ (k + 1) (b - a) s`, then from every `j ≥ k` the tail is
at most `t / (t - s)` times the point mass: `(t - s) · Pr[Bin ≥ j] ≤ t · Pr[Bin = j]`. -/
theorem binTailW_geometric (a b s t f k : Nat) (hab : a < b) (hst : s ≤ t)
    (hr : (f - k) * a * t ≤ (k + 1) * (b - a) * s) :
    ∀ d j : Nat, k ≤ j → f < j + d →
      (t - s) * binTailW a b f j ≤ t * binPointW a b f j := by
  intro d
  induction d with
  | zero =>
    intro j _ hj
    rw [binTailW_eq_zero_of_lt a b f j (by omega)]; simp
  | succ d ih =>
    intro j hkj hj
    have hsplit := binTailW_eq_point_add a b (Nat.le_of_lt hab) f j
    have hnext := ih (j + 1) (by omega) (by omega)
    have hstep := binPointW_step a b f j
    have hratio : (f - j) * a * t ≤ (j + 1) * (b - a) * s := by
      have h1 : (f - j) * a * t ≤ (f - k) * a * t :=
        Nat.mul_le_mul_right t (Nat.mul_le_mul_right a (by omega))
      have h2 : (k + 1) * (b - a) * s ≤ (j + 1) * (b - a) * s :=
        Nat.mul_le_mul_right s (Nat.mul_le_mul_right (b - a) (by omega))
      exact Nat.le_trans h1 (Nat.le_trans hr h2)
    generalize binTailW a b f j = W0 at hsplit ⊢
    generalize binTailW a b f (j + 1) = W1 at hsplit hnext
    generalize binPointW a b f j = P0 at hsplit hstep ⊢
    generalize binPointW a b f (j + 1) = P1 at hnext hstep
    have hc : 0 < (j + 1) * (b - a) := Nat.mul_pos (Nat.succ_pos j) (by omega)
    have hP : t * P1 ≤ s * P0 := by
      refine Nat.le_of_mul_le_mul_left ?_ hc
      calc (j + 1) * (b - a) * (t * P1) = t * ((j + 1) * ((b - a) * P1)) := by
              simp only [Nat.mul_assoc, Nat.mul_comm]
        _ = t * ((f - j) * (a * P0)) := by rw [hstep]
        _ = ((f - j) * a * t) * P0 := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ ((j + 1) * (b - a) * s) * P0 := Nat.mul_le_mul_right P0 hratio
        _ = (j + 1) * (b - a) * (s * P0) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    subst hsplit
    calc (t - s) * (P0 + W1) = (t - s) * P0 + (t - s) * W1 := Nat.mul_add _ _ _
      _ ≤ (t - s) * P0 + t * P1 := Nat.add_le_add_left hnext _
      _ ≤ (t - s) * P0 + s * P0 := Nat.add_le_add_left hP _
      _ = t * P0 := by rw [← Nat.add_mul, Nat.sub_add_cancel hst]

/-- Falling factorial `n (n - 1) ⋯ (n - k + 1)`. -/
def descFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => descFact n k * (n - k)

/-- Factorial. -/
def factN : Nat → Nat
  | 0 => 1
  | k + 1 => factN k * (k + 1)

theorem factN_pos (k : Nat) : 0 < factN k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos k)

theorem nChooseK_mul_factN (n : Nat) : ∀ k : Nat, nChooseK n k * factN k = descFact n k := by
  intro k
  induction k with
  | zero => simp [factN, descFact]
  | succ k ih =>
    have h := succ_mul_nChooseK n k
    calc nChooseK n (k + 1) * factN (k + 1)
        = ((k + 1) * nChooseK n (k + 1)) * factN k := by
          show nChooseK n (k + 1) * (factN k * (k + 1)) = _
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = ((n - k) * nChooseK n k) * factN k := by rw [h]
      _ = (nChooseK n k * factN k) * (n - k) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ = descFact n (k + 1) := by rw [ih]; rfl

/-- A checked first-term certificate gives an upper-tail bound: if the ratio of consecutive point
masses at `k` is at most `s / t < 1` and `2^B · t · C(f, k) a^k (b - a)^(f - k) ≤ (t - s) · b^f`
(with `C(f, k) = descFact f k / k!` cleared), then `Pr[Bin(f, a / b) ≥ k] ≤ 2^-B`. -/
theorem binTailW_tail_of_point_certificate (a b s t f k B : Nat) (hab : a < b) (hst : s < t)
    (hr : (f - k) * a * t ≤ (k + 1) * (b - a) * s)
    (hcert : 2 ^ B * (t * (descFact f k * a ^ k * (b - a) ^ (f - k))) ≤
      (t - s) * (factN k * b ^ f)) :
    2 ^ B * binTailW a b f k ≤ b ^ f := by
  have hgeo := binTailW_geometric a b s t f k hab (Nat.le_of_lt hst) hr (f + 1) k
    (Nat.le_refl k) (by omega)
  rw [binPointW_eq] at hgeo
  have hpos : 0 < (t - s) * factN k := Nat.mul_pos (by omega) (factN_pos k)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (t - s) * factN k * (2 ^ B * binTailW a b f k)
      = 2 ^ B * (factN k * ((t - s) * binTailW a b f k)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ 2 ^ B * (factN k * (t * (nChooseK f k * a ^ k * (b - a) ^ (f - k)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgeo)
    _ = 2 ^ B * (t * ((nChooseK f k * factN k) * a ^ k * (b - a) ^ (f - k))) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ = 2 ^ B * (t * (descFact f k * a ^ k * (b - a) ^ (f - k))) := by rw [nChooseK_mul_factN]
    _ ≤ (t - s) * (factN k * b ^ f) := hcert
    _ = (t - s) * factN k * b ^ f := by rw [Nat.mul_assoc]

/-- `lowerScaled a c N m = m! · ∑_{j ≤ m} C(N, j) a^j c^(m - j)`, by a Horner recurrence. -/
def lowerScaled (a c N : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (m + 1) * c * lowerScaled a c N m + descFact N (m + 1) * a ^ (m + 1)

theorem factN_mul_lower_sum (a b N : Nat) : ∀ m : Nat, m ≤ N →
    factN m * sumRange m (fun j => binPointW a b N j) =
      lowerScaled a (b - a) N m * (b - a) ^ (N - m) := by
  intro m
  induction m with
  | zero => intro _; simp [factN, sumRange, lowerScaled, binPointW_zero_right]
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hpt : factN (m + 1) * binPointW a b N (m + 1) =
        descFact N (m + 1) * a ^ (m + 1) * (b - a) ^ (N - (m + 1)) := by
      rw [binPointW_eq, ← nChooseK_mul_factN]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    show factN (m + 1) * (sumRange m (fun j => binPointW a b N j) + binPointW a b N (m + 1)) =
      ((m + 1) * (b - a) * lowerScaled a (b - a) N m + descFact N (m + 1) * a ^ (m + 1)) *
        (b - a) ^ (N - (m + 1))
    rw [Nat.mul_add, hpt, Nat.add_mul]
    congr 1
    calc factN (m + 1) * sumRange m (fun j => binPointW a b N j)
        = (m + 1) * (factN m * sumRange m (fun j => binPointW a b N j)) := by
          show factN m * (m + 1) * _ = _
          simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = (m + 1) * (lowerScaled a (b - a) N m * ((b - a) ^ (N - (m + 1)) * (b - a))) := by
          rw [ihm, show N - m = (N - (m + 1)) + 1 by omega, Nat.pow_succ]
      _ = (m + 1) * (b - a) * lowerScaled a (b - a) N m * (b - a) ^ (N - (m + 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- All weight is the point masses up to `m` plus the tail from `m + 1`. -/
theorem pow_eq_lower_add_tail (a b : Nat) (hab : a ≤ b) (N : Nat) : ∀ m : Nat,
    b ^ N = sumRange m (fun j => binPointW a b N j) + binTailW a b N (m + 1) := by
  intro m
  induction m with
  | zero =>
    have h := binTailW_eq_point_add a b hab N 0
    rw [binTailW_zero_right] at h
    exact h
  | succ m ih =>
    have h := binTailW_eq_point_add a b hab N (m + 1)
    show b ^ N = sumRange m (fun j => binPointW a b N j) + binPointW a b N (m + 1) +
      binTailW a b N (m + 1 + 1)
    rw [Nat.add_assoc, ← h]; exact ih

/-- A checked exact certificate gives a lower-tail bound: if
`2^B · ∑_{j < k} C(N, j) a^j (b - a)^(N - j) ≤ b^N`, the sum evaluated by `lowerScaled` with
`(k - 1)!` cleared, then `Pr[Bin(N, a / b) < k] ≤ 2^-B`. -/
theorem binTailW_lower_of_certificate (a b N k B : Nat) (hab : a ≤ b) (hk : 0 < k)
    (hkN : k ≤ N + 1)
    (hcert : 2 ^ B * (lowerScaled a (b - a) N (k - 1) * (b - a) ^ (N - (k - 1))) ≤
      factN (k - 1) * b ^ N) :
    2 ^ B * (b ^ N - binTailW a b N k) ≤ b ^ N := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcert
  have hsum := pow_eq_lower_add_tail a b hab N m
  have hL : b ^ N - binTailW a b N (m + 1) = sumRange m (fun j => binPointW a b N j) := by omega
  rw [hL]
  refine Nat.le_of_mul_le_mul_left ?_ (factN_pos m)
  calc factN m * (2 ^ B * sumRange m (fun j => binPointW a b N j))
      = 2 ^ B * (factN m * sumRange m (fun j => binPointW a b N j)) := by
        simp only [Nat.mul_left_comm]
    _ = 2 ^ B * (lowerScaled a (b - a) N m * (b - a) ^ (N - m)) := by
        rw [factN_mul_lower_sum a b N m (by omega)]
    _ ≤ factN m * b ^ N := hcert

/-- `Pr[Bin(10, 1/2) ≥ 3] = Pr[= 3] + Pr[≥ 4]` with `Pr[= 3] = 120 / 1024`, and
`Pr[Bin(10, 1/2) ≤ 2] = 56 / 1024` through `lowerScaled`. -/
theorem witness_binPoint_10_half_3 :
    binPointW 1 2 10 3 = 120 ∧ binTailW 1 2 10 4 = 848 ∧
    lowerScaled 1 1 10 2 = 56 * factN 2 := by decide

set_option exponentiation.threshold 100000 in
/-- At `n = 100,000` with the rank-closed sortition threshold, more than `m_qual_max = 674`
winners among all seats has probability at most `2^-128` (first term at `675`, ratio at most
`3/5`). -/
theorem witness_dealer_cap_tail_100k_128bit :
    2 ^ 128 * binTailW thrRankClosed100k (2 ^ 128) 100000 675 ≤ (2 ^ 128) ^ 100000 :=
  binTailW_tail_of_point_certificate thrRankClosed100k (2 ^ 128) 3 5 100000 675 128
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option exponentiation.threshold 100000 in
/-- At `n = 100,000`, `f = 33,333` with the rank-closed sortition threshold, fewer than
`m_qual_min = 81` winners among the `66,667` honest seats has probability at most `2^-128`
(the exact sum of the `81` point masses). -/
theorem witness_honest_floor_tail_100k_128bit :
    2 ^ 128 * ((2 ^ 128) ^ 66667 - binTailW thrRankClosed100k (2 ^ 128) 66667 81) ≤
      (2 ^ 128) ^ 66667 :=
  binTailW_lower_of_certificate thrRankClosed100k (2 ^ 128) 66667 81 128
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option exponentiation.threshold 100000 in
/-- At `n = 100,000`, `f = 33,333` with the censored-leader threshold, `1,389` or more corrupt
winners has probability at most `2^-128` (first term at `1,389`, ratio at most `7/10`). -/
theorem witness_censored_leader_corrupt_tail_100k_128bit :
    2 ^ 128 * binTailW thrCensored100k (2 ^ 128) 33333 1389 ≤ (2 ^ 128) ^ 33333 :=
  binTailW_tail_of_point_certificate thrCensored100k (2 ^ 128) 7 10 33333 1389 128
    (by decide) (by decide) (by decide) (by decide +kernel)

end BinomialPoint

/-! ## 11. Composition: Censored Inclusion, Rank-Prefix Cuts and Zero Erasure -/

section CensoredComposition

theorem exists_of_not_maskSubset {n : Nat} (S C : Fin n → Bool) (h : maskSubset S C = false) :
    ∃ i, S i = true ∧ C i = false := by
  induction n with
  | zero => cases h
  | succ n ih =>
    cases hinit : maskSubset (fun i : Fin n => S i.castSucc) (fun i => C i.castSucc) with
    | false =>
      obtain ⟨i, hi⟩ := ih _ _ hinit
      exact ⟨i.castSucc, hi⟩
    | true =>
      simp only [maskSubset, hinit, Bool.true_and] at h
      cases hS : S (Fin.last n) with
      | false => rw [hS] at h; simp at h
      | true =>
        cases hC : C (Fin.last n) with
        | false => exact ⟨Fin.last n, hS, hC⟩
        | true => rw [hS, hC] at h; simp at h

/-- **Censored inclusion composed with zero-erasure exchangeability.** Index the admitted cohort
by `Fin m` with corruption mask `C`. If at most `c < m` admitted dealers are corrupt (whichever
`m` tickets the proposer admitted), then at least `m - c` are honest, one of them absorbs any
public aggregate, and all of them are exchangeable given the adversary's view. -/
theorem censored_inclusion_zero_erasure_soundness {G : Type} [LawfulCommRing G] [DecidableEq G]
    (m c s : Nat) (C : Fin m → Bool) (hc : maskCard C ≤ c) (hm : c < m)
    (supp : Fin s → G) (w : G → Nat) (rev : Fin m → G) (S : G) :
    (m - c ≤ maskCard (fun j => !C j)) ∧
    (∃ u : Fin m, C u = false ∧
      ∀ v : Fin m → G, ∃ δ : G, rsum m (fun j => if j = u then δ else v j) = S) ∧
    (∀ u₁ u₂ : Fin m, C u₁ = false → C u₂ = false → ∀ val : G,
      condWeight m s supp w C rev S u₁ val = condWeight m s supp w C rev S u₂ val) := by
  have hsplit : m = maskCard C + maskCard (fun j => !C j) := by
    have h := maskCard_split (fun _ : Fin m => true) C
    rw [maskCard_const_true] at h
    simp only [Bool.true_and] at h
    exact h
  have hsurv : countCorrupted C < m := Nat.lt_of_le_of_lt hc hm
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_uncorrupted_of_count_lt C hsurv
    refine ⟨u, hu, fun v => ?_⟩
    let rest := rsum m (fun j => if j = u then zero else v j)
    refine ⟨sub S rest, ?_⟩
    rw [rsum_update_eq]
    exact sub_add_cancel S rest
  · intro u₁ u₂ hu₁ hu₂ val
    exact sparse_sum_exchangeable m s supp w C rev S u₁ u₂ hu₁ hu₂ val

/-- **128-bit survivor bound for rank-prefix closed cuts.** Fix the final corrupt seat set
(`|corrupt| ≤ f`, `3 f < n`) and a cohort floor `81 ≤ m ≤ n`.

(a) Among all `m`-element seat sets, those lying inside the corrupt set are at most a `2^-128`
fraction (exact counts `C(|corrupt|, m)` and `C(n, m)`).

(b) For every other choice of the `m` lowest-ranked seats `L`, every rank-prefix closed cut of at
least `m` winning tickets contains an honest dealer, whichever cut the proposer chose. -/
theorem rank_closed_cut_128bit_survivor {n : Nat} (f m : Nat)
    (hbft : 3 * f < n) (hm81 : 81 ≤ m) (hmn : m ≤ n)
    (corrupt : Fin n → Bool) (hf : maskCard corrupt ≤ f) :
    (2 ^ 128 * countMasks n (fun L => maskSubset L corrupt && decide (maskCard L = m)) ≤
      countMasks n (fun L => decide (maskCard L = m))) ∧
    (∀ (rank : Fin n → Nat) (wins cut L : Fin n → Bool),
      (∀ i j, rank i = rank j → i = j) →
      (∀ i j, wins j = true → rank i < rank j → wins i = true) →
      (∀ j, cut j = true → wins j = true) →
      (∀ i j, cut j = true → wins i = true → corrupt i = false → rank i < rank j → cut i = true) →
      (∀ i j, L i = true → rank j < rank i → L j = true) →
      maskCard L = m → m ≤ maskCard cut → maskSubset L corrupt = false →
      ∃ i, cut i = true ∧ corrupt i = false) := by
  constructor
  · rw [countMasks_subset_card, countMasks_card]
    exact anonymous_sortition_128bit_survivor_bound n (maskCard corrupt) m (by omega) hm81 hmn
  · intro rank wins cut L hinj hwinsDown hcutWins hclosed hLdown hLcard hsize hnot
    obtain ⟨i, hiL, hhon⟩ := exists_of_not_maskSubset L corrupt hnot
    exact ⟨i, rank_prefix_cut_contains_lowest_honest rank hinj wins corrupt cut L hwinsDown
      hcutWins hclosed hLdown (by omega) i hiL hhon, hhon⟩

/-- Non-vacuity of `rank_closed_cut_128bit_survivor` (b) on 4 seats: ranks `[2, 0, 3, 1]`, seat 1
corrupt, the 2 lowest-ranked seats are `{1, 3}`; the cut `{1, 3}` satisfies every hypothesis and
contains honest seat 3, while dropping seat 3 for seat 0 violates prefix closure. -/
theorem witness_rank_closed_cut_4 :
    let rank : Fin 4 → Nat := fun i => [2, 0, 3, 1].getD i.val 0
    let corrupt : Fin 4 → Bool := fun i => decide (i.val = 1)
    let L : Fin 4 → Bool := fun i => decide (i.val = 1 ∨ i.val = 3)
    let cut : Fin 4 → Bool := fun i => decide (i.val = 1 ∨ i.val = 3)
    let bad : Fin 4 → Bool := fun i => decide (i.val = 1 ∨ i.val = 0)
    maskCard L = 2 ∧ maskSubset L corrupt = false ∧
    (∀ i j : Fin 4, L i = true → rank j < rank i → L j = true) ∧
    (∀ i j : Fin 4, cut j = true → corrupt i = false → rank i < rank j → cut i = true) ∧
    ¬ (∀ i j : Fin 4, bad j = true → corrupt i = false → rank i < rank j → bad i = true) := by
  decide

end CensoredComposition

/-! ## 12. Zero-Custom-Axiom Audit Gate -/

#assert_std_axioms
  hornerEval_eq_shamirEval
  ntt_eval_eq_shamir_eval
  ntt_eval_eq_horner_eval
  coset_ntt_eval_eq_shamir_eval
  iterative_fft_eq_shamir_eval
  qSign_factorizations
  omega32768_isRadix2Root
  omega65536_isRadix2Root
  ntt32768_zqSign_eq_horner
  witness_ntt8_eq_horner
  aggSum_perm_eq
  jointWeight_perm_eq
  sparse_sum_pointwise_exchangeable
  sparse_sum_exchangeable
  lazy_designation_survivor_absorbs
  witness_sparse_sum_exchangeable_lopsided
  vandermonde_identity
  hypergeom_sum_eq_choose
  anonymous_sortition_honest_survivor_bound
  anonymous_sortition_128bit_survivor_bound
  sparse_dealing_adaptive_zero_erasure_soundness
  witness_hypergeom_10_6_5
  witness_128bit_cohort_100k
  fftLayer_twiddle_eq_fft32_table
  witness_fft8_known_answer
  censored_inclusion_honest_survivors
  censored_inclusion_exists_honest
  quorum_has_honest_voter
  certified_cut_rank_closed
  rank_prefix_cut_contains_lowest_honest
  rank_prefix_cut_honest_dominates
  countMasks_subset_card
  countMasks_card
  binTailW_chernoff
  witness_binTail_10_half_3
  binTailW_tail_of_certificate
  witness_dealer_cap_tail_100k
  witness_censored_leader_corrupt_tail_100k
  binPointW_eq
  binTailW_eq_point_add
  binTailW_geometric
  binTailW_tail_of_point_certificate
  factN_mul_lower_sum
  binTailW_lower_of_certificate
  witness_binPoint_10_half_3
  witness_dealer_cap_tail_100k_128bit
  witness_honest_floor_tail_100k_128bit
  witness_censored_leader_corrupt_tail_100k_128bit
  censored_inclusion_zero_erasure_soundness
  rank_closed_cut_128bit_survivor
  witness_rank_closed_cut_4

end PanZk.Bushel.SparseDealing
