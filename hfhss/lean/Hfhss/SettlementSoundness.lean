import Hfhss.DarkPouw
import Hfhss.DeepSoundness

/-!
# Soundness of the public integer GEMM settlement over its actual challenge distribution

`crates/dark-pouw/src/proof_freivalds.rs::settle_integer_gemm` (and `settle_q5_lift`, which runs the same two legs
on `B_c W = Y5 + Q5 Z`, `settle_q5_lift_sound`) accepts a claimed integer product `X` of `A` (`|a| <= a_abs_max`) and `INT8` `W`
(`|w| <= 127`) iff `|X_ij| <= K * a_abs_max * 127` for every entry and

* the `p61` leg holds: `X v = A (W v)` modulo `p61 = 2^61 - 2^54 + 1` for one `B61Ext5` probe `v`, and
* the `M61` leg holds: the same modulo `M61 = 2^61 - 1` for three independent `GF(M61)` probes.

The probes are read from a `TurboSHAKE256` stream over the statement, the dims, the bound and every entry of `X`,
so they are fixed only after all of `X` is. Modelling that stream as uniform (the random-oracle step, which is
not mechanized), each probe coordinate is uniform: `next_below` rejection-samples.

Every operation of the `p61` leg on the probe is `B61Ext5::add` or `B61Ext5::scale_base` by a base-field
residue of `A`, `W` or `X` (`benches/src/lib.rs`), both coordinatewise. So the `B61Ext5` equality is the
conjunction of five base-field checks, one per coordinate of `v`: here `allProbes (legAccept p61 A W X) 5`
over five uniform base-field vectors. The `M61` leg is `allProbes (legAccept m61 A W X) 3`.

Results:

1. `lucas_prime`: a Lucas certificate (generator, full factor list of `n - 1`, `powModFuel` checks) proves
   primality in the coprime form `p61_is_prime` uses. `m61_is_prime` instantiates it with generator `37`.
2. `leg_count_mul_le`: if some entry of `X - A W` is not divisible by the prime `p`, at most `p^(n - 1)` of the
   `p^n` probes pass the leg.
3. `settle_integer_gemm_sound`: if `X != A W`, the accepted probe pairs number at most
   `p61^(5n) M61^(3n) / M61^3`, i.e. error `<= 1/M61^3 < 2^-182` (`settle_integer_gemm_error_lt_2pow_neg182`).
   The range check is what makes the two primes enough: `|X - A W| <= 2 K a_abs_max 127 < p61 M61`. Both this and
   `settle_q5_lift_sound` (the `Q5` lift's own bounds: `|B_c|, |Y5| <= H5`, `|Z| <= z_max`, column `L1 <= l1`,
   `2 (H5 l1 + H5 + Q5 z_max) < p61 M61`) are corollaries of `two_prime_settlement_sound`.

Controls: `rejects_one_prime_leg_accepts_every_probe` (an error divisible by `p` passes the `p` leg at every probe,
so neither leg suffices alone) and `rejects_range_check_needed` (`X = A W + p61 M61` passes both legs at every
probe and is stopped only by the range check).
-/

namespace Hfhss.DarkPouw.Settlement

/-! ## Primality from a Lucas certificate -/

/-- Primality in the coprime form of `p61_is_prime`. -/
def IsPrimeC (n : Nat) : Prop := ∀ a, 0 < a → a < n → Nat.gcd a n = 1

theorem isPrimeC_of_check (q : Nat) (h : (List.range q).all (fun a => a == 0 || Nat.gcd a q == 1) = true) :
    IsPrimeC q := by
  intro a ha0 hlt
  have := List.all_eq_true.mp h a (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  omega

theorem allPrime_of_check (L : List Nat)
    (h : L.all (fun q => decide (2 ≤ q) && (List.range q).all (fun a => a == 0 || Nat.gcd a q == 1)) = true) :
    ∀ q ∈ L, 2 ≤ q ∧ IsPrimeC q := by
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
  exact ⟨hq'.1, isPrimeC_of_check q hq'.2⟩

/-- The coprime form gives the trial-division `IsPrime` of the Freivalds development. -/
theorem isPrime_of_isPrimeC {p : Nat} (hp2 : 2 ≤ p) (hp : IsPrimeC p) : IsPrime p := by
  refine ⟨hp2, fun d hd2 hdp hmod => ?_⟩
  have hg := hp d (by omega) hdp
  rw [Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hmod)] at hg
  omega

/-- A prime dividing a product of primes is one of them. -/
theorem mem_of_prime_dvd_prodList {r : Nat} (hr2 : 2 ≤ r) (hr : IsPrimeC r) :
    ∀ L : List Nat, (∀ q ∈ L, 2 ≤ q ∧ IsPrimeC q) → r ∣ prodList L → r ∈ L
  | [], _, h => by
    have := Nat.le_of_dvd (by decide) (show r ∣ 1 from h)
    omega
  | q :: L, hL, h => by
    by_cases hrq : r = q
    · rw [hrq]; exact List.mem_cons_self
    · have hq := hL q List.mem_cons_self
      have hcop : Nat.Coprime r q := by
        rcases Nat.lt_or_gt_of_ne hrq with hlt | hgt
        · exact hq.2 r (by omega) hlt
        · show Nat.gcd r q = 1
          rw [Nat.gcd_comm]; exact hr q (by omega) hgt
      have hdvd : r ∣ prodList L := Nat.Coprime.dvd_of_dvd_mul_left hcop (show r ∣ q * prodList L from h)
      exact List.mem_cons_of_mem q
        (mem_of_prime_dvd_prodList hr2 hr L (fun x hx => hL x (List.mem_cons_of_mem q hx)) hdvd)

/-- A proper divisor of `N = prod L` divides `N / q` for some `q` in `L`. -/
theorem exists_dvd_div_of_proper (L : List Nat) (hL : ∀ q ∈ L, 2 ≤ q ∧ IsPrimeC q) {N m : Nat}
    (hN : prodList L = N) (hm : m ∣ N) (hlt : m < N) : ∃ q ∈ L, m ∣ N / q := by
  obtain ⟨k, hk⟩ := hm
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · rw [Nat.mul_zero] at hk; omega
    · rw [Nat.mul_one] at hk; omega
    · omega
  obtain ⟨hr2, _, hrk, hrcop⟩ :=
    minDivFrom_spec k hk2 k 2 (by omega) hk2 (by omega) (fun _ h1 h2 => by omega)
  generalize minDivFrom k k 2 = r at hr2 hrk hrcop
  have hrN : r ∣ prodList L := by rw [hN, hk]; exact Nat.dvd_trans hrk (Nat.dvd_mul_left k m)
  refine ⟨r, mem_of_prime_dvd_prodList hr2 hrcop L hL hrN, ?_⟩
  obtain ⟨k', hk'⟩ := hrk
  refine ⟨k', ?_⟩
  rw [hk, hk', show m * (r * k') = r * (m * k') by
    rw [← Nat.mul_assoc, Nat.mul_comm m r, Nat.mul_assoc]]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- **Lucas.** If `g^(n-1) = 1 (mod n)`, `n - 1 = prod L` with every `q` in `L` prime, and every
    `g^((n-1)/q) - 1` is coprime to `n`, then `n` is prime. All checks are `powModFuel` evaluations. -/
theorem lucas_prime (n g : Nat) (L : List Nat) (hn : 3 ≤ n) (hN64 : n - 1 < 2 ^ 64)
    (hL : ∀ q ∈ L, 2 ≤ q ∧ IsPrimeC q) (hN : prodList L = n - 1)
    (hfull : powModFuel 64 g (n - 1) n = 1)
    (hpart : ∀ q ∈ L, Nat.gcd (powModFuel 64 g ((n - 1) / q) n - 1) n = 1) :
    IsPrimeC n := by
  intro a ha0 halt
  by_cases hg1 : Nat.gcd a n = 1
  · exact hg1
  exfalso
  have hg0_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha0
  have hg0_le : Nat.gcd a n ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a n)
  have hg0_dvd : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
  generalize Nat.gcd a n = g0 at hg1 hg0_pos hg0_le hg0_dvd
  have hg0_2 : 2 ≤ g0 := by omega
  obtain ⟨hq2, hq_le, hq_dvd, hq_cop⟩ :=
    minDivFrom_spec g0 hg0_2 g0 2 (by omega) hg0_2 (by omega) (fun _ hk2 hklt => by omega)
  generalize minDivFrom g0 g0 2 = q0 at hq2 hq_le hq_dvd hq_cop
  have hq_n : q0 ∣ n := Nat.dvd_trans hq_dvd hg0_dvd
  have hq1 : 1 < q0 := by omega
  rw [powModFuel_eq_of_lt_pow2 64 g (n - 1) n hN64] at hfull
  have hpow_p : (g ^ (n - 1)) % q0 = 1 := by
    rw [pow_mod_dvd hq_n, hfull, Nat.mod_eq_of_lt hq1]
  have hgq : g % q0 ≠ 0 := by
    intro h0
    have : (g ^ (n - 1)) % q0 = 0 := by
      rw [Nat.pow_mod, h0, Nat.zero_pow (by omega)]; exact Nat.zero_mod q0
    omega
  let Fq := mkPrimeFieldSpec q0 hq1 hq_cop
  let x : Fin q0 := ⟨g % q0, Nat.mod_lt _ (by omega)⟩
  have hx : x ≠ Fq.zero := fun h => hgq (congrArg Fin.val h)
  have hferm := congrArg Fin.val (Fq.pow_card_sub_one_eq_one x hx)
  have hcard : Fq.card = q0 := rfl
  have hone : Fq.one.val = 1 := rfl
  rw [hcard, hone, pow_finPrime_eq hq1 hq_cop x (q0 - 1)] at hferm
  have hpow_q : (g ^ (q0 - 1)) % q0 = 1 := by rw [Nat.pow_mod]; exact hferm
  have hgcd := pow_gcd_mod_eq_one (q0 - 1) (n - 1) g q0 hq1 hpow_q hpow_p
  have hm_dvd : Nat.gcd (q0 - 1) (n - 1) ∣ n - 1 := Nat.gcd_dvd_right _ _
  have hm_le : Nat.gcd (q0 - 1) (n - 1) ≤ q0 - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hq_lt : q0 < n := by omega
  obtain ⟨q, hqL, u, hu⟩ := exists_dvd_div_of_proper L hL hN hm_dvd (by omega)
  have h1 : (g ^ ((n - 1) / q)) % q0 = 1 := by
    rw [hu, Nat.pow_mul, Nat.pow_mod, hgcd, Nat.one_pow, Nat.mod_eq_of_lt hq1]
  have hlt64 : (n - 1) / q < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN64
  have hp := hpart q hqL
  rw [powModFuel_eq_of_lt_pow2 64 g _ n hlt64] at hp
  have hr : ((g ^ ((n - 1) / q)) % n) % q0 = 1 := by rw [← pow_mod_dvd hq_n]; exact h1
  generalize (g ^ ((n - 1) / q)) % n = r at hr hp
  have hdvd : q0 ∣ r - 1 := ⟨r / q0, by have := Nat.div_add_mod r q0; omega⟩
  have hq_one := Nat.dvd_gcd hdvd hq_n
  rw [hp] at hq_one
  have := Nat.le_of_dvd (by decide) hq_one
  omega

/-! ## `M61 = 2^61 - 1` is prime -/

def m61 : Nat := 2 ^ 61 - 1

/-- `M61 - 1 = 2 * 3^2 * 5^2 * 7 * 11 * 13 * 31 * 41 * 61 * 151 * 331 * 1321`. -/
def m61Factors : List Nat := [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]

set_option maxRecDepth 16384 in
theorem m61Factors_prime : ∀ q ∈ m61Factors, 2 ≤ q ∧ IsPrimeC q :=
  allPrime_of_check m61Factors (by decide)

set_option maxRecDepth 8192 in
/-- **`m61_is_prime`**: Lucas certificate with generator `37`. -/
theorem m61_is_prime : IsPrimeC m61 :=
  lucas_prime m61 37 m61Factors (by decide) (by decide) m61Factors_prime (by decide) (by decide) (by decide)

theorem p61_isPrimeC : IsPrimeC p61 := p61_is_prime

theorem p61_m61_coprime : Nat.Coprime p61 m61 := by decide

/-! ## One leg of the settlement -/

/-- A base-field probe as integers in `[0, p)`. -/
def probeInt {p n : Nat} (v : Fin n → Fin p) : Fin n → Int := fun j => ((v j).val : Int)

/-- One leg at one base-field probe `v`: `X v = A (W v)` modulo `p`, row by row, as the settlement compares
    `rhs = sum_j x_ij v_j` and `lhs = sum_k a_ik (W v)_k` reduced modulo `p`. -/
def legAccept (p : Nat) {m l n : Nat} (A : Mat Int m l) (W : Mat Int l n) (X : Mat Int m n)
    (v : Fin n → Fin p) : Bool :=
  allFin m (fun i => decide (matVec X (probeInt v) i % (p : Int) = matVec A (matVec W (probeInt v)) i % (p : Int)))

theorem not_dvd_natAbs {p : Nat} {d : Int} (h : ¬ (p : Int) ∣ d) : ¬ p ∣ d.natAbs := fun hd =>
  h (Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact hd))

/-- **`leg_count_mul_le`**: if `p` is prime and `p ∤ (X - A W)_{i0 j0}`, at most `p^(n-1)` probes pass. -/
theorem leg_count_mul_le {p m l n : Nat} (hp2 : 2 ≤ p) (hp : IsPrimeC p)
    (A : Mat Int m l) (W : Mat Int l n) (X : Mat Int m n) (i0 : Fin m) (j0 : Fin n)
    (hD : ¬ (p : Int) ∣ X i0 j0 - (A * W) i0 j0) :
    vecCount p n (legAccept p A W X) * p ≤ p ^ n := by
  let D : Mat Int m n := X - A * W
  let row : (Fin n → Fin p) → Bool := fun v => decide (matVec D (probeInt v) i0 % (p : Int) = 0)
  have himp : ∀ v, legAccept p A W X v = true → row v = true := by
    intro v hv
    have hi := _root_.of_decide_eq_true (allFin_spec m _ hv i0)
    apply _root_.decide_eq_true
    show matVec (X - A * W) (probeInt v) i0 % (p : Int) = 0
    rw [matVec_sub, ← matVec_assoc, Int.sub_emod, hi, Int.sub_self, Int.zero_emod]
  have hDabs : ¬ p ∣ (D i0 j0).natAbs := not_dvd_natAbs hD
  have hcop : Nat.Coprime p (D i0 j0).natAbs := by
    show Nat.gcd p (D i0 j0).natAbs = 1
    rw [Nat.gcd_rec]
    have hpos : 0 < (D i0 j0).natAbs % p := Nat.pos_of_ne_zero (fun h0 => hDabs (Nat.dvd_of_mod_eq_zero h0))
    exact hp _ hpos (Nat.mod_lt _ (by omega))
  have huniq : ∀ v w, (∀ i, i ≠ j0 → v i = w i) → row v = true → row w = true → v j0 = w j0 := by
    intro v w hvw hv hw
    have hv0 : (p : Int) ∣ matVec D (probeInt v) i0 := Int.dvd_of_emod_eq_zero (_root_.of_decide_eq_true hv)
    have hw0 : (p : Int) ∣ matVec D (probeInt w) i0 := Int.dvd_of_emod_eq_zero (_root_.of_decide_eq_true hw)
    have hdiff : matVec D (probeInt v) i0 - matVec D (probeInt w) i0 =
        D i0 j0 * (probeInt v j0 - probeInt w j0) := by
      show ringSum n (fun k => D i0 k * probeInt v k) - ringSum n (fun k => D i0 k * probeInt w k) = _
      rw [← ringSum_sub]
      rw [ringSum_congr (fun k => (mul_sub' (D i0 k) (probeInt v k) (probeInt w k)).symm)]
      exact ringSum_single n _ j0 (fun k hk => by
        show D i0 k * (probeInt v k - probeInt w k) = 0
        simp only [probeInt, hvw k hk, Int.sub_self, Int.mul_zero])
    have hprod : (p : Int) ∣ D i0 j0 * (probeInt v j0 - probeInt w j0) := hdiff ▸ Int.dvd_sub hv0 hw0
    have hnat : p ∣ (D i0 j0).natAbs * (probeInt v j0 - probeInt w j0).natAbs := by
      rw [← Int.natAbs_mul]
      have := Int.natAbs_dvd_natAbs.mpr hprod
      rwa [Int.natAbs_natCast] at this
    have hdv := Nat.Coprime.dvd_of_dvd_mul_left hcop hnat
    have hvj := (v j0).isLt
    have hwj := (w j0).isLt
    have hlt : (probeInt v j0 - probeInt w j0).natAbs < p := by
      simp only [probeInt]; omega
    have h0 : (probeInt v j0 - probeInt w j0).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdv hlt
    apply Fin.ext
    simp only [probeInt] at h0
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right p (vecCount_le_of_imp p n _ _ himp))
    (vecCount_mul_le_of_coord_unique p n j0 row huniq)

/-- `k` independent probes on one leg: at most `p^(n k) / p^k` probe tuples pass. -/
theorem leg_k_count_mul_le {p m l n : Nat} (hp2 : 2 ≤ p) (hp : IsPrimeC p)
    (A : Mat Int m l) (W : Mat Int l n) (X : Mat Int m n) (i0 : Fin m) (j0 : Fin n)
    (hD : ¬ (p : Int) ∣ X i0 j0 - (A * W) i0 j0) (k : Nat) :
    tupleCount p n k (allProbes (legAccept p A W X) k) * p ^ k ≤ p ^ (n * k) :=
  tupleCount_allProbes_le p n _ (leg_count_mul_le hp2 hp A W X i0 j0 hD) k

theorem tupleSum_le (p n : Nat) : ∀ (k : Nat) (f g : (Fin k → Fin n → Fin p) → Nat),
    (∀ V, f V ≤ g V) → tupleSum p n k f ≤ tupleSum p n k g
  | 0, _, _, h => h _
  | k + 1, _, _, h => vecSum_le p n _ _ (fun _ => tupleSum_le p n k _ _ (fun _ => h _))

theorem tupleSum_one (p n : Nat) : ∀ k, tupleSum p n k (fun _ => 1) = p ^ (n * k)
  | 0 => rfl
  | k + 1 => by
    show vecSum p n (fun _ => tupleSum p n k (fun _ => 1)) = _
    rw [tupleSum_one p n k, vecSum_const, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

theorem tupleCount_le_total (p n k : Nat) (P : (Fin k → Fin n → Fin p) → Bool) :
    tupleCount p n k P ≤ p ^ (n * k) := by
  rw [← tupleSum_one p n k]
  exact tupleSum_le p n k _ _ (fun V => by cases P V <;> simp)

/-! ## The integer settlement -/

theorem natAbs_ringSum_mul_le (amax wmax : Nat) : ∀ (k : Nat) (a w : Fin k → Int),
    (∀ t, (a t).natAbs ≤ amax) → (∀ t, (w t).natAbs ≤ wmax) →
    (ringSum k (fun t => a t * w t)).natAbs ≤ k * (amax * wmax)
  | 0, _, _, _, _ => by show (0 : Int).natAbs ≤ 0 * (amax * wmax); simp
  | k + 1, a, w, ha, hw => by
    rw [ringSum_succ]
    have ih := natAbs_ringSum_mul_le amax wmax k (fun t => a ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
      (fun t => w ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) (fun _ => ha _) (fun _ => hw _)
    have h0 : (a ⟨0, Nat.zero_lt_succ k⟩ * w ⟨0, Nat.zero_lt_succ k⟩).natAbs ≤ amax * wmax := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha _) (hw _)
    have := Int.natAbs_add_le (a ⟨0, Nat.zero_lt_succ k⟩ * w ⟨0, Nat.zero_lt_succ k⟩)
      (ringSum k (fun t => a ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ * w ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩))
    rw [Nat.succ_mul]
    omega

/-- Accepted probe tuples of the two legs: five base-field coordinate probes modulo `p61` and three probes
    modulo `M61`, drawn independently, so the joint count is the product. -/
def settleAcceptCount {m l n : Nat} (A : Mat Int m l) (W : Mat Int l n) (X : Mat Int m n) : Nat :=
  tupleCount p61 n 5 (allProbes (legAccept p61 A W X) 5) * tupleCount m61 n 3 (allProbes (legAccept m61 A W X) 3)

theorem m61_cube_le_p61_pow5 : m61 ^ 3 ≤ p61 ^ 5 := by decide

/-- **`two_prime_settlement_sound`**: if some entry of `X` differs from `(A W)` by less than `p61 M61`, a wrong `X`
    passes both legs for at most a `1 / M61^3` fraction of the probe tuples. Both settlements reduce to this. -/
theorem two_prime_settlement_sound {m l n : Nat} (A : Mat Int m l) (W : Mat Int l n) (X : Mat Int m n)
    (hD : ∃ i j, X i j ≠ (A * W) i j ∧ (X i j - (A * W) i j).natAbs < p61 * m61) :
    settleAcceptCount A W X * m61 ^ 3 ≤ p61 ^ (n * 5) * m61 ^ (n * 3) := by
  obtain ⟨i0, j0, hij, hDle⟩ := hD
  have hDne : (X i0 j0 - (A * W) i0 j0).natAbs ≠ 0 := by
    intro h0; exact hij (Int.eq_of_sub_eq_zero (Int.natAbs_eq_zero.mp h0))
  have hnot : ¬ ((p61 : Int) ∣ X i0 j0 - (A * W) i0 j0 ∧ (m61 : Int) ∣ X i0 j0 - (A * W) i0 j0) := by
    rintro ⟨hp, hm⟩
    have hpn : p61 ∣ (X i0 j0 - (A * W) i0 j0).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hp; rwa [Int.natAbs_natCast] at this
    have hmn : m61 ∣ (X i0 j0 - (A * W) i0 j0).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hm; rwa [Int.natAbs_natCast] at this
    have hpm := Nat.Coprime.mul_dvd_of_dvd_of_dvd p61_m61_coprime hpn hmn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hDne) hpm
    omega
  have hp2 : 2 ≤ p61 := by decide
  have hm2 : 2 ≤ m61 := by decide
  unfold settleAcceptCount
  generalize hcP : tupleCount p61 n 5 (allProbes (legAccept p61 A W X) 5) = cP
  generalize hcM : tupleCount m61 n 3 (allProbes (legAccept m61 A W X) 3) = cM
  by_cases hpd : (p61 : Int) ∣ X i0 j0 - (A * W) i0 j0
  · have hmd : ¬ (m61 : Int) ∣ X i0 j0 - (A * W) i0 j0 := fun h => hnot ⟨hpd, h⟩
    have hM := leg_k_count_mul_le hm2 m61_is_prime A W X i0 j0 hmd 3
    have hP := tupleCount_le_total p61 n 5 (allProbes (legAccept p61 A W X) 5)
    rw [hcM] at hM
    rw [hcP] at hP
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hP hM
  · have hP := leg_k_count_mul_le hp2 p61_isPrimeC A W X i0 j0 hpd 5
    have hM := tupleCount_le_total m61 n 3 (allProbes (legAccept m61 A W X) 3)
    rw [hcP] at hP
    rw [hcM] at hM
    calc cP * cM * m61 ^ 3 = cP * m61 ^ 3 * cM := by rw [Nat.mul_assoc, Nat.mul_comm cM, ← Nat.mul_assoc]
      _ ≤ cP * p61 ^ 5 * cM := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m61_cube_le_p61_pow5)
      _ ≤ p61 ^ (n * 5) * m61 ^ (n * 3) := Nat.mul_le_mul hP hM


/-- **`settle_integer_gemm_sound`**: for `|a| <= a_abs_max`, `|w| <= 127` and a claimed `X` inside the settlement's
    range bound `K a_abs_max 127` with `2 K a_abs_max 127 < p61 M61` (both checked by `settle_integer_gemm`),
    a wrong `X` passes both legs for at most a `1 / M61^3` fraction of the probe tuples. -/
theorem settle_integer_gemm_sound {m l n : Nat} (amax : Nat) (A : Mat Int m l) (W : Mat Int l n)
    (X : Mat Int m n) (hA : ∀ i t, (A i t).natAbs ≤ amax) (hW : ∀ t j, (W t j).natAbs ≤ 127)
    (hX : ∀ i j, (X i j).natAbs ≤ l * (amax * 127)) (hB : 2 * (l * (amax * 127)) < p61 * m61)
    (hne : ∃ i j, X i j ≠ (A * W) i j) :
    settleAcceptCount A W X * m61 ^ 3 ≤ p61 ^ (n * 5) * m61 ^ (n * 3) := by
  obtain ⟨i0, j0, hij⟩ := hne
  refine two_prime_settlement_sound A W X ⟨i0, j0, hij, ?_⟩
  have hAW : ((A * W) i0 j0).natAbs ≤ l * (amax * 127) :=
    natAbs_ringSum_mul_le amax 127 l (fun t => A i0 t) (fun t => W t j0) (fun t => hA i0 t) (fun t => hW t j0)
  have := Int.natAbs_sub_le (X i0 j0) ((A * W) i0 j0)
  have := hX i0 j0
  omega

/-- Sum of `f` over `Fin k` (same recursion as `ringSum`). -/
def sumFinNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem natAbs_ringSum_mul_le_l1 (amax : Nat) : ∀ (k : Nat) (a w : Fin k → Int),
    (∀ t, (a t).natAbs ≤ amax) → (ringSum k (fun t => a t * w t)).natAbs ≤ amax * sumFinNat k (fun t => (w t).natAbs)
  | 0, _, _, _ => by show (0 : Int).natAbs ≤ amax * 0; simp
  | k + 1, a, w, ha => by
    rw [ringSum_succ]
    have ih := natAbs_ringSum_mul_le_l1 amax k (fun t => a ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
      (fun t => w ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) (fun _ => ha _)
    have h0 : (a ⟨0, Nat.zero_lt_succ k⟩ * w ⟨0, Nat.zero_lt_succ k⟩).natAbs ≤ amax * (w ⟨0, Nat.zero_lt_succ k⟩).natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ (ha _)
    have := Int.natAbs_add_le (a ⟨0, Nat.zero_lt_succ k⟩ * w ⟨0, Nat.zero_lt_succ k⟩)
      (ringSum k (fun t => a ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ * w ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩))
    show _ ≤ amax * ((w ⟨0, Nat.zero_lt_succ k⟩).natAbs + sumFinNat k (fun t => (w ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).natAbs))
    rw [Nat.mul_add]
    omega

/-- **`settle_q5_lift_sound`**: `bonsai_ternary_pouw::settle_q5_lift` settles `Y5 = B_c W mod Q5` through the integer
    identity `B_c W = Y5 + Q5 Z` with the same two legs on `X = Y5 + Q5 Z`. Under its checks `|B_c|, |Y5| <= H5`,
    `|Z| <= z_max`, every column `L1` norm of `W` at most `l1`, and `2 (H5 l1 + H5 + Q5 z_max) < p61 M61`, a lift with
    `Y5 + Q5 Z != B_c W` passes both legs for at most a `1 / M61^3` fraction of the probe tuples. -/
theorem settle_q5_lift_sound {m l n : Nat} (H5 Q5 zmax l1 : Nat) (Bc : Mat Int m l) (W : Mat Int l n)
    (Y5 Z : Mat Int m n) (hB : ∀ i t, (Bc i t).natAbs ≤ H5) (hY : ∀ i j, (Y5 i j).natAbs ≤ H5)
    (hZ : ∀ i j, (Z i j).natAbs ≤ zmax) (hW : ∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1)
    (hT : 2 * (H5 * l1 + H5 + Q5 * zmax) < p61 * m61)
    (hne : ∃ i j, Y5 i j + (Q5 : Int) * Z i j ≠ (Bc * W) i j) :
    settleAcceptCount Bc W (fun i j => Y5 i j + (Q5 : Int) * Z i j) * m61 ^ 3 ≤ p61 ^ (n * 5) * m61 ^ (n * 3) := by
  obtain ⟨i0, j0, hij⟩ := hne
  refine two_prime_settlement_sound Bc W _ ⟨i0, j0, hij, ?_⟩
  have hAW : ((Bc * W) i0 j0).natAbs ≤ H5 * l1 :=
    Nat.le_trans (natAbs_ringSum_mul_le_l1 H5 l (fun t => Bc i0 t) (fun t => W t j0) (fun t => hB i0 t))
      (Nat.mul_le_mul_left _ (hW j0))
  have hX : (Y5 i0 j0 + (Q5 : Int) * Z i0 j0).natAbs ≤ H5 + Q5 * zmax := by
    have h1 := Int.natAbs_add_le (Y5 i0 j0) ((Q5 : Int) * Z i0 j0)
    have h2 : ((Q5 : Int) * Z i0 j0).natAbs = Q5 * (Z i0 j0).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hY i0 j0
    have := Nat.mul_le_mul_left Q5 (hZ i0 j0)
    omega
  have := Int.natAbs_sub_le (Y5 i0 j0 + (Q5 : Int) * Z i0 j0) ((Bc * W) i0 j0)
  have hmul : H5 * l1 + (H5 + Q5 * zmax) ≤ 2 * (H5 * l1 + H5 + Q5 * zmax) := by omega
  omega

theorem two_pow_182_lt_m61_cube : 2 ^ 182 < m61 ^ 3 := by decide

/-- **`settle_integer_gemm_error_lt_2pow_neg182`**: the same bound as a strict `2^-182`. -/
theorem settle_integer_gemm_error_lt_2pow_neg182 {m l n : Nat} (amax : Nat) (A : Mat Int m l)
    (W : Mat Int l n) (X : Mat Int m n) (hA : ∀ i t, (A i t).natAbs ≤ amax) (hW : ∀ t j, (W t j).natAbs ≤ 127)
    (hX : ∀ i j, (X i j).natAbs ≤ l * (amax * 127)) (hB : 2 * (l * (amax * 127)) < p61 * m61)
    (hne : ∃ i j, X i j ≠ (A * W) i j) :
    settleAcceptCount A W X * 2 ^ 182 < p61 ^ (n * 5) * m61 ^ (n * 3) := by
  have h := settle_integer_gemm_sound amax A W X hA hW hX hB hne
  have hpos : 0 < p61 ^ (n * 5) * m61 ^ (n * 3) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rcases Nat.eq_zero_or_pos (settleAcceptCount A W X) with h0 | hc
  · rw [h0, Nat.zero_mul]; exact hpos
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left two_pow_182_lt_m61_cube hc) h

/-! ## Controls -/

/-- **Counterexample**: an error divisible by `p` everywhere passes the `p` leg at every one of the `p^n` probes, so a
    single-prime leg does not bind an integer product (each leg alone is beaten by a multiple of its prime). -/
theorem rejects_one_prime_leg_accepts_every_probe {p m l n : Nat} (A : Mat Int m l) (W : Mat Int l n)
    (X : Mat Int m n) (h : ∀ i j, (p : Int) ∣ X i j - (A * W) i j) :
    vecCount p n (legAccept p A W X) = p ^ n := by
  have hall : ∀ v, legAccept p A W X v = true := by
    intro v
    have hrow : ∀ i, decide (matVec X (probeInt v) i % (p : Int) = matVec A (matVec W (probeInt v)) i % (p : Int)) = true := by
      intro i
      apply _root_.decide_eq_true
      have hd : (p : Int) ∣ matVec (X - A * W) (probeInt v) i := by
        show (p : Int) ∣ ringSum n (fun k => (X i k - (A * W) i k) * probeInt v k)
        have : ∀ (k : Nat) (f g : Fin k → Int), (∀ t, (p : Int) ∣ f t) → (p : Int) ∣ ringSum k (fun t => f t * g t) := by
          intro k
          induction k with
          | zero => intro _ _ _; exact Int.dvd_zero _
          | succ k ih =>
            intro f g hf
            rw [ringSum_succ]
            exact Int.dvd_add (Int.dvd_trans (hf _) (Int.dvd_mul_right _ _)) (ih _ _ (fun t => hf _))
        exact this n _ _ (fun t => h i t)
      rw [matVec_sub, ← matVec_assoc] at hd
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
    clear h
    induction m with
    | zero => rfl
    | succ m ih =>
      show (decide _ && allFin m _) = true
      rw [hrow ⟨0, Nat.zero_lt_succ m⟩, Bool.true_and]
      exact ih (fun i t => A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ t) (fun i j => X ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)
        (fun i => hrow ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  have hcnt : vecCount p n (legAccept p A W X) = vecCount p n (fun _ => true) := by
    unfold vecCount
    congr 1
    funext v
    rw [hall v]
  rw [hcnt]
  show vecSum p n (fun _ => if true = true then 1 else 0) = p ^ n
  simp only [ite_true]
  rw [vecSum_const, Nat.mul_one]

/-- **Counterexample**: `X = A W + p61 M61` (one entry) is divisible by both primes, so it passes both legs at every probe
    tuple. Only the range check `|X_ij| <= K a_abs_max 127` with `2 K a_abs_max 127 < p61 M61` stops it. -/
theorem rejects_range_check_needed :
    let A : Mat Int 1 1 := fun _ _ => 0
    let W : Mat Int 1 1 := fun _ _ => 0
    let X : Mat Int 1 1 := fun _ _ => ((p61 * m61 : Nat) : Int)
    X ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ (A * W) ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    vecCount p61 1 (legAccept p61 A W X) = p61 ^ 1 ∧ vecCount m61 1 (legAccept m61 A W X) = m61 ^ 1 ∧
    ¬ (X ⟨0, by decide⟩ ⟨0, by decide⟩).natAbs ≤ 1 * (0 * 127) := by
  intro A W X
  have hAW : ∀ i j, (A * W) i j = 0 := fun _ _ => by
    show ringSum 1 (fun _ => (0 : Int) * 0) = 0
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAW]; decide
  · exact rejects_one_prime_leg_accepts_every_probe A W X (fun i j => by
      rw [hAW, Int.sub_zero]; exact ⟨(m61 : Int), by show ((p61 * m61 : Nat) : Int) = _; push_cast; rfl⟩)
  · exact rejects_one_prime_leg_accepts_every_probe A W X (fun i j => by
      rw [hAW, Int.sub_zero]; exact ⟨(p61 : Int), by show ((p61 * m61 : Nat) : Int) = _; push_cast; exact Int.mul_comm _ _⟩)
  · decide

end Hfhss.DarkPouw.Settlement
