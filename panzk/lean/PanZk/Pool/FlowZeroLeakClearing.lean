-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowClearingSearch
import Dsig.Piop.Core

/-!
# Zero-Depth-Leak Clamped Price-Only Dark Clearing

`FlowClearingSearch` reduced 256-slot opening to 7 adaptive gap openings plus 2 terminal totals,
but opening the raw integer gaps `G(m) = D(m+1) - S(m)` at the 7 binary-search probe ticks still
leaks two-sided resting depth between every pair of sampled ticks (`FlowClearingSearch.same_view_iff`
and `FlowClearingSearch.distinct_books`).

This module mechanizes the **zero-depth-leak clamped price-only clearing** protocol
(`panzk-zkvm`, `solana_squared::flow_zero_leak`):

1. **Single-Prime Additive Reduction & Exact Riesel-61 Shift-Subtract Extraction**:
   - Each seat in an active threshold quorum `H` (`|H| ≤ 1024`) projects its local masked Hint-MLWE
     decryption vector `d_i` (kept strictly local in `Zeroizing<CrtPoly>`, never published) onto
     a single 61-bit additive share `y_i = ((x_i^(1) - x_i^(0)) * q0⁻¹) mod q1` in `𝔽_{q1}`.
   - Because `r0 + c0 * q0 < 1025 * q0 ≪ 2^80 < Δ / 2` (`Δ = 2^82`), the unknown mod-`q0`
     wraparound carry `c0` is completely absorbed into the rounding headroom!
   - `single_prime_sign_exact`: for any signed aggregate `m` (`|m| ≤ 48 * 2^30`) and noise
     `|e| < 2^80`, `0 < m ↔ 0 < ((Y - theta) mod q1) ≤ halfQ1`, where `theta = floor(2^81 / q0)`.
   - `inSignInterval_iff`: masking `Y' = (Y - theta) mod q1` by a uniform bit-shared `R ∈ [0, q1)`
     reduces the sign test to two public-constant 61-bit comparisons on `R` with zero modular
     subtraction.
   - `single_prime_round_exact` & `riesel61_shift_sub_exact`: for any non-negative `m ≤ 48 * 2^30`,
     `Ypos = (Y + theta) mod q1 < 2^58`, and `(((Ypos <<< 7) + (Ypos >>> 54)) - Ypos) >>> 28 = m`
     recovers the exact integer `m` inside GF(2) MPC via one 65-bit subtraction (using
     `q0 = 2^61 - 2^54 + 1`).
2. **Parallel Hidden Sign Discovery & Clamped Terminal Clearing**:
   - `popcount_signs_eq_first` & `allGapSigns_from_tick`: computing all 127 sign bits
     `b_m = [G(m) > 0]` in parallel under shares and summing `∑ b_m` recovers `p* = first s`
     directly with zero partial-interval leakage on abort; all 127 sign bits and the 7 binary-search
     path bits are deterministic functions of `p*` alone.
   - `clampedClearing` outputs only `(p*, matchedLots, candidates)` (where each candidate carries
     `(clear, boughtGrains, soldGrains)`), plus optional `feeLots` only on reserve-bearing venues.
     When `matchedLots = 0`, even a massive resting order right at `p*` is clamped to `(0, 0, 0, 0)`.
   - `zero_leak_matches_full_clearing` & `zero_leak_self_settle_conserves`: exact agreement with
     full 256-tick `FlowCurve` opening, `FlowKeeperSettle`, and deferred `FlowSelfSettle` payouts.
3. **Information-Theoretic Zero-Off-Tick-Depth-Leakage & Distinguisher Indistinguishability**:
   - `zero_leak_bijection_real_sim` & `zero_leak_bijection_two_books`: explicit two-sided
     bijection (zero `Classical.choice`) on the full MPC randomness tape (all `𝔽_{q1}` masks,
     all daBit masks, and all GF(2) Beaver triple masks) mapping any real execution to an ideal
     simulator fed ONLY `ClampedOutcome`, and mapping any two books with identical `ClampedOutcome`
     to identical transcripts.
   - `zero_leak_distinguisher_zero_advantage`: for any finite uniform tape domain and any
     distinguisher `D : MpcTranscript → Bool`, `D` has **exact advantage 0** between the real
     transcript and the simulator, and between any two books with identical `ClampedOutcome`.
     (In Rust, expanding a tape from a 256-bit secret dealer seed via TurboSHAKE256 yields
     computational indistinguishability under XOF/PRF security, conditional on secret per-seat
     dealer or distributed preprocessing and single-use erasure.)
   - `out_of_the_money_whales_invisible`, `in_the_money_redistribution_invisible`, and
     `unmatched_whale_at_tick_clamped_invisible`: adding arbitrarily large resting buy/sell whale
     walls away from `p*`, redistributing in-the-money depth across off-price ticks, or adding an
     unmatched whale at `p*` leaves `ClampedOutcome` unchanged and is information-theoretically
     invisible to every distinguisher.
4. **SPDZ Active Integrity Soundness**:
   - `spdz_mac_forgery_unique_key`: over any `LawfulIntegralDomain` (covering both `𝔽_{q1}` and
     `GF(2^128)`), any nonzero additive tampering `δ ≠ 0` to an opened wire satisfies the MAC
     check for at most one key value.
-/

namespace PanZk.Pool.FlowZeroLeakClearing

open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowKeeperSettle
open PanZk.Pool.FlowClearingSearch
open PanZk.Pool.SwapClear (Word)
open Dsig.Piop

set_option autoImplicit false

/-! ## 1. Exact Single-Prime Additive Reduction & Riesel-61 Shift-Subtract Extraction -/

/-- Rounding offset `⌊(Δ / 2) / q0⌋ = 1,056,832` in `𝔽_{q1}`. -/
def theta : Nat := (flowDelta / 2) / q0

/-- Upper positive half of `𝔽_{q1}` (`(q1 - 1) / 2`, since `q1` is odd). -/
def halfQ1 : Nat := (q1 - 1) / 2

theorem theta_val : theta = 1056832 := rfl
theorem halfQ1_val : halfQ1 = 1152921504606777344 := rfl
theorem q1_eq_two_half_add_one : q1 = 2 * halfQ1 + 1 := rfl
theorem theta_mul_q0_bounds :
    flowDelta / 2 - q0 < q0 * theta ∧ q0 * theta ≤ flowDelta / 2 := by
  decide

/-- One seat's single-prime additive share in `𝔽_{q1}` derived locally from its CRT additive
pair `(x0 mod q0, x1 mod q1)`. Because `q0 < q1`, `x0 % q0 < q1` needs no further reduction. -/
def singlePrimeShare (x0 x1 : Nat) : Nat :=
  (((x1 % q1) + q1 - (x0 % q0)) % q1 * q0InvModQ1) % q1

/-- Sum of all active quorum seats' single-prime shares in `𝔽_{q1}`. -/
def sumSinglePrime (shares : List (Nat × Nat)) : Nat :=
  (shares.map fun p => singlePrimeShare p.1 p.2).sum % q1

/-- Canonical centered lift of `y ∈ [0, q1)` into `(-q1/2, q1/2]`. -/
def centerQ1 (y : Nat) : Int :=
  if y ≤ halfQ1 then (y : Int) else (y : Int) - (q1 : Int)

private theorem int_sub_mod_zero_of_mod_eq {a b m : Int} (h : a % m = b % m) : (a - b) % m = 0 := by
  rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

private theorem int_mod_eq_of_sub_mod_zero {a b m : Int} (hm : 0 < m) (h : (a - b) % m = 0) :
    a % m = b % m := by
  have h1 : (a % m - b % m) % m = 0 := by rwa [← Int.sub_emod]
  have ha0 : 0 ≤ a % m := Int.emod_nonneg a (by omega)
  have ha1 : a % m < m := Int.emod_lt_of_pos a hm
  have hb0 : 0 ≤ b % m := Int.emod_nonneg b (by omega)
  have hb1 : b % m < m := Int.emod_lt_of_pos b hm
  by_cases hge : b % m ≤ a % m
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1; omega
  · have h2 : (a % m - b % m + m) % m = 0 := by rwa [Int.add_emod_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2; omega

private theorem int_mul_pos_right_cancel {a x : Int} (ha : 0 < a) (h : 0 < a * x) : 0 < x := by
  rcases Int.lt_trichotomy 0 x with hlt | heq | hgt
  · exact hlt
  · subst heq; rw [Int.mul_zero] at h; omega
  · have : a * x ≤ a * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_zero] at this; omega

private theorem int_mul_le_left_cancel {a x y : Int} (ha : 0 < a) (h : a * x ≤ a * y) : x ≤ y := by
  rcases Int.lt_trichotomy y x with hlt | heq | hgt
  · have hpos : 0 < a * (x - y) := Int.mul_pos ha (by omega)
    rw [Int.mul_sub] at hpos; omega
  · omega
  · omega

private theorem int_mul_lt_left_cancel {a x y : Int} (ha : 0 < a) (h : a * x < a * y) : x < y := by
  rcases Int.lt_trichotomy x y with hlt | heq | hgt
  · exact hlt
  · subst heq; omega
  · have hnn : 0 ≤ a * (x - y) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hnn; omega

private theorem sum_fst_le_mul (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < q0) :
    (shares.map Prod.fst).sum ≤ shares.length * q0 := by
  induction shares with
  | nil => simp
  | cons p ps ih =>
    have hp := h0 p List.mem_cons_self
    have hps := ih fun q hq => h0 q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sumSinglePrime_int_mod (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < q0) (h1 : ∀ p ∈ shares, p.2 < q1) :
    ((sumSinglePrime shares : Int) -
      (((shares.map Prod.snd).sum : Int) - ((shares.map Prod.fst).sum : Int)) *
        (q0InvModQ1 : Int)) % (q1 : Int) = 0 := by
  have hq0lt : q0 < q1 := q0_lt_q1
  have hfold : ∀ l : List (Nat × Nat), (∀ p ∈ l, p.1 < q0) → (∀ p ∈ l, p.2 < q1) →
      (((l.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
        (((l.map Prod.snd).sum : Int) - ((l.map Prod.fst).sum : Int)) *
          (q0InvModQ1 : Int)) % (q1 : Int) = 0 := by
    intro l
    induction l with
    | nil => intros; simp
    | cons p ps ih =>
      intro ha hb
      have hp0 : p.1 < q0 := ha p List.mem_cons_self
      have hp1 : p.2 < q1 := hb p List.mem_cons_self
      have hrest := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
        (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      have hterm : ((singlePrimeShare p.1 p.2 : Int) -
          ((p.2 : Int) - (p.1 : Int)) * (q0InvModQ1 : Int)) % (q1 : Int) = 0 := by
        apply int_sub_mod_zero_of_mod_eq
        unfold singlePrimeShare
        rw [Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1]
        have hsub : ((p.2 + q1 - p.1 : Nat) : Int) = (p.2 : Int) + (q1 : Int) - (p.1 : Int) := by
          omega
        push_cast
        rw [Int.emod_emod, Int.mul_emod, Int.emod_emod, hsub]
        have hadd : ((p.2 : Int) + (q1 : Int) - (p.1 : Int)) % (q1 : Int) =
            ((p.2 : Int) - (p.1 : Int)) % (q1 : Int) := by
          rw [show (p.2 : Int) + (q1 : Int) - (p.1 : Int) =
              ((p.2 : Int) - (p.1 : Int)) + (q1 : Int) by omega, Int.add_emod_right]
        rw [hadd, ← Int.mul_emod]
      simp only [List.map_cons, List.sum_cons]
      push_cast
      have hrew : ((singlePrimeShare p.1 p.2 : Int) +
            ((ps.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
            ((p.2 : Int) + ((ps.map Prod.snd).sum : Int) -
              ((p.1 : Int) + ((ps.map Prod.fst).sum : Int))) * (q0InvModQ1 : Int)) =
          ((singlePrimeShare p.1 p.2 : Int) - ((p.2 : Int) - (p.1 : Int)) * (q0InvModQ1 : Int)) +
          (((ps.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
            (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int)) * (q0InvModQ1 : Int)) := by
        have hm : (((p.2 : Int) - (p.1 : Int)) +
            (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int))) * (q0InvModQ1 : Int) =
            ((p.2 : Int) - (p.1 : Int)) * (q0InvModQ1 : Int) +
            (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int)) * (q0InvModQ1 : Int) :=
          Int.add_mul _ _ _
        have heq : (p.2 : Int) + ((ps.map Prod.snd).sum : Int) -
            ((p.1 : Int) + ((ps.map Prod.fst).sum : Int)) =
            ((p.2 : Int) - (p.1 : Int)) +
            (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int)) := by omega
        rw [heq, hm]; omega
      rw [hrew, Int.add_emod, hterm, hrest]; simp
  unfold sumSinglePrime
  have h := hfold shares h0 h1
  have hmod : ((((shares.map fun p => singlePrimeShare p.1 p.2).sum % q1 : Nat) : Int) -
      (((shares.map Prod.snd).sum : Int) - ((shares.map Prod.fst).sum : Int)) * (q0InvModQ1 : Int)) %
      (q1 : Int) =
    ((((shares.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
      (((shares.map Prod.snd).sum : Int) - ((shares.map Prod.fst).sum : Int)) * (q0InvModQ1 : Int)) %
      (q1 : Int)) := by
    push_cast
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [hmod, h]

/-- **Core algebraic identity**: summing single-prime shares mod `q1` yields the exact Garner
quotient `u` shifted down by the unknown mod-`q0` carry `c0 ≤ |H|`. -/
theorem sumSinglePrime_eq_garner_sub_carry (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < q0) (h1 : ∀ p ∈ shares, p.2 < q1) :
    let S0 := (shares.map Prod.fst).sum
    let S1 := (shares.map Prod.snd).sum
    let r0 := S0 % q0
    let c0 := S0 / q0
    let r1 := S1 % q1
    let u := ((r1 + q1 - r0) % q1 * q0InvModQ1) % q1
    c0 ≤ shares.length ∧ sumSinglePrime shares = (u + q1 - c0 % q1) % q1 := by
  intro S0 S1 r0 c0 r1 u
  have hq0pos : 0 < q0 := by decide
  have hq1pos : 0 < q1 := by decide
  have hq0lt : q0 < q1 := q0_lt_q1
  have hc0 : c0 ≤ shares.length :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact sum_fst_le_mul shares h0)
  refine ⟨hc0, ?_⟩
  have hsum := sumSinglePrime_int_mod shares h0 h1
  have hinv : ((q0 : Int) * (q0InvModQ1 : Int)) % (q1 : Int) = 1 := by decide
  have hS0_nat : S0 = r0 + c0 * q0 := by
    have hdm := Nat.div_add_mod S0 q0
    change q0 * c0 + r0 = S0 at hdm
    rw [Nat.add_comm, Nat.mul_comm]; exact hdm.symm
  have hS0 : (S0 : Int) = (r0 : Int) + (c0 : Int) * (q0 : Int) := by exact_mod_cast hS0_nat
  have hS1 : (S1 : Int) % (q1 : Int) = (r1 : Int) := by
    change (S1 : Int) % (q1 : Int) = ((S1 % q1 : Nat) : Int)
    push_cast; rfl
  have hr0lt : r0 < q1 := Nat.lt_trans (Nat.mod_lt S0 hq0pos) hq0lt
  have hr1lt : r1 < q1 := Nat.mod_lt S1 hq1pos
  have hu : (u : Int) % (q1 : Int) = (((r1 : Int) - (r0 : Int)) * (q0InvModQ1 : Int)) % (q1 : Int) := by
    unfold u
    push_cast
    rw [Int.emod_emod, Int.mul_emod, Int.emod_emod]
    have hsub : ((r1 + q1 - r0 : Nat) : Int) = ((r1 : Int) - (r0 : Int)) + (q1 : Int) := by omega
    rw [hsub, Int.add_emod_right, ← Int.mul_emod]
  have hsub_s : ((S1 : Int) - (S0 : Int)) % (q1 : Int) =
      (((r1 : Int) - (r0 : Int)) - (c0 : Int) * (q0 : Int)) % (q1 : Int) := by
    have hr1mod : (r1 : Int) % (q1 : Int) = (r1 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.sub_emod, hS1, hS0, ← hr1mod, ← Int.sub_emod]
    congr 1; omega
  have hrhs : ((((S1 : Int) - (S0 : Int)) * (q0InvModQ1 : Int)) % (q1 : Int)) =
      (((u : Int) - (c0 : Int)) % (q1 : Int)) := by
    rw [Int.mul_emod, hsub_s, ← Int.mul_emod, Int.sub_mul, Int.mul_assoc,
        Int.sub_emod, ← hu, Int.mul_emod (c0 : Int), hinv, Int.mul_one, Int.emod_emod, ← Int.sub_emod]
  have hlhs_lt : sumSinglePrime shares < q1 := Nat.mod_lt _ hq1pos
  have hrhs_lt : (u + q1 - c0 % q1) % q1 < q1 := Nat.mod_lt _ hq1pos
  have htarget : (((u + q1 - c0 % q1) % q1 : Nat) : Int) = ((u : Int) - (c0 : Int)) % (q1 : Int) := by
    have hcmod : c0 % q1 < q1 := Nat.mod_lt c0 hq1pos
    have hsub : ((u + q1 - c0 % q1 : Nat) : Int) = (u : Int) + (q1 : Int) - ((c0 % q1 : Nat) : Int) := by
      omega
    rw [Int.natCast_emod, hsub, Int.sub_emod ((u : Int) + (q1 : Int)), Int.add_emod_right,
        Int.natCast_emod c0 q1, Int.emod_emod, ← Int.sub_emod]
  have hmod_eq : (sumSinglePrime shares : Int) % (q1 : Int) =
      ((((S1 : Int) - (S0 : Int)) * (q0InvModQ1 : Int)) % (q1 : Int)) :=
    int_mod_eq_of_sub_mod_zero (by omega) hsum
  have heq : (sumSinglePrime shares : Int) = (((u + q1 - c0 % q1) % q1 : Nat) : Int) := by
    rw [htarget, ← hrhs, ← hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast heq

private theorem neg_lt_of_natAbs_lt (a : Int) (k : Nat) (h : a.natAbs < k) : -a < (k : Int) := by
  omega

/-- Centered lift equation linking `sumSinglePrime` to `z = Δ * m + e` with carry `c0 ≤ |H|`. -/
theorem sumSinglePrime_centered_eq (m : Int) (e : Int) (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < q0) (h1 : ∀ p ∈ shares, p.2 < q1)
    (hlen : shares.length ≤ 1024)
    (hm : m.natAbs ≤ 48 * 2 ^ 30) (he : e.natAbs < 2 ^ 80)
    (hz0 : ((shares.map Prod.fst).sum : Int) % (q0 : Int) = ((flowDelta : Int) * m + e) % (q0 : Int))
    (hz1 : ((shares.map Prod.snd).sum : Int) % (q1 : Int) = ((flowDelta : Int) * m + e) % (q1 : Int)) :
    let r0 := (shares.map Prod.fst).sum % q0
    let c0 := (shares.map Prod.fst).sum / q0
    let Y := sumSinglePrime shares
    c0 ≤ 1024 ∧ r0 < q0 ∧
    (q0 : Int) * centerQ1 Y = (flowDelta : Int) * m + e - (r0 : Int) - (c0 : Int) * (q0 : Int) := by
  intro r0 c0 Y
  have hq0pos : 0 < q0 := by decide
  have hq1pos : 0 < q1 := by decide
  have hq0lt : q0 < q1 := q0_lt_q1
  obtain ⟨hc0_len, hYeq⟩ := sumSinglePrime_eq_garner_sub_carry shares h0 h1
  have hc0 : c0 ≤ 1024 := Nat.le_trans hc0_len hlen
  have hr0 : r0 < q0 := Nat.mod_lt _ hq0pos
  refine ⟨hc0, hr0, ?_⟩
  let z : Int := (flowDelta : Int) * m + e
  have hz_abs : z.natAbs < 2 ^ 118 := by
    unfold z flowDelta
    omega
  have hz_half : 2 * z.natAbs < modulusQ := by
    unfold modulusQ q0 q1
    omega
  let zMod : Nat := (z % (modulusQ : Int)).toNat
  have hzMod_lt : zMod < modulusQ := by
    have hlt : z % (modulusQ : Int) < (modulusQ : Int) := Int.emod_lt_of_pos z (by decide)
    have hge : 0 ≤ z % (modulusQ : Int) := Int.emod_nonneg z (by decide)
    omega
  have hzMod_eq : (zMod : Int) = z % (modulusQ : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
  have hzMod_q0 : zMod % q0 = r0 := by
    have h1' : (zMod : Int) % (q0 : Int) = z % (q0 : Int) := by
      rw [hzMod_eq]
      have hdvd : (q0 : Int) ∣ (modulusQ : Int) := ⟨(q1 : Int), by unfold modulusQ; push_cast; rfl⟩
      exact Int.emod_emod_of_dvd z hdvd
    have h3' : (r0 : Int) = ((shares.map Prod.fst).sum : Int) % (q0 : Int) := by
      change (((shares.map Prod.fst).sum % q0 : Nat) : Int) = _
      push_cast; rfl
    have h4' : ((zMod % q0 : Nat) : Int) = (zMod : Int) % (q0 : Int) := by push_cast; rfl
    have h5' : ((zMod % q0 : Nat) : Int) = (r0 : Int) := by
      rw [h4', h1', h3', hz0]
    exact_mod_cast h5'
  have hzMod_q1 : zMod % q1 = (shares.map Prod.snd).sum % q1 := by
    have h1' : (zMod : Int) % (q1 : Int) = z % (q1 : Int) := by
      rw [hzMod_eq]
      have hdvd : (q1 : Int) ∣ (modulusQ : Int) := ⟨(q0 : Int), by unfold modulusQ; push_cast; rw [Int.mul_comm]⟩
      exact Int.emod_emod_of_dvd z hdvd
    have h3' : (((shares.map Prod.snd).sum % q1 : Nat) : Int) = ((shares.map Prod.snd).sum : Int) % (q1 : Int) := by
      push_cast; rfl
    have h4' : ((zMod % q1 : Nat) : Int) = (zMod : Int) % (q1 : Int) := by push_cast; rfl
    have h5' : ((zMod % q1 : Nat) : Int) = (((shares.map Prod.snd).sum % q1 : Nat) : Int) := by
      rw [h4', h1', h3', hz1]
    exact_mod_cast h5'
  let r1 := (shares.map Prod.snd).sum % q1
  let u := ((r1 + q1 - r0) % q1 * q0InvModQ1) % q1
  have hcrt : zMod = r0 + q0 * u := by
    have h := crtReconstruct_of_mods zMod hzMod_lt
    rw [hzMod_q0, hzMod_q1] at h
    have hr0_mod : r0 % q1 = r0 := Nat.mod_eq_of_lt (Nat.lt_trans hr0 hq0lt)
    unfold crtReconstruct at h
    dsimp only at h
    rw [hr0_mod] at h
    exact h.symm
  have hcrtI : (zMod : Int) = (r0 : Int) + (q0 : Int) * (u : Int) := by exact_mod_cast hcrt
  have hc0_mod : c0 % q1 = c0 := Nat.mod_eq_of_lt (by unfold q1; omega)
  have hu_lt : u < q1 := Nat.mod_lt _ hq1pos
  -- Split on the sign of `z`
  by_cases hzn : 0 ≤ z
  · have hzMod_pos : (zMod : Int) = z := by
      rw [hzMod_eq, Int.emod_eq_of_lt hzn (by unfold modulusQ q0 q1 at *; omega)]
    have hu_small : u < 2 ^ 58 := by
      have hq0_big : 2 ^ 60 < q0 := by unfold q0; omega
      have hle : (q0 : Int) * (u : Int) ≤ z := by omega
      have hltI : ((q0 * u : Nat) : Int) < ((2 ^ 118 : Nat) : Int) := by
        rw [Int.natCast_mul]; omega
      have hltN : q0 * u < 2 ^ 118 := by exact_mod_cast hltI
      have : 2 ^ 60 * u < 2 ^ 118 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right u (Nat.le_of_lt hq0_big)) hltN
      omega
    by_cases huc : c0 ≤ u
    · have hY_val : Y = u - c0 := by
        rw [show Y = (u + q1 - c0 % q1) % q1 from hYeq, hc0_mod]
        rw [show u + q1 - c0 = (u - c0) + q1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hY_le : Y ≤ halfQ1 := by rw [hY_val]; unfold halfQ1 q1; omega
      unfold centerQ1
      rw [ite_eq_left hY_le, hY_val]
      have hsub : ((u - c0 : Nat) : Int) = (u : Int) - (c0 : Int) := by omega
      rw [hsub, Int.mul_sub]
      have hqu : (q0 : Int) * (u : Int) = z - (r0 : Int) := by omega
      rw [hqu, Int.mul_comm (c0 : Int) (q0 : Int)]
    · have hY_val : Y = u + q1 - c0 := by
        rw [show Y = (u + q1 - c0 % q1) % q1 from hYeq, hc0_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hY_gt : ¬ Y ≤ halfQ1 := by rw [hY_val]; unfold halfQ1 q1; omega
      unfold centerQ1
      rw [ite_eq_right hY_gt, hY_val]
      have hsub : ((u + q1 - c0 : Nat) : Int) - (q1 : Int) = (u : Int) - (c0 : Int) := by omega
      rw [hsub, Int.mul_sub]
      have hqu : (q0 : Int) * (u : Int) = z - (r0 : Int) := by omega
      rw [hqu, Int.mul_comm (c0 : Int) (q0 : Int)]
  · have hz_neg : z < 0 := by omega
    have hzMod_neg : (zMod : Int) = (modulusQ : Int) + z := by
      rw [hzMod_eq]
      have : z % (modulusQ : Int) = (z + (modulusQ : Int)) % (modulusQ : Int) := (Int.add_emod_right z _).symm
      rw [this, Int.emod_eq_of_lt (by unfold modulusQ q0 q1 at *; omega) (by unfold modulusQ q0 q1 at *; omega)]
      omega
    have hqu : (q0 : Int) * ((q1 : Int) - (u : Int)) = (r0 : Int) - z := by
      have hmQ : (modulusQ : Int) = (q0 : Int) * (q1 : Int) := by unfold modulusQ; push_cast; rfl
      rw [Int.mul_sub]
      omega
    have hu_close : q1 - u < 2 ^ 58 := by
      have hq0_big : 2 ^ 60 + 2 ^ 59 < q0 := by decide
      have hq0_lt : q0 < 2 ^ 61 := by decide
      have hnegz : -z < (2 ^ 118 : Int) := neg_lt_of_natAbs_lt z (2 ^ 118) hz_abs
      have hltN : q0 * (q1 - u) < 2 ^ 118 + q0 := by
        have hcast : ((q0 * (q1 - u) : Nat) : Int) = (q0 : Int) * ((q1 : Int) - (u : Int)) := by
          rw [Int.natCast_mul, Int.ofNat_sub (Nat.le_of_lt hu_lt)]
        have hltI : ((q0 * (q1 - u) : Nat) : Int) < ((2 ^ 118 + q0 : Nat) : Int) := by
          rw [hcast, hqu, Int.natCast_add]
          have hr0I : (r0 : Int) < (q0 : Int) := by exact_mod_cast hr0
          have h1' : (r0 : Int) + -z < (q0 : Int) + (2 ^ 118 : Int) := Int.add_lt_add hr0I hnegz
          rw [Int.add_comm (q0 : Int)] at h1'
          exact h1'
        exact_mod_cast hltI
      have h2 : (2 ^ 60 + 2 ^ 59) * (q1 - u) < 2 ^ 118 + 2 ^ 61 := by
        have h1' : (2 ^ 60 + 2 ^ 59) * (q1 - u) ≤ q0 * (q1 - u) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hq0_big)
        exact Nat.lt_of_le_of_lt h1' (Nat.lt_trans hltN (Nat.add_lt_add_left hq0_lt _))
      have h3 : 2 ^ 118 + 2 ^ 61 < (2 ^ 60 + 2 ^ 59) * 2 ^ 58 := by decide
      have h4 : (2 ^ 60 + 2 ^ 59) * (q1 - u) < (2 ^ 60 + 2 ^ 59) * 2 ^ 58 := Nat.lt_trans h2 h3
      exact Nat.lt_of_mul_lt_mul_left h4
    have hu_ge_c0 : c0 ≤ u := by unfold q1 at *; omega
    have hY_val : Y = u - c0 := by
      rw [show Y = (u + q1 - c0 % q1) % q1 from hYeq, hc0_mod]
      rw [show u + q1 - c0 = (u - c0) + q1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hY_gt : ¬ Y ≤ halfQ1 := by rw [hY_val]; unfold halfQ1 q1 at *; omega
    unfold centerQ1
    rw [ite_eq_right hY_gt, hY_val]
    have hsub : ((u - c0 : Nat) : Int) - (q1 : Int) = -((q1 : Int) - (u : Int)) - (c0 : Int) := by omega
    rw [hsub, Int.mul_sub, Int.mul_neg, hqu, Int.mul_comm (c0 : Int) (q0 : Int)]
    omega

/-- **Exact Sign-Bit Extraction in a Single 61-Bit Prime Field `𝔽_{q1}`**:
For any admitted batch (`|m| ≤ 48 * 2^30`, `|e| < 2^80`, `|H| ≤ 1024`), shifting the
single-prime sum `Y = sumSinglePrime shares` by `-theta mod q1` determines `0 < m` with zero
false positives, zero false negatives, and zero mod-`q0` carry arithmetic in MPC. -/
theorem single_prime_sign_exact (m : Int) (e : Int) (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < q0) (h1 : ∀ p ∈ shares, p.2 < q1)
    (hlen : shares.length ≤ 1024)
    (hm : m.natAbs ≤ 48 * 2 ^ 30) (he : e.natAbs < 2 ^ 80)
    (hz0 : ((shares.map Prod.fst).sum : Int) % (q0 : Int) = ((flowDelta : Int) * m + e) % (q0 : Int))
    (hz1 : ((shares.map Prod.snd).sum : Int) % (q1 : Int) = ((flowDelta : Int) * m + e) % (q1 : Int)) :
    let Y := sumSinglePrime shares
    let Y' := (Y + q1 - theta) % q1
    Y' ≠ 0 ∧ (0 < m ↔ (0 < Y' ∧ Y' ≤ halfQ1)) := by
  intro Y Y'
  obtain ⟨hc0, hr0, hcent⟩ := sumSinglePrime_centered_eq m e shares h0 h1 hlen hm he hz0 hz1
  have hYlt : Y < q1 := Nat.mod_lt _ (by decide)
  have htheta : flowDelta / 2 - q0 < q0 * theta ∧ q0 * theta ≤ flowDelta / 2 := theta_mul_q0_bounds
  -- Bound `q0 * (centerQ1 Y - theta)` cleanly on both sides of 0
  have hdiff : (q0 : Int) * (centerQ1 Y - (theta : Int)) =
      (flowDelta : Int) * m + e - ((shares.map Prod.fst).sum % q0 : Nat) -
      ((shares.map Prod.fst).sum / q0 : Nat) * (q0 : Int) - (q0 : Int) * (theta : Int) := by
    rw [Int.mul_sub, hcent]
  have hq0_val : q0 = 2287828610704211969 := rfl
  have hq1_val : q1 = 2305843009213554689 := rfl
  have hhalf_val : halfQ1 = 1152921504606777344 := rfl
  have hth_val : theta = 1056832 := rfl
  have hdelta_val : flowDelta = 2 ^ 82 := rfl
  have hY'_eq : (Y' : Int) = (centerQ1 Y - (theta : Int)) % (q1 : Int) := by
    unfold Y' centerQ1
    split
    · next hle =>
      by_cases hgt : theta ≤ Y
      · rw [show Y + q1 - theta = (Y - theta) + q1 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        have : ((Y : Int) - (theta : Int)) % (q1 : Int) =
            ((Y : Int) - (theta : Int) + (q1 : Int)) % (q1 : Int) := (Int.add_emod_right _ _).symm
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · next hgt =>
      have hYge : theta ≤ Y := by omega
      rw [show Y + q1 - theta = (Y - theta) + q1 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have : ((Y : Int) - (q1 : Int) - (theta : Int)) % (q1 : Int) =
          ((Y : Int) - (q1 : Int) - (theta : Int) + (q1 : Int)) % (q1 : Int) :=
        (Int.add_emod_right _ _).symm
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hq0_posI : (0 : Int) < (q0 : Int) := by rw [hq0_val]; omega
  have hdelta_posI : (0 : Int) ≤ (flowDelta : Int) := by rw [hdelta_val]; omega
  have hc0_q0_le : ((shares.map Prod.fst).sum / q0 : Nat) * (q0 : Int) ≤ 1024 * (q0 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by rw [hq0_val]; omega)
  have htheta_loI : ((flowDelta / 2 : Nat) : Int) - (q0 : Int) < (q0 : Int) * (theta : Int) := by
    have h1' : ((flowDelta / 2 - q0 : Nat) : Int) < ((q0 * theta : Nat) : Int) := by
      exact_mod_cast htheta.1
    rw [Int.ofNat_sub (by unfold flowDelta q0; omega), Int.natCast_mul] at h1'
    exact h1'
  have htheta_hiI : (q0 : Int) * (theta : Int) ≤ ((flowDelta / 2 : Nat) : Int) := by
    have h1' : ((q0 * theta : Nat) : Int) ≤ ((flowDelta / 2 : Nat) : Int) := by
      exact_mod_cast htheta.2
    rwa [Int.natCast_mul] at h1'
  have hq0_half : (q0 : Int) * (halfQ1 : Int) = 2287828610704211969 * 1152921504606777344 := by
    rw [hq0_val, hhalf_val]; rfl
  by_cases hpos : 0 < m
  · -- `m ≥ 1`: `centerQ1 Y - theta` lies strictly in `(0, halfQ1]`
    have hm_lo : (flowDelta : Int) ≤ (flowDelta : Int) * m := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ m) hdelta_posI
      rwa [Int.mul_one] at h1'
    have hm_hi : (flowDelta : Int) * m ≤ (2 ^ 82 : Int) * (48 * 2 ^ 30 : Int) := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ 48 * 2 ^ 30) hdelta_posI
      rwa [hdelta_val] at h1'
    have hlow : 0 < centerQ1 Y - (theta : Int) :=
      @int_mul_pos_right_cancel (q0 : Int) _ hq0_posI (by
        rw [hdiff]
        simp only [hq0_val, hdelta_val, hth_val] at hm_lo hc0_q0_le htheta_hiI hr0 ⊢
        omega)
    have hhigh : centerQ1 Y - (theta : Int) ≤ (halfQ1 : Int) :=
      @int_mul_le_left_cancel (q0 : Int) _ _ hq0_posI (by
        rw [hdiff, hq0_half]
        simp only [hq0_val, hdelta_val, hth_val] at hm_hi htheta_loI ⊢
        omega)
    have hY'val : (Y' : Int) = centerQ1 Y - (theta : Int) := by
      rw [hY'_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨by omega, ⟨fun _ => by omega, fun _ => hpos⟩⟩
  · -- `m ≤ 0`: `centerQ1 Y - theta` lies strictly in `[-halfQ1, 0)`
    have hm_hi : (flowDelta : Int) * m ≤ 0 := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by omega : m ≤ 0) hdelta_posI
      rwa [Int.mul_zero] at h1'
    have hm_lo : -((2 ^ 82 : Int) * (48 * 2 ^ 30 : Int)) ≤ (flowDelta : Int) * m := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by omega : -(48 * 2 ^ 30 : Int) ≤ m) hdelta_posI
      rw [Int.mul_neg, hdelta_val] at h1'
      exact h1'
    have hhigh : centerQ1 Y - (theta : Int) < 0 :=
      @int_mul_lt_left_cancel (q0 : Int) _ _ hq0_posI (by
        rw [hdiff, Int.mul_zero]
        simp only [hq0_val, hdelta_val, hth_val] at hm_hi htheta_loI ⊢
        omega)
    have hlow : -(halfQ1 : Int) ≤ centerQ1 Y - (theta : Int) :=
      @int_mul_le_left_cancel (q0 : Int) _ _ hq0_posI (by
        rw [hdiff, Int.mul_neg, hq0_half]
        simp only [hq0_val, hdelta_val, hth_val] at hm_lo hc0_q0_le htheta_hiI hr0 ⊢
        omega)
    have hY'val : (Y' : Int) = centerQ1 Y - (theta : Int) + (q1 : Int) := by
      rw [hY'_eq]
      have : (centerQ1 Y - (theta : Int)) % (q1 : Int) =
          (centerQ1 Y - (theta : Int) + (q1 : Int)) % (q1 : Int) := (Int.add_emod_right _ _).symm
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨by omega, ⟨fun h => absurd h hpos, fun h => by omega⟩⟩

/-- **Cyclic-Interval Sign Test Using Only Two Public-Constant Comparisons**:
Given public masked `c = (y' + r) mod q1` and secret bit-shared `r ∈ [0, q1)`, tests
`0 < y' ≤ halfQ1` without modular subtraction. -/
def inSignInterval (c r : Nat) : Bool :=
  if c = 0 then decide (q1 - halfQ1 ≤ r)
  else if c ≤ halfQ1 then decide (r < c ∨ c + q1 - halfQ1 ≤ r)
  else decide (c - halfQ1 ≤ r ∧ r < c)

theorem inSignInterval_iff (y' r : Nat) (hy : y' < q1) (hr : r < q1) :
    inSignInterval ((y' + r) % q1) r = decide (0 < y' ∧ y' ≤ halfQ1) := by
  have hq : q1 = 2 * halfQ1 + 1 := q1_eq_two_half_add_one
  unfold inSignInterval
  by_cases hwrap : y' + r < q1
  · rw [Nat.mod_eq_of_lt hwrap]
    split
    · next hc0 =>
      simp only [decide_eq_decide]
      constructor <;> intro <;> omega
    · next hc0 =>
      split
      · next hle =>
        simp only [decide_eq_decide]
        constructor
        · intro h; rcases h with h | h <;> omega
        · intro h; exact Or.inl (by omega)
      · next hgt =>
        simp only [decide_eq_decide]
        constructor <;> intro <;> omega
  · have hmod : (y' + r) % q1 = y' + r - q1 := by
      have hsplit : y' + r = (y' + r - q1) + q1 := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split
    · next hc0 =>
      simp only [decide_eq_decide]
      constructor <;> intro <;> omega
    · next hc0 =>
      split
      · next hle =>
        simp only [decide_eq_decide]
        constructor
        · intro h; rcases h with h | h <;> omega
        · intro h; exact Or.inr (by omega)
      · next hgt =>
        simp only [decide_eq_decide]
        constructor <;> intro <;> omega

/-- **Exact Non-Negative Integer Recovery & Riesel-61 65-Bit Shift-Subtract Circuit**:
For any non-negative aggregate `m ∈ [0, 48 * 2^30]`, shifting `Y = sumSinglePrime shares` by
`+theta mod q1` gives a 58-bit unsigned integer `Ypos` whose exact integer message is recovered
both by `(q0 * Ypos) / 2^82` and by the single 65-bit subtraction
`(((Ypos <<< 7) + (Ypos >>> 54)) - Ypos) >>> 28`. -/
theorem single_prime_round_and_riesel61_exact (m : Nat) (e : Int) (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < q0) (h1 : ∀ p ∈ shares, p.2 < q1)
    (hlen : shares.length ≤ 1024)
    (hm : m ≤ 48 * 2 ^ 30) (he : e.natAbs < 2 ^ 80)
    (hz0 : ((shares.map Prod.fst).sum : Int) % (q0 : Int) = ((flowDelta : Int) * (m : Int) + e) % (q0 : Int))
    (hz1 : ((shares.map Prod.snd).sum : Int) % (q1 : Int) = ((flowDelta : Int) * (m : Int) + e) % (q1 : Int)) :
    let Y := sumSinglePrime shares
    let Ypos := (Y + theta) % q1
    Ypos < 2 ^ 58 ∧
    (q0 * Ypos) / flowDelta = m ∧
    (((Ypos <<< 7) + (Ypos >>> 54)) - Ypos) >>> 28 = m := by
  intro Y Ypos
  obtain ⟨hc0, hr0, hcent⟩ := sumSinglePrime_centered_eq (m : Int) e shares h0 h1 hlen (by omega) he hz0 hz1
  have hYlt : Y < q1 := Nat.mod_lt _ (by decide)
  have htheta := theta_mul_q0_bounds
  have hq0_val : q0 = 2287828610704211969 := rfl
  have hq1_val : q1 = 2305843009213554689 := rfl
  have hhalf_val : halfQ1 = 1152921504606777344 := rfl
  have hth_val : theta = 1056832 := rfl
  have hdelta_val : flowDelta = 2 ^ 82 := rfl
  have hprod : (q0 : Int) * (centerQ1 Y + (theta : Int)) =
      (flowDelta : Int) * (m : Int) +
        (e - ((shares.map Prod.fst).sum % q0 : Nat) -
          ((shares.map Prod.fst).sum / q0 : Nat) * (q0 : Int) + (q0 : Int) * (theta : Int)) := by
    rw [Int.mul_add, hcent]; omega
  have hq0_posI : (0 : Int) < (q0 : Int) := by rw [hq0_val]; omega
  have hdelta_posI : (0 : Int) ≤ (flowDelta : Int) := by rw [hdelta_val]; omega
  have hc0_q0_le : ((shares.map Prod.fst).sum / q0 : Nat) * (q0 : Int) ≤ 1024 * (q0 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by rw [hq0_val]; omega)
  have htheta_loI : ((flowDelta / 2 : Nat) : Int) - (q0 : Int) < (q0 : Int) * (theta : Int) := by
    have h1' : ((flowDelta / 2 - q0 : Nat) : Int) < ((q0 * theta : Nat) : Int) := by
      exact_mod_cast htheta.1
    rw [Int.ofNat_sub (by unfold flowDelta q0; omega), Int.natCast_mul] at h1'
    exact h1'
  have htheta_hiI : (q0 : Int) * (theta : Int) ≤ ((flowDelta / 2 : Nat) : Int) := by
    have h1' : ((q0 * theta : Nat) : Int) ≤ ((flowDelta / 2 : Nat) : Int) := by
      exact_mod_cast htheta.2
    rwa [Int.natCast_mul] at h1'
  have hm_lo : (0 : Int) ≤ (flowDelta : Int) * (m : Int) := Int.mul_nonneg hdelta_posI (by omega)
  have hm_hi : (flowDelta : Int) * (m : Int) ≤ (2 ^ 82 : Int) * (48 * 2 ^ 30 : Int) := by
    have h1' := Int.mul_le_mul_of_nonneg_left (by omega : (m : Int) ≤ 48 * 2 ^ 30) hdelta_posI
    rwa [hdelta_val] at h1'
  have hq0_pow58 : (q0 : Int) * (2 ^ 58 : Int) = 2287828610704211969 * (2 ^ 58 : Int) := by
    rw [hq0_val]; rfl
  have hpos_int : 0 < centerQ1 Y + (theta : Int) :=
    @int_mul_pos_right_cancel (q0 : Int) _ hq0_posI (by
      rw [hprod]
      simp only [hq0_val, hdelta_val, hth_val] at hm_lo hc0_q0_le htheta_loI hr0 ⊢
      omega)
  have hlt_58_int : centerQ1 Y + (theta : Int) < (2 ^ 58 : Int) :=
    @int_mul_lt_left_cancel (q0 : Int) _ _ hq0_posI (by
      rw [hprod, hq0_pow58]
      simp only [hq0_val, hdelta_val, hth_val] at hm_hi htheta_hiI ⊢
      omega)
  have hYpos_eq : (Ypos : Int) = centerQ1 Y + (theta : Int) := by
    have hmod : (Ypos : Int) = (centerQ1 Y + (theta : Int)) % (q1 : Int) := by
      unfold Ypos centerQ1
      split
      · rw [Int.natCast_emod, Int.natCast_add]
      · have : ((Y : Int) - (q1 : Int) + (theta : Int)) % (q1 : Int) =
            ((Y : Int) - (q1 : Int) + (theta : Int) + (q1 : Int)) % (q1 : Int) :=
          (Int.add_emod_right _ _).symm
        rw [this]
        have heq : (Y : Int) - (q1 : Int) + (theta : Int) + (q1 : Int) = ((Y + theta : Nat) : Int) := by
          rw [Int.natCast_add]; omega
        rw [heq, Int.natCast_emod]
    rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
  have hYpos_lt : Ypos < 2 ^ 58 := by omega
  have hrem_bounds : (flowDelta : Int) * (m : Int) ≤ (q0 : Int) * (Ypos : Int) ∧
      (q0 : Int) * (Ypos : Int) < (flowDelta : Int) * ((m : Int) + 1) := by
    rw [hYpos_eq, hprod, Int.mul_add, Int.mul_one]
    simp only [hq0_val, hdelta_val, hth_val] at hc0_q0_le htheta_loI htheta_hiI hr0 ⊢
    omega
  have hdiv : (q0 * Ypos) / flowDelta = m := by
    have hlo : m * flowDelta ≤ q0 * Ypos := by
      have : ((m * flowDelta : Nat) : Int) ≤ ((q0 * Ypos : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm]; exact hrem_bounds.1
      exact_mod_cast this
    have hhi : q0 * Ypos < (m + 1) * flowDelta := by
      have : ((q0 * Ypos : Nat) : Int) < (((m + 1) * flowDelta : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add]
        change (q0 : Int) * (Ypos : Int) < ((m : Int) + 1) * (flowDelta : Int)
        rw [Int.mul_comm ((m : Int) + 1)]
        exact hrem_bounds.2
      exact_mod_cast this
    have hdpos : 0 < flowDelta := by rw [hdelta_val]; omega
    have h1 : m ≤ (q0 * Ypos) / flowDelta := (Nat.le_div_iff_mul_le hdpos).mpr hlo
    have h2 : (q0 * Ypos) / flowDelta < m + 1 := (Nat.div_lt_iff_lt_mul hdpos).mpr hhi
    omega
  -- Now prove the Riesel-61 shift-subtract circuit equals `(q0 * Ypos) / 2^82`
  have hriesel : (((Ypos <<< 7) + (Ypos >>> 54)) - Ypos) >>> 28 = (q0 * Ypos) / flowDelta := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hq0_split : q0 = 2 ^ 54 * 127 + 1 := by unfold q0; omega
    have hdecomp : 2 ^ 54 * (Ypos / 2 ^ 54) + Ypos % 2 ^ 54 = Ypos := Nat.div_add_mod Ypos (2 ^ 54)
    have hmod_lt : Ypos % 2 ^ 54 < 2 ^ 54 := Nat.mod_lt Ypos (by omega)
    have h127 : Ypos * 2 ^ 7 - Ypos = 127 * Ypos := by omega
    have hmul : q0 * Ypos = 2 ^ 54 * (Ypos * 2 ^ 7 + Ypos / 2 ^ 54 - Ypos) + Ypos % 2 ^ 54 := by
      have hge : Ypos ≤ Ypos * 2 ^ 7 := by omega
      have hrew : Ypos * 2 ^ 7 + Ypos / 2 ^ 54 - Ypos = 127 * Ypos + Ypos / 2 ^ 54 := by omega
      rw [hrew, hq0_split, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc,
          Nat.add_assoc, hdecomp]
    have hflow : flowDelta = 2 ^ 54 * 2 ^ 28 := by unfold flowDelta; omega
    rw [hmul, hflow, ← Nat.div_div_eq_div_mul]
    have hdiv54 : (2 ^ 54 * (Ypos * 2 ^ 7 + Ypos / 2 ^ 54 - Ypos) + Ypos % 2 ^ 54) / 2 ^ 54 =
        Ypos * 2 ^ 7 + Ypos / 2 ^ 54 - Ypos := by
      rw [Nat.mul_add_div (by omega : 0 < 2 ^ 54), Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    rw [hdiv54]
  exact ⟨hYpos_lt, hdiv, hriesel.trans hdiv⟩

/-! ## 2. Parallel Sign-Only Price Discovery & Clamped Clearing Outcome -/

private theorem gap_eq_def (s : FlowStepSchedule) (i : Nat) :
    gap s i = (demandPast s ⟨min i 127, by omega⟩ : Int) -
      sellSupplyByTick s ⟨min i 127, by omega⟩ := rfl

private theorem full_eq_def (s : FlowStepSchedule) :
    let t : Fin 128 := ⟨min (first s) 127, by omega⟩
    full s = ⟨first s, buyDemandByTick s t, sellSupplyByTick s t,
      demandPast s t, supplyPast s t⟩ := rfl

private theorem full_congr {s1 s2 : FlowStepSchedule} (hf : first s1 = first s2)
    (hD : buyDemandByTick s1 ⟨min (first s2) 127, by omega⟩ =
      buyDemandByTick s2 ⟨min (first s2) 127, by omega⟩)
    (hS : sellSupplyByTick s1 ⟨min (first s2) 127, by omega⟩ =
      sellSupplyByTick s2 ⟨min (first s2) 127, by omega⟩)
    (hDp : demandPast s1 ⟨min (first s2) 127, by omega⟩ =
      demandPast s2 ⟨min (first s2) 127, by omega⟩)
    (hSp : supplyPast s1 ⟨min (first s2) 127, by omega⟩ =
      supplyPast s2 ⟨min (first s2) 127, by omega⟩) :
    full s1 = full s2 := by
  rw [full_eq_def, full_eq_def]
  have ht : (⟨min (first s1) 127, by omega⟩ : Fin 128) = ⟨min (first s2) 127, by omega⟩ :=
    Fin.ext (by simp [hf])
  rw [ht, hD, hS, hDp, hSp, hf]

private theorem full_eq_at {s : FlowStepSchedule} {t0 b0 s0 dp0 sp0 : Nat}
    (hf : first s = t0)
    (hD : buyDemandByTick s ⟨min t0 127, by omega⟩ = b0)
    (hS : sellSupplyByTick s ⟨min t0 127, by omega⟩ = s0)
    (hDp : demandPast s ⟨min t0 127, by omega⟩ = dp0)
    (hSp : supplyPast s ⟨min t0 127, by omega⟩ = sp0) :
    full s = ⟨t0, b0, s0, dp0, sp0⟩ := by
  rw [full_eq_def]
  have ht : (⟨min (first s) 127, by omega⟩ : Fin 128) = ⟨min t0 127, by omega⟩ :=
    Fin.ext (by simp [hf])
  rw [ht, hD, hS, hDp, hSp, hf]

/-- All 127 gap sign bits `[G(m) > 0]` for `m = 0..126` (kept secret-shared in MPC). -/
def allGapSigns (s : FlowStepSchedule) : List Bool :=
  (List.range 127).map fun m => decide (0 < gap s m)

/-- Number of `true` entries in a list of bits. -/
def popcount (bs : List Bool) : Nat := (bs.filter id).length

/-- Every one of the 127 gap sign bits is a deterministic function of `p* = first s` alone. -/
theorem allGapSigns_from_tick (os : List FlowStepSchedule) :
    let s := sumSchedules os
    allGapSigns s = (List.range 127).map fun m => decide (m < first s) := by
  intro s
  have hspec := first_spec os
  unfold allGapSigns
  refine List.map_congr_left fun m hm => ?_
  have hmlt : m < 127 := List.mem_range.mp hm
  by_cases h : m < first s
  · rw [decide_eq_true (hspec.2.2 m h), decide_eq_true h]
  · have hge : first s ≤ m := by omega
    have hdec := (prefix_sum_excess_demand_exact_and_monotone os).2.2
    have hle : gap s m ≤ gap s (first s) := by
      have hf : first s ≤ 127 := hspec.1
      rw [gap_eq_def, gap_eq_def]
      unfold demandPast
      have hm_min : min m 127 = m := Nat.min_eq_left (by omega)
      have hf_min : min (first s) 127 = first s := Nat.min_eq_left hf
      have hsf := (hdec ⟨min (first s) 127, by omega⟩ ⟨min m 127, by omega⟩ (by simp [hm_min, hf_min, hge])).2.1
      have hbf := (hdec ⟨min (first s) 127 + 1, by omega⟩ ⟨min m 127 + 1, by omega⟩ (by simp [hm_min, hf_min]; omega)).1
      rw [dite_eq_left (by simp [hm_min]; omega), dite_eq_left (by simp [hf_min]; omega)]
      dsimp only [s] at *
      omega
    have hle0 : gap s (first s) ≤ 0 := hspec.2.1
    have hng : ¬ 0 < gap s m := by omega
    rw [decide_eq_false hng, decide_eq_false h]

private theorem popcount_lt_range (n k : Nat) (hk : k ≤ n) :
    popcount ((List.range n).map fun m => decide (m < k)) = k := by
  induction n generalizing k with
  | zero => simp [popcount]; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    unfold popcount
    rw [List.filter_append, List.length_append]
    by_cases h : n < k
    · have hk' : k = n + 1 := by omega
      subst hk'
      have hprev : ((List.range n).map fun m => decide (m < n + 1)) =
          ((List.range n).map fun m => decide (m < n)) :=
        List.map_congr_left fun m hm => by
          have := List.mem_range.mp hm
          simp [decide_eq_true (by omega : m < n + 1), decide_eq_true this]
      rw [hprev]
      have hih := ih n (Nat.le_refl n)
      unfold popcount at hih
      simp [hih]
    · have hle : k ≤ n := by omega
      have hih := ih k hle
      unfold popcount at hih
      simp [hih, h]

/-- **Parallel popcount recovers the exact first clearing tick `p*`**: summing the 127 hidden
sign bits inside MPC yields `p* = first s` directly without opening any intermediate probe bit. -/
theorem popcount_signs_eq_first (os : List FlowStepSchedule) :
    popcount (allGapSigns (sumSchedules os)) = first (sumSchedules os) := by
  rw [allGapSigns_from_tick os]
  exact popcount_lt_range 127 (first (sumSchedules os)) (first_spec os).1

/-- One clamped clearing candidate emitted at `p*`: the public clearing rule plus exact
matched buy and sell grains. No raw off-tick or unmatched resting depth is included. -/
structure ClampedCandidate where
  clear : Clear
  boughtGrains : Nat
  soldGrains : Nat

/-- The entire public clearing output of the zero-depth-leak protocol.
On L1 / fee-free venues (`reserve = false`), `feeLots = none` and zero off-tick numbers appear. -/
structure ClampedOutcome where
  tick : Nat
  matchedLots : Nat
  candidates : List ClampedCandidate
  feeLots : Option Nat

/-- Compute the clamped outcome from an `At` snapshot at the single winning tick `p*`
(evaluated strictly inside GF(2) MPC over the 4 secret-shared terminal sums). -/
def clampedFromAt (a : At) (price : Nat → Word) (size : Word) (reserve : Bool)
    (feeLots : Option Nat) : ClampedOutcome :=
  let matched := min a.buy a.sell
  let cs := a.clearings price size reserve
  let cands := cs.map fun c =>
    ⟨c, grains * a.pastBuy + c.kBuy.toNat * (a.buy - a.pastBuy),
        grains * a.pastSell + c.kSell.toNat * (a.sell - a.pastSell)⟩
  ⟨a.t, matched, cands, feeLots⟩

/-- Ideal zero-leak clamped clearing of a batch schedule `s`. -/
def clampedClearing (price : Nat → Word) (size : Word) (reserve : Bool)
    (s : FlowStepSchedule) : ClampedOutcome :=
  clampedFromAt (full s) price size reserve (if reserve then some (buyDemandByTick s 0) else none)

/-- Canonical 7-step binary search bits derived solely from the winning tick `t`
(`FlowClearingSearch.bits_from_tick`). -/
def tickSearchBits (t : Nat) : List (Nat × Bool) :=
  let model : Nat → Int := fun m => if m < t then 1 else 0
  (probes model 7 0 127).map fun m => (m, decide (0 < model m))

/-- **Exact equivalence with full 256-tick opening and `FlowSelfSettle` payouts**:
`clampedClearing` matches full 256-tick `FlowCurve` opening on `p*`, candidate clearings,
aggregate bought/sold grains, and every owner's exact `(money, goods)` `FlowSelfSettle` notes. -/
theorem zero_leak_matches_full_clearing (os : List FlowStepSchedule) (price : Nat → Word)
    (size : Word) (reserve : Bool) (o : Order) :
    let s := sumSchedules os
    let out := clampedClearing price size reserve s
    let t : Fin 128 := ⟨min (first s) 127, by omega⟩
    out.tick = first s ∧
    out.matchedLots = min (buyDemandByTick s t) (sellSupplyByTick s t) ∧
    (out.candidates.map fun cc => (cc.clear, o.fill cc.clear, o.mint cc.clear, cc.boughtGrains, cc.soldGrains)) =
      (((full s).clearings price size reserve).map fun c =>
        (c, o.fill c, o.mint c, boughtOf s t c.kBuy.toNat, soldOf s t c.kSell.toNat)) ∧
    ((probes (gap s) 7 0 127).map fun m => (m, decide (0 < gap s m))) = tickSearchBits out.tick := by
  intro s out t
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [out, clampedClearing, clampedFromAt, List.map_map, Function.comp_def, full, boughtOf, soldOf]
    rfl
  · exact bits_from_tick os

/-- **Deferred owner self-settlement conservation under zero-leak clearing**:
every clamped candidate `cc ∈ (clampedClearing ...).candidates` satisfies exact batch
conservation (`exact_fill_or_full_refund_conservation`) using only `cc.boughtGrains` and
`cc.soldGrains`, so every owner settles exact `(money, goods)` `DRGPOOL5` notes from `cc.clear`
without any producer or committee member ever seeing individual orders or off-tick depth. -/
theorem zero_leak_self_settle_conserves {l : List Order} {price : Nat → Word} {size : Word}
    {reserve : Bool} (ht : ∀ o ∈ l, o.tick.toNat < 128)
    {cc : ClampedCandidate}
    (hmem : cc ∈ (clampedClearing price size reserve (sumSchedules (l.map Order.schedule))).candidates)
    (funded : ∀ o ∈ l, o.spent cc.clear ≤ o.amount.toNat) :
    let agg := sumSchedules (l.map Order.schedule)
    let t : Fin 128 := ⟨min (first agg) 127, by omega⟩
    cc.clear.tick.toNat = t.val ∧
    cc.boughtGrains = boughtOf agg t cc.clear.kBuy.toNat ∧
    cc.soldGrains = soldOf agg t cc.clear.kSell.toNat ∧
    (l.map fun o => (o.mint cc.clear).1).sum + cc.boughtGrains * cc.clear.price.toNat =
      (l.map moneyIn).sum + cc.soldGrains * cc.clear.price.toNat ∧
    (l.map fun o => (o.mint cc.clear).2).sum + cc.soldGrains * cc.clear.size.toNat =
      (l.map goodsIn).sum + cc.boughtGrains * cc.clear.size.toNat := by
  intro agg t
  simp only [clampedClearing, clampedFromAt, List.mem_map] at hmem
  obtain ⟨c, hc, rfl⟩ := hmem
  have hfirst : first agg ≤ 127 := (first_spec (l.map Order.schedule)).1
  have htick : c.tick.toNat = t.val := by
    have hcand_tick : ∀ (a : At), a.t < 128 → ∀ cs ∈ a.candidates price size, cs.tick.toNat = a.t := by
      intro a hat cs hcs
      unfold At.candidates at hcs
      by_cases hbl : a.sell ≤ a.buy
      · simp only [hbl, decide_true, ↓reduceIte] at hcs
        split at hcs
        · cases hcs
        · simp only [List.mem_map, List.mem_filter] at hcs
          obtain ⟨r, _, rfl⟩ := hcs
          simp only [BitVec.toNat_ofNat]
          omega
      · simp only [hbl, decide_false, Bool.false_eq_true, ↓reduceIte] at hcs
        split at hcs
        · cases hcs
        · simp only [List.mem_map, List.mem_filter] at hcs
          obtain ⟨r, _, rfl⟩ := hcs
          simp only [BitVec.toNat_ofNat]
          omega
    have hclear_tick : ∀ cs ∈ (full agg).clearings price size reserve, cs.tick.toNat = (full agg).t := by
      intro cs hcs
      unfold At.clearings at hcs
      dsimp only at hcs
      split at hcs
      · simp only [List.mem_singleton] at hcs
        subst hcs
        simp only [BitVec.toNat_ofNat, full]
        omega
      · exact hcand_tick (full agg) (by simp only [full]; omega) cs hcs
    rw [hclear_tick c hc]
    simp only [full, t]
    omega
  have hb : grains * (full agg).pastBuy + c.kBuy.toNat * ((full agg).buy - (full agg).pastBuy) =
      boughtOf agg t c.kBuy.toNat := rfl
  have hs : grains * (full agg).pastSell + c.kSell.toNat * ((full agg).sell - (full agg).pastSell) =
      soldOf agg t c.kSell.toNat := rfl
  obtain ⟨hm, hg, _⟩ := exact_fill_or_full_refund_conservation htick ht funded
  exact ⟨htick, hb, hs, hb ▸ hs ▸ hm, hb ▸ hs ▸ hg⟩

/-! ## 3. Information-Theoretic Zero-Leak Simulation Bijection & Distinguisher Theorem -/

/-- Shape of the MPC opening transcript: number of masked `𝔽_{q1}` gap probes (`127`),
daBit lifts (`127`), masked `𝔽_{q1}` terminal sums (`4` or `5`), and GF(2) Beaver AND gates. -/
structure MpcShape where
  nGaps : Nat
  nDa : Nat
  nTerms : Nat
  nAnd : Nat
  deriving DecidableEq

/-- All secret wire values masked during an execution of the zero-leak MPC protocol. -/
structure MpcSecrets where
  gapVals : List Nat
  daVals : List Bool
  termVals : List Nat
  andVals : List (Bool × Bool)
  deriving DecidableEq

/-- Uniform committee masking randomness tape (preprocessed `𝔽_{q1}` masks, daBit masks,
and GF(2) Beaver triple masks `(a, b)`). -/
structure MpcTape where
  gapMasks : List Nat
  daMasks : List Bool
  termMasks : List Nat
  beaverMasks : List (Bool × Bool)
  deriving DecidableEq

/-- Full public wire transcript visible to any observer or coalition of `< t` seats. -/
structure MpcTranscript where
  maskedGaps : List Nat
  maskedDaBits : List Bool
  maskedTerms : List Nat
  beaverOpenings : List (Bool × Bool)
  searchBits : List (Nat × Bool)
  outcome : ClampedOutcome

/-- Validity of secrets and tapes over modulus `M` (instantiated at `M = q1`). -/
structure MpcSecrets.Valid (M : Nat) (sh : MpcShape) (sec : MpcSecrets) : Prop where
  lenGaps : sec.gapVals.length = sh.nGaps
  lenDa : sec.daVals.length = sh.nDa
  lenTerms : sec.termVals.length = sh.nTerms
  lenAnd : sec.andVals.length = sh.nAnd
  ltGaps : ∀ x ∈ sec.gapVals, x < M
  ltTerms : ∀ x ∈ sec.termVals, x < M

structure MpcTape.Valid (M : Nat) (sh : MpcShape) (t : MpcTape) : Prop where
  lenGaps : t.gapMasks.length = sh.nGaps
  lenDa : t.daMasks.length = sh.nDa
  lenTerms : t.termMasks.length = sh.nTerms
  lenAnd : t.beaverMasks.length = sh.nAnd
  ltGaps : ∀ x ∈ t.gapMasks, x < M
  ltTerms : ∀ x ∈ t.termMasks, x < M

/-- Modular addition / subtraction on `Fin M` lists. -/
private def addModList (M : Nat) (a b : List Nat) : List Nat :=
  List.zipWith (fun x y => (x + y) % M) a b

private def subModList (M : Nat) (a b : List Nat) : List Nat :=
  List.zipWith (fun x y => (y + M - x % M) % M) a b

private def xorList (a b : List Bool) : List Bool :=
  List.zipWith xor a b

private def xorPairList (a b : List (Bool × Bool)) : List (Bool × Bool) :=
  List.zipWith (fun x y => (xor x.1 y.1, xor x.2 y.2)) a b

private theorem addMod_subMod (M x y : Nat) (hx : x < M) (hy : y < M) :
    ((x + y) % M + M - x % M) % M = y := by
  rw [Nat.mod_eq_of_lt hx]
  by_cases h : x + y < M
  · rw [Nat.mod_eq_of_lt h, show x + y + M - x = y + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · have hinner : (x + y) % M = x + y - M := by
      have hsplit : x + y = (x + y - M) + M := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hinner, show x + y - M + M - x = y by omega, Nat.mod_eq_of_lt hy]

private theorem subMod_addMod (M x y : Nat) (hx : x < M) (hy : y < M) :
    (x + (y + M - x % M) % M) % M = y := by
  rw [Nat.mod_eq_of_lt hx]
  by_cases h : x ≤ y
  · have hinner : (y + M - x) % M = y - x := by
      rw [show y + M - x = (y - x) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hinner, show x + (y - x) = y by omega, Nat.mod_eq_of_lt hy]
  · have hinner : (y + M - x) % M = y + M - x := Nat.mod_eq_of_lt (by omega)
    rw [hinner, show x + (y + M - x) = y + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private theorem addModList_length (M : Nat) : ∀ a b : List Nat,
    a.length = b.length → (addModList M a b).length = a.length
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by simp [addModList] at h ⊢; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem subModList_length (M : Nat) : ∀ a b : List Nat,
    a.length = b.length → (subModList M a b).length = a.length
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by simp [subModList] at h ⊢; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem addModList_lt {M : Nat} (hM : 0 < M) : ∀ a b : List Nat,
    ∀ z ∈ addModList M a b, z < M
  | [], _, _, h => by simp [addModList] at h
  | _, [], _, h => by simp [addModList] at h
  | x :: a, y :: b, z, h => by
    simp only [addModList, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ hM
    · exact addModList_lt hM a b z h

private theorem subModList_lt {M : Nat} (hM : 0 < M) : ∀ a b : List Nat,
    ∀ z ∈ subModList M a b, z < M
  | [], _, _, h => by simp [subModList] at h
  | _, [], _, h => by simp [subModList] at h
  | x :: a, y :: b, z, h => by
    simp only [subModList, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ hM
    · exact subModList_lt hM a b z h

private theorem subMod_addModList (M : Nat) : ∀ a b : List Nat, a.length = b.length →
    (∀ x ∈ a, x < M) → (∀ y ∈ b, y < M) → subModList M a (addModList M a b) = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, hl, ha, hb => by
    simp only [addModList, subModList, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨addMod_subMod M x y (ha x List.mem_cons_self) (hb y List.mem_cons_self),
      subMod_addModList M a b (Nat.succ.inj hl)
        (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => hb z (List.mem_cons_of_mem _ hz))⟩
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

private theorem addMod_subModList (M : Nat) : ∀ a b : List Nat, a.length = b.length →
    (∀ x ∈ a, x < M) → (∀ y ∈ b, y < M) → addModList M a (subModList M a b) = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, hl, ha, hb => by
    simp only [addModList, subModList, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨subMod_addMod M x y (ha x List.mem_cons_self) (hb y List.mem_cons_self),
      addMod_subModList M a b (Nat.succ.inj hl)
        (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => hb z (List.mem_cons_of_mem _ hz))⟩
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

private theorem xorList_length : ∀ a b : List Bool,
    a.length = b.length → (xorList a b).length = a.length
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by simp [xorList] at h ⊢; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem xorList_invol : ∀ a b : List Bool,
    a.length = b.length → xorList a (xorList a b) = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [xorList, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨by cases x <;> cases y <;> rfl, xorList_invol a b (Nat.succ.inj h)⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem xorPairList_length : ∀ a b : List (Bool × Bool),
    a.length = b.length → (xorPairList a b).length = a.length
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by simp [xorPairList] at h ⊢; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem xorPairList_invol : ∀ a b : List (Bool × Bool),
    a.length = b.length → xorPairList a (xorPairList a b) = b
  | [], [], _ => rfl
  | ⟨x1, x2⟩ :: a, ⟨y1, y2⟩ :: b, h => by
    simp only [xorPairList, List.zipWith_cons_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨by cases x1 <;> cases y1 <;> rfl, by cases x2 <;> cases y2 <;> rfl⟩,
      xorPairList_invol a b (Nat.succ.inj h)⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Real MPC wire transcript produced from secret wire values `sec`, public `outcome`, and `tape`. -/
def realTranscript (M : Nat) (sec : MpcSecrets) (outcome : ClampedOutcome) (tape : MpcTape) :
    MpcTranscript where
  maskedGaps := addModList M sec.gapVals tape.gapMasks
  maskedDaBits := xorList sec.daVals tape.daMasks
  maskedTerms := addModList M sec.termVals tape.termMasks
  beaverOpenings := xorPairList sec.andVals tape.beaverMasks
  searchBits := tickSearchBits outcome.tick
  outcome := outcome

/-- Ideal simulator transcript: depends **ONLY** on `outcome` and uniform randomness `tape` —
completely blind to every off-tick demand number, every individual order, and every resting wall! -/
def simTranscript (outcome : ClampedOutcome) (tape : MpcTape) : MpcTranscript where
  maskedGaps := tape.gapMasks
  maskedDaBits := tape.daMasks
  maskedTerms := tape.termMasks
  beaverOpenings := tape.beaverMasks
  searchBits := tickSearchBits outcome.tick
  outcome := outcome

/-- Constructive randomness bijection mapping a real tape to the simulator tape producing the
identical transcript. -/
def retargetToSim (M : Nat) (sec : MpcSecrets) (tape : MpcTape) : MpcTape where
  gapMasks := addModList M sec.gapVals tape.gapMasks
  daMasks := xorList sec.daVals tape.daMasks
  termMasks := addModList M sec.termVals tape.termMasks
  beaverMasks := xorPairList sec.andVals tape.beaverMasks

/-- Exact inverse bijection mapping a simulator tape back to a real tape. -/
def retargetFromSim (M : Nat) (sec : MpcSecrets) (tape : MpcTape) : MpcTape where
  gapMasks := subModList M sec.gapVals tape.gapMasks
  daMasks := xorList sec.daVals tape.daMasks
  termMasks := subModList M sec.termVals tape.termMasks
  beaverMasks := xorPairList sec.andVals tape.beaverMasks

/-- Explicit bijection mapping a tape for book 1 to the unique tape for book 2 producing the
bit-for-bit identical MPC transcript. -/
def swapTape (M : Nat) (sec1 sec2 : MpcSecrets) (tape : MpcTape) : MpcTape :=
  retargetFromSim M sec2 (retargetToSim M sec1 tape)

theorem retargetToSim_valid {M : Nat} (hM : 0 < M) {sh : MpcShape} {sec : MpcSecrets}
    {tape : MpcTape} (hs : sec.Valid M sh) (ht : tape.Valid M sh) :
    (retargetToSim M sec tape).Valid M sh where
  lenGaps := by rw [retargetToSim, addModList_length M _ _ (hs.lenGaps.trans ht.lenGaps.symm), hs.lenGaps]
  lenDa := by rw [retargetToSim, xorList_length _ _ (hs.lenDa.trans ht.lenDa.symm), hs.lenDa]
  lenTerms := by rw [retargetToSim, addModList_length M _ _ (hs.lenTerms.trans ht.lenTerms.symm), hs.lenTerms]
  lenAnd := by rw [retargetToSim, xorPairList_length _ _ (hs.lenAnd.trans ht.lenAnd.symm), hs.lenAnd]
  ltGaps := addModList_lt hM _ _
  ltTerms := addModList_lt hM _ _

theorem retargetFromSim_valid {M : Nat} (hM : 0 < M) {sh : MpcShape} {sec : MpcSecrets}
    {tape : MpcTape} (hs : sec.Valid M sh) (ht : tape.Valid M sh) :
    (retargetFromSim M sec tape).Valid M sh where
  lenGaps := by rw [retargetFromSim, subModList_length M _ _ (hs.lenGaps.trans ht.lenGaps.symm), hs.lenGaps]
  lenDa := by rw [retargetFromSim, xorList_length _ _ (hs.lenDa.trans ht.lenDa.symm), hs.lenDa]
  lenTerms := by rw [retargetFromSim, subModList_length M _ _ (hs.lenTerms.trans ht.lenTerms.symm), hs.lenTerms]
  lenAnd := by rw [retargetFromSim, xorPairList_length _ _ (hs.lenAnd.trans ht.lenAnd.symm), hs.lenAnd]
  ltGaps := subModList_lt hM _ _
  ltTerms := subModList_lt hM _ _

/-- **Constructive two-sided real-vs-ideal simulation bijection** (zero `Classical.choice`). -/
theorem zero_leak_bijection_real_sim {M : Nat} (hM : 0 < M) {sh : MpcShape} {sec : MpcSecrets}
    (outcome : ClampedOutcome) (hs : sec.Valid M sh) {tape : MpcTape} (ht : tape.Valid M sh) :
    (retargetToSim M sec tape).Valid M sh ∧
    (retargetFromSim M sec tape).Valid M sh ∧
    retargetFromSim M sec (retargetToSim M sec tape) = tape ∧
    retargetToSim M sec (retargetFromSim M sec tape) = tape ∧
    realTranscript M sec outcome tape = simTranscript outcome (retargetToSim M sec tape) := by
  refine ⟨retargetToSim_valid hM hs ht, retargetFromSim_valid hM hs ht, ?_, ?_, rfl⟩
  · cases tape with | mk gm dm tm bm =>
    simp only [retargetFromSim, retargetToSim, MpcTape.mk.injEq]
    exact ⟨subMod_addModList M _ _ (hs.lenGaps.trans ht.lenGaps.symm) hs.ltGaps ht.ltGaps,
      xorList_invol _ _ (hs.lenDa.trans ht.lenDa.symm),
      subMod_addModList M _ _ (hs.lenTerms.trans ht.lenTerms.symm) hs.ltTerms ht.ltTerms,
      xorPairList_invol _ _ (hs.lenAnd.trans ht.lenAnd.symm)⟩
  · cases tape with | mk gm dm tm bm =>
    simp only [retargetFromSim, retargetToSim, MpcTape.mk.injEq]
    exact ⟨addMod_subModList M _ _ (hs.lenGaps.trans ht.lenGaps.symm) hs.ltGaps ht.ltGaps,
      xorList_invol _ _ (hs.lenDa.trans ht.lenDa.symm),
      addMod_subModList M _ _ (hs.lenTerms.trans ht.lenTerms.symm) hs.ltTerms ht.ltTerms,
      xorPairList_invol _ _ (hs.lenAnd.trans ht.lenAnd.symm)⟩

/-- **Constructive two-book transcript bijection**: any two books producing the same
`ClampedOutcome` (regardless of arbitrary off-tick resting whale walls!) admit an explicit
two-sided bijection on randomness tapes yielding bit-for-bit identical MPC transcripts. -/
theorem zero_leak_bijection_two_books {M : Nat} (hM : 0 < M) {sh : MpcShape}
    {sec1 sec2 : MpcSecrets} (outcome : ClampedOutcome)
    (hs1 : sec1.Valid M sh) (hs2 : sec2.Valid M sh)
    {tape : MpcTape} (ht : tape.Valid M sh) :
    (swapTape M sec1 sec2 tape).Valid M sh ∧
    swapTape M sec2 sec1 (swapTape M sec1 sec2 tape) = tape ∧
    realTranscript M sec2 outcome (swapTape M sec1 sec2 tape) =
      realTranscript M sec1 outcome tape := by
  have h1 := zero_leak_bijection_real_sim hM outcome hs1 ht
  have h2 := zero_leak_bijection_real_sim hM outcome hs2 h1.1
  refine ⟨h2.2.1, ?_, ?_⟩
  · unfold swapTape
    rw [h2.2.2.2.1, h1.2.2.1]
  · unfold swapTape
    rw [realTranscript, simTranscript] at h1 h2
    have hEq2 : realTranscript M sec2 outcome (retargetFromSim M sec2 (retargetToSim M sec1 tape)) =
        simTranscript outcome (retargetToSim M sec2 (retargetFromSim M sec2 (retargetToSim M sec1 tape))) :=
      rfl
    rw [hEq2, h2.2.2.2.1]
    exact h1.2.2.2.2.symm

private theorem filter_length_le_of_inj {α : Type} [DecidableEq α] (f : α → α) {a b : List α}
    (ha : a.Nodup) (hinj : ∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y)
    (hmem : ∀ x ∈ a, f x ∈ b) : a.length ≤ b.length := by
  have hnodup : (a.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp ha).imp_of_mem fun hx hy hne heq => hne (hinj _ hx _ hy heq)
  have hsub : ∀ z ∈ a.map f, z ∈ b := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hmem x hx
  have go : ∀ l r : List α, l.Nodup → (∀ z ∈ l, z ∈ r) → l.length ≤ r.length := by
    intro l
    induction l with
    | nil => intros; exact Nat.zero_le _
    | cons x xs ih =>
      intro r hnd hsub'
      have hx := hsub' x List.mem_cons_self
      have hnd' := List.nodup_cons.mp hnd
      have hlen := ih (r.erase x) hnd'.2 fun y hy => by
        have hne : y ≠ x := fun he => hnd'.1 (he ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub' y (List.mem_cons_of_mem _ hy))
      rw [List.length_erase_of_mem hx] at hlen
      have hpos := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega
  rw [← List.length_map (f := f)]
  exact go (a.map f) b hnodup hsub

/-- **Exact Zero Distinguisher Advantage (Identically Distributed Transcripts)**:
Over any finite uniform tape universe `T` (`Nodup` and enumerating `MpcTape.Valid M sh`),
**EVERY** distinguisher `D : MpcTranscript → Bool` accepts the exact same number of tapes
on the real transcript as on the simulator, and the exact same number on any two books
sharing `ClampedOutcome`. -/
theorem zero_leak_distinguisher_zero_advantage {M : Nat} (hM : 0 < M) {sh : MpcShape}
    (T : List MpcTape) (hnd : T.Nodup) (hdom : ∀ t, t ∈ T ↔ t.Valid M sh)
    {sec1 sec2 : MpcSecrets} (outcome : ClampedOutcome)
    (hs1 : sec1.Valid M sh) (hs2 : sec2.Valid M sh)
    (D : MpcTranscript → Bool) :
    (T.filter fun t => D (realTranscript M sec1 outcome t)).length =
      (T.filter fun t => D (simTranscript outcome t)).length ∧
    (T.filter fun t => D (realTranscript M sec1 outcome t)).length =
      (T.filter fun t => D (realTranscript M sec2 outcome t)).length := by
  have real_eq_sim : ∀ (sec : MpcSecrets) (hs : sec.Valid M sh),
      (T.filter fun t => D (realTranscript M sec outcome t)).length =
      (T.filter fun t => D (simTranscript outcome t)).length := by
    intro sec hs
    have hle1 : (T.filter fun t => D (realTranscript M sec outcome t)).length ≤
        (T.filter fun t => D (simTranscript outcome t)).length := by
      refine filter_length_le_of_inj (retargetToSim M sec) (hnd.filter _) ?_ ?_
      · intro x hx y hy heq
        have hxv := (hdom x).mp (List.mem_filter.mp hx).1
        have hyv := (hdom y).mp (List.mem_filter.mp hy).1
        have bx := (zero_leak_bijection_real_sim hM outcome hs hxv).2.2.1
        have by_ := (zero_leak_bijection_real_sim hM outcome hs hyv).2.2.1
        rw [← bx, ← by_, heq]
      · intro x hx
        obtain ⟨hxT, hxD⟩ := List.mem_filter.mp hx
        have hxv := (hdom x).mp hxT
        have b := zero_leak_bijection_real_sim hM outcome hs hxv
        exact List.mem_filter.mpr ⟨(hdom _).mpr b.1, b.2.2.2.2 ▸ hxD⟩
    have hle2 : (T.filter fun t => D (simTranscript outcome t)).length ≤
        (T.filter fun t => D (realTranscript M sec outcome t)).length := by
      refine filter_length_le_of_inj (retargetFromSim M sec) (hnd.filter _) ?_ ?_
      · intro x hx y hy heq
        have hxv := (hdom x).mp (List.mem_filter.mp hx).1
        have hyv := (hdom y).mp (List.mem_filter.mp hy).1
        have bx := (zero_leak_bijection_real_sim hM outcome hs hxv).2.2.2.1
        have by_ := (zero_leak_bijection_real_sim hM outcome hs hyv).2.2.2.1
        rw [← bx, ← by_, heq]
      · intro x hx
        obtain ⟨hxT, hxD⟩ := List.mem_filter.mp hx
        have hxv := (hdom x).mp hxT
        have b := zero_leak_bijection_real_sim hM outcome hs hxv
        have b2 := zero_leak_bijection_real_sim hM outcome hs b.2.1
        refine List.mem_filter.mpr ⟨(hdom _).mpr b.2.1, ?_⟩
        rw [b2.2.2.2.2, b.2.2.2.1]
        exact hxD
    omega
  have e1 := real_eq_sim sec1 hs1
  have e2 := real_eq_sim sec2 hs2
  exact ⟨e1, e1.trans e2.symm⟩

/-! ## 4. Off-Tick Whale Wall Invariance Theorems -/

/-- Single resting buy whale order of `qty` lots at tick `lim`. -/
def buyWhale (lim : Fin 128) (qty : Nat) : FlowStepSchedule where
  buySteps i := if i = lim then qty else 0
  sellSteps _ := 0

/-- Single resting sell whale order of `qty` lots at tick `lim`. -/
def sellWhale (lim : Fin 128) (qty : Nat) : FlowStepSchedule where
  buySteps _ := 0
  sellSteps i := if i = lim then qty else 0

private theorem buyWhale_curves (lim : Fin 128) (qty : Nat) (t : Fin 128) :
    buyDemandByTick (buyWhale lim qty) t = (if t.val ≤ lim.val then qty else 0) ∧
    sellSupplyByTick (buyWhale lim qty) t = 0 := by
  have hb : buyDemandByTick (buyWhale lim qty) t = if t.val ≤ lim.val then qty else 0 := by
    unfold buyDemandByTick buyWhale
    have hfun : (fun i : Fin 128 => if i = lim then qty else 0) =
        (fun i : Fin 128 => if i.val = lim.val then qty else 0) := by
      funext i; by_cases h : i = lim
      · subst h; simp
      · have hne : i.val ≠ lim.val := fun e => h (Fin.ext e)
        simp [h, hne]
    rw [hfun, suffix_one lim.val qty lim.isLt (128 - t.val) (by omega)]
    by_cases h : t.val ≤ lim.val <;> simp [show 128 ≤ lim.val + (128 - t.val) ↔ t.val ≤ lim.val by omega, h]
  have hs : sellSupplyByTick (buyWhale lim qty) t = 0 := by
    unfold sellSupplyByTick buyWhale; exact prefix_none t.val
  exact ⟨hb, hs⟩

private theorem sellWhale_curves (lim : Fin 128) (qty : Nat) (t : Fin 128) :
    buyDemandByTick (sellWhale lim qty) t = 0 ∧
    sellSupplyByTick (sellWhale lim qty) t = (if lim.val ≤ t.val then qty else 0) := by
  have hb : buyDemandByTick (sellWhale lim qty) t = 0 := by
    unfold buyDemandByTick sellWhale; exact suffix_none _
  have hs : sellSupplyByTick (sellWhale lim qty) t = if lim.val ≤ t.val then qty else 0 := by
    unfold sellSupplyByTick sellWhale
    have hfun : (fun i : Fin 128 => if i = lim then qty else 0) =
        (fun i : Fin 128 => if i.val = lim.val then qty else 0) := by
      funext i; by_cases h : i = lim
      · subst h; simp
      · have hne : i.val ≠ lim.val := fun e => h (Fin.ext e)
        simp [h, hne]
    rw [hfun, prefix_one lim.val qty t.val t.isLt]
  exact ⟨hb, hs⟩

private theorem first_eq_of_cut (os : List FlowStepSchedule) (t : Nat)
    (_ht : t ≤ 127) (hle : gap (sumSchedules os) t ≤ 0)
    (hgt : ∀ i, i < t → 0 < gap (sumSchedules os) i) :
    first (sumSchedules os) = t := by
  have hs := first_spec os
  rcases Nat.lt_trichotomy (first (sumSchedules os)) t with hlt | heq | hgt'
  · have := hgt (first (sumSchedules os)) hlt; omega
  · exact heq
  · have := hs.2.2 t hgt'; omega

/-- **Out-of-the-money resting whales are 100% invisible** (in price-only mode `reserve = false`):
adding an arbitrarily massive resting buy whale `(tb, wb)` strictly below `p*` (`tb < p*`) AND
an arbitrarily massive resting sell whale `(ts, ws)` strictly above `p*` (`p* < ts`) leaves
`first`, all four terminal sums at `p*`, and `clampedClearing` **IDENTICAL** — so by
`zero_leak_distinguisher_zero_advantage`, **every distinguisher has exact advantage 0**! -/
theorem out_of_the_money_whales_invisible (os : List FlowStepSchedule)
    (price : Nat → Word) (size : Word)
    (tb ts : Fin 128) (wb ws : Nat)
    (hb_below : tb.val < first (sumSchedules os))
    (hs_above : first (sumSchedules os) < ts.val) :
    let s := sumSchedules os
    let s' := sumSchedules (buyWhale tb wb :: sellWhale ts ws :: os)
    first s' = first s ∧
    full s' = full s ∧
    clampedClearing price size false s' = clampedClearing price size false s := by
  intro s s'
  have hbase := first_spec os
  have hf_le : first (sumSchedules os) ≤ 127 := hbase.1
  have hmin_f : min (first (sumSchedules os)) 127 = first (sumSchedules os) := Nat.min_eq_left hf_le
  have hadd : ∀ t : Fin 128,
      buyDemandByTick s' t = buyDemandByTick (buyWhale tb wb) t + buyDemandByTick s t ∧
      sellSupplyByTick s' t = sellSupplyByTick (sellWhale ts ws) t + sellSupplyByTick s t := by
    intro t
    have h1 := prefix_sum_excess_demand_exact_and_monotone (buyWhale tb wb :: sellWhale ts ws :: os)
    have h2 := prefix_sum_excess_demand_exact_and_monotone os
    have hb1 := h1.1 t
    have hs1 := h1.2.1 t
    have hb2 := h2.1 t
    have hs2 := h2.2.1 t
    unfold sumCurveAt at hb1 hs1 hb2 hs2
    simp only [List.map_cons, List.sum_cons] at hb1 hs1
    rw [← hb2, (sellWhale_curves ts ws t).1] at hb1
    rw [← hs2, (buyWhale_curves tb wb t).2] at hs1
    dsimp only [s, s']
    exact ⟨by omega, by omega⟩
  have hfirst' : first s' = first s := by
    refine first_eq_of_cut _ (first (sumSchedules os)) hf_le ?_ ?_
    · rw [gap_eq_def]; unfold demandPast
      have hsup := (hadd ⟨min (first (sumSchedules os)) 127, by omega⟩).2
      rw [(sellWhale_curves ts ws _).2, ite_eq_right (by simp only [hmin_f]; omega)] at hsup
      have hle := hbase.2.1
      rw [gap_eq_def] at hle; unfold demandPast at hle
      dsimp only [s, s'] at hsup ⊢
      split
      · next hlt =>
        rw [dite_eq_left hlt] at hle
        have hdem := (hadd ⟨min (first (sumSchedules os)) 127 + 1, hlt⟩).1
        rw [(buyWhale_curves tb wb _).1, ite_eq_right (by simp only [hmin_f]; omega)] at hdem
        dsimp only [s, s'] at hdem
        have hfin : (⟨(⟨min (first (sumSchedules os)) 127, by omega⟩ : Fin 128).val + 1, hlt⟩ : Fin 128) =
            ⟨min (first (sumSchedules os)) 127 + 1, hlt⟩ := rfl
        rw [hfin] at hle ⊢
        omega
      · next hnlt =>
        rw [dite_eq_right hnlt] at hle
        omega
    · intro i hi
      rw [gap_eq_def]; unfold demandPast
      have hmin_i : min i 127 = i := Nat.min_eq_left (by omega)
      have hsup := (hadd ⟨min i 127, by omega⟩).2
      rw [(sellWhale_curves ts ws _).2, ite_eq_right (by simp only [hmin_i]; omega)] at hsup
      have hlt : (⟨min i 127, by omega⟩ : Fin 128).val + 1 < 128 := by simp only [hmin_i]; omega
      rw [dite_eq_left hlt]
      have hdem := (hadd ⟨min i 127 + 1, hlt⟩).1
      have hgt := hbase.2.2 i hi
      rw [gap_eq_def] at hgt; unfold demandPast at hgt
      rw [dite_eq_left hlt] at hgt
      dsimp only [s, s'] at hsup hdem ⊢
      have hfin : (⟨(⟨min i 127, by omega⟩ : Fin 128).val + 1, hlt⟩ : Fin 128) =
          ⟨min i 127 + 1, hlt⟩ := rfl
      rw [hfin] at hgt ⊢
      omega
  have hfull' : full s' = full s := by
    have hD : buyDemandByTick s' ⟨min (first s) 127, by omega⟩ =
        buyDemandByTick s ⟨min (first s) 127, by omega⟩ := by
      rw [(hadd _).1, (buyWhale_curves tb wb _).1,
          ite_eq_right (by dsimp only [s]; simp only [hmin_f]; omega), Nat.zero_add]
    have hS : sellSupplyByTick s' ⟨min (first s) 127, by omega⟩ =
        sellSupplyByTick s ⟨min (first s) 127, by omega⟩ := by
      rw [(hadd _).2, (sellWhale_curves ts ws _).2,
          ite_eq_right (by dsimp only [s]; simp only [hmin_f]; omega), Nat.zero_add]
    have hDp : demandPast s' ⟨min (first s) 127, by omega⟩ =
        demandPast s ⟨min (first s) 127, by omega⟩ := by
      unfold demandPast
      split
      · rw [(hadd _).1, (buyWhale_curves tb wb _).1,
            ite_eq_right (by dsimp only [s]; simp only [hmin_f]; omega), Nat.zero_add]
      · rfl
    have hSp : supplyPast s' ⟨min (first s) 127, by omega⟩ =
        supplyPast s ⟨min (first s) 127, by omega⟩ := by
      unfold supplyPast
      split
      · rw [(hadd _).2, (sellWhale_curves ts ws _).2,
            ite_eq_right (by dsimp only [s]; simp only [hmin_f]; omega), Nat.zero_add]
      · rfl
    exact full_congr hfirst' hD hS hDp hSp
  exact ⟨hfirst', hfull', by simp [clampedClearing, hfull']⟩

/-- **In-the-money whale tick redistribution is 100% invisible** (in BOTH `reserve = false` and
`reserve = true` modes!): moving a buy whale of size `q` between ANY two ticks `t1, t2 > p*`
leaves `clampedClearing` identical — eliminating the exact leak demonstrated in
`FlowClearingSearch.distinct_books` (where `observe (pair 125) ≠ observe (pair 31)`). -/
theorem in_the_money_buy_redistribution_invisible (os : List FlowStepSchedule)
    (price : Nat → Word) (size : Word) (reserve : Bool)
    (t1 t2 : Fin 128) (q : Nat)
    (h1 : first (sumSchedules (buyWhale t1 q :: os)) < t1.val)
    (h2 : first (sumSchedules (buyWhale t1 q :: os)) < t2.val) :
    let s1 := sumSchedules (buyWhale t1 q :: os)
    let s2 := sumSchedules (buyWhale t2 q :: os)
    first s2 = first s1 ∧
    full s2 = full s1 ∧
    clampedClearing price size reserve s2 = clampedClearing price size reserve s1 := by
  intro s1 s2
  have hb1 := first_spec (buyWhale t1 q :: os)
  have hf1_le : first s1 ≤ 127 := hb1.1
  have hmin1 : min (first s1) 127 = first s1 := Nat.min_eq_left hf1_le
  have hcur : ∀ (lim : Fin 128) (u : Fin 128),
      buyDemandByTick (sumSchedules (buyWhale lim q :: os)) u =
        (if u.val ≤ lim.val then q else 0) + buyDemandByTick (sumSchedules os) u ∧
      sellSupplyByTick (sumSchedules (buyWhale lim q :: os)) u =
        sellSupplyByTick (sumSchedules os) u := by
    intro lim u
    have ha := prefix_sum_excess_demand_exact_and_monotone (buyWhale lim q :: os)
    have hb := prefix_sum_excess_demand_exact_and_monotone os
    have hda := ha.1 u; have hsa := ha.2.1 u
    have hdb := hb.1 u; have hsb := hb.2.1 u
    unfold sumCurveAt at hda hsa hdb hsb
    simp only [List.map_cons, List.sum_cons] at hda hsa
    rw [← hdb, (buyWhale_curves lim q u).1] at hda
    rw [← hsb, (buyWhale_curves lim q u).2] at hsa
    exact ⟨hda, by omega⟩
  have hfirst2 : first s2 = first s1 := by
    refine first_eq_of_cut _ (first s1) hf1_le ?_ ?_
    · have hle := hb1.2.1
      rw [gap_eq_def] at hle ⊢; unfold demandPast at hle ⊢
      rw [(hcur t2 _).2]
      rw [(hcur t1 _).2] at hle
      by_cases hlt : (⟨min (first s1) 127, by omega⟩ : Fin 128).val + 1 < 128
      · rw [dite_eq_left hlt] at hle ⊢
        rw [(hcur t2 _).1, ite_eq_left (by dsimp only [s1] at hmin1 ⊢; simp only [hmin1]; omega)]
        rw [(hcur t1 _).1, ite_eq_left (by dsimp only [s1] at hmin1 ⊢; simp only [hmin1]; omega)] at hle
        exact hle
      · rw [dite_eq_right hlt] at hle ⊢
        exact hle
    · intro i hi
      have hgt := hb1.2.2 i hi
      rw [gap_eq_def] at hgt ⊢; unfold demandPast at hgt ⊢
      have hmin_i : min i 127 = i := Nat.min_eq_left (by omega)
      have hlt : (⟨min i 127, by omega⟩ : Fin 128).val + 1 < 128 := by simp only [hmin_i]; omega
      rw [dite_eq_left hlt] at hgt ⊢
      rw [(hcur t2 _).1, (hcur t2 _).2, ite_eq_left (by dsimp only [s1] at hi ⊢; simp only [hmin_i]; omega)]
      rw [(hcur t1 _).1, (hcur t1 _).2, ite_eq_left (by dsimp only [s1] at hi ⊢; simp only [hmin_i]; omega)] at hgt
      exact hgt
  have hfull2 : full s2 = full s1 := by
    have hD : buyDemandByTick s2 ⟨min (first s1) 127, by omega⟩ =
        buyDemandByTick s1 ⟨min (first s1) 127, by omega⟩ := by
      rw [(hcur t2 _).1, (hcur t1 _).1,
          ite_eq_left (by dsimp only [s1] at hmin1 ⊢; simp only [hmin1]; omega),
          ite_eq_left (by dsimp only [s1] at hmin1 ⊢; simp only [hmin1]; omega)]
    have hS : sellSupplyByTick s2 ⟨min (first s1) 127, by omega⟩ =
        sellSupplyByTick s1 ⟨min (first s1) 127, by omega⟩ := by
      rw [(hcur t2 _).2, (hcur t1 _).2]
    have hDp : demandPast s2 ⟨min (first s1) 127, by omega⟩ =
        demandPast s1 ⟨min (first s1) 127, by omega⟩ := by
      unfold demandPast
      split
      · rw [(hcur t2 _).1, (hcur t1 _).1,
            ite_eq_left (by dsimp only [s1] at hmin1 ⊢; simp only [hmin1]; omega),
            ite_eq_left (by dsimp only [s1] at hmin1 ⊢; simp only [hmin1]; omega)]
      · rfl
    have hSp : supplyPast s2 ⟨min (first s1) 127, by omega⟩ =
        supplyPast s1 ⟨min (first s1) 127, by omega⟩ := by
      unfold supplyPast
      split
      · rw [(hcur t2 _).2, (hcur t1 _).2]
      · rfl
    exact full_congr hfirst2 hD hS hDp hSp
  have hfee : buyDemandByTick s2 0 = buyDemandByTick s1 0 := by
    rw [(hcur t2 0).1, (hcur t1 0).1]
    simp
  exact ⟨hfirst2, hfull2, by simp [clampedClearing, hfull2, hfee]⟩

private theorem sumSchedules_singleton (s : FlowStepSchedule) : sumSchedules [s] = s := by
  cases s with | mk b sl =>
    simp [sumSchedules]

/-- **Unmatched whale right at `p*` is clamped invisible**: when buy demand is empty, an
arbitrarily huge sell whale at tick `0` (or `1`) produces the exact same clamped outcome
`(tick = 0, matchedLots = 0, candidates = [] or [refund(0,0,0)])` regardless of whale size! -/
theorem unmatched_sell_whale_clamped_invisible (price : Nat → Word) (size : Word)
    (reserve : Bool) (t1 t2 : Fin 128) (w1 w2 : Nat) :
    clampedClearing price size reserve (sellWhale t1 w1) =
    clampedClearing price size reserve (sellWhale t2 w2) := by
  have hzero : ∀ (t : Fin 128) (w : Nat),
      first (sellWhale t w) = 0 ∧
      buyDemandByTick (sellWhale t w) 0 = 0 ∧
      demandPast (sellWhale t w) 0 = 0 ∧
      supplyPast (sellWhale t w) 0 = 0 := by
    intro t w
    have h1 := first_eq_of_cut [sellWhale t w] 0 (by decide)
      (by
        rw [sumSchedules_singleton, gap_eq_def]; unfold demandPast
        rw [dite_eq_left (by decide), (sellWhale_curves t w _).1]; omega)
      (fun i hi => by omega)
    rw [sumSchedules_singleton] at h1
    refine ⟨h1, (sellWhale_curves t w 0).1, ?_, ?_⟩
    · unfold demandPast; rw [dite_eq_left (by decide), (sellWhale_curves t w _).1]
    · unfold supplyPast; simp
  obtain ⟨f1, b1, dp1, sp1⟩ := hzero t1 w1
  obtain ⟨f2, b2, dp2, sp2⟩ := hzero t2 w2
  have hfull_eq : ∀ (t : Fin 128) (w : Nat),
      full (sellWhale t w) = ⟨0, 0, sellSupplyByTick (sellWhale t w) 0, 0, 0⟩ := by
    intro t w
    obtain ⟨f, b, dp, sp⟩ := hzero t w
    exact full_eq_at f b rfl dp sp
  unfold clampedClearing clampedFromAt
  rw [hfull_eq t1 w1, hfull_eq t2 w2, b1, b2]
  dsimp only
  have hm : ∀ u : Nat, min 0 u = 0 := fun _ => rfl
  have hc : ∀ u : Nat,
      (At.mk 0 0 u 0 0).clearings price size reserve =
      (At.mk 0 0 0 0 0).clearings price size reserve := by
    intro u
    unfold At.clearings At.candidates
    by_cases hu : u = 0
    · subst hu; rfl
    · simp [hu]
  rw [hm, hm, hc (sellSupplyByTick (sellWhale t1 w1) 0), hc (sellSupplyByTick (sellWhale t2 w2) 0)]
  have hcand_eq :
      ((At.mk 0 0 0 0 0).clearings price size reserve).map
        (fun c => ClampedCandidate.mk c (grains * 0 + c.kBuy.toNat * (0 - 0))
          (grains * 0 + c.kSell.toNat * (sellSupplyByTick (sellWhale t1 w1) 0 - 0))) =
      ((At.mk 0 0 0 0 0).clearings price size reserve).map
        (fun c => ClampedCandidate.mk c (grains * 0 + c.kBuy.toNat * (0 - 0))
          (grains * 0 + c.kSell.toNat * (sellSupplyByTick (sellWhale t2 w2) 0 - 0))) := by
    refine List.map_congr_left fun c hc' => ?_
    have hks : c.kBuy.toNat = 0 ∧ c.kSell.toNat = 0 := by
      unfold At.clearings At.candidates at hc'
      dsimp only at hc'
      simp only [Nat.zero_le, decide_true, ↓reduceIte, true_or, List.isEmpty_nil, true_and] at hc'
      split at hc'
      · simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨rfl, rfl⟩
      · cases hc'
    simp only [hks.1, hks.2, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  rw [hcand_eq]

/-! ## 5. SPDZ Active MAC Soundness (Over `𝔽_{q1}` and `GF(2^128)`) -/

/-- **Active SPDZ MAC Soundness**: over any integral domain `R` (instantiated at `𝔽_{q1}` for
arithmetic wires and `GF(2^128)` for binary wires), if a corrupt coalition injects any nonzero
additive tampering `δ ≠ 0` to an opened value `v` (with corresponding tampered MAC error `τ`),
at most ONE secret MAC key `Δ ∈ R` passes the check `Δ * δ = τ`. -/
theorem spdz_mac_forgery_unique_key {R : Type} [LawfulIntegralDomain R]
    {δ τ Δ₁ Δ₂ : R} (hδ : δ ≠ CommRingOps.zero)
    (h1 : CommRingOps.mul Δ₁ δ = τ) (h2 : CommRingOps.mul Δ₂ δ = τ) : Δ₁ = Δ₂ :=
  LawfulIntegralDomain.mul_right_cancel hδ (h1.trans h2.symm)

/-! ## 6. Concrete Kernel-Verified Whale-Wall Witness -/

private def crossingBase : FlowStepSchedule where
  buySteps i := if i.val = 80 then 50 else if i.val = 60 then 30 else 0
  sellSteps i := if i.val = 50 then 40 else if i.val = 60 then 20 else 0

private def crossingWithMassiveWhales : FlowStepSchedule :=
  sumSchedules [buyWhale ⟨40, by decide⟩ 100000, sellWhale ⟨62, by decide⟩ 250000, crossingBase]

private def pairBook (bid : Fin 128) : FlowStepSchedule :=
  ⟨fun i => if i = bid then 2 else 0, fun i => if i = 1 then 3 else 0⟩

private theorem crossingBase_curves (t : Fin 128) :
    buyDemandByTick crossingBase t =
      (if t.val ≤ 80 then 50 else 0) + (if t.val ≤ 60 then 30 else 0) ∧
    sellSupplyByTick crossingBase t =
      (if 50 ≤ t.val then 40 else 0) + (if 60 ≤ t.val then 20 else 0) := by
  have heq : crossingBase = sumSchedules [
      buyWhale ⟨80, by decide⟩ 50,
      buyWhale ⟨60, by decide⟩ 30,
      sellWhale ⟨50, by decide⟩ 40,
      sellWhale ⟨60, by decide⟩ 20] := by
    cases h : crossingBase with | mk b sl =>
      have hb : b = fun i => if i.val = 80 then 50 else if i.val = 60 then 30 else 0 := by
        have := congrArg FlowStepSchedule.buySteps h; exact this.symm
      have hs : sl = fun i => if i.val = 50 then 40 else if i.val = 60 then 20 else 0 := by
        have := congrArg FlowStepSchedule.sellSteps h; exact this.symm
      subst hb hs
      have h80 : (80 : Fin 128).val = 80 := rfl
      have h60 : (60 : Fin 128).val = 60 := rfl
      have h50 : (50 : Fin 128).val = 50 := rfl
      simp only [sumSchedules, buyWhale, sellWhale, FlowStepSchedule.mk.injEq]
      constructor <;> funext i <;> by_cases h1 : i.val = 80 <;> by_cases h2 : i.val = 60 <;>
        by_cases h3 : i.val = 50 <;> simp [Fin.ext_iff, h80, h60, h50, h1, h2, h3]
  rw [heq]
  have hm := prefix_sum_excess_demand_exact_and_monotone
    [buyWhale ⟨80, by decide⟩ 50, buyWhale ⟨60, by decide⟩ 30,
     sellWhale ⟨50, by decide⟩ 40, sellWhale ⟨60, by decide⟩ 20]
  have hb := hm.1 t
  have hs := hm.2.1 t
  simp only [sumCurveAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (buyWhale_curves _ _ t).1, (buyWhale_curves _ _ t).2,
    (sellWhale_curves _ _ t).1, (sellWhale_curves _ _ t).2] at hb hs
  exact ⟨by omega, by omega⟩

private theorem crossingBase_observe :
    first (sumSchedules [crossingBase]) = 60 ∧
    full crossingBase = ⟨60, 80, 60, 50, 40⟩ ∧
    63 ∈ path crossingBase ∧
    gap crossingBase 63 ≠ gap crossingWithMassiveWhales 63 := by
  have hfirst : first (sumSchedules [crossingBase]) = 60 := by
    refine first_eq_of_cut [crossingBase] 60 (by decide) ?_ ?_
    · rw [sumSchedules_singleton, gap_eq_def]
      unfold demandPast
      rw [dite_eq_left (by decide), (crossingBase_curves _).1, (crossingBase_curves _).2]
      decide
    · intro i hi
      rw [sumSchedules_singleton, gap_eq_def]
      unfold demandPast
      have hmin_i : min i 127 = i := Nat.min_eq_left (by omega)
      have hlt : (⟨min i 127, by omega⟩ : Fin 128).val + 1 < 128 := by simp only [hmin_i]; omega
      rw [dite_eq_left hlt, (crossingBase_curves _).1, (crossingBase_curves _).2]
      simp only [hmin_i]
      split <;> split <;> split <;> split <;> omega
  have hfirst_cb : first crossingBase = 60 := by rw [← sumSchedules_singleton crossingBase]; exact hfirst
  have hfull : full crossingBase = ⟨60, 80, 60, 50, 40⟩ := by
    have h60f : (⟨min 60 127, by omega⟩ : Fin 128) = ⟨60, by decide⟩ := rfl
    refine full_eq_at hfirst_cb ?_ ?_ ?_ ?_
    · rw [h60f, (crossingBase_curves _).1]; decide
    · rw [h60f, (crossingBase_curves _).2]; decide
    · rw [h60f]; unfold demandPast; rw [dite_eq_left (by decide), (crossingBase_curves _).1]; decide
    · rw [h60f]; unfold supplyPast; rw [ite_eq_left (by decide), (crossingBase_curves _).2]; decide
  have h63 : 63 ∈ path crossingBase := by
    unfold path probes
    exact List.mem_cons_self
  have hgap63 : gap crossingBase 63 ≠ gap crossingWithMassiveWhales 63 := by
    unfold crossingWithMassiveWhales
    rw [gap_eq_def, gap_eq_def]; unfold demandPast
    have h63f : (⟨min 63 127, by omega⟩ : Fin 128) = ⟨63, by decide⟩ := rfl
    rw [h63f, dite_eq_left (by decide), dite_eq_left (by decide)]
    have h64f : (⟨(⟨63, by decide⟩ : Fin 128).val + 1, by decide⟩ : Fin 128) = ⟨64, by decide⟩ := rfl
    rw [h64f]
    have hm := prefix_sum_excess_demand_exact_and_monotone
      [buyWhale ⟨40, by decide⟩ 100000, sellWhale ⟨62, by decide⟩ 250000, crossingBase]
    have hb := hm.1 ⟨64, by decide⟩
    have hs := hm.2.1 ⟨63, by decide⟩
    simp only [sumCurveAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      (buyWhale_curves _ _ _).1, (buyWhale_curves _ _ _).2,
      (sellWhale_curves _ _ _).1, (sellWhale_curves _ _ _).2] at hb hs
    have hcb_d := (crossingBase_curves ⟨64, by decide⟩).1
    have hcb_s := (crossingBase_curves ⟨63, by decide⟩).2
    rw [hb, hs, hcb_d, hcb_s]
    decide
  exact ⟨hfirst, hfull, h63, hgap63⟩

private theorem pairBook_eval :
    observe (pairBook 125) ≠ observe (pairBook 31) ∧
    clampedClearing (fun _ => 1#64) 1#64 true (pairBook 125) =
      clampedClearing (fun _ => 1#64) 1#64 true (pairBook 31) := by
  have hpair_as_sum : ∀ b : Fin 128, pairBook b = sumSchedules [buyWhale b 2, sellWhale ⟨1, by decide⟩ 3] := by
    intro b
    simp only [sumSchedules, pairBook, buyWhale, sellWhale, FlowStepSchedule.mk.injEq]
    constructor <;> funext i <;> simp
  have hpair_cur : ∀ (b t : Fin 128),
      buyDemandByTick (pairBook b) t = (if t.val ≤ b.val then 2 else 0) ∧
      sellSupplyByTick (pairBook b) t = (if 1 ≤ t.val then 3 else 0) := by
    intro b t
    rw [hpair_as_sum b]
    have hm := prefix_sum_excess_demand_exact_and_monotone [buyWhale b 2, sellWhale ⟨1, by decide⟩ 3]
    have hb := hm.1 t; have hs := hm.2.1 t
    simp only [sumCurveAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      (buyWhale_curves _ _ _).1, (buyWhale_curves _ _ _).2,
      (sellWhale_curves _ _ _).1, (sellWhale_curves _ _ _).2] at hb hs
    exact ⟨by omega, by omega⟩
  have hfirst1 : ∀ b : Fin 128, 1 ≤ b.val → first (pairBook b) = 1 := by
    intro b hb
    rw [hpair_as_sum b]
    refine first_eq_of_cut _ 1 (by decide) ?_ ?_
    · rw [← hpair_as_sum b, gap_eq_def]; unfold demandPast
      have h1f : (⟨min 1 127, by omega⟩ : Fin 128) = ⟨1, by decide⟩ := rfl
      rw [h1f, dite_eq_left (by decide), (hpair_cur b _).1, (hpair_cur b _).2]
      rw [ite_eq_left (by decide : 1 ≤ (⟨1, by decide⟩ : Fin 128).val)]
      split <;> omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [← hpair_as_sum b, gap_eq_def]; unfold demandPast
      have h0f : (⟨min 0 127, by omega⟩ : Fin 128) = ⟨0, by decide⟩ := rfl
      rw [h0f, dite_eq_left (by decide), (hpair_cur b _).1, (hpair_cur b _).2]
      rw [ite_eq_left hb, ite_eq_right (by decide : ¬ 1 ≤ (⟨0, by decide⟩ : Fin 128).val)]
      omega
  have hobs_ne : observe (pairBook 125) ≠ observe (pairBook 31) := by
    intro heq
    have h1 := (same_view_iff (pairBook 125) (pairBook 31)).mp heq
    have h63 : 63 ∈ path (pairBook 125) := List.mem_cons_self
    have hgap := h1.1 63 h63
    rw [gap_eq_def, gap_eq_def] at hgap; unfold demandPast at hgap
    have h63f : (⟨min 63 127, by omega⟩ : Fin 128) = ⟨63, by decide⟩ := rfl
    rw [h63f, dite_eq_left (by decide), dite_eq_left (by decide),
        (hpair_cur 125 _).1, (hpair_cur 125 _).2,
        (hpair_cur 31 _).1, (hpair_cur 31 _).2] at hgap
    have h125v : (125 : Fin 128).val = 125 := rfl
    have h31v : (31 : Fin 128).val = 31 := rfl
    simp [h125v, h31v] at hgap
  have hinv := (in_the_money_buy_redistribution_invisible [sellWhale ⟨1, by decide⟩ 3]
    (fun _ => 1#64) 1#64 true ⟨125, by decide⟩ ⟨31, by decide⟩ 2
    (by rw [← hpair_as_sum ⟨125, by decide⟩, hfirst1 _ (by decide)]; decide)
    (by rw [← hpair_as_sum ⟨125, by decide⟩, hfirst1 _ (by decide)]; decide)).2.2
  rw [← hpair_as_sum ⟨125, by decide⟩, ← hpair_as_sum ⟨31, by decide⟩] at hinv
  exact ⟨hobs_ne, hinv.symm⟩

/-- Concrete kernel-verified comparison between legacy 7-gap opening (`FlowClearingSearch.observe`)
and zero-leak clamped clearing (`clampedClearing`):
1. Adding massive unfilled off-tick whales (`100,000` buy lots at tick 40 and `250,000` sell lots
   at tick 62) to `crossingBase` (`p* = 60`) **changes** `FlowClearingSearch.observe` (directly
   leaking the sell whale in probe `m = 63`!), while `clampedClearing` is **IDENTICAL**
   (`p* = 60`, `matchedLots = 60`)!
2. Moving an in-the-money bid from tick 125 to tick 31 (`pairBook 125` vs `pairBook 31`)
   **changes** `FlowClearingSearch.observe`, while `clampedClearing` is **IDENTICAL** even with
   `reserve = true`! -/
theorem zero_leak_beats_raw_gap_search_witness :
    observe crossingBase ≠ observe crossingWithMassiveWhales ∧
    clampedClearing (fun _ => 1#64) 1#64 false crossingBase =
      clampedClearing (fun _ => 1#64) 1#64 false crossingWithMassiveWhales ∧
    (clampedClearing (fun _ => 1#64) 1#64 false crossingBase).tick = 60 ∧
    (clampedClearing (fun _ => 1#64) 1#64 false crossingBase).matchedLots = 60 ∧
    observe (pairBook 125) ≠ observe (pairBook 31) ∧
    clampedClearing (fun _ => 1#64) 1#64 true (pairBook 125) =
      clampedClearing (fun _ => 1#64) 1#64 true (pairBook 31) := by
  obtain ⟨hfirst_cb, hfull_cb, h63, hgap63⟩ := crossingBase_observe
  obtain ⟨hpair_obs, hpair_eq⟩ := pairBook_eval
  have hobs_ne : observe crossingBase ≠ observe crossingWithMassiveWhales := fun heq =>
    hgap63 (((same_view_iff crossingBase crossingWithMassiveWhales).mp heq).1 63 h63)
  have hinv := (out_of_the_money_whales_invisible [crossingBase] (fun _ => 1#64) 1#64
    ⟨40, by decide⟩ ⟨62, by decide⟩ 100000 250000
    (by simp only [hfirst_cb]; decide)
    (by simp only [hfirst_cb]; decide)).2.2
  rw [sumSchedules_singleton] at hinv
  have ht : (clampedClearing (fun _ => 1#64) 1#64 false crossingBase).tick = 60 := by
    simp [clampedClearing, clampedFromAt, hfull_cb]
  have hm : (clampedClearing (fun _ => 1#64) 1#64 false crossingBase).matchedLots = 60 := by
    simp [clampedClearing, clampedFromAt, hfull_cb]
  exact ⟨hobs_ne, hinv.symm, ht, hm, hpair_obs, hpair_eq⟩

#assert_std_axioms
  sumSinglePrime_eq_garner_sub_carry
  sumSinglePrime_centered_eq
  single_prime_sign_exact
  inSignInterval_iff
  single_prime_round_and_riesel61_exact
  allGapSigns_from_tick
  popcount_signs_eq_first
  zero_leak_matches_full_clearing
  zero_leak_self_settle_conserves
  zero_leak_bijection_real_sim
  zero_leak_bijection_two_books
  zero_leak_distinguisher_zero_advantage
  out_of_the_money_whales_invisible
  in_the_money_buy_redistribution_invisible
  unmatched_sell_whale_clamped_invisible
  spdz_mac_forgery_unique_key
  zero_leak_beats_raw_gap_search_witness

end PanZk.Pool.FlowZeroLeakClearing
