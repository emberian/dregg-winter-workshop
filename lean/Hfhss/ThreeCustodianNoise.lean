import Hfhss.DarkPouw

/-!
# Worst-case decryption correctness of the 3-custodian joint rounding (`ThreeCustodianNoise.lean`)

Models `JointRoundParams::round_entry` in `crates/dark-pouw/src/subring_ct_pt.rs`: custodian shares of
`X = phase + offset` (`offset = bias * Δ + Δ/4`) over `Z_Q`, `Q = 2h + 1`, become shares of
`⌊X / Δ⌋ - bias` in two exact steps, each taking a dealer pad:

1. **Unwrap `Z_Q → Z`** (`unwrap_exact`). With `pad = r_lo + bit (h + 1)`, `r_lo < h`, the opening is
   `z = (X + pad) mod Q`, and `x_pos = z - r_lo + bit k(z)` with `k(z) = -(h+1)` if `z ≥ h` else `h`.
   For `0 ≤ X < h` this equals `X` for **every** pad.
2. **Low part `X mod Δ`** (`lowstep_exact`). With `half = Δ/2`, `pad_low = r + b half`, `r < half`, the
   opening is `z = (x_low + pad_low) mod Δ` and the result is `z mod half + half (b xor ⌊z / half⌋) - r`.
   For `x_low < half` this equals `x_low` for every pad; for `x_low ≥ half` some pad gets it wrong
   (`rejects_lowstep_top_bit_set`).

`joint_round_exact` composes both: for every dealer pad the output is the message `m` whenever the noise
satisfies `-Δ/4 ≤ e < Δ/4` and `m` lies in the window `0 ≤ m + bias`, `Δ (m + bias) + Δ/2 ≤ h`.

**Noise.** In the 3-custodian path the phase of one output entry is `Δ m + ∑_k e_k w_k` with
`e_k = e_{k,0} + e_{k,1} + e_{k,2} ∈ [-3, 3]` (three custodians' ternary draws) and `INT8` weights
`|w_k| ≤ 127`. `noiseSum_natAbs_le` bounds `|∑ e_k w_k| ≤ K E W`, so `3 · 127 · K < Δ/4` is the worst-case
side condition.

**At the parameters the code runs (`Q_PT6`, `Δ = 2^20`, `K = 1024` and `K = 3584`) it does not hold.**
`pt6_3c_worstcase_correct` proves correctness for every `K ≤ 688`; `rejects_pt6_3c_side_condition_k689` shows
the side condition fails at `K = 689`; `rejects_pt6_3c_k689_counterexample` gives a concrete noise vector of
length `689` (and hence `1024`, `3584`) whose phase leaves the window of step 2. The two `Δ` that cover the
qwen35 projection widths in the worst case are `2^21` (`K ≤ 1376`) and `2^23` (`K ≤ 5504`), with the
message windows stated in `pt6_3c_worstcase_delta21` / `pt6_3c_worstcase_delta23`.
-/

namespace Hfhss.ThreeCustodianNoise

open Hfhss.DarkPouw

/-! ## 1. Step 1: the `Z_Q → Z` unwrap is exact for every pad -/

/-- The wrap coefficient `a` applies to the bit share: `-(h+1)` when the opening is at least `h`. -/
def wrapCoeff (h z : Int) : Int := if h ≤ z then -(h + 1) else h

/-- The opening `z = (X + pad) mod Q` seen by `a`. -/
def unwrapZ (h r_lo bit X : Int) : Int := (X + (r_lo + bit * (h + 1))) % (2 * h + 1)

/-- `a`'s reconstruction from the opening (the bit and `r_lo` shares summed). -/
def unwrapOut (h r_lo bit X : Int) : Int :=
  unwrapZ h r_lo bit X - r_lo + bit * wrapCoeff h (unwrapZ h r_lo bit X)

theorem unwrap_exact (h r_lo bit X : Int) (_hh : 0 < h) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < h)
    (hb : bit = 0 ∨ bit = 1) (hx0 : 0 ≤ X) (hx1 : X < h) :
    unwrapOut h r_lo bit X = X := by
  unfold unwrapOut wrapCoeff unwrapZ
  rcases hb with hb | hb <;> subst hb
  · have hz : (X + (r_lo + 0 * (h + 1))) % (2 * h + 1) = X + r_lo := by
      rw [Int.emod_eq_of_lt] <;> omega
    rw [hz]; split <;> omega
  · by_cases hw : X + (r_lo + 1 * (h + 1)) < 2 * h + 1
    · have hz : (X + (r_lo + 1 * (h + 1))) % (2 * h + 1) = X + r_lo + h + 1 := by
        rw [Int.emod_eq_of_lt] <;> omega
      rw [hz]; split <;> omega
    · have hz : (X + (r_lo + 1 * (h + 1))) % (2 * h + 1) = X + r_lo - h := by
        have : X + (r_lo + 1 * (h + 1)) = (X + r_lo - h) + 1 * (2 * h + 1) := by omega
        rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
      rw [hz]; split <;> omega

/-! ## 2. Step 2: the low part is exact iff its top bit is clear -/

/-- Sum of `a`'s and `b`'s shares of `x_low` after the masked opening mod `Δ = 2 half`. -/
def lowZ (half r b x_low : Int) : Int := (x_low + (r + b * half)) % (2 * half)

def lowOut (half r b x_low : Int) : Int :=
  lowZ half r b x_low % half + half * (if lowZ half r b x_low / half = 0 then b else 1 - b) - r

theorem lowstep_exact (half r b x_low : Int) (hh : 0 < half) (hr0 : 0 ≤ r) (hr1 : r < half)
    (hb : b = 0 ∨ b = 1) (hx0 : 0 ≤ x_low) (hx1 : x_low < half) :
    lowOut half r b x_low = x_low := by
  unfold lowOut lowZ
  rcases hb with hb | hb <;> subst hb
  · have hz : (x_low + (r + 0 * half)) % (2 * half) = x_low + r := by
      rw [Int.emod_eq_of_lt] <;> omega
    rw [hz]
    by_cases hc : x_low + r < half
    · have h1 : (x_low + r) / half = 0 := Int.ediv_eq_zero_of_lt (by omega) hc
      have h2 : (x_low + r) % half = x_low + r := Int.emod_eq_of_lt (by omega) hc
      simp only [h1, h2, ite_true]; omega
    · have e : x_low + r = (x_low + r - half) + 1 * half := by omega
      have h1 : (x_low + r) / half = 1 := by
        rw [e, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl
      have h2 : (x_low + r) % half = x_low + r - half := by
        rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
      simp only [h1, h2]; simp
  · by_cases hw : x_low + (r + 1 * half) < 2 * half
    · have hz : (x_low + (r + 1 * half)) % (2 * half) = (x_low + r) + 1 * half := by
        rw [Int.emod_eq_of_lt] <;> omega
      rw [hz]
      have h1 : ((x_low + r) + 1 * half) / half = 1 := by
        rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl
      have h2 : ((x_low + r) + 1 * half) % half = x_low + r := by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
      simp only [h1, h2]; simp
    · have hz : (x_low + (r + 1 * half)) % (2 * half) = x_low + r - half := by
        have : x_low + (r + 1 * half) = (x_low + r - half) + 1 * (2 * half) := by omega
        rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
      rw [hz]
      have h1 : (x_low + r - half) / half = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have h2 : (x_low + r - half) % half = x_low + r - half := Int.emod_eq_of_lt (by omega) (by omega)
      simp only [h1, h2, ite_true]; omega

/-- **Counterexample** for the step-2 side condition: with the top bit of `x_low` set, a valid pad
    (`r = half - 1`, `b = 0`) returns `x_low - Δ`, so the output is off by one message unit. -/
theorem rejects_lowstep_top_bit_set :
    lowOut (2 ^ 19) (2 ^ 19 - 1) 0 (2 ^ 19 + 1) = (2 ^ 19 + 1) - 2 ^ 20 := by decide

/-! ## 3. Composition: the joint rounding returns `m` for every dealer pad -/

/-- `⌊X / Δ⌋ - bias` computed by the protocol: `(x_pos - x_low) / Δ - bias` with both steps' outputs.
    The Rust computes the same quantity as `(x_pos - e_pos) * Δ⁻¹ - bias` in `Fp61`. The two agree whenever
    `x_pos - x_low` is a multiple of `Δ` (always: `lowOut` is congruent to `x_low` mod `Δ`) and the result is far below
    `p61`, which holds throughout the window this file proves; outside it `jointOut` is an integer model only. -/
def jointOut (h quarter bias r_lo bit r b X : Int) : Int :=
  (unwrapOut h r_lo bit X - lowOut (2 * quarter) r b (unwrapOut h r_lo bit X % (4 * quarter))) / (4 * quarter)
    - bias

/-- The phase plus offset that custodian 0 adds: `X = Δ (m + bias) + Δ/4 + e`, `Δ = 4 quarter`. -/
def offsetPhase (quarter bias m e : Int) : Int := 4 * quarter * (m + bias) + quarter + e

theorem joint_round_exact (h quarter bias m e r_lo bit r b : Int) (hq : 0 < quarter)
    (he0 : -quarter ≤ e) (he1 : e < quarter)
    (hm0 : 0 ≤ m + bias) (hm1 : 4 * quarter * (m + bias) + 2 * quarter ≤ h)
    (hr0 : 0 ≤ r_lo) (hr1 : r_lo < h) (hbit : bit = 0 ∨ bit = 1)
    (hl0 : 0 ≤ r) (hl1 : r < 2 * quarter) (hb : b = 0 ∨ b = 1) :
    jointOut h quarter bias r_lo bit r b (offsetPhase quarter bias m e) = m := by
  unfold jointOut offsetPhase
  have hk : 0 ≤ 4 * quarter * (m + bias) := Int.mul_nonneg (by omega) hm0
  have hu := unwrap_exact h r_lo bit (4 * quarter * (m + bias) + quarter + e) (by omega) hr0 hr1 hbit
    (by omega) (by omega)
  rw [hu]
  have hmod : (4 * quarter * (m + bias) + quarter + e) % (4 * quarter) = quarter + e := by
    have : 4 * quarter * (m + bias) + quarter + e = (quarter + e) + (m + bias) * (4 * quarter) := by
      rw [Int.mul_comm (m + bias)]; omega
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
  rw [hmod, lowstep_exact (2 * quarter) r b (quarter + e) (by omega) hl0 hl1 hb (by omega) (by omega)]
  have : 4 * quarter * (m + bias) + quarter + e - (quarter + e) = (m + bias) * (4 * quarter) := by
    rw [Int.mul_comm (m + bias)]; omega
  rw [this, Int.mul_ediv_cancel _ (by omega)]
  omega

/-! ## 4. Worst-case noise of `K` summed 3-custodian terms -/

/-- `∑_k e_k w_k` over a list of `(e_k, w_k)`. -/
def noiseSum : List (Int × Int) → Int
  | [] => 0
  | p :: t => p.1 * p.2 + noiseSum t

theorem noiseSum_natAbs_le (E W : Nat) :
    ∀ l : List (Int × Int), (∀ p ∈ l, p.1.natAbs ≤ E ∧ p.2.natAbs ≤ W) →
      (noiseSum l).natAbs ≤ l.length * (E * W)
  | [], _ => by simp [noiseSum]
  | p :: t, hl => by
    have hp := hl p (List.mem_cons_self ..)
    have ht := noiseSum_natAbs_le E W t (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have h1 : (p.1 * p.2).natAbs ≤ E * W := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hp.1 hp.2
    have h2 := Int.natAbs_add_le (p.1 * p.2) (noiseSum t)
    simp only [noiseSum, List.length_cons, Nat.succ_mul]
    omega

theorem noiseSum_replicate (n : Nat) (p : Int × Int) :
    noiseSum (List.replicate n p) = n * (p.1 * p.2) := by
  induction n with
  | zero => simp [noiseSum]
  | succ n ih => simp only [List.replicate_succ, noiseSum, ih]; push_cast; rw [Int.add_mul, Int.one_mul, Int.add_comm]

/-- Generic worst-case theorem: `K` terms with `|e| ≤ E`, `|w| ≤ W` and `K E W < Δ/4` decrypt to `m` for
    every dealer pad, for every message in the window. -/
theorem worstcase_correct (h quarter bias : Int) (E W K : Nat) (hq : 0 < quarter)
    (hside : ((K * (E * W) : Nat) : Int) < quarter)
    (l : List (Int × Int)) (hlen : l.length ≤ K) (hb : ∀ p ∈ l, p.1.natAbs ≤ E ∧ p.2.natAbs ≤ W)
    (m : Int) (hm0 : 0 ≤ m + bias) (hm1 : 4 * quarter * (m + bias) + 2 * quarter ≤ h)
    (r_lo bit r b : Int) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < h) (hbit : bit = 0 ∨ bit = 1)
    (hl0 : 0 ≤ r) (hl1 : r < 2 * quarter) (hbb : b = 0 ∨ b = 1) :
    jointOut h quarter bias r_lo bit r b (offsetPhase quarter bias m (noiseSum l)) = m := by
  have hn := noiseSum_natAbs_le E W l hb
  have hmono : l.length * (E * W) ≤ K * (E * W) := Nat.mul_le_mul_right _ hlen
  have habs : (noiseSum l).natAbs < quarter.toNat := by omega
  apply joint_round_exact h quarter bias m (noiseSum l) r_lo bit r b hq _ _ hm0 hm1 hr0 hr1 hbit hl0 hl1 hbb
  · omega
  · omega

/-! ## 5. The `Q_PT6` instances -/

/-- `H_QPT6 = (Q_PT6 - 1) / 2` with `Q_PT6 = 251 · 241 · 239 · 233 · 229 · 227` (the existing `primeOzaki6`). -/
def hPt6 : Int := ((prodList primeOzaki6 : Nat) - 1) / 2

theorem hPt6_value : hPt6 = 87553987462305 := by decide

/-- `DEC_M_BIAS` and `DEC_MSG_MAX` of `subring_ct_pt.rs` at `Δ = 2^20`. -/
def pt6Bias : Int := 40000000
def pt6MsgMax : Int := (hPt6 - 2 ^ 19) / 2 ^ 20 - pt6Bias

theorem pt6MsgMax_value : pt6MsgMax = 43497988 := by decide

/-- Largest worst-case-correct width at `Δ = 2^20`: every `K ≤ 688` (three custodians, `INT8` weights),
    every message in `[DEC_MSG_MIN, DEC_MSG_MAX]`, every dealer pad. -/
theorem pt6_3c_worstcase_correct (l : List (Int × Int)) (hlen : l.length ≤ 688)
    (hb : ∀ p ∈ l, p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 127)
    (m : Int) (hm0 : -pt6Bias ≤ m) (hm1 : m ≤ pt6MsgMax)
    (r_lo bit r b : Int) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < hPt6) (hbit : bit = 0 ∨ bit = 1)
    (hl0 : 0 ≤ r) (hl1 : r < 2 ^ 19) (hbb : b = 0 ∨ b = 1) :
    jointOut hPt6 (2 ^ 18) pt6Bias r_lo bit r b (offsetPhase (2 ^ 18) pt6Bias m (noiseSum l)) = m := by
  have hh := hPt6_value
  have hmax := pt6MsgMax_value
  unfold pt6Bias at hm0 ⊢
  exact worstcase_correct hPt6 (2 ^ 18) 40000000 3 127 688 (by decide) (by decide) l hlen hb m (by omega)
    (by rw [hh]; omega) r_lo bit r b hr0 hr1 hbit hl0 (by omega) hbb

/-- **Counterexample**: one step past the bound, `K = 689` violates the side condition `3 · 127 · K < Δ/4`. -/
theorem rejects_pt6_3c_side_condition_k689 : ¬ (3 * 127 * 689 < (2 : Nat) ^ 18) := by decide

/-- **Counterexample**: the side condition fails at both qwen35 widths the code runs with `Δ = 2^20`. -/
theorem rejects_pt6_3c_side_condition_qwen35 :
    ¬ (3 * 127 * 1024 < (2 : Nat) ^ 18) ∧ ¬ (3 * 127 * 3584 < (2 : Nat) ^ 18) := by decide

/-- **Counterexample**: a concrete length-689 noise vector (`e_k = -3`, `w_k = 127`, admissible for three custodians)
    leaves the exactness window: the low part of `X` has its top bit set, and with the all-zero dealer pad
    the rounding of message `0` returns `-1`. `rejects_pt6_3c_qwen35_counterexamples` pads it with zero terms to the
    qwen35 widths `K = 1024` and `K = 3584`. -/
theorem rejects_pt6_3c_k689_counterexample :
    let l := List.replicate 689 ((-3 : Int), (127 : Int))
    let X := offsetPhase (2 ^ 18) pt6Bias 0 (noiseSum l)
    (∀ p ∈ l, p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 127) ∧
    2 ^ 19 ≤ X % 2 ^ 20 ∧
    jointOut hPt6 (2 ^ 18) pt6Bias 0 0 0 0 X = -1 := by
  intro l X
  have hx : X = 4 * 2 ^ 18 * (0 + pt6Bias) + 2 ^ 18 + 689 * (-3 * 127) := by
    show offsetPhase _ _ _ (noiseSum (List.replicate 689 _)) = _
    rw [noiseSum_replicate]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; rw [List.eq_of_mem_replicate hp]; decide
  · rw [hx]; decide
  · rw [hx]; decide

theorem noiseSum_append (l l' : List (Int × Int)) : noiseSum (l ++ l') = noiseSum l + noiseSum l' := by
  induction l with
  | nil => simp [noiseSum]
  | cons p t ih => simp only [List.cons_append, noiseSum, ih]; grind

/-- **Counterexample** at the widths the qwen35 path runs: for `K = 1024` and `K = 3584` there is an admissible noise vector
    of exactly that length (the length-689 vector of `rejects_pt6_3c_k689_counterexample` padded with zero terms) for
    which the all-zero dealer pad rounds message `0` to `-1` at `Delta = 2^20`. -/
theorem rejects_pt6_3c_qwen35_counterexamples :
    ∀ K ∈ [1024, 3584],
      let l := List.replicate 689 ((-3 : Int), (127 : Int)) ++ List.replicate (K - 689) ((0 : Int), (0 : Int))
      l.length = K ∧ (∀ p ∈ l, p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 127) ∧
      jointOut hPt6 (2 ^ 18) pt6Bias 0 0 0 0 (offsetPhase (2 ^ 18) pt6Bias 0 (noiseSum l)) = -1 := by
  intro K hK l
  have hK' : K = 1024 ∨ K = 3584 := by simpa using hK
  have hsum : noiseSum l = 689 * (-3 * 127) := by
    show noiseSum (List.replicate 689 _ ++ List.replicate (K - 689) _) = _
    rw [noiseSum_append, noiseSum_replicate, noiseSum_replicate]; simp
  refine ⟨?_, ?_, ?_⟩
  · show (List.replicate 689 _ ++ List.replicate (K - 689) _).length = K
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  · intro p hp
    rcases List.mem_append.mp hp with h | h <;> rw [List.eq_of_mem_replicate h] <;> decide
  · rw [hsum]; decide

/-- Worst-case parameters for the qwen35 gate/up width (`K = 1024 ≤ 1376`): `Δ = 2^21`, centred window. -/
def d21Bias : Int := 20874497

theorem pt6_3c_worstcase_delta21 (l : List (Int × Int)) (hlen : l.length ≤ 1376)
    (hb : ∀ p ∈ l, p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 127)
    (m : Int) (hm0 : -d21Bias ≤ m) (hm1 : m ≤ 20874497)
    (r_lo bit r b : Int) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < hPt6) (hbit : bit = 0 ∨ bit = 1)
    (hl0 : 0 ≤ r) (hl1 : r < 2 ^ 20) (hbb : b = 0 ∨ b = 1) :
    jointOut hPt6 (2 ^ 19) d21Bias r_lo bit r b (offsetPhase (2 ^ 19) d21Bias m (noiseSum l)) = m := by
  have hh := hPt6_value
  unfold d21Bias at hm0 ⊢
  exact worstcase_correct hPt6 (2 ^ 19) 20874497 3 127 1376 (by decide) (by decide) l hlen hb m (by omega)
    (by rw [hh]; omega) r_lo bit r b hr0 hr1 hbit hl0 (by omega) hbb

/-- Worst-case parameters for the qwen35 down width (`K = 3584 ≤ 5504`): `Δ = 2^23`, centred window. -/
def d23Bias : Int := 5218624

theorem pt6_3c_worstcase_delta23 (l : List (Int × Int)) (hlen : l.length ≤ 5504)
    (hb : ∀ p ∈ l, p.1.natAbs ≤ 3 ∧ p.2.natAbs ≤ 127)
    (m : Int) (hm0 : -d23Bias ≤ m) (hm1 : m ≤ 5218624)
    (r_lo bit r b : Int) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < hPt6) (hbit : bit = 0 ∨ bit = 1)
    (hl0 : 0 ≤ r) (hl1 : r < 2 ^ 22) (hbb : b = 0 ∨ b = 1) :
    jointOut hPt6 (2 ^ 21) d23Bias r_lo bit r b (offsetPhase (2 ^ 21) d23Bias m (noiseSum l)) = m := by
  have hh := hPt6_value
  unfold d23Bias at hm0 ⊢
  exact worstcase_correct hPt6 (2 ^ 21) 5218624 3 127 5504 (by decide) (by decide) l hlen hb m (by omega)
    (by rw [hh]; omega) r_lo bit r b hr0 hr1 hbit hl0 (by omega) hbb

/-- **Counterexample**: the two raised-`Δ` widths are tight: `K = 1377` and `K = 5505` violate their side conditions,
    and the centred windows cannot grow by one (`Δ (msg_max + 1 + bias) + Δ/2 > h`). -/
theorem rejects_raised_delta_tight :
    ¬ (3 * 127 * 1377 < (2 : Nat) ^ 19) ∧ ¬ (3 * 127 * 5505 < (2 : Nat) ^ 21) ∧
    2 ^ 21 * (20874497 + 1 + d21Bias) + 2 ^ 20 > hPt6 ∧
    2 ^ 23 * (5218624 + 1 + d23Bias) + 2 ^ 22 > hPt6 := by decide

end Hfhss.ThreeCustodianNoise
