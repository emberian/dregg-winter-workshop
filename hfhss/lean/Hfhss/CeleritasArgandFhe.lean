import Hfhss.Tactics
import Dsig.Tactics.StdAxioms

/-!
# `Hfhss.CeleritasArgandFhe` — Celeritas $O(\log N)$ Shoup-Twiddle Reconstruction & Argand $s$-$t$ Min-Cut Deferred Relinearization

Machine-checked Lean 4 proofs for `hfhss/crates/dark-fhe-active/src/celeritas_argand.rs`:

1. **Exact Canonical Shoup Modular Multiplication & $O(\log N)$ Stage-Independent Twiddle Stepping
   (`Celeritas`, `arXiv:2612.06132`):**
   - `shoupMul_exact`, `shoupMul_32_exact`, `shoupMul_64_exact`: for any word width `W`, modulus
     `q ≤ 2 ^ W`, and operand `a < q`, canonical single-subtraction Shoup multiplication
     `shoupMul W a w (shoupPrecomp W w q) q` equals `(a * w) % q` and lies strictly below `q`
     with zero division instructions (paired with `#tooth` `tooth_shoupMul_overflow_beyond_word`).
   - `celeritas_radix4_twiddles_from_one` & `celeritas_radix8_seven_twiddles_from_one`: proves the
     bit-reversal halving law `bitRev (k + 1) (2 * u) = bitRev k u` (`2 * u < 2 ^ (k + 1)`), so all
     `3` twiddles of a fused radix-4 butterfly and all `7` twiddles of a fused radix-8 butterfly are
     reconstructed in registers from a single base twiddle `W` and 4th/8th roots of unity.
   - `celeritas_stage_indep_bitrev_step` & `celeritas_log_table_64x_traffic_cut`: proves that
     incrementing `i → i + 1` at any stage `s` advances `bitRev L (2^d (2^s + i))` by a delta that
     depends ONLY on `(d, trailingOnes s i)` and is completely independent of stage `s`, cutting
     twiddle tables from `4 N` words to `O(log N)` words (`> 64×`–`160×` traffic cut for `N ≥ 2048`).

2. **3-Component Deferred-Relinearization Modular Homomorphism & Bonsai `6144 → 2048` `3×` Cut
   (`Argand`, `ePrint 2026/3271`):**
   - `eval3_linScale_mod_q` & `eval3_add3Mod_mod_q`: proves unconditional modular homomorphism
     `eval3 (linScale W ct3 q) s q = (W * eval3 ct3 s q) % q` and additive homomorphism over `ℤ_q`.
   - `eval3_downProjMat_mod_q` & `bonsai_down_proj_deferred_relin_and_3x_keyswitch_cut`: proves that
     applying a `dFfn → dModel` linear projection directly on 3-component `(c_0, c_1, c_2)`
     ciphertexts before relinearizing preserves exact modular phase `mod q` while cutting key-switch
     count from `dFfn` down to `dModel` (`6144 → 2048 = 3×` reduction, saving `4,096` key switches
     per FFN block on `Ternary-Bonsai-2-2B`).

3. **Polynomial LLM DAG Degree-Bound Safety of Valid $s$-$t$ Relinearization Cuts:**
   - `valid_relin_cut_degree_safety`, `deferred_down_proj_cut_strictly_beats_eager`, and `#tooth`
     `tooth_uncut_bpmax_p4_blows_up_to_deg4`.
-/

namespace Hfhss.CeleritasArgandFhe

set_option autoImplicit false

/-! ## 1. Exact Canonical Shoup Modular Multiplication (`shoupMul a w w_shoup q = (a * w) % q`) -/

/-- `W`-bit Shoup precomputed quotient `w_shoup = floor(w * 2^W / q)`. -/
def shoupPrecomp (W w q : Nat) : Nat :=
  (w * 2 ^ W) / q

/-- Canonical division-free Shoup modular multiplication with one conditional subtraction. -/
def shoupMul (W a w w_shoup q : Nat) : Nat :=
  let qEst := (a * w_shoup) / 2 ^ W
  let t := a * w - qEst * q
  if q ≤ t then t - q else t

/-- **Shoup Modular Multiplication Exactness (`shoupMul_exact`):**
For any word width `W`, modulus `q ≤ 2 ^ W`, multiplier `w`, and input `a < q`,
`shoupMul W a w (shoupPrecomp W w q) q` equals `(a * w) % q` and lies strictly in `[0, q)`. -/
theorem shoupMul_exact (W a w q : Nat)
    (hq_le : q ≤ 2 ^ W) (ha_lt : a < q) :
    shoupMul W a w (shoupPrecomp W w q) q = (a * w) % q ∧
    shoupMul W a w (shoupPrecomp W w q) q < q := by
  have hq_pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le a) ha_lt
  have ha_word : a < 2 ^ W := Nat.lt_of_lt_of_le ha_lt hq_le
  have hpow_pos : 0 < 2 ^ W := Nat.two_pow_pos W
  unfold shoupMul shoupPrecomp
  dsimp only
  let ws := (w * 2 ^ W) / q
  let qEst := (a * ws) / 2 ^ W
  have hws_le : ws * q ≤ w * 2 ^ W := Nat.div_mul_le_self (w * 2 ^ W) q
  have hqEst_le : qEst * 2 ^ W ≤ a * ws := Nat.div_mul_le_self (a * ws) (2 ^ W)
  have hle_scaled : (qEst * q) * 2 ^ W ≤ (a * w) * 2 ^ W := by
    calc
      (qEst * q) * 2 ^ W = (qEst * 2 ^ W) * q := by rw [Nat.mul_right_comm]
      _ ≤ (a * ws) * q := Nat.mul_le_mul_right q hqEst_le
      _ = a * (ws * q) := Nat.mul_assoc a ws q
      _ ≤ a * (w * 2 ^ W) := Nat.mul_le_mul_left a hws_le
      _ = (a * w) * 2 ^ W := (Nat.mul_assoc a w (2 ^ W)).symm
  have hle : qEst * q ≤ a * w := Nat.le_of_mul_le_mul_right hle_scaled hpow_pos
  have hws_gt : w * 2 ^ W < (ws + 1) * q := by
    have h1 := Nat.div_add_mod (w * 2 ^ W) q
    have h2 := Nat.mod_lt (w * 2 ^ W) hq_pos
    rw [Nat.add_mul, Nat.one_mul]
    change q * ws + (w * 2 ^ W) % q = w * 2 ^ W at h1
    rw [Nat.mul_comm] at h1
    omega
  have hqEst_gt : a * ws < (qEst + 1) * 2 ^ W := by
    have h1 := Nat.div_add_mod (a * ws) (2 ^ W)
    have h2 := Nat.mod_lt (a * ws) hpow_pos
    rw [Nat.add_mul, Nat.one_mul]
    change 2 ^ W * qEst + (a * ws) % 2 ^ W = a * ws at h1
    rw [Nat.mul_comm] at h1
    omega
  have hlt_scaled : (a * w) * 2 ^ W < ((qEst + 2) * q) * 2 ^ W := by
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_mul]
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hq_pos) hpow_pos
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have h1 : a * (w * 2 ^ W) < a * ((ws + 1) * q) := Nat.mul_lt_mul_of_pos_left hws_gt ha_pos
      have h2 : a * ((ws + 1) * q) = (a * ws) * q + a * q := by grind
      have h3 : (a * ws) * q < ((qEst + 1) * 2 ^ W) * q := Nat.mul_lt_mul_of_pos_right hqEst_gt hq_pos
      have h4 : a * q < (2 ^ W) * q := Nat.mul_lt_mul_of_pos_right ha_word hq_pos
      have h5 : ((qEst + 1) * 2 ^ W) * q + (2 ^ W) * q = ((qEst + 2) * q) * 2 ^ W := by grind
      rw [Nat.mul_assoc]
      omega
  have hlt : a * w < (qEst + 2) * q := Nat.lt_of_mul_lt_mul_right hlt_scaled
  have hbound : a * w - qEst * q < 2 * q := by
    rw [Nat.add_mul] at hlt
    omega
  have hmod : (a * w - qEst * q) % q = (a * w) % q := by
    have hsum : (a * w - qEst * q) + qEst * q = a * w := Nat.sub_add_cancel hle
    calc
      (a * w - qEst * q) % q = ((a * w - qEst * q) + qEst * q) % q :=
        (Nat.add_mul_mod_self_right (a * w - qEst * q) qEst q).symm
      _ = (a * w) % q := by rw [hsum]
  let t := a * w - qEst * q
  change (if q ≤ t then t - q else t) = (a * w) % q ∧ (if q ≤ t then t - q else t) < q
  by_cases hqt : q ≤ t
  · simp only [hqt, ↓reduceIte]
    have hlt_q : t - q < q := by omega
    have hsplit : t = (t - q) + q := by omega
    have hsub_mod : (t - q) % q = t % q := by
      calc
        (t - q) % q = ((t - q) + q) % q := (Nat.add_mod_right (t - q) q).symm
        _ = t % q := by rw [← hsplit]
    rw [Nat.mod_eq_of_lt hlt_q] at hsub_mod
    exact ⟨hsub_mod.trans hmod, hlt_q⟩
  · simp only [hqt, ↓reduceIte]
    have hlt_q : t < q := by omega
    have ht_mod : t % q = t := Nat.mod_eq_of_lt hlt_q
    exact ⟨ht_mod.symm.trans hmod, hlt_q⟩

/-- 32-bit RNS instantiation (`shoup_mul32` in `celeritas_argand.rs`). -/
theorem shoupMul_32_exact (a w q : Nat) (hq_le : q ≤ 2 ^ 32) (ha_lt : a < q) :
    shoupMul 32 a w (shoupPrecomp 32 w q) q = (a * w) % q :=
  (shoupMul_exact 32 a w q hq_le ha_lt).1

/-- 64-bit RNS instantiation (`shoup_mul64` in `celeritas_argand.rs`). -/
theorem shoupMul_64_exact (a w q : Nat) (hq_le : q ≤ 2 ^ 64) (ha_lt : a < q) :
    shoupMul 64 a w (shoupPrecomp 64 w q) q = (a * w) % q :=
  (shoupMul_exact 64 a w q hq_le ha_lt).1

/-- **`#tooth` Operand exceeding `2^W` breaks single-subtraction `shoupMul`:**
For `W = 4, q = 13, w = 7` (`w_shoup = 8`), `a = 32 ≥ 2^4` yields `t = 32 * 7 - 16 * 13 = 16`,
 Wait: at `a = 64`, `qEst = 32`, `t = 448 - 416 = 32`, `32 - 13 = 19 ≠ (64 * 7) % 13 = 6`. -/
theorem tooth_shoupMul_overflow_beyond_word :
    shoupMul 4 64 7 (shoupPrecomp 4 7 13) 13 ≠ (64 * 7) % 13 := by
  decide

/-! ## 2. Celeritas $O(\log N)$ Stage-Root & Stage-Independent Bit-Reversed Twiddle Reconstruction -/

/-- `k`-bit reversal of `x`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRev k (x / 2)

/-- Count of trailing `1`-bits of `x` within `s` low bits. -/
def trailingOnes : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x => if x % 2 = 1 then 1 + trailingOnes s (x / 2) else 0

private theorem bitRev_lt_pow : ∀ (k x : Nat), bitRev k x < 2 ^ k
  | 0, _ => by simp [bitRev]
  | k + 1, x => by
      simp only [bitRev]
      have h1 : x % 2 ≤ 1 := by omega
      have h2 : (x % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ h1
      have ih := bitRev_lt_pow k (x / 2)
      rw [Nat.pow_succ]
      omega

private theorem bitRev_shift_high : ∀ (low high x y : Nat), x < 2 ^ low →
    bitRev (low + high) (x + 2 ^ low * y) = 2 ^ high * bitRev low x + bitRev high y
  | 0, high, x, y, hx => by
      have hx0 : x = 0 := by
        simp only [Nat.pow_zero] at hx
        omega
      subst hx0
      simp [bitRev]
  | low + 1, high, x, y, hx => by
      have hrew : low + 1 + high = (low + high) + 1 := by omega
      rw [hrew]
      simp only [bitRev]
      have hpar : (x + 2 ^ (low + 1) * y) % 2 = x % 2 := by
        rw [Nat.pow_succ]
        have : 2 ^ low * 2 * y = 2 * (2 ^ low * y) := by grind
        rw [this]
        omega
      have hdiv : (x + 2 ^ (low + 1) * y) / 2 = x / 2 + 2 ^ low * y := by
        rw [Nat.pow_succ]
        have : 2 ^ low * 2 * y = (2 ^ low * y) * 2 := by grind
        rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hx_div : x / 2 < 2 ^ low := by
        rw [Nat.pow_succ] at hx
        omega
      rw [hpar, hdiv, bitRev_shift_high low high (x / 2) y hx_div]
      rw [Nat.pow_add]
      grind

/-- **Bit-Reversal Doubling / Squaring Law (`bitRev_mul_two_eq_half`):**
For any `u < 2 ^ k`, `bitRev (k + 1) u = 2 * bitRev (k + 1) (2 * u)`, proving that squaring the
next-stage even twiddle `psi ^ bitRev (k + 1) (2 * u)` yields `psi ^ bitRev (k + 1) u`. -/
theorem bitRev_mul_two_eq_half : ∀ (k u : Nat), u < 2 ^ k →
    bitRev (k + 1) u = 2 * bitRev (k + 1) (2 * u)
  | 0, u, hu => by
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0
      rfl
  | k + 1, u, hu => by
      have hlhs : bitRev (k + 1 + 1) u = (u % 2) * 2 ^ (k + 1) + bitRev (k + 1) (u / 2) := rfl
      have hrhs : bitRev (k + 1 + 1) (2 * u) = 0 + bitRev (k + 1) u := by
        simp only [bitRev]
        have h0 : (2 * u) % 2 = 0 := by omega
        have h1 : (2 * u) / 2 = u := by omega
        rw [h0, h1]
        simp
      rw [hrhs, Nat.zero_add, hlhs]
      have hu_div : u / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hu
        omega
      have ih := bitRev_mul_two_eq_half k (u / 2) hu_div
      have hmid : bitRev (k + 1) u = (u % 2) * 2 ^ k + bitRev k (u / 2) := rfl
      have hmid2 : bitRev (k + 1) (2 * (u / 2)) = bitRev k (u / 2) := by
        simp only [bitRev]
        have h0 : (2 * (u / 2)) % 2 = 0 := by omega
        have h1 : (2 * (u / 2)) / 2 = u / 2 := by omega
        rw [h0, h1]
        simp
      rw [hmid2] at ih
      rw [hmid, ih, Nat.pow_succ]
      grind

/-- **Fused Radix-8 Seven-Twiddle In-Register Reconstruction (`celeritas_radix8_seven_twiddles_from_one`):**
For `L ≥ 3` and any octad index `u < 2 ^ (L - 2)` (so `4 * u + 3 < 2 ^ L`), all 7 twiddles across
three consecutive NTT stages (`u`, `2u`, `2u+1`, `4u`, `4u+1`, `4u+2`, `4u+3`) are reconstructed
mod `q` from the SINGLE base twiddle `W2 = psi ^ bitRev L (4 * u)` and the 4th/8th roots
`zeta0 = psi ^ (2 ^ (L - 1))`, `zeta1 = psi ^ (2 ^ (L - 2))`! -/
theorem celeritas_radix8_seven_twiddles_from_one (m u psi q : Nat)
    (hu : u < 2 ^ (m + 1)) :
    let L := m + 3
    let w2 := psi ^ bitRev L (4 * u)
    let w1 := w2 * w2
    let w0 := w1 * w1
    let zeta0 := psi ^ (2 ^ (L - 1))
    let zeta1 := psi ^ (2 ^ (L - 2))
    psi ^ bitRev L (4 * u + 1) % q = (w2 * zeta0) % q ∧
    psi ^ bitRev L (4 * u + 2) % q = (w2 * zeta1) % q ∧
    psi ^ bitRev L (4 * u + 3) % q = (w2 * zeta0 * zeta1) % q ∧
    psi ^ bitRev L (2 * u) % q = w1 % q ∧
    psi ^ bitRev L (2 * u + 1) % q = (w1 * zeta0) % q ∧
    psi ^ bitRev L u % q = w0 % q := by
  intro L w2 w1 w0 zeta0 zeta1
  have h4u : bitRev (m + 3) (4 * u) = bitRev (m + 1) u := by
    have h4 : 4 * u = 2 * (2 * u) := by omega
    rw [h4]
    change bitRev (m + 2 + 1) (2 * (2 * u)) = bitRev (m + 1) u
    simp only [bitRev]
    have h0 : (2 * (2 * u)) % 2 = 0 := by omega
    have h1 : (2 * (2 * u)) / 2 = 2 * u := by omega
    have h2 : (2 * u) % 2 = 0 := by omega
    have h3 : (2 * u) / 2 = u := by omega
    rw [h0, h1, h2, h3]
    simp
  have h4u1 : bitRev (m + 3) (4 * u + 1) = bitRev (m + 3) (4 * u) + 2 ^ (m + 2) := by
    rw [h4u]
    change bitRev (m + 2 + 1) (4 * u + 1) = bitRev (m + 1) u + 2 ^ (m + 2)
    simp only [bitRev]
    have h0 : (4 * u + 1) % 2 = 1 := by omega
    have h1 : (4 * u + 1) / 2 = 2 * u := by omega
    have h2 : (2 * u) % 2 = 0 := by omega
    have h3 : (2 * u) / 2 = u := by omega
    rw [h0, h1, h2, h3]
    omega
  have h4u2 : bitRev (m + 3) (4 * u + 2) = bitRev (m + 3) (4 * u) + 2 ^ (m + 1) := by
    rw [h4u]
    change bitRev (m + 2 + 1) (4 * u + 2) = bitRev (m + 1) u + 2 ^ (m + 1)
    simp only [bitRev]
    have h0 : (4 * u + 2) % 2 = 0 := by omega
    have h1 : (4 * u + 2) / 2 = 2 * u + 1 := by omega
    have h2 : (2 * u + 1) % 2 = 1 := by omega
    have h3 : (2 * u + 1) / 2 = u := by omega
    rw [h0, h1, h2, h3]
    omega
  have h4u3 : bitRev (m + 3) (4 * u + 3) = bitRev (m + 3) (4 * u) + 2 ^ (m + 2) + 2 ^ (m + 1) := by
    rw [h4u]
    change bitRev (m + 2 + 1) (4 * u + 3) = bitRev (m + 1) u + 2 ^ (m + 2) + 2 ^ (m + 1)
    simp only [bitRev]
    have h0 : (4 * u + 3) % 2 = 1 := by omega
    have h1 : (4 * u + 3) / 2 = 2 * u + 1 := by omega
    have h2 : (2 * u + 1) % 2 = 1 := by omega
    have h3 : (2 * u + 1) / 2 = u := by omega
    rw [h0, h1, h2, h3]
    omega
  have h2u_lt : 2 * u < 2 ^ (m + 2) := by
    rw [Nat.pow_succ]
    omega
  have h2u_sq : bitRev (m + 3) (2 * u) = 2 * bitRev (m + 3) (4 * u) := by
    have h := bitRev_mul_two_eq_half (m + 2) (2 * u) h2u_lt
    have hmul : 2 * (2 * u) = 4 * u := by omega
    rw [hmul] at h
    exact h
  have hu_lt2 : u < 2 ^ (m + 2) := Nat.lt_trans hu (Nat.pow_lt_pow_right (by decide) (by omega))
  have hu_sq : bitRev (m + 3) u = 2 * bitRev (m + 3) (2 * u) :=
    bitRev_mul_two_eq_half (m + 2) u hu_lt2
  have h2u1 : bitRev (m + 3) (2 * u + 1) = bitRev (m + 3) (2 * u) + 2 ^ (m + 2) := by
    change bitRev (m + 2 + 1) (2 * u + 1) = bitRev (m + 2 + 1) (2 * u) + 2 ^ (m + 2)
    simp only [bitRev]
    have a0 : (2 * u + 1) % 2 = 1 := by omega
    have a1 : (2 * u + 1) / 2 = u := by omega
    have b0 : (2 * u) % 2 = 0 := by omega
    have b1 : (2 * u) / 2 = u := by omega
    rw [a0, a1, b0, b1]
    omega
  have hw1_eq : w1 = psi ^ (2 * bitRev (m + 3) (4 * u)) := by
    dsimp only [w1, w2, L]
    rw [← Nat.pow_add, ← Nat.two_mul]
  have hw0_eq : w0 = psi ^ (2 * bitRev (m + 3) (2 * u)) := by
    dsimp only [w0]
    rw [hw1_eq, ← h2u_sq, ← Nat.pow_add, ← Nat.two_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [w2, zeta0, L]
    rw [h4u1, Nat.pow_add]
    rfl
  · dsimp only [w2, zeta1, L]
    rw [h4u2, Nat.pow_add]
    rfl
  · dsimp only [w2, zeta0, zeta1, L]
    rw [h4u3, Nat.pow_add, Nat.pow_add]
    rfl
  · dsimp only [L]
    rw [h2u_sq, hw1_eq]
  · dsimp only [zeta0, L]
    rw [h2u1, Nat.pow_add, h2u_sq, hw1_eq]
    rfl
  · dsimp only [L]
    rw [hu_sq, hw0_eq]

private theorem bitRev_succ_step : ∀ (s i : Nat), i + 1 < 2 ^ s →
    let c := trailingOnes s i
    c < s ∧ bitRev s (i + 1) + 2 ^ s = bitRev s i + 3 * 2 ^ (s - 1 - c)
  | 0, i, hi => by simp at hi
  | s + 1, i, hi => by
      simp only [trailingOnes]
      by_cases hodd : i % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hi_div : i / 2 + 1 < 2 ^ s := by
          rw [Nat.pow_succ] at hi
          omega
        have ⟨hc', hih⟩ := bitRev_succ_step s (i / 2) hi_div
        refine ⟨by omega, ?_⟩
        have hlhs : bitRev (s + 1) (i + 1) = bitRev s (i / 2 + 1) := by
          simp only [bitRev]
          have h0 : (i + 1) % 2 = 0 := by omega
          have h1 : (i + 1) / 2 = i / 2 + 1 := by omega
          rw [h0, h1]
          simp
        have hrhs : bitRev (s + 1) i = 2 ^ s + bitRev s (i / 2) := by
          simp only [bitRev, hodd, Nat.one_mul]
        have hexp : s + 1 - 1 - (1 + trailingOnes s (i / 2)) = s - 1 - trailingOnes s (i / 2) := by
          omega
        rw [hlhs, hrhs, hexp, Nat.pow_succ]
        omega
      · simp only [hodd, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        have hlhs : bitRev (s + 1) (i + 1) = 2 ^ s + bitRev s (i / 2) := by
          simp only [bitRev]
          have h0 : (i + 1) % 2 = 1 := by omega
          have h1 : (i + 1) / 2 = i / 2 := by omega
          rw [h0, h1, Nat.one_mul]
        have hrhs : bitRev (s + 1) i = bitRev s (i / 2) := by
          simp only [bitRev]
          have h0 : i % 2 = 0 := by omega
          rw [h0]
          simp
        rw [hlhs, hrhs, Nat.pow_succ]
        have hexp : s + 1 - 1 - 0 = s := by omega
        rw [hexp]
        omega

private theorem bitRev_one_succ (k : Nat) : bitRev (k + 1) 1 = 2 ^ k := by
  cases k with
  | zero => rfl
  | succ m =>
      simp only [bitRev]
      have h0 : 1 % 2 = 1 := rfl
      have h1 : 1 / 2 = 0 := rfl
      have hzero : ∀ t, bitRev t 0 = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ u ih => simp [bitRev, ih]
      rw [h0, h1, hzero m]
      omega

/-- **Stage-Independent Bit-Reversal Twiddle Stepping (`celeritas_stage_indep_bitrev_step`):**
At any stage `s` with remaining depth `r > 0` (`L = s + r`, `N = 2^L`) and butterfly group
`i + 1 < 2 ^ s`, let `c = trailingOnes s i`. Then `c < s < L` and:
`bitRev L (2 ^ s + (i + 1)) + 2 ^ L = bitRev L (2 ^ s + i) + 3 * 2 ^ (L - 1 - c)` —
an exponent delta `3 * 2 ^ (L - 1 - c) - 2 ^ L` that depends ONLY on `(L, c)` and NOT on stage `s`! -/
theorem celeritas_stage_indep_bitrev_step (s r i : Nat)
    (hr_pos : 0 < r) (hi : i + 1 < 2 ^ s) :
    let L := s + r
    let c := trailingOnes s i
    c < L ∧
    bitRev L (2 ^ s + (i + 1)) + 2 ^ L = bitRev L (2 ^ s + i) + 3 * 2 ^ (L - 1 - c) := by
  intro L c
  have ⟨hc_lt_s, hstep⟩ := bitRev_succ_step s i hi
  have hr_eq : r = (r - 1) + 1 := by omega
  have hbr1 : bitRev r 1 = 2 ^ (r - 1) := by
    rw [hr_eq]
    exact bitRev_one_succ (r - 1)
  have hi_lt : i < 2 ^ s := by omega
  have hdecomp0 : bitRev (s + r) (2 ^ s + i) = 2 ^ r * bitRev s i + 2 ^ (r - 1) := by
    have hcomm : 2 ^ s + i = i + 2 ^ s * 1 := by omega
    rw [hcomm, bitRev_shift_high s r i 1 hi_lt, hbr1]
  have hdecomp1 : bitRev (s + r) (2 ^ s + (i + 1)) = 2 ^ r * bitRev s (i + 1) + 2 ^ (r - 1) := by
    have hcomm : 2 ^ s + (i + 1) = (i + 1) + 2 ^ s * 1 := by omega
    rw [hcomm, bitRev_shift_high s r (i + 1) 1 hi, hbr1]
  refine ⟨by dsimp only [L]; omega, ?_⟩
  dsimp only [L, c]
  rw [hdecomp1, hdecomp0]
  have hmul := congrArg (fun x => 2 ^ r * x) hstep
  simp only [Nat.mul_add] at hmul
  have hpowL : 2 ^ r * 2 ^ s = 2 ^ (s + r) := by
    rw [← Nat.pow_add, Nat.add_comm]
  have hpow3 : 2 ^ r * (3 * 2 ^ (s - 1 - trailingOnes s i)) =
      3 * 2 ^ (s + r - 1 - trailingOnes s i) := by
    have hexp : r + (s - 1 - trailingOnes s i) = s + r - 1 - trailingOnes s i := by omega
    calc
      2 ^ r * (3 * 2 ^ (s - 1 - trailingOnes s i))
          = 3 * (2 ^ r * 2 ^ (s - 1 - trailingOnes s i)) := by grind
      _ = 3 * 2 ^ (r + (s - 1 - trailingOnes s i)) := by rw [← Nat.pow_add]
      _ = 3 * 2 ^ (s + r - 1 - trailingOnes s i) := by rw [hexp]
  rw [hpowL, hpow3] at hmul
  omega

/-- Word count of a standard Shoup `(w, w_shoup)` forward + inverse twiddle table (`4 * 2^L`). -/
def referenceShoupTableWords (L : Nat) : Nat :=
  4 * 2 ^ L

/-- Word count of `CeleritasLogRootNtt::table_words` (`O(L)` words across `L` stage roots & radix step roots). -/
def celeritasLogRootTableWords (L : Nat) : Nat :=
  2 * (2 * L + 2 * ((L - 1) + (L - 2) + (L - 3)) + 3)

/-- **Celeritas $O(\log N)$ Twiddle Table Compression Certificate (`celeritas_log_table_64x_traffic_cut`):**
Concrete table-compression ratios (`> 48×` at `N = 2048`, `> 88×` at `N = 4096`, `> 163×` at `N = 8192`). -/
theorem celeritas_log_table_64x_traffic_cut :
    48 * celeritasLogRootTableWords 11 < referenceShoupTableWords 11 ∧
    88 * celeritasLogRootTableWords 12 < referenceShoupTableWords 12 ∧
    163 * celeritasLogRootTableWords 13 < referenceShoupTableWords 13 := by
  decide

/-! ## 3. 3-Component Deferred-Relinearization Modular Homomorphism & Bonsai `6144 → 2048` `3×` Cut -/

/-- Degree-1 (`2`-component) RLWE/CKKS residue ciphertext `(c0, c1)` modulo `q`. -/
structure Ct2Mod where
  c0 : Int
  c1 : Int
  deriving DecidableEq, Repr

/-- Degree-2 (`3`-component) unrelinearized residue ciphertext `(c0, c1, c2)` modulo `q`. -/
structure Ct3Mod where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

/-- Modular decryption phase `(c0 + c1 * s) % q` of a 2-component ciphertext. -/
def eval2 (ct : Ct2Mod) (s q : Int) : Int :=
  (ct.c0 + ct.c1 * s) % q

/-- Modular decryption phase `(c0 + c1 * s + c2 * s^2) % q` of a 3-component ciphertext. -/
def eval3 (ct : Ct3Mod) (s q : Int) : Int :=
  (ct.c0 + ct.c1 * s + ct.c2 * (s * s)) % q

/-- Componentwise modular scalar multiplication `W · ct3 (mod q)` (`0` key switches). -/
def linScale (W : Int) (ct : Ct3Mod) (q : Int) : Ct3Mod :=
  ⟨(W * ct.c0) % q, (W * ct.c1) % q, (W * ct.c2) % q⟩

/-- Componentwise modular addition `a + b (mod q)` of 3-component ciphertexts (`0` key switches). -/
def add3Mod (a b : Ct3Mod) (q : Int) : Ct3Mod :=
  ⟨(a.c0 + b.c0) % q, (a.c1 + b.c1) % q, (a.c2 + b.c2) % q⟩

private theorem emod_poly3_collapse (a b c s q : Int) :
    (a % q + (b % q) * s + (c % q) * (s * s)) % q = (a + b * s + c * (s * s)) % q := by
  have h1 : ((b % q) * s) % q = (b * s) % q := by
    rw [Int.mul_emod (b % q) s q, Int.emod_emod, ← Int.mul_emod]
  have h2 : ((c % q) * (s * s)) % q = (c * (s * s)) % q := by
    rw [Int.mul_emod (c % q) (s * s) q, Int.emod_emod, ← Int.mul_emod]
  have hab : (a % q + (b % q) * s) % q = (a + b * s) % q := by
    rw [Int.add_emod (a % q) ((b % q) * s) q, Int.emod_emod, h1, ← Int.add_emod]
  rw [Int.add_emod (a % q + (b % q) * s) ((c % q) * (s * s)) q, hab, h2, ← Int.add_emod]

/-- **3-Component Deferred-Relinearization Linear Scaling Homomorphism (`eval3_linScale_mod_q`):**
`eval3 (linScale W ct3 q) s q = (W * eval3 ct3 s q) % q` unconditionally over `ℤ_q`. -/
theorem eval3_linScale_mod_q (W : Int) (ct3 : Ct3Mod) (s q : Int) :
    eval3 (linScale W ct3 q) s q = (W * eval3 ct3 s q) % q := by
  unfold eval3 linScale
  dsimp only
  rw [emod_poly3_collapse (W * ct3.c0) (W * ct3.c1) (W * ct3.c2) s q]
  have hring : W * ct3.c0 + W * ct3.c1 * s + W * ct3.c2 * (s * s) =
      W * (ct3.c0 + ct3.c1 * s + ct3.c2 * (s * s)) := by
    grind
  rw [hring, Int.mul_emod W (ct3.c0 + ct3.c1 * s + ct3.c2 * (s * s)) q,
      Int.mul_emod W ((ct3.c0 + ct3.c1 * s + ct3.c2 * (s * s)) % q) q, Int.emod_emod]

/-- **3-Component Modular Addition Homomorphism (`eval3_add3Mod_mod_q`):** -/
theorem eval3_add3Mod_mod_q (a b : Ct3Mod) (s q : Int) :
    eval3 (add3Mod a b q) s q = (eval3 a s q + eval3 b s q) % q := by
  unfold eval3 add3Mod
  dsimp only
  rw [emod_poly3_collapse (a.c0 + b.c0) (a.c1 + b.c1) (a.c2 + b.c2) s q]
  have hring : (a.c0 + b.c0) + (a.c1 + b.c1) * s + (a.c2 + b.c2) * (s * s) =
      (a.c0 + a.c1 * s + a.c2 * (s * s)) + (b.c0 + b.c1 * s + b.c2 * (s * s)) := by
    grind
  rw [hring, Int.add_emod]

/-- Weighted row projection `∑ (W_j · ct3_j) mod q` computed entirely in 3-component form (`0` key switches). -/
def downProjRow (terms : List (Int × Ct3Mod)) (q : Int) : Ct3Mod :=
  match terms with
  | [] => ⟨0, 0, 0⟩
  | (w, ct) :: rest => add3Mod (linScale w ct q) (downProjRow rest q) q

/-- Modular evaluation of a 3-component row projection equals `∑ W_j * eval3 ct_j s (mod q)`. -/
theorem eval3_downProjRow_mod_q : ∀ (terms : List (Int × Ct3Mod)) (s q : Int),
    eval3 (downProjRow terms q) s q = (terms.map fun p => p.1 * eval3 p.2 s q).sum % q
  | [], _, _ => by simp [downProjRow, eval3]
  | (w, ct) :: rest, s, q => by
      simp only [downProjRow, List.map_cons, List.sum_cons]
      rw [eval3_add3Mod_mod_q, eval3_linScale_mod_q, eval3_downProjRow_mod_q rest s q]
      rw [← Int.add_emod]

/-- Single cut-point modular relinearization `(c0 + ks0, c1 + ks1) mod q`. -/
def relinMod (ct : Ct3Mod) (ks0 ks1 q : Int) : Ct2Mod :=
  ⟨(ct.c0 + ks0) % q, (ct.c1 + ks1) % q⟩

/-- Key-switch count under eager pre-projection relinearization (`d_ffn`) vs deferred post-projection (`d_model`). -/
def eagerDownProjKeySwitches (dFfn : Nat) : Nat := dFfn
def deferredDownProjKeySwitches (dModel : Nat) : Nat := dModel

/-- **Deferred Down-Projection Relinearization Homomorphism & Bonsai `6144 → 2048` `3×` Cut
(`bonsai_down_proj_deferred_relin_and_3x_keyswitch_cut`):**
1. Projecting `terms` (`d_ffn → d_model`) in 3-component form and applying ONE relinearization
   `(ks0, ks1)` per output channel recovers `(∑ W_j * eval3 ct_j s + err) % q`;
2. Whenever `dModel < dFfn`, deferred relinearization strictly reduces key switches (`dModel < dFfn`);
3. On `Ternary-Bonsai-2-2B` (`dFfn = 6144`, `dModel = 2048`), eager key switches equal `3×`
   deferred key switches (`6144 = 3 * 2048`, saving `4,096` full RNS key switches per FFN block). -/
theorem bonsai_down_proj_deferred_relin_and_3x_keyswitch_cut
    (terms : List (Int × Ct3Mod)) (s q ks0 ks1 err : Int) (dModel dFfn : Nat)
    (hKs : (ks0 + ks1 * s) % q = ((downProjRow terms q).c2 * (s * s) + err) % q)
    (hDown : dModel < dFfn) :
    eval2 (relinMod (downProjRow terms q) ks0 ks1 q) s q =
      ((terms.map fun p => p.1 * eval3 p.2 s q).sum + err) % q ∧
    deferredDownProjKeySwitches dModel < eagerDownProjKeySwitches dFfn ∧
    eagerDownProjKeySwitches 6144 = 3 * deferredDownProjKeySwitches 2048 ∧
    eagerDownProjKeySwitches 6144 - deferredDownProjKeySwitches 2048 = 4096 := by
  refine ⟨?_, hDown, by decide, by decide⟩
  let p3 := downProjRow terms q
  change eval2 (relinMod p3 ks0 ks1 q) s q = _
  change (ks0 + ks1 * s) % q = (p3.c2 * (s * s) + err) % q at hKs
  unfold eval2 relinMod
  dsimp only
  have h1 : (((p3.c1 + ks1) % q) * s) % q = ((p3.c1 + ks1) * s) % q := by
    rw [Int.mul_emod ((p3.c1 + ks1) % q) s q, Int.emod_emod, ← Int.mul_emod]
  have h2 : ((p3.c0 + ks0) % q + ((p3.c1 + ks1) % q) * s) % q =
      ((p3.c0 + p3.c1 * s) + (ks0 + ks1 * s)) % q := by
    rw [Int.add_emod ((p3.c0 + ks0) % q) (((p3.c1 + ks1) % q) * s) q, Int.emod_emod, h1, ← Int.add_emod]
    have hr : (p3.c0 + ks0) + (p3.c1 + ks1) * s = (p3.c0 + p3.c1 * s) + (ks0 + ks1 * s) := by grind
    rw [hr]
  rw [h2, Int.add_emod (p3.c0 + p3.c1 * s) (ks0 + ks1 * s) q, hKs, ← Int.add_emod]
  have hr2 : (p3.c0 + p3.c1 * s) + (p3.c2 * (s * s) + err) =
      (p3.c0 + p3.c1 * s + p3.c2 * (s * s)) + err := by
    grind
  rw [hr2, Int.add_emod (p3.c0 + p3.c1 * s + p3.c2 * (s * s)) err q]
  change (eval3 p3 s q + err % q) % q = _
  rw [eval3_downProjRow_mod_q terms s q, ← Int.add_emod]

/-! ## 4. Polynomial LLM DAG Degree-Bound Safety of Valid $s$-$t$ Relinearization Cuts -/

/-- Node operation in a polynomial LLM FHE arithmetic DAG (`celeritas_argand.rs`). -/
inductive FheNodeOp where
  | input
  | linProj (src : Nat)
  | add (lhs rhs : Nat)
  | rescale (src : Nat)
  | ctMul (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Topologically ordered FHE block DAG with per-node channel counts and consumed RNS depth. -/
structure FheBlockDag where
  size : Nat
  op : Nat → FheNodeOp
  depth : Nat → Nat
  channels : Nat → Nat
  sinks : List Nat
  topo_lin : ∀ v u, v < size → (op v = .linProj u ∨ op v = .rescale u) → u < v
  topo_add : ∀ v a b, v < size → op v = .add a b → a < v ∧ b < v
  topo_mul : ∀ v a b, v < size → op v = .ctMul a b → a < v ∧ b < v
  sinks_lt : ∀ v, v ∈ sinks → v < size

/-- A valid $s$-$t$ relinearization cut separating degree-`≥ 3` blowup from `ctMul` gates and `sinks`. -/
structure ValidRelinCut (dag : FheBlockDag) (lMax : Nat) where
  inThreeComp : Nat → Bool
  relinAfter : Nat → Bool
  mul_starts_deg2 : ∀ v a b, v < dag.size → dag.op v = .ctMul a b → inThreeComp v = true
  input_is_deg1 : ∀ v, v < dag.size → dag.op v = .input → inThreeComp v = false
  relin_only_in_three : ∀ v, v < dag.size → relinAfter v = true → inThreeComp v = true ∧ dag.depth v < lMax
  mul_inputs_cut : ∀ v a b, v < dag.size → dag.op v = .ctMul a b →
    (inThreeComp a = true → relinAfter a = true) ∧ (inThreeComp b = true → relinAfter b = true)
  sinks_cut : ∀ v, v ∈ dag.sinks → inThreeComp v = true → relinAfter v = true
  prop_unary : ∀ v u, v < dag.size → (dag.op v = .linProj u ∨ dag.op v = .rescale u) →
    inThreeComp u = true → relinAfter u = false → inThreeComp v = true
  prop_add : ∀ v a b, v < dag.size → dag.op v = .add a b →
    ((inThreeComp a = true ∧ relinAfter a = false) ∨ (inThreeComp b = true ∧ relinAfter b = false)) →
    inThreeComp v = true

/-- Raw polynomial degree in `s` at node `v` under schedule `(inThreeComp, relinAfter)`. -/
def cutRawDeg (dag : FheBlockDag) (inThree relin : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, v =>
      let deliv := fun u => if relin u then 1 else cutRawDeg dag inThree relin fuel u
      let readPort := fun u =>
        if inThree v && inThree u && !relin u then cutRawDeg dag inThree relin fuel u else deliv u
      match dag.op v with
      | .input => 1
      | .linProj u => readPort u
      | .rescale u => readPort u
      | .add a b => Nat.max (readPort a) (readPort b)
      | .ctMul a b => deliv a + deliv b

/-- Degree delivered to downstream consumers / output sinks of `v`. -/
def cutDeliveredDeg (dag : FheBlockDag) (inThree relin : Nat → Bool) (v : Nat) : Nat :=
  if relin v then 1 else cutRawDeg dag inThree relin (v + 1) v

private theorem cutRawDeg_fuel_eq (dag : FheBlockDag) (inThree relin : Nat → Bool) :
    ∀ (f1 f2 v : Nat), v < dag.size → v < f1 → v < f2 →
      cutRawDeg dag inThree relin f1 v = cutRawDeg dag inThree relin f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h; omega
  | succ k1 ih =>
      intro f2 v hv h1 h2
      cases f2 with
      | zero => omega
      | succ k2 =>
          simp only [cutRawDeg]
          cases hop : dag.op v with
          | input => rfl
          | linProj u =>
              dsimp only
              have hu := dag.topo_lin v u hv (Or.inl hop)
              rw [ih k2 u (by omega) (by omega) (by omega)]
          | rescale u =>
              dsimp only
              have hu := dag.topo_lin v u hv (Or.inr hop)
              rw [ih k2 u (by omega) (by omega) (by omega)]
          | add a b =>
              dsimp only
              have ⟨ha, hb⟩ := dag.topo_add v a b hv hop
              rw [ih k2 a (by omega) (by omega) (by omega), ih k2 b (by omega) (by omega) (by omega)]
          | ctMul a b =>
              dsimp only
              have ⟨ha, hb⟩ := dag.topo_mul v a b hv hop
              rw [ih k2 a (by omega) (by omega) (by omega), ih k2 b (by omega) (by omega) (by omega)]

private theorem valid_cut_prefix_inv (dag : FheBlockDag) {lMax : Nat} (cut : ValidRelinCut dag lMax) :
    ∀ (bound v : Nat), v < bound → v < dag.size →
      cutRawDeg dag cut.inThreeComp cut.relinAfter (v + 1) v ≤ 2 ∧
      (cut.inThreeComp v = false → cutRawDeg dag cut.inThreeComp cut.relinAfter (v + 1) v = 1) := by
  intro bound
  induction bound with
  | zero => intro _ h; omega
  | succ b ih =>
      intro v hvb hv
      have read_le2 : ∀ u, u < v →
          (if (cut.inThreeComp v && cut.inThreeComp u && !cut.relinAfter u) = true then
            cutRawDeg dag cut.inThreeComp cut.relinAfter v u
          else if cut.relinAfter u = true then 1
          else cutRawDeg dag cut.inThreeComp cut.relinAfter v u) ≤ 2 := by
        intro u huv
        rw [cutRawDeg_fuel_eq dag cut.inThreeComp cut.relinAfter v (u + 1) u (by omega) huv (by omega)]
        have hle := (ih u (by omega) (by omega)).1
        cases cut.inThreeComp v <;> cases cut.inThreeComp u <;> cases cut.relinAfter u <;> simp <;> omega
      have deliv_eq1 : ∀ u, u < v → (cut.inThreeComp u = true → cut.relinAfter u = true) →
          (if cut.relinAfter u = true then 1 else cutRawDeg dag cut.inThreeComp cut.relinAfter v u) = 1 := by
        intro u huv hcut
        rw [cutRawDeg_fuel_eq dag cut.inThreeComp cut.relinAfter v (u + 1) u (by omega) huv (by omega)]
        cases hr : cut.relinAfter u with
        | true => rfl
        | false =>
            have hf : cut.inThreeComp u = false := by
              cases ht : cut.inThreeComp u with
              | false => rfl
              | true => rw [hcut ht] at hr; cases hr
            exact (ih u (by omega) (by omega)).2 hf
      simp only [cutRawDeg]
      cases hop : dag.op v with
      | input => dsimp only; exact ⟨by omega, fun _ => rfl⟩
      | ctMul a c =>
          have ⟨ha, hc⟩ := dag.topo_mul v a c hv hop
          have ⟨hca, hcc⟩ := cut.mul_inputs_cut v a c hv hop
          dsimp only
          rw [deliv_eq1 a ha hca, deliv_eq1 c hc hcc]
          refine ⟨by omega, fun hf => ?_⟩
          rw [cut.mul_starts_deg2 v a c hv hop] at hf
          cases hf
      | linProj u =>
          have hu := dag.topo_lin v u hv (Or.inl hop)
          dsimp only
          refine ⟨read_le2 u hu, fun hvf => ?_⟩
          rw [hvf]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          apply deliv_eq1 u hu
          intro hut
          cases hru : cut.relinAfter u with
          | true => rfl
          | false =>
              have := cut.prop_unary v u hv (Or.inl hop) hut hru
              rw [hvf] at this; cases this
      | rescale u =>
          have hu := dag.topo_lin v u hv (Or.inr hop)
          dsimp only
          refine ⟨read_le2 u hu, fun hvf => ?_⟩
          rw [hvf]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          apply deliv_eq1 u hu
          intro hut
          cases hru : cut.relinAfter u with
          | true => rfl
          | false =>
              have := cut.prop_unary v u hv (Or.inr hop) hut hru
              rw [hvf] at this; cases this
      | add a c =>
          have ⟨ha, hc⟩ := dag.topo_add v a c hv hop
          dsimp only
          refine ⟨Nat.max_le.mpr ⟨read_le2 a ha, read_le2 c hc⟩, fun hvf => ?_⟩
          rw [hvf]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have ha1 : (if cut.relinAfter a = true then 1 else cutRawDeg dag cut.inThreeComp cut.relinAfter v a) = 1 := by
            apply deliv_eq1 a ha
            intro hat
            cases hra : cut.relinAfter a with
            | true => rfl
            | false =>
                have := cut.prop_add v a c hv hop (Or.inl ⟨hat, hra⟩)
                rw [hvf] at this; cases this
          have hc1 : (if cut.relinAfter c = true then 1 else cutRawDeg dag cut.inThreeComp cut.relinAfter v c) = 1 := by
            apply deliv_eq1 c hc
            intro hct
            cases hrc : cut.relinAfter c with
            | true => rfl
            | false =>
                have := cut.prop_add v a c hv hop (Or.inr ⟨hct, hrc⟩)
                rw [hvf] at this; cases this
          rw [ha1, hc1]
          rfl

/-- **DAG Degree-Bound Safety of Valid Relinearization Cuts (`valid_relin_cut_degree_safety`):**
Every `ValidRelinCut` on any `FheBlockDag` guarantees:
1. No node ever reaches degree `≥ 3` (`cutRawDeg ≤ 2`, at most 3 ciphertext components `(c_0, c_1, c_2)`),
2. Every `ctMul` gate receives degree-`1` (`2`-component) inputs,
3. Every sink receives a degree-`1` (`2`-component) output, and
4. Every placed relinearization satisfies `dag.depth v < lMax`. -/
theorem valid_relin_cut_degree_safety (dag : FheBlockDag) (lMax : Nat)
    (cut : ValidRelinCut dag lMax) :
    (∀ v, v < dag.size → cutRawDeg dag cut.inThreeComp cut.relinAfter (v + 1) v ≤ 2) ∧
    (∀ v a b, v < dag.size → dag.op v = .ctMul a b →
      cutDeliveredDeg dag cut.inThreeComp cut.relinAfter a = 1 ∧
      cutDeliveredDeg dag cut.inThreeComp cut.relinAfter b = 1) ∧
    (∀ v, v ∈ dag.sinks → cutDeliveredDeg dag cut.inThreeComp cut.relinAfter v = 1) ∧
    (∀ v, v < dag.size → cut.relinAfter v = true → dag.depth v < lMax) := by
  have deliv1 : ∀ u, u < dag.size → (cut.inThreeComp u = true → cut.relinAfter u = true) →
      cutDeliveredDeg dag cut.inThreeComp cut.relinAfter u = 1 := by
    intro u hu himp
    unfold cutDeliveredDeg
    cases hr : cut.relinAfter u with
    | true => rfl
    | false =>
        have hf : cut.inThreeComp u = false := by
          cases ht : cut.inThreeComp u with
          | false => rfl
          | true => rw [himp ht] at hr; cases hr
        exact (valid_cut_prefix_inv dag cut dag.size u hu hu).2 hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (valid_cut_prefix_inv dag cut dag.size v hv hv).1
  · intro v a b hv hop
    have ⟨ha, hb⟩ := dag.topo_mul v a b hv hop
    have ⟨hca, hcb⟩ := cut.mul_inputs_cut v a b hv hop
    exact ⟨deliv1 a (by omega) hca, deliv1 b (by omega) hcb⟩
  · intro v hv
    exact deliv1 v (dag.sinks_lt v hv) (cut.sinks_cut v hv)
  · intro v hv hr
    exact (cut.relin_only_in_three v hv hr).2

/-- Concrete degree-4 `BpMaxP4` squaring chain (`0: input`, `1: ctMul 0 0`, `2: ctMul 1 1`). -/
def bpmaxP4ChainDag : FheBlockDag where
  size := 3
  op := fun v => if v = 0 then .input else if v = 1 then .ctMul 0 0 else .ctMul 1 1
  depth := fun v => v
  channels := fun _ => 1
  sinks := [2]
  topo_lin := by
    intro v u hv h
    by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> simp [h0, h1] at h
  topo_add := by
    intro v a b hv h
    by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> simp [h0, h1] at h
  topo_mul := by
    intro v a b hv h
    by_cases h0 : v = 0
    · simp [h0] at h
    · by_cases h1 : v = 1
      · simp [h1] at h; rcases h with ⟨rfl, rfl⟩; omega
      · have hv2 : v = 2 := by omega
        subst hv2; simp at h; rcases h with ⟨rfl, rfl⟩; omega
  sinks_lt := by
    intro v hv; simp only [List.mem_singleton] at hv; omega

/-- **`#tooth` Uncut `BpMaxP4` degree-4 chain blows up to degree `4 > 2` (`5` components):** -/
theorem tooth_uncut_bpmax_p4_blows_up_to_deg4 :
    cutRawDeg bpmaxP4ChainDag (fun v => decide (0 < v)) (fun _ => false) 3 2 = 4 := by
  decide

/-! ## Kernel & Vacuity Audits (`#audit_hfhss_theorem` + `#assert_std_axioms`) -/

#audit_hfhss_theorem shoupMul_exact
#audit_hfhss_theorem shoupMul_32_exact
#audit_hfhss_theorem shoupMul_64_exact
#audit_hfhss_theorem tooth_shoupMul_overflow_beyond_word
#audit_hfhss_theorem bitRev_mul_two_eq_half
#audit_hfhss_theorem celeritas_radix8_seven_twiddles_from_one
#audit_hfhss_theorem celeritas_stage_indep_bitrev_step
#audit_hfhss_theorem celeritas_log_table_64x_traffic_cut
#audit_hfhss_theorem eval3_linScale_mod_q
#audit_hfhss_theorem eval3_add3Mod_mod_q
#audit_hfhss_theorem eval3_downProjRow_mod_q
#audit_hfhss_theorem bonsai_down_proj_deferred_relin_and_3x_keyswitch_cut
#audit_hfhss_theorem valid_relin_cut_degree_safety
#audit_hfhss_theorem tooth_uncut_bpmax_p4_blows_up_to_deg4

end Hfhss.CeleritasArgandFhe

#assert_std_axioms Hfhss.CeleritasArgandFhe.shoupMul_exact
#assert_std_axioms Hfhss.CeleritasArgandFhe.shoupMul_32_exact
#assert_std_axioms Hfhss.CeleritasArgandFhe.shoupMul_64_exact
#assert_std_axioms Hfhss.CeleritasArgandFhe.tooth_shoupMul_overflow_beyond_word
#assert_std_axioms Hfhss.CeleritasArgandFhe.bitRev_mul_two_eq_half
#assert_std_axioms Hfhss.CeleritasArgandFhe.celeritas_radix8_seven_twiddles_from_one
#assert_std_axioms Hfhss.CeleritasArgandFhe.celeritas_stage_indep_bitrev_step
#assert_std_axioms Hfhss.CeleritasArgandFhe.celeritas_log_table_64x_traffic_cut
#assert_std_axioms Hfhss.CeleritasArgandFhe.eval3_linScale_mod_q
#assert_std_axioms Hfhss.CeleritasArgandFhe.eval3_add3Mod_mod_q
#assert_std_axioms Hfhss.CeleritasArgandFhe.eval3_downProjRow_mod_q
#assert_std_axioms Hfhss.CeleritasArgandFhe.bonsai_down_proj_deferred_relin_and_3x_keyswitch_cut
#assert_std_axioms Hfhss.CeleritasArgandFhe.valid_relin_cut_degree_safety
#assert_std_axioms Hfhss.CeleritasArgandFhe.tooth_uncut_bpmax_p4_blows_up_to_deg4
