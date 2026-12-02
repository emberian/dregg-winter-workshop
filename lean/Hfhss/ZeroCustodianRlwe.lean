import Hfhss.TracedMatrixHss
import Hfhss.SettlementSoundness

/-!
# Zero-custodian `Dark-PoUW`: constant-term RLWE unmasking (`zero_custodian_pouw.rs`)

The client's secret `S` is ephemeral, the matrix `A` and the hint `H = A W mod Q5` are public, and the miner
returns an RLWE encryption of `S H`. Each scalar `S[m, d]` travels as a *constant* polynomial of
`Z_q[X] / (X^n + 1)`, so the miner's work is one slotwise matrix product. This file proves:

1. `qRlwe_is_prime`, `deltaR_mul_q5`: the modulus `1 + 8192 * 333 * Q5` is prime (Lucas certificate) and
   `DELTA_RLWE * Q5 = Q_RLWE - 1`.
2. `mulNegacyclic_const`: a constant polynomial times `h` in `Z[X] / (X^n + 1)` is `h` scaled coefficient by
   coefficient: no cross terms and no negacyclic wrap. `mask_phase_coeff` lifts this to the whole mask: the
   coefficients of `sum_{d,k} (Delta_R 2^(8k) S_d + e_{d,k}) * h_{d,k}` are
   `Delta_R * sum_d S_d * (sum_k 2^(8k) h_{d,k}[u])` plus the error convolutions.
3. `evalAt_mulNegacyclic`: evaluation at any integer `w` is multiplicative on negacyclic products up to a multiple
   of `w^n + 1`, so every NTT slot (`q | w^n + 1`) of a product is the product of the slots; `slot_phase` is the
   decryption identity the code computes slot by slot.
4. `gadget_reconstruct`, `gadgetDigit_range`: the five signed base-`2^8` digits rebuild every centered `Q5`
   residue and lie in `[-128, 127]`.
5. `rlwe_decode_within`, `zero_custodian_decrypt_exact`: rounding the centered phase to the nearest multiple of
   `DELTA_RLWE` gives `S H` modulo `Q5` up to `eps`, and with the LWE noise below `Delta / 4` and `eps <= Delta / 4`
   the final rounding returns `X W` exactly. `std128_mask_budget` / `ev80_mask_budget` check the shipped constants.
6. `mask_reaction_none_of_reject`, `mask_reaction_of_honest`, `mask_wrong_answer_accept_count`: the client's reaction
   to a miner answer. The verdict is the public Freivalds predicate; an honest answer always decrypts; a wrong answer
   is accepted by at most a `1 / q` fraction of probes, the same bound for every client secret.

Outside this file: the Hoeffding tail that puts the RLWE error inside the radius `tau` (it enters as the hypothesis
`|eta| <= tau`; `std128_tau_sq` and `ev80_tau_sq` only pin `tau` to the formula), and invertibility of the transform
pair (the client reads coefficients by inverting the transform whose slots item 3 describes).
-/

namespace Hfhss.ZeroCustodian

open Hfhss Hfhss.DarkPouw Hfhss.DarkPouw.Settlement

/-! ## 1. The RLWE modulus -/

def q5 : Nat := 771400770593
/-- `Q_RLWE = 1 + 8192 * 333 * Q5`. -/
def qRlwe : Nat := 1 + 8192 * 333 * q5
/-- `DELTA_RLWE = (Q_RLWE - 1) / Q5`. -/
def deltaR : Nat := 8192 * 333

theorem qRlwe_val : qRlwe = 2104331932528386049 := by decide
theorem deltaR_val : deltaR = 2727936 := by decide
theorem q5_planes : q5 = 251 * 241 * 239 * 233 * 229 := by decide

/-- A multiple of `Q5` in the plaintext costs one unit of phase. -/
theorem deltaR_mul_q5 : deltaR * q5 + 1 = qRlwe := by decide

/-- `R_q` splits completely for every power-of-two degree up to `4096`. -/
theorem qRlwe_mod_8192 : qRlwe % 8192 = 1 := by decide

theorem qRlwe_lt_two_pow_61 : qRlwe < 2 ^ 61 := by decide

/-- `Q_RLWE - 1 = 2^13 * 3^2 * 37 * 229 * 233 * 239 * 241 * 251`. -/
def qRlweFactors : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 37, 229, 233, 239, 241, 251]

set_option maxRecDepth 16384 in
theorem qRlweFactors_prime : ∀ q ∈ qRlweFactors, 2 ≤ q ∧ IsPrimeC q :=
  allPrime_of_check qRlweFactors (by decide)

set_option maxRecDepth 16384 in
/-- **`qRlwe_is_prime`**: Lucas certificate with generator `7`. -/
theorem qRlwe_is_prime : IsPrimeC qRlwe :=
  lucas_prime qRlwe 7 qRlweFactors (by decide) (by decide) qRlweFactors_prime (by decide) (by decide)
    (by decide)

theorem qRlwe_isPrime : IsPrime qRlwe := isPrime_of_isPrimeC (by decide) qRlwe_is_prime

/-! ## 2. Constant-term products have no cross terms -/

/-- The constant polynomial `c * X^0`. -/
def constPoly {n : Nat} (c : Int) : Fin n → Int := fun i => if i.val = 0 then c else 0

/-- **`mulNegacyclic_const`**: `(c * X^0) * (sum_u h_u X^u) = sum_u (c h_u) X^u` in `Z[X] / (X^n + 1)`. -/
theorem mulNegacyclic_const {n : Nat} (hn : 0 < n) (c : Int) (h : Fin n → Int) (u : Fin n) :
    mulNegacyclic (constPoly c) h u = c * h u := by
  have houter := finSum_eq_single (n := n) ⟨0, hn⟩
    (fun k : Fin n => finSum fun l : Fin n =>
      if k.val + l.val = u.val then constPoly c k * h l
      else if k.val + l.val = n + u.val then -(constPoly c k * h l)
      else 0)
    (by
      intro k hk
      have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
      apply finSum_eq_zero
      intro l
      simp [constPoly, hk0])
  have hinner := finSum_eq_single (n := n) u
    (fun l : Fin n =>
      if (0 : Nat) + l.val = u.val then c * h l
      else if (0 : Nat) + l.val = n + u.val then -(c * h l)
      else 0)
    (by
      intro l hl
      have hlu : l.val ≠ u.val := fun h0 => hl (Fin.ext h0)
      have hl2 : l.val ≠ n + u.val := by have := l.isLt; omega
      simp [hlu, hl2])
  have hc : constPoly (n := n) c ⟨0, hn⟩ = c := by simp [constPoly]
  unfold mulNegacyclic
  rw [houter]
  simp only [hc]
  rw [hinner]
  simp

/-- Negacyclic multiplication is additive in its first argument. -/
theorem mulNegacyclic_add_left {n : Nat} (a a' b : Fin n → Int) (u : Fin n) :
    mulNegacyclic (fun i => a i + a' i) b u = mulNegacyclic a b u + mulNegacyclic a' b u := by
  unfold mulNegacyclic
  rw [← finSum_add]
  apply finSum_congr
  intro k
  rw [← finSum_add]
  apply finSum_congr
  intro l
  by_cases h1 : k.val + l.val = u.val
  · simp only [eq_true h1, ↓reduceIte, Int.add_mul]
  · by_cases h2 : k.val + l.val = n + u.val
    · simp only [eq_false h1, eq_true h2, ↓reduceIte, Int.add_mul, Int.neg_add]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, Int.add_zero]

/-- **`mask_phase_coeff`**: with phases `Delta_R 2^(8k) S_d + e_{d,k}` (a constant plus an error polynomial) the
    miner's linear combination against the digit polynomials `h_{d,k}` has, at every coefficient `u`, the value
    `Delta_R * sum_d S_d * (sum_k 2^(8k) h_{d,k}[u])` plus the error convolutions. The message part involves only
    coefficient `u` of each `h_{d,k}`. -/
theorem mask_phase_coeff {D T n : Nat} (hn : 0 < n) (dr : Int) (S : Fin D → Int)
    (e hd : Fin D → Fin T → Fin n → Int) (u : Fin n) :
    finSum (fun d : Fin D => finSum (fun k : Fin T =>
        mulNegacyclic (fun i => constPoly (dr * (256 ^ k.val * S d)) i + e d k i) (hd d k) u))
      = dr * finSum (fun d : Fin D => S d * finSum (fun k : Fin T => 256 ^ k.val * hd d k u))
        + finSum (fun d : Fin D => finSum (fun k : Fin T => mulNegacyclic (e d k) (hd d k) u)) := by
  rw [← finSum_mul_left, ← finSum_add]
  apply finSum_congr
  intro d
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  apply finSum_congr
  intro k
  rw [mulNegacyclic_add_left, mulNegacyclic_const hn]
  have : dr * (256 ^ k.val * S d) * hd d k u = dr * (S d * (256 ^ k.val * hd d k u)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (256 ^ k.val) (S d)]
  rw [this]

/-! ## 3. NTT slots: evaluation is multiplicative modulo `w^n + 1` -/

/-- The value of `sum_k a_k X^k` at the integer `w`. -/
def evalAt {n : Nat} (w : Int) (a : Fin n → Int) : Int := finSum fun k : Fin n => a k * w ^ k.val

/-- The part of the plain product that wraps past degree `n`, divided by `X^n`. -/
def wrapPart {n : Nat} (w : Int) (a b : Fin n → Int) : Int :=
  finSum fun k : Fin n => finSum fun l : Fin n =>
    if n ≤ k.val + l.val then a k * b l * w ^ (k.val + l.val - n) else 0

private theorem eval_term {n : Nat} (w x : Int) (k l : Fin n) :
    (finSum fun i : Fin n =>
        (if k.val + l.val = i.val then x else if k.val + l.val = n + i.val then -x else 0) * w ^ i.val)
      = if n ≤ k.val + l.val then -(x * w ^ (k.val + l.val - n)) else x * w ^ (k.val + l.val) := by
  by_cases hge : n ≤ k.val + l.val
  · have hlt : k.val + l.val - n < n := by have := k.isLt; have := l.isLt; omega
    rw [finSum_eq_single ⟨k.val + l.val - n, hlt⟩]
    · have h1 : ¬ (k.val + l.val = k.val + l.val - n) := by have := k.isLt; omega
      have h2 : k.val + l.val = n + (k.val + l.val - n) := by omega
      simp only [eq_true hge, eq_false h1, eq_true h2, ↓reduceIte, Int.neg_mul]
    · intro i hi
      have hne : i.val ≠ k.val + l.val - n := fun h0 => hi (Fin.ext h0)
      have h1 : ¬ (k.val + l.val = i.val) := by have := i.isLt; omega
      have h2 : ¬ (k.val + l.val = n + i.val) := by omega
      simp only [eq_false h1, eq_false h2, ↓reduceIte, Int.zero_mul]
  · have hlt : k.val + l.val < n := by omega
    rw [finSum_eq_single ⟨k.val + l.val, hlt⟩]
    · simp [hge]
    · intro i hi
      have hne : i.val ≠ k.val + l.val := fun h0 => hi (Fin.ext h0)
      have h1 : ¬ (k.val + l.val = i.val) := fun h0 => hne h0.symm
      have h2 : ¬ (k.val + l.val = n + i.val) := by omega
      simp only [eq_false h1, eq_false h2, ↓reduceIte, Int.zero_mul]

/-- **`evalAt_mulNegacyclic`**: `a(w) b(w) = (a * b)(w) + (w^n + 1) * wrap(w)` over `Z`, for every integer `w`.
    Hence modulo any `q` dividing `w^n + 1` (the NTT evaluation points) the slot of a negacyclic product is the
    product of the slots. -/
theorem evalAt_mulNegacyclic {n : Nat} (w : Int) (a b : Fin n → Int) :
    evalAt w a * evalAt w b = evalAt w (mulNegacyclic a b) + (w ^ n + 1) * wrapPart w a b := by
  -- Left side as a double sum of `a_k b_l w^(k+l)`.
  have hL : evalAt w a * evalAt w b
      = finSum fun k : Fin n => finSum fun l : Fin n => a k * b l * w ^ (k.val + l.val) := by
    unfold evalAt
    rw [← finSum_mul_right]
    apply finSum_congr
    intro k
    rw [← finSum_mul_left]
    apply finSum_congr
    intro l
    rw [Int.pow_add, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (w ^ k.val) (b l)]
  -- The product's evaluation, summed over `(k, l)` first.
  have hR : evalAt w (mulNegacyclic a b)
      = finSum fun k : Fin n => finSum fun l : Fin n =>
          if n ≤ k.val + l.val then -(a k * b l * w ^ (k.val + l.val - n))
          else a k * b l * w ^ (k.val + l.val) := by
    unfold evalAt mulNegacyclic
    have step1 : (finSum fun i : Fin n =>
          (finSum fun k : Fin n => finSum fun l : Fin n =>
            if k.val + l.val = i.val then a k * b l
            else if k.val + l.val = n + i.val then -(a k * b l) else 0) * w ^ i.val)
        = finSum fun i : Fin n => finSum fun k : Fin n => finSum fun l : Fin n =>
            (if k.val + l.val = i.val then a k * b l
             else if k.val + l.val = n + i.val then -(a k * b l) else 0) * w ^ i.val := by
      apply finSum_congr
      intro i
      rw [← finSum_mul_right]
      apply finSum_congr
      intro k
      rw [← finSum_mul_right]
    rw [step1, finSum_comm]
    apply finSum_congr
    intro k
    rw [finSum_comm]
    apply finSum_congr
    intro l
    exact eval_term w (a k * b l) k l
  rw [hL, hR]
  unfold wrapPart
  rw [← finSum_mul_left, ← finSum_add]
  apply finSum_congr
  intro k
  rw [← finSum_mul_left, ← finSum_add]
  apply finSum_congr
  intro l
  by_cases hge : n ≤ k.val + l.val
  · have hsplit : w ^ (k.val + l.val) = w ^ n * w ^ (k.val + l.val - n) := by
      rw [← Int.pow_add]
      congr 1
      omega
    simp only [eq_true hge, ↓reduceIte]
    rw [hsplit, Int.add_mul, Int.one_mul, Int.mul_left_comm (a k * b l) (w ^ n)]
    omega
  · simp [hge]

/-- **`slot_phase`**: in one NTT slot, with `b_r = a_r s + p_r`, the client's
    `sum_r b_r h_r - (sum_r a_r h_r) s` is `sum_r p_r h_r`: the key cancels exactly. -/
theorem slot_phase {R : Nat} (s : Int) (a p h : Fin R → Int) :
    finSum (fun r : Fin R => (a r * s + p r) * h r) - finSum (fun r : Fin R => a r * h r) * s
      = finSum (fun r : Fin R => p r * h r) := by
  have hsplit : finSum (fun r : Fin R => (a r * s + p r) * h r)
      = finSum (fun r : Fin R => a r * h r * s) + finSum (fun r : Fin R => p r * h r) := by
    rw [← finSum_add]
    apply finSum_congr
    intro r
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm s (h r), ← Int.mul_assoc]
  rw [hsplit, finSum_mul_right]
  omega

/-! ## 4. Signed base-`2^8` gadget digits -/

/-- Low signed digit in `[-128, 127]`. -/
def digit0 (v : Int) : Int := (v + 128) % 256 - 128
/-- What remains after removing the low signed digit, divided by `2^8`. -/
def shift8 (v : Int) : Int := (v + 128) / 256

/-- The `k`-th signed digit (`signed_digits` in the Rust). -/
def gadgetDigit : Nat → Int → Int
  | 0, v => digit0 v
  | k + 1, v => gadgetDigit k (shift8 v)

theorem gadgetDigit_range (k : Nat) (v : Int) : -128 ≤ gadgetDigit k v ∧ gadgetDigit k v ≤ 127 := by
  induction k generalizing v with
  | zero => simp only [gadgetDigit, digit0]; omega
  | succ k ih => exact ih (shift8 v)

/-- Every centered `Q5` residue is below `2^39` in absolute value. -/
theorem h5_lt_two_pow_39 : (q5 - 1) / 2 < 2 ^ 39 := by decide

/-- Five signed digits reach `127 * (256^5 - 1) / 255`, which covers every centered `Q5` residue. -/
theorem h5_le_digit_range : (q5 - 1) / 2 = 385700385296 ∧ 385700385296 ≤ 127 * ((256 ^ 5 - 1) / 255) := by decide

/-- **`gadget_reconstruct`**: five signed digits rebuild every centered `Q5` residue (`|v| <= H5`). -/
theorem gadget_reconstruct (v : Int) (hlo : -385700385296 ≤ v) (hhi : v ≤ 385700385296) :
    gadgetDigit 0 v + 256 * gadgetDigit 1 v + 65536 * gadgetDigit 2 v + 16777216 * gadgetDigit 3 v
      + 4294967296 * gadgetDigit 4 v = v := by
  simp only [gadgetDigit, digit0, shift8]
  omega

/-- The same statement in the summation form `mask_phase_coeff` uses. -/
theorem gadget_reconstruct_sum (v : Int) (hlo : -385700385296 ≤ v) (hhi : v ≤ 385700385296) :
    finSum (fun k : Fin 5 => 256 ^ k.val * gadgetDigit k.val v) = v := by
  have h := gadget_reconstruct v hlo hhi
  simp only [finSum, rangeSum]
  simp
  omega

/-! ## 5. Decoding the mask and the final rounding -/

/-- Nearest multiple of `DELTA_RLWE` to a centered phase, by sign and magnitude as the client computes it. -/
def roundDeltaR (p : Int) : Int :=
  if 0 ≤ p then (p + 1363968) / 2727936 else -((-p + 1363968) / 2727936)

/-- Bound on the decoded mask error for an RLWE error radius `tau` and LWE dimension `D`
    (`ZcParams::mask_error_bound`). -/
def maskEps (tau D : Int) : Int := (tau + D + 2 + 2727935) / 2727936 + 1

/-- **`rlwe_decode_within`**: let `V` be the integer `sum_d S_d h_d[u]` (`|V| <= D * H5`), `eta` the RLWE error of
    that coefficient with `|eta| <= tau`, and `p` the centered representative of `DELTA_RLWE * V + eta` modulo
    `Q_RLWE` (so `p = DELTA_RLWE * V + eta - t * Q_RLWE` for some `t`). Then the decoded value differs from
    `V - t * Q5`, a representative of `V` modulo `Q5`, by at most `maskEps tau D`. -/
theorem rlwe_decode_within (D V eta t tau : Int) (hD : 0 ≤ D)
    (hV : -(385700385296 * D) ≤ V ∧ V ≤ 385700385296 * D)
    (heta : -tau ≤ eta ∧ eta ≤ tau) (htau : 2 * tau < 2104331932528386049)
    (hc : -1052165966264193024 ≤ 2727936 * V + eta - t * 2104331932528386049
      ∧ 2727936 * V + eta - t * 2104331932528386049 ≤ 1052165966264193024) :
    -maskEps tau D ≤ roundDeltaR (2727936 * V + eta - t * 2104331932528386049) - (V - t * 771400770593)
      ∧ roundDeltaR (2727936 * V + eta - t * 2104331932528386049) - (V - t * 771400770593) ≤ maskEps tau D := by
  have ht : -(D + 1) ≤ 2 * t ∧ 2 * t ≤ D + 1 := by omega
  unfold roundDeltaR maskEps
  split <;> omega

/-- **`zero_custodian_decrypt_exact`**: the client's whole decryption of one entry.

    `y` is the settled centered product entry and `V` the true `(S H)` integer, tied by the LWE identity
    `y + V = Delta * xw + ew (mod Q5)` (`hlwe`, with `m = Delta * xw`). The client decodes `vt` from the phase
    (`rlwe_decode_within`), forms the centered residue `c` of `y + vt` modulo `Q5`, and outputs
    `(c + Delta / 2) / Delta`. If the message is in the window, `|ew| <= Delta / 4 - 1` and the mask error bound is
    at most `Delta / 4`, the output is `xw`. -/
theorem zero_custodian_decrypt_exact (D V eta t tau y m ew xw delta half c k0 k : Int) (hD : 0 ≤ D)
    (hV : -(385700385296 * D) ≤ V ∧ V ≤ 385700385296 * D)
    (heta : -tau ≤ eta ∧ eta ≤ tau) (htau : 2 * tau < 2104331932528386049)
    (hc : -1052165966264193024 ≤ 2727936 * V + eta - t * 2104331932528386049
      ∧ 2727936 * V + eta - t * 2104331932528386049 ≤ 1052165966264193024)
    (hm : m = delta * xw) (hdelta : delta = 2 * half) (hpos : 0 < delta)
    (hwin : -(2 * 385700385296) ≤ 2 * m - delta ∧ 2 * m + delta ≤ 2 * 385700385296)
    (hew : -(delta - 4) ≤ 4 * ew ∧ 4 * ew ≤ delta - 4)
    (heps : 4 * maskEps tau D ≤ delta)
    (hlwe : y + V = m + ew + 771400770593 * k0)
    (hcent : c = y + roundDeltaR (2727936 * V + eta - t * 2104331932528386049) - 771400770593 * k)
    (hcr : -385700385296 ≤ c ∧ c ≤ 385700385296) :
    (c + half) / delta = xw := by
  have hdec := rlwe_decode_within D V eta t tau hD hV heta htau hc
  generalize roundDeltaR (2727936 * V + eta - t * 2104331932528386049) = vt at hdec hcent
  generalize maskEps tau D = eps at hdec heps
  -- The two centered values differ by a multiple of `Q5` smaller than `Q5`.
  have hk : c = m + ew + (vt - (V - t * 771400770593)) := by omega
  have hsmall : 0 ≤ ew + (vt - (V - t * 771400770593)) + half
      ∧ ew + (vt - (V - t * 771400770593)) + half < delta := by omega
  have hform : c + half = (ew + (vt - (V - t * 771400770593)) + half) + delta * xw := by
    rw [hk, hm]; omega
  rw [hform, Int.add_mul_ediv_left _ _ (by omega : delta ≠ 0), Int.ediv_eq_zero_of_lt hsmall.1 hsmall.2]
  omega

/-- Hoeffding radius of the shipped profiles for up to `2^24` decrypted coefficients per call at failure `2^-64`
    (`bits = 1 + 64 + 24`), errors in `[-2^13, 2^13]` against digits in `[-128, 127]`. -/
def tauStd128 : Nat := 84334953510
def tauEv80 : Nat := 46192156424

/-- `tau^2 >= 2 * 0.6931472 * bits * B^2 * (D * 5 * n * 128^2)` for `Standard128` (`D = 2560`, `n = 4096`). -/
theorem std128_tau_sq :
    2 * 6931472 * 89 * 8192 ^ 2 * (2560 * 5 * 4096 * 128 ^ 2) ≤ tauStd128 ^ 2 * 10 ^ 7 := by decide

/-- The same for `Everyday80` (`D = 1536`, `n = 2048`). -/
theorem ev80_tau_sq :
    2 * 6931472 * 89 * 8192 ^ 2 * (1536 * 5 * 2048 * 128 ^ 2) ≤ tauEv80 ^ 2 * 10 ^ 7 := by decide

/-- **`std128_mask_budget`**: the decoded mask error is at most `30917 <= 2^17 / 4`. -/
theorem std128_mask_budget : maskEps 84334953510 2560 = 30917 ∧ 4 * maskEps 84334953510 2560 ≤ 2 ^ 17 := by
  decide

/-- **`ev80_mask_budget`**: the decoded mask error is at most `16935 <= 2^17 / 4`. -/
theorem ev80_mask_budget : maskEps 46192156424 1536 = 16935 ∧ 4 * maskEps 46192156424 1536 ≤ 2 ^ 17 := by
  decide

/-! ## 6. Verify before decrypt: the client's reaction -/

/-- What the miner observes of the client after sending the answer `C` to the mask relation `C = A B` in one NTT slot
    (`A`: the uploaded ciphertext components, `B`: the public hint): nothing unless the public Freivalds check under
    the probe `v` passes, and otherwise the decryption of `C` under the client's secret. -/
def maskReaction {Sec Out : Type} {p m l n : Nat} [NeZero p] (dec : Sec → DarkPouw.Mat (Fin p) m n → Out)
    (sec : Sec) (A : DarkPouw.Mat (Fin p) m l) (B : DarkPouw.Mat (Fin p) l n) (C : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) :
    Option Out :=
  if freivaldsAccept A B C v then some (dec sec C) else none

theorem allFin_intro : ∀ (m : Nat) (f : Fin m → Bool), (∀ i, f i = true) → allFin m f = true
  | 0, _, _ => rfl
  | m + 1, f, h => by
    show (f ⟨0, Nat.zero_lt_succ m⟩ && allFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = true
    rw [h, allFin_intro m _ (fun i => h _)]
    rfl

/-- The honest answer passes under every probe. -/
theorem freivaldsAccept_honest {p m l n : Nat} [NeZero p] (A : DarkPouw.Mat (Fin p) m l) (B : DarkPouw.Mat (Fin p) l n)
    (v : Fin n → Fin p) : freivaldsAccept A B (A * B) v = true := by
  unfold freivaldsAccept
  apply allFin_intro
  intro i
  apply _root_.decide_eq_true
  exact (matVec_assoc A B v i).symm

/-- A rejected answer produces no reaction, whatever the secret and whatever the decryption would have been. -/
theorem mask_reaction_none_of_reject {Sec Out : Type} {p m l n : Nat} [NeZero p]
    (dec : Sec → DarkPouw.Mat (Fin p) m n → Out) (sec : Sec) (A : DarkPouw.Mat (Fin p) m l) (B : DarkPouw.Mat (Fin p) l n)
    (C : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) (hrej : freivaldsAccept A B C v = false) :
    maskReaction dec sec A B C v = none := by
  unfold maskReaction
  rw [hrej]
  rfl

/-- The honest answer is decrypted under every probe: the reaction is the decryption of `A B`. -/
theorem mask_reaction_of_honest {Sec Out : Type} {p m l n : Nat} [NeZero p]
    (dec : Sec → DarkPouw.Mat (Fin p) m n → Out) (sec : Sec) (A : DarkPouw.Mat (Fin p) m l) (B : DarkPouw.Mat (Fin p) l n)
    (v : Fin n → Fin p) : maskReaction dec sec A B (A * B) v = some (dec sec (A * B)) := by
  unfold maskReaction
  rw [freivaldsAccept_honest]
  rfl

/-- The probes under which the client reacts to `C` at all: a property of `(A, B, C, v)`, the same for every
    secret and every decryption function. -/
theorem mask_reaction_isSome_iff {Sec Out : Type} {p m l n : Nat} [NeZero p]
    (dec : Sec → DarkPouw.Mat (Fin p) m n → Out) (sec : Sec) (A : DarkPouw.Mat (Fin p) m l) (B : DarkPouw.Mat (Fin p) l n)
    (C : DarkPouw.Mat (Fin p) m n) (v : Fin n → Fin p) :
    (maskReaction dec sec A B C v).isSome = freivaldsAccept A B C v := by
  unfold maskReaction
  cases freivaldsAccept A B C v <;> rfl

/-- **`mask_wrong_answer_accept_count`**: a miner answer that differs from `A B` anywhere, however it was chosen
    (the choice `adv` may depend on the client's secret), makes the client react under at most `q^(n-1)` of the
    `q^n` probes, for the shipped modulus `q = Q_RLWE`. The count is over probes only; no secret enters it. -/
theorem mask_wrong_answer_accept_count {Sec Out : Type} {m l n : Nat} [NeZero qRlwe]
    (dec : Sec → DarkPouw.Mat (Fin qRlwe) m n → Out) (A : DarkPouw.Mat (Fin qRlwe) m l) (B : DarkPouw.Mat (Fin qRlwe) l n)
    (adv : Sec → DarkPouw.Mat (Fin qRlwe) m n) (sec : Sec) (hne : ∃ i j, adv sec i j ≠ (A * B) i j) :
    vecCount qRlwe n (fun v => (maskReaction dec sec A B (adv sec) v).isSome) * qRlwe ≤ qRlwe ^ n := by
  have hfun : (fun v => (maskReaction dec sec A B (adv sec) v).isSome) = freivaldsAccept A B (adv sec) :=
    funext (fun v => mask_reaction_isSome_iff dec sec A B (adv sec) v)
  rw [hfun]
  exact freivalds_count_mul_le qRlwe_isPrime A B (adv sec) hne

/-- With the three independent probes the settlement draws, the wrong-answer acceptance fraction is at most
    `1 / q^3`. -/
theorem mask_wrong_answer_three_probes {m l n : Nat} [NeZero qRlwe]
    (A : DarkPouw.Mat (Fin qRlwe) m l) (B : DarkPouw.Mat (Fin qRlwe) l n) (C : DarkPouw.Mat (Fin qRlwe) m n)
    (hne : ∃ i j, C i j ≠ (A * B) i j) :
    (freivaldsErrProbK A B C 3).le ⟨1, qRlwe ^ 3⟩ :=
  public_freivalds_k_sound_ratProb qRlwe_isPrime A B C hne 3

theorem two_pow_182_lt_qRlwe_cube : 2 ^ 182 < qRlwe ^ 3 := by decide

end Hfhss.ZeroCustodian
