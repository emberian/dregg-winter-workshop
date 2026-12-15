/-!
# Wrap-free truncation over the two-plane modulus `p61 * m61` (`RnsTruncation.lean`)

Models `dark_nonlin::rns_trunc` and the three-custodian gate `Party::trunc_rns`. A value `x` with `|x| < 2^vb` is
held modulo `M = p61 * m61` (`p61 = 2^61 - 2^54 + 1`, `m61 = 2^61 - 1`). Each custodian pair expands from its seed a
mask `r = w - h`, `w ∈ [0, 2^K)`, `h = 2^(s-1)`, `d = 2^s = 2 h`, and its quotient `q = ⌊w / d⌋`; the custodians open
`xhat = x + r₁ + r₂ + r₃` in both planes and output `⌊(xhat + h) / d⌋ - (q₁ + q₂ + q₃)`.

1. **Mask parts** (`pair_mask_parts`): `r = d q + ρ` with `ρ ∈ [-h, h)` and `0 ≤ q`, `d q ≤ w`.
2. **Wrap-free** (`xhat_wrap_free`): with `h ≤ 2^K` and `2 (2^vb + 3 · 2^K) ≤ M`, `-M < 2 xhat < M`.
3. **The opening determines the integer** (`opening_determines`): two integers in `(-M/2, M/2)` with the same
   residues modulo `p61` and `m61` are equal (CRT through an explicit Bézout identity, `bezout`). So the opened
   residue pair is a bijective image of `xhat` on the support, and the Rust centered lift `crt_centered` returns it.
4. **Output** (`trunc_output`): the output equals `⌊(x + ρ₁ + ρ₂ + ρ₃ + h) / d⌋`.
5. **Error** (`trunc_error_bound`): `-2 d < d y - x < 2 d`.
6. **Privacy** (`opening_l1`, `opening_stat_dist`): a single custodian misses one mask, uniform on an interval of
   `2^K` integers. The law of its view of `xhat` given input `x` is the uniform law on `[x + c - h, x + c - h + 2^K)`
   (`c` the two masks it knows). Over any window containing both supports, the `l1` distance of the laws for `x`
   and `x'`, counted in units of `2^-K`, is exactly `2 min(|x - x'|, 2^K)`; the statistical distance is half of it,
   `min(|x - x'|, 2^K) / 2^K < 2^(vb + 1 - K)`. `opening_stat_dist_deployed`: at the deployed `K = 119` and `vb ≤ 48`
   that is below `2^-70`, i.e. `2^70 · l1 < 2 · 2^K`.

7. **CRT gap** (`crt_gap`): an integer in `(-M/2, M/2)` that is `0` modulo `p61` and `δ ≠ 0` modulo `m61`,
   `|δ| ≤ 4`, is at least `2^119` in size (eight kernel-checked constants).
8. **Range check** (`range_rns_sound`, `Party::range_check_rns`): if the output of the truncation of `w + 2^k` by
   `2^k` (`k ≥ 3`) is in `{0, …, 3}` modulo both primes, the two residues name the same integer, the output is that
   integer, and `w` is congruent modulo `M` to an integer in `[-3 · 2^k + 3, 4 · 2^k)`, for any `w`.

Every statement is over `Int` with `d`, `h`, `K`, `vb` as parameters; `p61`, `m61` are the deployed primes.
-/

namespace Hfhss
namespace RnsTruncation

def p61 : Int := 2 ^ 61 - 2 ^ 54 + 1
def m61 : Int := 2 ^ 61 - 1
def M : Int := p61 * m61

/-- `p61 · u + m61 · v = 1`: the primes are coprime (kernel-checked numerals). -/
theorem bezout : p61 * 334573299376104613 + m61 * (-331959445474728796) = 1 := by decide

/-- CRT: a common multiple of `p61` and `m61` is a multiple of `M`. -/
theorem dvd_M_of_dvd_both (t : Int) (hp : p61 ∣ t) (hm : m61 ∣ t) : M ∣ t := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hm
  refine ⟨334573299376104613 * b + (-331959445474728796) * a, ?_⟩
  have e : t = t * (p61 * 334573299376104613 + m61 * (-331959445474728796)) := by rw [bezout, Int.mul_one]
  calc t = t * (p61 * 334573299376104613 + m61 * (-331959445474728796)) := e
    _ = p61 * 334573299376104613 * t + m61 * (-331959445474728796) * t := by
        rw [Int.mul_add, Int.mul_comm t, Int.mul_comm t]
    _ = p61 * 334573299376104613 * (m61 * b) + m61 * (-331959445474728796) * (p61 * a) := by
        rw [← hb]; rw [← ha]
    _ = M * (334573299376104613 * b + (-331959445474728796) * a) := by
        simp only [M, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]

theorem M_pos : 0 < M := by decide

theorem dvd_sub_of_emod_eq {v w p : Int} (h : v % p = w % p) : p ∣ v - w := by
  refine ⟨v / p - w / p, ?_⟩
  have h1 := Int.mul_ediv_add_emod v p
  have h2 := Int.mul_ediv_add_emod w p
  rw [Int.mul_sub]; omega

theorem emod_eq_of_dvd_sub {a b m : Int} (h : m ∣ a - b) : a % m = b % m := by
  obtain ⟨t, ht⟩ := h
  have e : a = b + m * t := by omega
  rw [e, Int.add_mul_emod_self_left]

theorem two_pow_mono (m n : Nat) (h : m ≤ n) : (2 : Int) ^ m ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  have e1 : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by simp
  have e2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  rw [← e1, ← e2]; exact Int.ofNat_le.mpr this

/-- **The opening determines the integer.** Two integers in `(-M/2, M/2)` with equal residues modulo both primes
    are equal. -/
theorem opening_determines (v v' : Int) (hv : -M < 2 * v ∧ 2 * v < M) (hv' : -M < 2 * v' ∧ 2 * v' < M)
    (hp : v % p61 = v' % p61) (hm : v % m61 = v' % m61) : v = v' := by
  have hp' : p61 ∣ v - v' := dvd_sub_of_emod_eq hp
  have hm' : m61 ∣ v - v' := dvd_sub_of_emod_eq hm
  obtain ⟨k, hk⟩ := dvd_M_of_dvd_both (v - v') hp' hm'
  have hM := M_pos
  -- `|v - v'| < M` forces `k = 0`.
  rcases Int.lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : M * k ≤ -M := by
      have : k ≤ -1 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hM)
      simpa using this
    omega
  · subst hk0; simp at hk; omega
  · have : M ≤ M * k := by
      have : 1 ≤ k := by omega
      have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hM)
      simpa using this
    omega

/-- **Mask parts.** `w ∈ [0, 2^K)` (the low `K` bits of a pair-seed word), `r = w - h`, `q = ⌊w / d⌋`: then
    `r = d q + ρ` with `ρ = r - d q ∈ [-h, h)`, `0 ≤ q` and `d q ≤ w`. -/
theorem pair_mask_parts (h w : Int) (hh : 0 < h) (hw : 0 ≤ w) :
    let d := 2 * h; let q := w / d; let ρ := (w - h) - d * q
    (-h ≤ ρ ∧ ρ < h ∧ 0 ≤ q ∧ d * q ≤ w) := by
  intro d q ρ
  have hd : 0 < d := by omega
  have h1 : d * q ≤ w := Int.mul_ediv_self_le (by omega)
  have h2 : w < d * q + d := by have := Int.lt_mul_ediv_self_add (x := w) hd; omega
  have h3 : 0 ≤ q := Int.ediv_nonneg hw (by omega)
  omega

/-- **Wrap-free.** With `|x| < 2^vb`, each mask `r_i ∈ [-h, 2^K - h)`, `0 < h ≤ 2^K` and
    `2 (2^vb + 3 · 2^K) ≤ M`, the opened sum lies in `(-M/2, M/2)`. -/
theorem xhat_wrap_free (vb K : Nat) (h x r₁ r₂ r₃ : Int) (hh : 0 < h) (hhK : h ≤ 2 ^ K)
    (hwf : 2 * (2 ^ vb + 3 * 2 ^ K) ≤ M) (hx : -2 ^ vb < x ∧ x < 2 ^ vb)
    (h₁ : -h ≤ r₁ ∧ r₁ < 2 ^ K - h) (h₂ : -h ≤ r₂ ∧ r₂ < 2 ^ K - h) (h₃ : -h ≤ r₃ ∧ r₃ < 2 ^ K - h) :
    -M < 2 * (x + r₁ + r₂ + r₃) ∧ 2 * (x + r₁ + r₂ + r₃) < M := by
  omega

/-- The deployed parameters satisfy the wrap-free hypothesis for every `vb ≤ 58`: `2 (2^vb + 3 · 2^119) ≤ M`. -/
theorem wrap_free_deployed (vb : Nat) (hvb : vb ≤ 58) : 2 * ((2 : Int) ^ vb + 3 * 2 ^ 119) ≤ M := by
  have h58 : (2 : Int) ^ vb ≤ 2 ^ 58 := two_pow_mono _ _ hvb
  have : 2 * ((2 : Int) ^ 58 + 3 * 2 ^ 119) ≤ M := by decide
  omega

/-- The same for `vb ≤ 66`, the bound of the wrap-count stage in `threshold_decrypt.rs`
    (`mpc_round_authenticated_phase`) over every `q` that `ThresholdDecryptParams::new` accepts: it truncates at
    `s_w = wrap_shift ≤ 61` with `vb_w = s_w + 5`. For `Q5` and `Q_PT6`, `vb_w ≤ 58` and [`wrap_free_deployed`] is
    enough; only `q > 2^53 / 50` goes above it. Covers the no-wrap hypothesis only; the stage's input bound and its result
    are not stated here. -/
theorem wrap_free_wrap_stage (vb : Nat) (hvb : vb ≤ 66) : 2 * ((2 : Int) ^ vb + 3 * 2 ^ 119) ≤ M := by
  have h66 : (2 : Int) ^ vb ≤ 2 ^ 66 := two_pow_mono _ _ hvb
  have : 2 * ((2 : Int) ^ 66 + 3 * 2 ^ 119) ≤ M := by decide
  omega

/-- One more mask bit breaks it: `2 (2^48 + 3 · 2^120) > M`. -/
theorem wrap_free_fails_at_120 : M < 2 * ((2 : Int) ^ 48 + 3 * 2 ^ 120) := by decide

/-- **Output.** With `r_i = d q_i + ρ_i`, the gate's output `⌊(xhat + h) / d⌋ - Σ q_i` is
    `⌊(x + Σ ρ_i + h) / d⌋`. -/
theorem trunc_output (d h x q₁ q₂ q₃ ρ₁ ρ₂ ρ₃ : Int) (hd : 0 < d) :
    (x + (d * q₁ + ρ₁) + (d * q₂ + ρ₂) + (d * q₃ + ρ₃) + h) / d - (q₁ + q₂ + q₃)
      = (x + ρ₁ + ρ₂ + ρ₃ + h) / d := by
  have e : x + (d * q₁ + ρ₁) + (d * q₂ + ρ₂) + (d * q₃ + ρ₃) + h
      = (x + ρ₁ + ρ₂ + ρ₃ + h) + (q₁ + q₂ + q₃) * d := by
    simp only [Int.add_mul, Int.mul_comm d]; omega
  rw [e, Int.add_mul_ediv_right _ _ (by omega)]
  omega

/-- **Error.** For `d = 2 h` and `ρ_i ∈ [-h, h)`, `y = ⌊(x + Σ ρ_i + h) / d⌋` satisfies `-2 d < d y - x < 2 d`:
    the output is within two units of `x / d`. -/
theorem trunc_error_bound (h x ρ₁ ρ₂ ρ₃ : Int) (hh : 0 < h)
    (h₁ : -h ≤ ρ₁ ∧ ρ₁ < h) (h₂ : -h ≤ ρ₂ ∧ ρ₂ < h) (h₃ : -h ≤ ρ₃ ∧ ρ₃ < h) :
    let y := (x + ρ₁ + ρ₂ + ρ₃ + h) / (2 * h)
    (-(2 * (2 * h)) < 2 * h * y - x ∧ 2 * h * y - x < 2 * (2 * h)) := by
  intro y
  simp only [y]
  have hd : 0 < 2 * h := by omega
  have l := Int.mul_ediv_self_le (x := x + ρ₁ + ρ₂ + ρ₃ + h) (k := 2 * h) (by omega)
  have u := Int.lt_mul_ediv_self_add (x := x + ρ₁ + ρ₂ + ρ₃ + h) hd
  omega

/-- The full gate, composed: in-range masks from pair-seed words, the wrap-free opening, and the output within two
    units of `x / d`. -/
theorem trunc_sound (vb K : Nat) (h x w₁ w₂ w₃ : Int) (hh : 0 < h) (hhK : h ≤ 2 ^ K)
    (hwf : 2 * (2 ^ vb + 3 * 2 ^ K) ≤ M) (hx : -2 ^ vb < x ∧ x < 2 ^ vb)
    (hw₁ : 0 ≤ w₁ ∧ w₁ < 2 ^ K) (hw₂ : 0 ≤ w₂ ∧ w₂ < 2 ^ K) (hw₃ : 0 ≤ w₃ ∧ w₃ < 2 ^ K) :
    let xhat := x + (w₁ - h) + (w₂ - h) + (w₃ - h)
    let y := (xhat + h) / (2 * h) - (w₁ / (2 * h) + w₂ / (2 * h) + w₃ / (2 * h))
    (-M < 2 * xhat ∧ 2 * xhat < M) ∧ -(2 * (2 * h)) < 2 * h * y - x ∧ 2 * h * y - x < 2 * (2 * h) := by
  intro xhat y
  have p₁ := pair_mask_parts h w₁ hh hw₁.1
  have p₂ := pair_mask_parts h w₂ hh hw₂.1
  have p₃ := pair_mask_parts h w₃ hh hw₃.1
  simp only at p₁ p₂ p₃
  refine ⟨xhat_wrap_free vb K h x _ _ _ hh hhK hwf hx (by omega) (by omega) (by omega), ?_⟩
  have hy : y = (x + ((w₁ - h) - 2 * h * (w₁ / (2 * h))) + ((w₂ - h) - 2 * h * (w₂ / (2 * h)))
      + ((w₃ - h) - 2 * h * (w₃ / (2 * h))) + h) / (2 * h) := by
    have := trunc_output (2 * h) h x (w₁ / (2 * h)) (w₂ / (2 * h)) (w₃ / (2 * h))
      ((w₁ - h) - 2 * h * (w₁ / (2 * h))) ((w₂ - h) - 2 * h * (w₂ / (2 * h))) ((w₃ - h) - 2 * h * (w₃ / (2 * h)))
      (by omega)
    have e : xhat = x + (2 * h * (w₁ / (2 * h)) + ((w₁ - h) - 2 * h * (w₁ / (2 * h))))
        + (2 * h * (w₂ / (2 * h)) + ((w₂ - h) - 2 * h * (w₂ / (2 * h))))
        + (2 * h * (w₃ / (2 * h)) + ((w₃ - h) - 2 * h * (w₃ / (2 * h)))) := by simp only [xhat]; omega
    simp only [y]; rw [e]; exact this
  rw [hy]
  exact trunc_error_bound h x _ _ _ hh ⟨p₁.1, p₁.2.1⟩ ⟨p₂.1, p₂.2.1⟩ ⟨p₃.1, p₃.2.1⟩

/-! ## Privacy: the `l1` distance of two shifted uniform laws -/

/-- `Σ_{j < n} f (lo + j)`. -/
def isum (f : Int → Nat) (lo : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => isum f lo n + f (lo + n)

theorem isum_add (f g : Int → Nat) (lo : Int) (n : Nat) :
    isum (fun v => f v + g v) lo n = isum f lo n + isum g lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, ih]; omega

theorem isum_congr (f g : Int → Nat) (lo : Int) (n : Nat) (hfg : ∀ v, f v = g v) : isum f lo n = isum g lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, ih, hfg]

/-- Indicator of the integer interval `[u, w)`. -/
def ind (u w v : Int) : Nat := if u ≤ v ∧ v < w then 1 else 0

/-- The number of points of `[u, w)` in the window `[lo, lo + n)`. -/
theorem isum_ind (u w lo : Int) (n : Nat) :
    (isum (ind u w) lo n : Int) = max 0 (min w (lo + n) - max u lo) := by
  induction n with
  | zero => simp only [isum]; omega
  | succ n ih =>
    simp only [isum, ind]
    split <;> simp only [Int.natCast_add, ih] <;> omega

/-- The law (scaled by its support size `N`) of `a + U`, `U` uniform on `[0, N)`. -/
def law (a : Int) (N : Nat) : Int → Nat := ind a (a + N)

/-- `|m - n|` on `Nat`. -/
def adiff (m n : Nat) : Nat := (m - n) + (n - m)

/-- `l1` distance of two laws over the window `[lo, lo + n)`, in units of `1 / N`. -/
def l1 (f g : Int → Nat) (lo : Int) (n : Nat) : Nat := isum (fun v => adiff (f v) (g v)) lo n

/-- **Shifted uniform laws.** Over any window that contains both supports, the `l1` distance between the uniform
    laws on `[a, a + N)` and `[b, b + N)` is `2 min(|a - b|, N)` (in units of `1 / N`); their statistical distance is
    `min(|a - b|, N) / N`. -/
theorem l1_shift (a b lo : Int) (N n : Nat) (hlo : lo ≤ a ∧ lo ≤ b) (hhi : a + N ≤ lo + n ∧ b + N ≤ lo + n) :
    (l1 (law a N) (law b N) lo n : Int) = 2 * min (if a ≤ b then b - a else a - b) N := by
  -- Pointwise, `|1_A - 1_B| = 1_{A \ B} + 1_{B \ A}`, two intervals.
  have hpt : ∀ v, adiff (law a N v) (law b N v)
      = ind (min a b) (min (max a b) (min a b + N)) v + ind (max (min a b + N) (max a b)) (max a b + N) v := by
    intro v
    simp only [adiff, law, ind]
    split <;> split <;> split <;> split <;> omega
  unfold l1
  rw [isum_congr _ _ lo n hpt, isum_add, Int.natCast_add, isum_ind, isum_ind]
  split <;> omega

/-- **Privacy of the opening.** The custodian's view of `xhat` given input `x` is `x + c + U`, `c` the sum of the
    two masks it holds and `U = w - h` its missing mask, `w` uniform on `[0, 2^K)`. For inputs `|x|, |x'| < 2^vb`,
    over any window containing both supports, the `l1` distance of the two laws (units `2^-K`) is
    `2 |x - x'| < 2 · 2^(vb + 1)`: the statistical distance is below `2^(vb + 1) / 2^K`. -/
theorem opening_stat_dist (vb K : Nat) (h c x x' lo : Int) (n : Nat)
    (hx : -2 ^ vb < x ∧ x < 2 ^ vb) (hx' : -2 ^ vb < x' ∧ x' < 2 ^ vb)
    (hlo : lo ≤ x + c - h ∧ lo ≤ x' + c - h)
    (hhi : x + c - h + (2 ^ K : Nat) ≤ lo + n ∧ x' + c - h + (2 ^ K : Nat) ≤ lo + n) :
    (l1 (law (x + c - h) (2 ^ K)) (law (x' + c - h) (2 ^ K)) lo n : Int) < 2 * 2 ^ (vb + 1) := by
  rw [l1_shift _ _ lo (2 ^ K) n hlo hhi]
  have e : (2 : Int) ^ (vb + 1) = 2 * 2 ^ vb := by rw [Int.pow_succ, Int.mul_comm]
  split <;> omega

/-- **Deployed bound.** At `K = 119` and `vb ≤ 48` the statistical distance is below `2^-70`:
    `2^70 · l1 < 2 · 2^119`, i.e. `l1 / (2 · 2^119) < 2^-70`. -/
theorem opening_stat_dist_deployed (vb : Nat) (hvb : vb ≤ 48) (h c x x' lo : Int) (n : Nat)
    (hx : -2 ^ vb < x ∧ x < 2 ^ vb) (hx' : -2 ^ vb < x' ∧ x' < 2 ^ vb)
    (hlo : lo ≤ x + c - h ∧ lo ≤ x' + c - h)
    (hhi : x + c - h + (2 ^ 119 : Nat) ≤ lo + n ∧ x' + c - h + (2 ^ 119 : Nat) ≤ lo + n) :
    2 ^ 70 * (l1 (law (x + c - h) (2 ^ 119)) (law (x' + c - h) (2 ^ 119)) lo n : Int) < 2 * 2 ^ 119 := by
  have hb := opening_stat_dist vb 119 h c x x' lo n hx hx' hlo hhi
  have h49 : (2 : Int) ^ (vb + 1) ≤ 2 ^ 49 := two_pow_mono _ _ (by omega)
  have : (2 : Int) ^ 70 * (2 * 2 ^ 49) = 2 * 2 ^ 119 := by decide
  have hl : (0 : Int) ≤ (l1 (law (x + c - h) (2 ^ 119)) (law (x' + c - h) (2 ^ 119)) lo n : Int) :=
    Int.natCast_nonneg _
  have hm : (2 : Int) ^ 70 * (l1 (law (x + c - h) (2 ^ 119)) (law (x' + c - h) (2 ^ 119)) lo n : Int)
      < 2 ^ 70 * (2 * 2 ^ 49) :=
    Int.mul_lt_mul_of_pos_left (by omega) (by decide)
  omega

/-- The bound is tight in the parameter: two inputs `2^vb - 1` apart that both sit in range give `l1` exactly
    `2 (2^vb - 1)` (so the statistical distance grows with `vb` and is not a constant). -/
theorem opening_stat_dist_attained (vb K : Nat) (h c lo : Int) (n : Nat) (hvbK : vb ≤ K)
    (hlo : lo ≤ c - h) (hhi : (2 ^ vb - 1 : Int) + c - h + (2 ^ K : Nat) ≤ lo + n) (hv : 1 ≤ (2 : Int) ^ vb) :
    (l1 (law (0 + c - h) (2 ^ K)) (law ((2 ^ vb - 1) + c - h) (2 ^ K)) lo n : Int) = 2 * (2 ^ vb - 1) := by
  have hK : (2 : Int) ^ vb ≤ ((2 ^ K : Nat) : Int) := by
    rw [Int.natCast_pow]; exact two_pow_mono _ _ hvbK
  rw [l1_shift _ _ lo (2 ^ K) n ⟨by omega, by omega⟩ ⟨by omega, hhi⟩]
  split <;> omega

/-! ## Range check over both planes (`Party::range_check_rns`) -/

/-- **CRT gap.** An integer in `(-M/2, M/2)` that is `0` modulo `p61` and `δ ≠ 0` modulo `m61`, `|δ| ≤ 4`, has
    size at least `2^119`: the per-plane values of a two-plane polynomial check with roots in `{0, …, 4}` can disagree
    only on huge integers. -/
theorem crt_gap (z δ : Int) (hδ : -4 ≤ δ ∧ δ ≤ 4 ∧ δ ≠ 0) (hp : z % p61 = 0) (hm : z % m61 = δ % m61)
    (hz : -M < 2 * z ∧ 2 * z < M) : 2 ^ 119 ≤ z ∨ z ≤ -2 ^ 119 := by
  have : δ = -4 ∨ δ = -3 ∨ δ = -2 ∨ δ = -1 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 := by omega
  rcases this with hd | hd | hd | hd | hd | hd | hd | hd
  · subst hd
    have hc : (2213588141509953646993594544714247531 : Int) % p61 = 0 ∧ (2213588141509953646993594544714247531 : Int) % m61 = (-4 : Int) % m61 ∧
        -M < 2 * (2213588141509953646993594544714247531 : Int) ∧ 2 * (2213588141509953646993594544714247531 : Int) < M := by decide
    have := opening_determines z (2213588141509953646993594544714247531) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (-2296339100071073417708553093212138991 : Int) % p61 = 0 ∧ (-2296339100071073417708553093212138991 : Int) % m61 = (-3 : Int) % m61 ∧
        -M < 2 * (-2296339100071073417708553093212138991 : Int) ∧ 2 * (-2296339100071073417708553093212138991 : Int) < M := by decide
    have := opening_determines z (-2296339100071073417708553093212138991) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (-1530892733380715611805702062141425994 : Int) % p61 = 0 ∧ (-1530892733380715611805702062141425994 : Int) % m61 = (-2 : Int) % m61 ∧
        -M < 2 * (-1530892733380715611805702062141425994 : Int) ∧ 2 * (-1530892733380715611805702062141425994 : Int) < M := by decide
    have := opening_determines z (-1530892733380715611805702062141425994) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (-765446366690357805902851031070712997 : Int) % p61 = 0 ∧ (-765446366690357805902851031070712997 : Int) % m61 = (-1 : Int) % m61 ∧
        -M < 2 * (-765446366690357805902851031070712997 : Int) ∧ 2 * (-765446366690357805902851031070712997 : Int) < M := by decide
    have := opening_determines z (-765446366690357805902851031070712997) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (765446366690357805902851031070712997 : Int) % p61 = 0 ∧ (765446366690357805902851031070712997 : Int) % m61 = (1 : Int) % m61 ∧
        -M < 2 * (765446366690357805902851031070712997 : Int) ∧ 2 * (765446366690357805902851031070712997 : Int) < M := by decide
    have := opening_determines z (765446366690357805902851031070712997) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (1530892733380715611805702062141425994 : Int) % p61 = 0 ∧ (1530892733380715611805702062141425994 : Int) % m61 = (2 : Int) % m61 ∧
        -M < 2 * (1530892733380715611805702062141425994 : Int) ∧ 2 * (1530892733380715611805702062141425994 : Int) < M := by decide
    have := opening_determines z (1530892733380715611805702062141425994) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (2296339100071073417708553093212138991 : Int) % p61 = 0 ∧ (2296339100071073417708553093212138991 : Int) % m61 = (3 : Int) % m61 ∧
        -M < 2 * (2296339100071073417708553093212138991 : Int) ∧ 2 * (2296339100071073417708553093212138991 : Int) < M := by decide
    have := opening_determines z (2296339100071073417708553093212138991) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide
  · subst hd
    have hc : (-2213588141509953646993594544714247531 : Int) % p61 = 0 ∧ (-2213588141509953646993594544714247531 : Int) % m61 = (4 : Int) % m61 ∧
        -M < 2 * (-2213588141509953646993594544714247531 : Int) ∧ 2 * (-2213588141509953646993594544714247531 : Int) < M := by decide
    have := opening_determines z (-2213588141509953646993594544714247531) hz ⟨hc.2.2.1, hc.2.2.2⟩ (by rw [hp, hc.1]) (by rw [hm, hc.2.1])
    subst this; decide

/-- **Range check soundness.** `d = 2h = 2^k` with `k ≥ 3`; masks `r_i = w_i - h` from words `w_i ∈ [0, 2^119)`;
    `xhat` is the centered lift of the opening of `w + d + Σ r_i` (`xhat ≡ w + d + Σ r_i (mod M)`); the output
    `y = ⌊(xhat + h)/d⌋ - Σ ⌊w_i / d⌋` is `i` modulo `p61` and `i'` modulo `m61` for `i, i' ∈ {0, …, 3}`. Then
    `i = i'`, `y = i`, and `w` is congruent modulo `M` to an integer in `[-3 d + 3, 4 d)`. No assumption on `w`. -/
theorem range_rns_sound (k : Nat) (hk : 3 ≤ k) (h w xhat w₁ w₂ w₃ i i' : Int) (hh : h = 2 ^ (k - 1))
    (hw₁ : 0 ≤ w₁ ∧ w₁ < 2 ^ 119) (hw₂ : 0 ≤ w₂ ∧ w₂ < 2 ^ 119) (hw₃ : 0 ≤ w₃ ∧ w₃ < 2 ^ 119)
    (hx : -M < 2 * xhat ∧ 2 * xhat ≤ M) (hmod : M ∣ xhat - (w + 2 * h + (w₁ - h) + (w₂ - h) + (w₃ - h)))
    (hi : 0 ≤ i ∧ i ≤ 3) (hi' : 0 ≤ i' ∧ i' ≤ 3)
    (hyp : ((xhat + h) / (2 * h) - (w₁ / (2 * h) + w₂ / (2 * h) + w₃ / (2 * h))) % p61 = i % p61)
    (hyq : ((xhat + h) / (2 * h) - (w₁ / (2 * h) + w₂ / (2 * h) + w₃ / (2 * h))) % m61 = i' % m61) :
    i = i' ∧ ∃ w', M ∣ w - w' ∧ -3 * (2 * h) + 3 ≤ w' ∧ w' < 4 * (2 * h) := by
  have h4 : (4 : Int) ≤ h := by
    have := two_pow_mono 2 (k - 1) (by omega); simp at this; omega
  have hd : 0 < 2 * h := by omega
  have hM : M = p61 * m61 := rfl
  have hMv : (2 : Int) ^ 121 < M ∧ M < 2 ^ 122 := by decide
  -- Size of y: |⌊(xhat + h)/d⌋| ≤ M / 8 + 1 and 0 ≤ Σ ⌊w_i / d⌋ < 3 · 2^119 / 8.
  obtain ⟨y, hy⟩ : ∃ y, y = (xhat + h) / (2 * h) - (w₁ / (2 * h) + w₂ / (2 * h) + w₃ / (2 * h)) := ⟨_, rfl⟩
  rw [← hy] at hyp hyq
  have l := Int.mul_ediv_self_le (x := xhat + h) (k := 2 * h) (by omega)
  have u := Int.lt_mul_ediv_self_add (x := xhat + h) hd
  have q₁ := pair_mask_parts h w₁ (by omega) hw₁.1
  have q₂ := pair_mask_parts h w₂ (by omega) hw₂.1
  have q₃ := pair_mask_parts h w₃ (by omega) hw₃.1
  simp only at q₁ q₂ q₃
  obtain ⟨c, hc⟩ : ∃ c, c = (xhat + h) / (2 * h) := ⟨_, rfl⟩
  rw [← hc] at hy l u
  have b8 : 8 * c ≤ M / 2 + 8 ∧ -(M / 2) - 8 ≤ 8 * c := by
    constructor
    · rcases Int.lt_or_le c 1 with hc1 | hc1
      · omega
      · have m1 : 8 * (c - 1) ≤ 2 * h * (c - 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have e : 2 * h * (c - 1) = 2 * h * c - 2 * h := by rw [Int.mul_sub, Int.mul_one]
        omega
    · rcases Int.lt_or_le c 0 with hc1 | hc1
      · have m1 : 2 * h * (c + 1) ≤ 8 * (c + 1) := Int.mul_le_mul_of_nonpos_right (by omega) (by omega)
        have e : 2 * h * (c + 1) = 2 * h * c + 2 * h := by rw [Int.mul_add, Int.mul_one]
        omega
      · omega
  have bq : ∀ wj : Int, 0 ≤ wj ∧ wj < 2 ^ 119 → 8 * (wj / (2 * h)) < 2 ^ 119 ∧ 0 ≤ wj / (2 * h) := by
    intro wj hwj
    have p := pair_mask_parts h wj (by omega) hwj.1
    simp only at p
    refine ⟨?_, p.2.2.1⟩
    have : 8 * (wj / (2 * h)) ≤ 2 * h * (wj / (2 * h)) := Int.mul_le_mul_of_nonneg_right (by omega) p.2.2.1
    omega
  have e₁ := bq w₁ hw₁
  have e₂ := bq w₂ hw₂
  have e₃ := bq w₃ hw₃
  -- So |y| < 2^119 - 4, and the CRT gap forces i = i'.
  have hys : -M < 2 * (y - i) ∧ 2 * (y - i) < M := by omega
  have hii : i = i' := by
    by_cases hne : i = i'
    · exact hne
    exfalso
    have hzp : (y - i) % p61 = 0 := by
      have := dvd_sub_of_emod_eq hyp
      exact Int.emod_eq_zero_of_dvd this
    have hzm : (y - i) % m61 = (i' - i) % m61 := by
      have hd' : m61 ∣ (y - i) - (i' - i) := by
        have := dvd_sub_of_emod_eq hyq
        have e : (y - i) - (i' - i) = y - i' := by omega
        rw [e]; exact this
      exact emod_eq_of_dvd_sub hd'
    rcases crt_gap (y - i) (i' - i) (by omega) hzp hzm hys with hg | hg <;> omega
  refine ⟨hii, ?_⟩
  -- y = i: both residues agree, and y is small.
  have hyi : y = i := by
    have hzp : (y - i) % p61 = 0 := Int.emod_eq_zero_of_dvd (dvd_sub_of_emod_eq hyp)
    have hzm : (y - i) % m61 = 0 := by subst hii; exact Int.emod_eq_zero_of_dvd (dvd_sub_of_emod_eq hyq)
    have := opening_determines (y - i) 0 hys (by decide) (by rw [hzp]; decide) (by rw [hzm]; decide)
    omega
  -- w' := xhat - d - Σ r_i lies in [-3 d + 3, 4 d).
  have hcs : 2 * h * c = 2 * h * i + (2 * h * (w₁ / (2 * h)) + 2 * h * (w₂ / (2 * h)) + 2 * h * (w₃ / (2 * h))) := by
    rw [show c = i + (w₁ / (2 * h) + w₂ / (2 * h) + w₃ / (2 * h)) by omega, Int.mul_add, Int.mul_add, Int.mul_add]
  have hib : 0 ≤ 2 * h * i ∧ 2 * h * i ≤ 2 * h * 3 :=
    ⟨Int.mul_nonneg (by omega) hi.1, Int.mul_le_mul_of_nonneg_left hi.2 (by omega)⟩
  refine ⟨xhat - 2 * h - (w₁ - h) - (w₂ - h) - (w₃ - h), ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hmod
    exact ⟨-c, by rw [Int.mul_neg]; omega⟩
  · omega
  · omega

end RnsTruncation
end Hfhss
