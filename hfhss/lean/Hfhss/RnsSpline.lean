import Hfhss.RnsTruncation

/-!
# Pair-seeded two-plane spline (`RnsSpline.lean`)

Models `Party::spline_v2` / `Party::spline_rns` in
`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rnsspline.rs`. The table has `K` buckets of `h = 2^F` ticks
(ring `N = K h = 2^R`). The evaluators know `cpub = t + q_ab + q_da + q_db` from the opening (`trunc_output`: `t` is
the truncation of the input), compute `hat = (cpub - x_min - q_ab) mod N` and read the dealer's key at rotation
`hat / h` with offset `hat mod h - r_low`. The dealer knows `A = q_da mod N`, `B = q_db mod N` and keys at
`α = (K - r_top) mod K` with `r_top = (A / h + B / h + c) mod K`, `c = (A mod h + B mod h) / h`,
`r_low = (A mod h + B mod h) mod h`.

1. **What is read** (`eval_point`, `eval_point_window`, `one_tick_exact`): for `tr ∈ [0, N)` with `tr = b h + o`, the
   key output `e_α` read at rotation `hat / h` names bucket `(b + β) mod K` at offset `o - h β`, `β = [o + r_low ≥ h]`;
   in the window `tr < N - h` that is `p_b(o)` or `p_(b+1)(o - h)`. With `h = 1` it is exactly bucket `tr`.
   `hat_from_opening` / `hat_from_opening_shift0`: the evaluators' `hat` is `(tr + A + B) mod N` for
   `tr = t - x_min`, with `t` the opening's truncation (shift `s ≥ 1`) or the input itself (shift `0`).
   `recombine_deg1`, `recombine_deg2`: with payload `(1, r, r^2)` the evaluators' recombination is
   `∑_j c_j (hl - r)^j` as an integer identity, so it holds in both planes.
2. **The carry is bound exactly** (`carry_bits_exact`, `carry_plane_sum`, `carry_planes_agree`): `F + 1` values that
   are bits in a plane and whose weighted sum passes the zero test against `A mod h + B mod h` modulo a plane prime
   `P ≥ 2^(F+2)` are the binary representation of that sum; so both planes hold the same bits, the top one is the
   carry `c` and the rest give `r_low`. `bit_of_square`: the bit check `b^2 = b` modulo a prime gives a bit.
3. **Point check** (`point_check_hint`, `point_check_hint_complete`, `point_check_cubic`): with a hint `c2 ∈ {0, 1}`
   (any, in each plane), `(I + r_top)(I + r_top - K) ≡ 0` modulo `P > 6 K^2`, `r_top = A / h + B / h + c - K c2`,
   forces `K ∣ I + A / h + B / h + c`; the honest hint passes. The cubic `(I + r')(I + r' - K)(I + r' - 2K) = 0` for
   `r' ∈ [0, 2K)` holds iff `K ∣ I + r'`.
4. **Privacy** (`pad_uniform`, `pads_law_indep`, `view_l1`, `evaluator_view_l1`, `evaluator_view_deployed`,
   `dealer_view_l1`): every value a custodian receives besides the opening of `xhat` is a secret plus a fresh uniform
   element of its plane that it does not hold (the padded hand-overs, `X + ρ`, `e = x - α`); the law of such a vector
   does not depend on the secrets. So the `l1` distance of an evaluator's view for two inputs is the `l1` distance of
   the law of `xhat` times the pads' mass: the statistical distance is `xhat`'s, below `2^(vb + 1 - 119)`
   (`opening_stat_dist`), `< 2^-60` for `vb ≤ 58`. The dealer's view is pads only: distance `0`. The `DPF` key share
   is outside this statistical statement (it hides its point and payload computationally, fixed-key AES as in
   `aes_ggm`).
5. **Batched checks** (`coin_at_most_one`, `batch_coin_count`, `batch_coin_deployed`, `batch_square_identity`,
   `batch_dealer_shift`; `Party::batch_zero2` and the batched MAC-half opening): a combination `∑ γ_k w_k` with coins
   drawn after `w` is fixed passes for a nonzero `w` with probability at most `1 / P` per plane (`< 2^-60` for both
   deployed primes); the squares inside it are `∑ ω (e^2 + 2 e α) + s` with the square dealer's combined `s = ∑ ω α^2`,
   and a wrong `s` shifts the combination by a constant only.

Over `Int`, core Lean only.
-/

namespace Hfhss
namespace RnsSpline

open RnsTruncation

/-! ## Division with remainder -/

theorem divmod_of (x q r d : Int) (hd : 0 < d) (hr : 0 ≤ r ∧ r < d) (hx : x = r + d * q) : x / d = q ∧ x % d = r :=
  (Int.ediv_emod_unique hd).mpr ⟨hx.symm, hr.1, hr.2⟩

theorem emod_bounds (x d : Int) (hd : 0 < d) : 0 ≤ x % d ∧ x % d < d :=
  ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hd⟩

theorem divmod_eq (x d : Int) : x = x % d + d * (x / d) := by
  have := Int.mul_ediv_add_emod x d
  omega

/-- `d q ≥ d (m + 1)` from `q > m` (`0 < d`). -/
theorem mul_ge_of_gt (d q m : Int) (hd : 0 < d) (h : m < q) : d * (m + 1) ≤ d * q :=
  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

/-! ## 1. What the evaluators read -/

/-- **What is read.** For any integers `tr = b h + o` (`o = tr mod h`), `A` and `B`, the dealer's key point
    `α = (K - r_top) mod K` read at rotation `hat / h` (the key output `e_α` against the rotated table column gives
    bucket `(α + hat / h) mod K`) and the offset `hat mod h - r_low` name bucket `(b + β) mod K` at offset `o - h β`,
    `β = [o + r_low ≥ h]`. `r_low ∈ [0, h)`. -/
theorem eval_point (h K tr A B : Int) (hh : 0 < h) (hK : 0 < K) :
    let c := (A % h + B % h) / h
    let rl := (A % h + B % h) % h
    let rtop := (A / h + B / h + c) % K
    let α := (K - rtop) % K
    let hat := (tr + A + B) % (K * h)
    let br : Int := if h ≤ tr % h + rl then 1 else 0
    0 ≤ rl ∧ rl < h ∧ (α + hat / h) % K = (tr / h + br) % K ∧ hat % h - rl = tr % h - h * br := by
  intro c rl rtop α hat br
  have eo := emod_bounds tr h hh
  have eA := emod_bounds A h hh
  have eB := emod_bounds B h hh
  have etr := divmod_eq tr h
  have eA' := divmod_eq A h
  have eB' := divmod_eq B h
  have hS := divmod_eq (A % h + B % h) h
  have erl := emod_bounds (A % h + B % h) h hh
  -- `A mod h + B mod h = rl + h c`, and `o + rl = o2 + h br` with `o2 ∈ [0, h)`.
  obtain ⟨o2, ho2, ho2b⟩ : ∃ o2, tr % h + rl = o2 + h * br ∧ 0 ≤ o2 ∧ o2 < h := by
    by_cases hb : h ≤ tr % h + rl
    · exact ⟨tr % h + rl - h, by simp only [br, ite_eq_left hb]; omega, by omega⟩
    · exact ⟨tr % h + rl, by simp only [br, ite_eq_right hb]; omega, by omega⟩
  -- `tr + A + B = o2 + h X`.
  obtain ⟨X, hX⟩ : ∃ X, X = tr / h + A / h + B / h + c + br := ⟨_, rfl⟩
  have hsum : tr + A + B = o2 + h * X := by
    have : h * X = h * (tr / h) + h * (A / h) + h * (B / h) + h * c + h * br := by
      rw [hX]; simp only [Int.mul_add]
    simp only [c, rl] at *
    omega
  -- `hat = o2 + h (X mod K)`.
  have eX := divmod_eq X K
  have eXb := emod_bounds X K hK
  have hlow : h * (X % K) ≤ h * (K - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlow0 : 0 ≤ h * (X % K) := Int.mul_nonneg (by omega) eXb.1
  have hKh : h * (K - 1) = K * h - h := by rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
  have hhat : hat = o2 + h * (X % K) := by
    have hpos : 0 < K * h := Int.mul_pos hK hh
    have := (divmod_of (tr + A + B) (X / K) (o2 + h * (X % K)) (K * h) hpos ⟨by omega, by omega⟩ (by
      rw [hsum]
      have : h * X = h * (X % K) + K * h * (X / K) := by
        conv => lhs; rw [eX]
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm h K]
      omega)).2
    exact this
  have hdiv := divmod_of hat (X % K) o2 h hh ⟨ho2b.1, ho2b.2⟩ (by rw [hhat])
  refine ⟨erl.1, erl.2, ?_, ?_⟩
  · rw [hdiv.1]
    apply emod_eq_of_dvd_sub
    -- `α + X mod K - (b + br) = K (1 + q_3 - q_1 - q_2)`.
    have e1 := divmod_eq (K - rtop) K
    have e3 := divmod_eq (A / h + B / h + c) K
    refine ⟨1 + (A / h + B / h + c) / K - (K - rtop) / K - X / K, ?_⟩
    simp only [α, rtop] at *
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    omega
  · rw [hdiv.2]; omega

/-- **In the window.** For `tr ∈ [0, K h - h)` the gate reads `p_b(o)` when `o + r_low < h` and `p_(b+1)(o - h)`
    otherwise (`b = tr / h`, `o = tr mod h`): bucket `b + 1 < K` needs no wrap. -/
theorem eval_point_window (h K tr A B : Int) (hh : 0 < h) (hK : 0 < K) (htr : 0 ≤ tr ∧ tr < K * h - h) :
    let rl := (A % h + B % h) % h
    let α := (K - (A / h + B / h + (A % h + B % h) / h) % K) % K
    let hat := (tr + A + B) % (K * h)
    (tr % h + rl < h ∧ (α + hat / h) % K = tr / h ∧ hat % h - rl = tr % h) ∨
    (h ≤ tr % h + rl ∧ (α + hat / h) % K = tr / h + 1 ∧ hat % h - rl = tr % h - h) := by
  have e := eval_point h K tr A B hh hK
  simp only at e ⊢
  obtain ⟨_, _, hb, ho⟩ := e
  have etr := divmod_eq tr h
  have eo := emod_bounds tr h hh
  have hb0 : 0 ≤ tr / h := Int.ediv_nonneg htr.1 (by omega)
  -- `b + 1 < K`: `h (b + 1) ≤ tr < K h - h`.
  have hbK : tr / h + 1 < K := by
    rcases Int.lt_or_le (tr / h + 1) K with hlt | hge
    · exact hlt
    · have : h * K ≤ h * (tr / h + 1) := Int.mul_le_mul_of_nonneg_left hge (by omega)
      have : h * (tr / h + 1) = h * (tr / h) + h := by rw [Int.mul_add, Int.mul_one]
      rw [Int.mul_comm] at htr
      omega
  by_cases hc : h ≤ tr % h + (A % h + B % h) % h
  · right
    rw [ite_eq_left hc] at hb ho
    refine ⟨hc, ?_, by omega⟩
    rw [hb, Int.emod_eq_of_lt (by omega) hbK]
  · left
    rw [ite_eq_right hc] at hb ho
    refine ⟨by omega, ?_, by omega⟩
    rw [hb, Int.add_zero, Int.emod_eq_of_lt hb0 (by omega)]

/-- **One-tick tables** (`F = 0`, `h = 1`): the gate reads bucket `tr` exactly, offset `0`, for every `tr ∈ [0, K)`. -/
theorem one_tick_exact (K tr A B : Int) (hK : 0 < K) (htr : 0 ≤ tr ∧ tr < K) :
    let α := (K - (A / 1 + B / 1 + (A % 1 + B % 1) / 1) % K) % K
    let hat := (tr + A + B) % (K * 1)
    (α + hat / 1) % K = tr ∧ hat % 1 - (A % 1 + B % 1) % 1 = 0 := by
  intro α hat
  have e := eval_point 1 K tr A B (by decide) hK
  simp only [Int.emod_one, Int.add_zero, Int.ediv_one] at e ⊢
  obtain ⟨_, _, hb, _⟩ := e
  simp only [show ¬ (1 : Int) ≤ 0 from by decide, ite_false, Int.add_zero] at hb
  refine ⟨?_, by simp⟩
  have := hb
  simp only [α, hat, Int.emod_one, Int.add_zero, Int.ediv_one, Int.mul_one] at this ⊢
  rw [this, Int.emod_eq_of_lt htr.1 htr.2]

/-- **The evaluators' `hat` from the opening** (shift `s ≥ 1`, `d = 2 hs`). The masks are `r = d q + ρ`; the opening
    gives `cpub = ⌊(xhat + hs) / d⌋`; the evaluators of the call with dealer `D` take
    `hat = (cpub - x_min - q_ab) mod N`. With `t = ⌊(x + Σ ρ + hs) / d⌋` (`trunc_output`: within two units of
    `x / d`, `trunc_error_bound`) and `tr = t - x_min`, `hat = (tr + A + B) mod N` for the dealer's `A = q_da mod N`,
    `B = q_db mod N`. -/
theorem hat_from_opening (d hs N x xmin qab qda qdb ρab ρda ρdb : Int) (hd : 0 < d) :
    let xhat := x + (d * qab + ρab) + (d * qda + ρda) + (d * qdb + ρdb)
    let cpub := (xhat + hs) / d
    let t := (x + ρab + ρda + ρdb + hs) / d
    (cpub - xmin - qab) % N = (t - xmin + qda % N + qdb % N) % N := by
  intro xhat cpub t
  have ht := trunc_output d hs x qab qda qdb ρab ρda ρdb hd
  have hc : cpub = t + (qab + qda + qdb) := by simp only [cpub, t, xhat] at *; omega
  apply emod_eq_of_dvd_sub
  refine ⟨qda / N + qdb / N, ?_⟩
  have e1 := divmod_eq qda N
  have e2 := divmod_eq qdb N
  rw [Int.mul_add]
  omega

/-- Shift `0`: masks `r = q = w`, `cpub = xhat`, and `hat = (x - x_min + A + B) mod N`: the table input is the input
    itself. -/
theorem hat_from_opening_shift0 (N x xmin qab qda qdb : Int) :
    (x + qab + qda + qdb - xmin - qab) % N = (x - xmin + qda % N + qdb % N) % N := by
  apply emod_eq_of_dvd_sub
  refine ⟨qda / N + qdb / N, ?_⟩
  have e1 := divmod_eq qda N
  have e2 := divmod_eq qdb N
  rw [Int.mul_add]
  omega

/-- Degree-1 recombination with payload `(1, r)`: `c_0 + hl c_1 - r c_1 = c_0 + c_1 (hl - r)`, an integer identity,
    hence one in both planes. -/
theorem recombine_deg1 (c0 c1 hl r : Int) : c0 + hl * c1 - r * c1 = c0 + c1 * (hl - r) := by
  grind

/-- Degree-2 recombination with payload `(1, r, r^2)` (`key_forms`: `∑_m (-1)^m ∑_(j ≥ m) binom(j, m) hl^(j-m) r^m c_j`). -/
theorem recombine_deg2 (c0 c1 c2 hl r : Int) :
    c0 + hl * c1 + hl ^ 2 * c2 - (r * c1 + 2 * hl * (r * c2)) + r ^ 2 * c2 = c0 + c1 * (hl - r) + c2 * (hl - r) ^ 2 := by
  grind

/-! ## 2. The carry is bound exactly -/

/-- `∑_(i < n) 2^i b_i`. -/
def bitsum (b : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => bitsum b n + 2 ^ n * b n

def Bits (b : Nat → Int) (n : Nat) : Prop := ∀ i, i < n → b i = 0 ∨ b i = 1

theorem pow_pos2 (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

theorem bitsum_bounds (b : Nat → Int) : ∀ n, Bits b n → 0 ≤ bitsum b n ∧ bitsum b n < 2 ^ n
  | 0, _ => by simp [bitsum]
  | n + 1, hb => by
    have ih := bitsum_bounds b n (fun i hi => hb i (by omega))
    have hp := pow_pos2 n
    have e : (2 : Int) ^ (n + 1) = 2 * 2 ^ n := by rw [Int.pow_succ, Int.mul_comm]
    simp only [bitsum]
    rcases hb n (by omega) with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

/-- A binary representation is unique: two bit vectors with the same weighted sum are equal. -/
theorem bitsum_unique (b b' : Nat → Int) : ∀ n, Bits b n → Bits b' n → bitsum b n = bitsum b' n → ∀ i, i < n → b i = b' i
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n + 1, hb, hb', he, i, hi => by
    have h1 := bitsum_bounds b n (fun j hj => hb j (by omega))
    have h2 := bitsum_bounds b' n (fun j hj => hb' j (by omega))
    have hp := pow_pos2 n
    simp only [bitsum] at he
    have htop : b n = b' n := by
      rcases hb n (by omega) with x | x <;> rcases hb' n (by omega) with y | y <;> rw [x, y] at he ⊢ <;> omega
    by_cases hin : i = n
    · subst hin; exact htop
    · rw [htop] at he
      exact bitsum_unique b b' n (fun j hj => hb j (by omega)) (fun j hj => hb' j (by omega)) (by omega) i (by omega)

theorem bitsum_succ (b : Nat → Int) (n : Nat) : bitsum b (n + 1) = bitsum b n + 2 ^ n * b n := rfl

/-- **Carry from the bits.** `F + 1` bits whose weighted sum is `S = A_low + B_low` (`A_low`, `B_low ∈ [0, 2^F)`):
    the top bit is the carry `⌊S / 2^F⌋` and the low `F` bits sum to `r_low = S mod 2^F`. -/
theorem carry_bits_exact (F : Nat) (Al Bl : Int) (b : Nat → Int) (hb : Bits b (F + 1))
    (hsum : bitsum b (F + 1) = Al + Bl) :
    b F = (Al + Bl) / 2 ^ F ∧ bitsum b F = (Al + Bl) % 2 ^ F := by
  have hl := bitsum_bounds b F (fun i hi => hb i (by omega))
  have hp := pow_pos2 F
  rw [bitsum_succ] at hsum
  have := divmod_of (Al + Bl) (b F) (bitsum b F) (2 ^ F) hp hl (by omega)
  exact ⟨this.1.symm, this.2.symm⟩

/-- `P ∣ x` with `|x| < P` forces `x = 0`. -/
theorem small_dvd_eq_zero (P x : Int) (hP : 0 < P) (hd : P ∣ x) (hx : -P < x ∧ x < P) : x = 0 := by
  obtain ⟨k, hk⟩ := hd
  rcases Int.lt_trichotomy k 0 with h | h | h
  · have : P * k ≤ P * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · subst h; simpa using hk
  · have : P * 1 ≤ P * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **One plane's zero test.** In a plane with prime `P ≥ 2^(F+2)`, bits whose weighted sum is congruent to
    `A_low + B_low` modulo `P` sum to it as integers. -/
theorem carry_plane_sum (F : Nat) (P Al Bl : Int) (b : Nat → Int) (hP : 2 ^ (F + 2) ≤ P)
    (hA : 0 ≤ Al ∧ Al < 2 ^ F) (hB : 0 ≤ Bl ∧ Bl < 2 ^ F) (hb : Bits b (F + 1))
    (hz : P ∣ bitsum b (F + 1) - (Al + Bl)) : bitsum b (F + 1) = Al + Bl := by
  have hl := bitsum_bounds b (F + 1) hb
  have hp0 := pow_pos2 F
  have e1 : (2 : Int) ^ (F + 1) = 2 * 2 ^ F := by rw [Int.pow_succ, Int.mul_comm]
  have e2 : (2 : Int) ^ (F + 2) = 2 * 2 ^ (F + 1) := by rw [Int.pow_succ, Int.mul_comm]
  have := small_dvd_eq_zero P _ (by omega) hz (by omega)
  omega

/-- **Both planes hold the exact carry.** The dealt bits `bp` (plane `p61`) and `bq` (plane `m61`), bits in their
    planes and passing both zero tests, are equal, and the top one is the carry and the rest give `r_low`. A
    plane-mixed carry (a bit in each plane, different in the two) is therefore rejected by one plane's zero test.
    (`F + 2 ≤ 60`: `rnsspline` asserts `F + 2 ≤ 58`.) -/
theorem carry_planes_agree (F : Nat) (hF : F + 2 ≤ 60) (Al Bl : Int) (bp bq : Nat → Int)
    (hA : 0 ≤ Al ∧ Al < 2 ^ F) (hB : 0 ≤ Bl ∧ Bl < 2 ^ F) (hbp : Bits bp (F + 1)) (hbq : Bits bq (F + 1))
    (hzp : p61 ∣ bitsum bp (F + 1) - (Al + Bl)) (hzq : m61 ∣ bitsum bq (F + 1) - (Al + Bl)) :
    (∀ i, i ≤ F → bp i = bq i) ∧ bp F = (Al + Bl) / 2 ^ F ∧ bitsum bp F = (Al + Bl) % 2 ^ F := by
  have h61 : (2 : Int) ^ (F + 2) ≤ 2 ^ 60 := two_pow_mono _ _ (by omega)
  have hp : (2 : Int) ^ 60 ≤ p61 := by decide
  have hm : (2 : Int) ^ 60 ≤ m61 := by decide
  have sp := carry_plane_sum F p61 Al Bl bp (by omega) hA hB hbp hzp
  have sq := carry_plane_sum F m61 Al Bl bq (by omega) hA hB hbq hzq
  exact ⟨fun i hi => bitsum_unique bp bq (F + 1) hbp hbq (by omega) i (by omega), carry_bits_exact F Al Bl bp hbp sp⟩

/-- **The bit check.** Modulo a prime `P` (Euclid's property), `b^2 ≡ b` gives `b ≡ 0` or `b ≡ 1`: the plane value
    of a checked bit is the integer `0` or `1`. (`p61`'s primality is `p61_is_prime` in `DeepSoundness.lean`; that
    `m61 = 2^61 - 1` is prime is not formalized here.) -/
theorem bit_of_square (P b : Int) (hP : ∀ x y : Int, P ∣ x * y → P ∣ x ∨ P ∣ y) (hz : P ∣ b * b - b) :
    P ∣ b ∨ P ∣ b - 1 := by
  apply hP
  have : b * (b - 1) = b * b - b := by rw [Int.mul_sub, Int.mul_one]
  rw [this]; exact hz

/-! ## 3. Point check -/

theorem natAbs_le_of (x m : Int) (h : -m ≤ x ∧ x ≤ m) : (x.natAbs : Int) ≤ m := by omega

/-- **Point check with a hint bit.** `I ∈ [0, K)` (the key's index), `T = A / h + B / h ∈ [0, 2K - 1)`, the exact carry
    `c ∈ {0, 1}` and any hint `c2 ∈ {0, 1}`: if `(I + r_top)(I + r_top - K) ≡ 0` modulo `P > 6 K^2` with
    `r_top = T + c - K c2`, then `K ∣ I + T + c`, i.e. `I = -(T + c) mod K`. The hint needs no binding beyond being a
    bit: either value leads to the same conclusion. -/
theorem point_check_hint (K P I T c c2 : Int) (hK : 0 < K) (hP : 6 * (K * K) < P) (hI : 0 ≤ I ∧ I < K)
    (hT : 0 ≤ T ∧ T ≤ 2 * K - 2) (hc : c = 0 ∨ c = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (hz : P ∣ (I + (T + c - K * c2)) * (I + (T + c - K * c2) - K)) : K ∣ I + T + c := by
  obtain ⟨u, hu⟩ : ∃ u, u = I + (T + c - K * c2) := ⟨_, rfl⟩
  rw [← hu] at hz
  have hKc : K * c2 = 0 ∨ K * c2 = K := by rcases hc2 with h | h <;> subst h <;> simp
  have hub : -K ≤ u ∧ u ≤ 3 * K := by omega
  -- `|u (u - K)| ≤ 3K · 2K < P`.
  have ha : (u.natAbs : Int) ≤ 3 * K := natAbs_le_of u (3 * K) (by omega)
  have hb : ((u - K).natAbs : Int) ≤ 2 * K := natAbs_le_of (u - K) (2 * K) (by omega)
  have hprod : ((u * (u - K)).natAbs : Int) ≤ 6 * (K * K) := by
    rw [Int.natAbs_mul, Int.natCast_mul]
    have := Int.mul_le_mul ha hb (by omega) (by omega)
    have e : 3 * K * (2 * K) = 6 * (K * K) := by grind
    omega
  have h0 : u * (u - K) = 0 := small_dvd_eq_zero P _ (by omega) hz (by omega)
  rcases Int.mul_eq_zero.mp h0 with h | h
  · rcases hKc with e | e
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  · rcases hKc with e | e
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

/-- **The honest hint passes.** With `c2 = [T + c ≥ K]`, `r_top = T + c - K c2 ∈ [0, K)` and the honest point
    `α = (K - r_top) mod K` satisfy `(α + r_top)(α + r_top - K) = 0`. -/
theorem point_check_hint_complete (K T c : Int) (hK : 0 < K) (hT : 0 ≤ T ∧ T ≤ 2 * K - 2) (hc : c = 0 ∨ c = 1) :
    let c2 : Int := if K ≤ T + c then 1 else 0
    let rtop := T + c - K * c2
    let α := (K - rtop) % K
    0 ≤ rtop ∧ rtop < K ∧ 0 ≤ α ∧ α < K ∧ (α + rtop) * (α + rtop - K) = 0 := by
  intro c2 rtop α
  have hr : 0 ≤ rtop ∧ rtop < K := by
    simp only [rtop, c2]
    split <;> omega
  have eα := emod_bounds (K - rtop) K hK
  refine ⟨hr.1, hr.2, eα.1, eα.2, ?_⟩
  by_cases h0 : rtop = 0
  · have : α = 0 := by simp only [α, h0, Int.sub_zero, Int.emod_self]
    rw [this, h0]; simp
  · have : α = K - rtop := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this, show K - rtop + rtop - K = 0 by omega, Int.mul_zero]

/-- **The cubic point check.** For `I ∈ [0, K)` and `r' ∈ [0, 2K)`, `(I + r')(I + r' - K)(I + r' - 2K) = 0` iff
    `K ∣ I + r'`, i.e. `I = -r' mod K`. (`(I + r') < 3K`, so modulo a prime above `(3K)^3` the field equation is this
    integer one.) -/
theorem point_check_cubic (K I r : Int) (hK : 0 < K) (hI : 0 ≤ I ∧ I < K) (hr : 0 ≤ r ∧ r < 2 * K) :
    (I + r) * (I + r - K) * (I + r - 2 * K) = 0 ↔ K ∣ I + r := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h | h
    · rcases Int.mul_eq_zero.mp h with h | h
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  · rintro ⟨m, hm⟩
    have hm0 : 0 ≤ m := by
      rcases Int.lt_or_le m 0 with h | h
      · have : K * m ≤ K * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact h
    have hm2 : m ≤ 2 := by
      rcases Int.lt_or_le 2 m with h | h
      · have := mul_ge_of_gt K m 2 hK h
        omega
      · exact h
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [show I + r = 0 by omega]; simp
    · rw [show I + r - K = 0 by omega]; simp
    · rw [show I + r - 2 * K = 0 by omega]; simp

/-! ## 4. Privacy -/

/-- `∑_(a ∈ L) f a` over a finite enumeration. -/
def lsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: L => f a + lsum f L

/-- `l1` distance of two laws (scaled to `Nat` counts) over an enumeration of their joint support. -/
def l1L {α : Type} (f g : α → Nat) (L : List α) : Nat := lsum (fun a => adiff (f a) (g a)) L

/-- All pairs. -/
def prodList {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: L, M => M.map (fun b => (a, b)) ++ prodList L M

theorem lsum_append {α : Type} (f : α → Nat) (L M : List α) : lsum f (L ++ M) = lsum f L + lsum f M := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih => simp only [List.cons_append, lsum, ih]; omega

theorem lsum_map {α β : Type} (f : β → Nat) (g : α → β) (L : List α) : lsum f (L.map g) = lsum (fun a => f (g a)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map, lsum, ih]

theorem lsum_mul_left {α : Type} (k : Nat) (f : α → Nat) (L : List α) : lsum (fun a => k * f a) L = k * lsum f L := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih => simp only [lsum, ih, Nat.mul_add]

theorem lsum_mul_right {α : Type} (k : Nat) (f : α → Nat) (L : List α) : lsum (fun a => f a * k) L = lsum f L * k := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih => simp only [lsum, ih, Nat.add_mul]

theorem lsum_congr {α : Type} (f g : α → Nat) (L : List α) (h : ∀ a, f a = g a) : lsum f L = lsum g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [lsum, ih, h]

theorem lsum_prod {α β : Type} (f : α × β → Nat) (L : List α) (M : List β) :
    lsum f (prodList L M) = lsum (fun a => lsum (fun b => f (a, b)) M) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [prodList, lsum_append, lsum_map, ih, lsum]

theorem adiff_mul (a b k : Nat) : adiff (a * k) (b * k) = adiff a b * k := by
  simp only [adiff, Nat.add_mul, Nat.sub_mul]

/-- **Appending an input-independent component.** For views `(v, w)` with law `f v * g w` (input `x`) and
    `f' v * g w` (input `x'`), the same `g` for both, the `l1` distance over `L × M` is `l1(f, f') * mass(g)`: the
    normalized distance is that of the first component. -/
theorem view_l1 {α β : Type} (f f' : α → Nat) (g : β → Nat) (L : List α) (M : List β) :
    l1L (fun p : α × β => f p.1 * g p.2) (fun p => f' p.1 * g p.2) (prodList L M) = l1L f f' L * lsum g M := by
  unfold l1L
  rw [lsum_prod]
  have : ∀ a, lsum (fun b => adiff (f (a, b).1 * g (a, b).2) (f' (a, b).1 * g (a, b).2)) M = adiff (f a) (f' a) * lsum g M := by
    intro a
    have : ∀ b, adiff (f (a, b).1 * g (a, b).2) (f' (a, b).1 * g (a, b).2) = adiff (f a) (f' a) * g b := by
      intro b; simp only [Nat.mul_comm (f a), Nat.mul_comm (f' a)]
      rw [Nat.mul_comm (g b), Nat.mul_comm (g b), adiff_mul]
    rw [lsum_congr _ _ M this, lsum_mul_left]
  rw [lsum_congr _ _ L this, lsum_mul_right]

/-- The law (counts) of `(s + U) mod P` for `U` uniform on `[0, P)`, at `v`. -/
def padLaw (P : Nat) (s v : Int) : Nat := isum (fun u => if (s + u) % P = v then 1 else 0) 0 P

theorem isum_congr_on (f g : Int → Nat) (lo : Int) : ∀ n : Nat, (∀ j : Nat, j < n → f (lo + j) = g (lo + j)) →
    isum f lo n = isum g lo n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [isum]
    rw [isum_congr_on f g lo n (fun j hj => h j (by omega)), h n (by omega)]

/-- **A one-time pad's law does not depend on the secret.** For `0 < P`, `(s + U) mod P` is uniform on `[0, P)`
    whatever `s` is. -/
theorem pad_uniform (P : Nat) (hP : 0 < P) (s v : Int) : padLaw P s v = if 0 ≤ v ∧ v < P then 1 else 0 := by
  have hP' : (0 : Int) < P := by omega
  unfold padLaw
  by_cases hv : 0 ≤ v ∧ v < P
  · rw [ite_eq_left hv]
    -- The single solution in `[0, P)` is `u0 = (v - s) mod P`.
    have eb := emod_bounds (v - s) P hP'
    have key := isum_congr_on (fun u => if (s + u) % P = v then 1 else 0) (ind ((v - s) % (P : Int)) ((v - s) % (P : Int) + 1)) 0 P (by
      intro j hj
      simp only [ind, Int.zero_add]
      by_cases hj' : (j : Int) = (v - s) % P
      · have h1 : (s + j) % P = v := by
          rw [hj', Int.add_emod_emod, show s + (v - s) = v by omega, Int.emod_eq_of_lt hv.1 hv.2]
        have h2 : (v - s) % (P : Int) ≤ j ∧ (j : Int) < (v - s) % P + 1 := by omega
        rw [ite_eq_left h1, ite_eq_left h2]
      · have h2 : ¬ ((v - s) % (P : Int) ≤ j ∧ (j : Int) < (v - s) % P + 1) := by omega
        have h1 : ¬ (s + j) % P = v := by
          intro h
          apply hj'
          have h1 : (s + j) % P = v % P := by rw [h, Int.emod_eq_of_lt hv.1 hv.2]
          have h2 := dvd_sub_of_emod_eq h1
          have h3 : (j : Int) % P = (v - s) % P := emod_eq_of_dvd_sub (by
            have : (s + j) - v = (j : Int) - (v - s) := by omega
            rw [← this]; exact h2)
          rw [← h3, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [ite_eq_right h1, ite_eq_right h2])
    rw [key]
    have := isum_ind ((v - s) % (P : Int)) ((v - s) % (P : Int) + 1) 0 P
    omega
  · rw [ite_eq_right hv]
    have : ∀ n : Nat, n ≤ P → isum (fun u => if (s + u) % P = v then 1 else 0) 0 n = 0 := by
      intro n
      induction n with
      | zero => intro; rfl
      | succ n ih =>
        intro hn
        simp only [isum]
        rw [ih (by omega), ite_eq_right]
        have := emod_bounds (s + (0 + (n : Int))) P hP'
        omega
    exact this P (Nat.le_refl _)

/-- The joint law of independent pads `(s_i + U_i) mod P_i` at `w` (the product of the coordinates' laws; lengths
    must match, otherwise the law is `0`). -/
def padsLaw : List Nat → List Int → List Int → Nat
  | [], [], [] => 1
  | P :: Ps, s :: ss, w :: ws => padLaw P s w * padsLaw Ps ss ws
  | _, _, _ => 0

/-- **The pads' joint law does not depend on the secrets.** -/
theorem pads_law_indep : ∀ (Ps : List Nat) (ss ss' : List Int) (w : List Int), (∀ P, P ∈ Ps → 0 < P) →
    ss.length = ss'.length → padsLaw Ps ss w = padsLaw Ps ss' w
  | [], [], [], [], _, _ => rfl
  | [], [], [], _ :: _, _, _ => rfl
  | [], [], _ :: _, _, _, h => by simp at h
  | [], _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _ :: _, _, _, _ => rfl
  | _ :: _, [], [], _, _, _ => rfl
  | _ :: _, [], _ :: _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _ => rfl
  | P :: Ps, s :: ss, s' :: ss', w :: ws, hP, hl => by
    simp only [padsLaw]
    rw [pad_uniform P (hP P (by simp)) s w, pad_uniform P (hP P (by simp)) s' w,
      pads_law_indep Ps ss ss' ws (fun Q hQ => hP Q (by simp [hQ])) (by simpa using hl)]

/-- `[lo, lo + n)` as a list. -/
def window (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => window lo n ++ [lo + n]

theorem isum_eq_lsum (f : Int → Nat) (lo : Int) : ∀ n, isum f lo n = lsum f (window lo n)
  | 0 => rfl
  | n + 1 => by simp only [isum, window, lsum_append, isum_eq_lsum f lo n, lsum]; omega

/-- **The evaluator's view.** The view is the opened `xhat` (law `law (x + c - h) 2^K` for input `x`,
    `opening_stat_dist`) together with a vector of pads, each a value that depends on the input (`ss` for `x`, `ss'` for
    `x'`) plus a fresh uniform element of its plane that the evaluator does not hold. Over any window holding both
    `xhat` supports and any enumeration `M` of pad vectors, the view's `l1` distance is `xhat`'s times the pads' mass:
    the statistical distance of the view is `xhat`'s, below `2^(vb + 1) / 2^K`. -/
theorem evaluator_view_l1 (vb K : Nat) (h c x x' lo : Int) (n : Nat) (Ps : List Nat) (ss ss' : List Int)
    (M : List (List Int)) (hPs : ∀ P, P ∈ Ps → 0 < P) (hl : ss.length = ss'.length)
    (hx : -2 ^ vb < x ∧ x < 2 ^ vb) (hx' : -2 ^ vb < x' ∧ x' < 2 ^ vb)
    (hlo : lo ≤ x + c - h ∧ lo ≤ x' + c - h)
    (hhi : x + c - h + (2 ^ K : Nat) ≤ lo + n ∧ x' + c - h + (2 ^ K : Nat) ≤ lo + n) :
    l1L (fun p : Int × List Int => law (x + c - h) (2 ^ K) p.1 * padsLaw Ps ss p.2)
        (fun p => law (x' + c - h) (2 ^ K) p.1 * padsLaw Ps ss' p.2) (prodList (window lo n) M)
      = l1 (law (x + c - h) (2 ^ K)) (law (x' + c - h) (2 ^ K)) lo n * lsum (padsLaw Ps ss) M ∧
    (l1 (law (x + c - h) (2 ^ K)) (law (x' + c - h) (2 ^ K)) lo n : Int) < 2 * 2 ^ (vb + 1) := by
  refine ⟨?_, opening_stat_dist vb K h c x x' lo n hx hx' hlo hhi⟩
  have hg : ∀ w, padsLaw Ps ss' w = padsLaw Ps ss w := fun w => (pads_law_indep Ps ss ss' w hPs hl).symm
  have : (fun p : Int × List Int => law (x' + c - h) (2 ^ K) p.1 * padsLaw Ps ss' p.2)
      = (fun p => law (x' + c - h) (2 ^ K) p.1 * padsLaw Ps ss p.2) := by
    funext p; rw [hg]
  rw [this, view_l1]
  unfold l1 l1L
  rw [isum_eq_lsum]

/-- **Deployed bound.** At `K = 119` and `vb ≤ 58` (every spline site of the Bonsai block has `val_bits ≤ 55`), the
    view's statistical distance is below `2^-60`: `2^60 · l1(view) < 2 · 2^119 · mass(pads)`. -/
theorem evaluator_view_deployed (vb : Nat) (hvb : vb ≤ 58) (h c x x' lo : Int) (n : Nat) (Ps : List Nat)
    (ss ss' : List Int) (M : List (List Int)) (hPs : ∀ P, P ∈ Ps → 0 < P) (hl : ss.length = ss'.length)
    (hx : -2 ^ vb < x ∧ x < 2 ^ vb) (hx' : -2 ^ vb < x' ∧ x' < 2 ^ vb)
    (hlo : lo ≤ x + c - h ∧ lo ≤ x' + c - h)
    (hhi : x + c - h + (2 ^ 119 : Nat) ≤ lo + n ∧ x' + c - h + (2 ^ 119 : Nat) ≤ lo + n)
    (hM : 0 < lsum (padsLaw Ps ss) M) :
    2 ^ 60 * (l1L (fun p : Int × List Int => law (x + c - h) (2 ^ 119) p.1 * padsLaw Ps ss p.2)
        (fun p => law (x' + c - h) (2 ^ 119) p.1 * padsLaw Ps ss' p.2) (prodList (window lo n) M) : Int)
      < 2 * 2 ^ 119 * (lsum (padsLaw Ps ss) M : Int) := by
  obtain ⟨he, hb⟩ := evaluator_view_l1 vb 119 h c x x' lo n Ps ss ss' M hPs hl hx hx' hlo hhi
  rw [he, Int.natCast_mul]
  have h59 : (2 : Int) ^ (vb + 1) ≤ 2 ^ 59 := two_pow_mono _ _ (by omega)
  have hc : (2 : Int) ^ 60 * (2 * 2 ^ 59) = 2 * 2 ^ 119 := by decide
  have hl1 : (0 : Int) ≤ (l1 (law (x + c - h) (2 ^ 119)) (law (x' + c - h) (2 ^ 119)) lo n : Int) := Int.natCast_nonneg _
  have hm : (0 : Int) < (lsum (padsLaw Ps ss) M : Int) := by omega
  have h1 : (2 : Int) ^ 60 * (l1 (law (x + c - h) (2 ^ 119)) (law (x' + c - h) (2 ^ 119)) lo n : Int) < 2 * 2 ^ 119 := by
    have := Int.mul_lt_mul_of_pos_left (show (l1 (law (x + c - h) (2 ^ 119)) (law (x' + c - h) (2 ^ 119)) lo n : Int)
      < 2 * 2 ^ 59 by omega) (show (0 : Int) < 2 ^ 60 by decide)
    omega
  have := Int.mul_lt_mul_of_pos_right h1 hm
  rw [← Int.mul_assoc]
  exact this

/-- **The dealer's view.** The dealer receives no opening: every value it receives is a secret plus a fresh pad
    it does not hold, so its view's `l1` distance for any two inputs is `0`. -/
theorem dealer_view_l1 (Ps : List Nat) (ss ss' : List Int) (M : List (List Int)) (hPs : ∀ P, P ∈ Ps → 0 < P)
    (hl : ss.length = ss'.length) : l1L (padsLaw Ps ss) (padsLaw Ps ss') M = 0 := by
  unfold l1L
  have : ∀ w, adiff (padsLaw Ps ss w) (padsLaw Ps ss' w) = 0 := by
    intro w; rw [pads_law_indep Ps ss ss' w hPs hl]; simp [adiff]
  rw [lsum_congr _ _ M this]
  induction M with
  | nil => rfl
  | cons a M ih => simp only [lsum, ih]

/-! ## 5. Batched checks (`Party::batch_zero2`, the batched MAC-half opening) -/

/-- Indicator that the coin `g` makes `g w + R` vanish modulo `P`. -/
def passes (P w R g : Int) : Nat := if P ∣ g * w + R then 1 else 0

theorem isum_zero_of (f : Int → Nat) (lo : Int) : ∀ n : Nat, (∀ j : Nat, j < n → f (lo + j) = 0) → isum f lo n = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [isum]; rw [isum_zero_of f lo n (fun j hj => h j (by omega)), h n (by omega)]

/-- **One coin.** Modulo a prime `P` (Euclid's property), if `P ∤ w`, at most one coin `g ∈ [0, P)` makes
    `g w + R ≡ 0`, for every `R`. -/
theorem coin_at_most_one (P w R : Int) (hP0 : 0 < P) (hP : ∀ x y : Int, P ∣ x * y → P ∣ x ∨ P ∣ y) (hw : ¬ P ∣ w) :
    ∀ n : Nat, n ≤ P.toNat → isum (passes P w R) 0 n ≤ 1 := by
  -- Two solutions `g₁ < g₂ < P` would give `P ∣ (g₂ - g₁) w`, so `P ∣ g₂ - g₁ ∈ (0, P)`.
  have uniq : ∀ g₁ g₂ : Int, 0 ≤ g₁ → g₁ < g₂ → g₂ < P → passes P w R g₁ = 1 → passes P w R g₂ = 1 → False := by
    intro g₁ g₂ h0 h12 h2 p1 p2
    unfold passes at p1 p2
    split at p1 <;> split at p2 <;> simp_all
    rename_i d1 d2
    have hd : P ∣ (g₂ - g₁) * w := by
      have : (g₂ - g₁) * w = (g₂ * w + R) - (g₁ * w + R) := by rw [Int.sub_mul]; omega
      rw [this]; exact Int.dvd_sub d2 d1
    rcases hP _ _ hd with h | h
    · obtain ⟨k, hk⟩ := h
      rcases Int.lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : P * k ≤ P * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · subst hk0; omega
      · have : P * 1 ≤ P * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    · exact hw h
  intro n
  induction n with
  | zero => intro; simp [isum]
  | succ n ih =>
    intro hn
    simp only [isum]
    have hb : passes P w R (0 + n) = 0 ∨ passes P w R (0 + n) = 1 := by unfold passes; split <;> simp
    rcases hb with h0 | h1
    · have := ih (by omega); omega
    · have : isum (passes P w R) 0 n = 0 := isum_zero_of _ 0 n (fun j hj => by
        have hb' : passes P w R (0 + j) = 0 ∨ passes P w R (0 + j) = 1 := by unfold passes; split <;> simp
        rcases hb' with e | e
        · exact e
        · exact absurd (uniq (0 + j) (0 + n) (by omega) (by omega) (by omega) e h1) id)
      omega

/-- **The batch.** A batched check `Z = ∑_k γ_k w_k ≡ 0 (mod P)` with the coins drawn after `w` is fixed: if some
    `w_j ≢ 0`, then over the coins (`γ_j` on `[0, P)`, the others on any enumeration `M` of their box, `R` their
    contribution `∑_(k ≠ j) γ_k w_k`), at most `|M|` of the `P |M|` coin vectors pass: probability `≤ 1 / P`.
    This is the soundness of `batch_zero2`'s `Z` and of the batched MAC-half opening's residual, per plane. -/
theorem batch_coin_count {β : Type} (P w : Int) (R : β → Int) (M : List β) (hP0 : 0 < P)
    (hP : ∀ x y : Int, P ∣ x * y → P ∣ x ∨ P ∣ y) (hw : ¬ P ∣ w) :
    lsum (fun p : β × Int => passes P w (R p.1) p.2) (prodList M (window 0 P.toNat)) ≤ M.length := by
  rw [lsum_prod]
  dsimp only
  have : ∀ b : β, lsum (fun g => passes P w (R b) g) (window 0 P.toNat) ≤ 1 := by
    intro b
    rw [← isum_eq_lsum]
    exact coin_at_most_one P w (R b) hP0 hP hw P.toNat (Nat.le_refl _)
  induction M with
  | nil => simp [lsum]
  | cons b M ih => simp only [lsum, List.length_cons]; have := this b; omega

/-- **Deployed fields.** With `P ≥ p61` (both planes: `m61 > p61`), the passing fraction `|M| / (P |M|)` of
    `batch_coin_count` is below `2^-60`: `2^60 · |M| < P · |M|` for nonempty `M`. -/
theorem batch_coin_deployed (P : Int) (hP : p61 ≤ P) (m : Nat) (hm : 0 < m) : (2 : Int) ^ 60 * m < P * m := by
  have : (2 : Int) ^ 60 < p61 := by decide
  exact Int.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- `∑ ω x^2` over a list of `(ω, x, α)`. -/
def sqSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, _) :: t => w * (x * x) + sqSum t

/-- The evaluators' part: `∑ ω (e^2 + 2 e α)` with the opened `e = x - α`. -/
def openedSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, x, a) :: t => w * ((x - a) * (x - a) + 2 * (x - a) * a) + openedSum t

/-- The square dealer's combined term `s = ∑ ω α^2`. -/
def maskSum : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, a) :: t => w * (a * a) + maskSum t

/-- **The batched squares** (`batch_sq_plane`): `∑ ω (e^2 + 2 e α) + ∑ ω α^2 = ∑ ω x^2`, an integer identity, hence
    one in both planes. -/
theorem batch_square_identity : ∀ L : List (Int × Int × Int), openedSum L + maskSum L = sqSum L
  | [] => rfl
  | (w, x, a) :: t => by
    simp only [openedSum, maskSum, sqSum]
    have ih := batch_square_identity t
    have : w * ((x - a) * (x - a) + 2 * (x - a) * a) + w * (a * a) = w * (x * x) := by grind
    omega

/-- **What a dealt combined term can do.** If the square dealer deals `s'` in place of `∑ ω α^2`, the custodians'
    `Z = lin + ∑ ω (e^2 + 2 e α) + s'` differs from the true `lin + ∑ ω x^2` by exactly `s' - ∑ ω α^2`: a constant
    of the dealer's choosing, independent of the squared values (no data-dependent abort). -/
theorem batch_dealer_shift (lin s' : Int) (L : List (Int × Int × Int)) :
    (lin + openedSum L + s') - (lin + sqSum L) = s' - maskSum L := by
  have := batch_square_identity L
  omega

end RnsSpline
end Hfhss
