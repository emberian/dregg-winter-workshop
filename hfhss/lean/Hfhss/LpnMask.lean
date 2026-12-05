import Hfhss.SettlementSoundness

/-!
# LPN-masked delegation: exact output and settlement over `M31`

`crates/dark-pouw/src/lpn_mask.rs`. The objects are those of the Rust code, as integer matrices of residues:

* custodian `c` holds an input share `Xc`, a mask `Hc * Lt + Sc` (public `Lt`), and a correction `Cc`;
* the miner multiplies `Xp` (the sum of the three masked shares, modulo `p`) by the public `W` and returns `Y`;
* the hint `LtW` is `Lt * W` modulo `p`;
* the output is the centered representative of `Y - C0 - C1 - C2` modulo `p` (`reconstruct`).

Results:

1. `m31_is_prime`: Lucas certificate for `p = 2^31 - 1` (generator `7`).
2. `lpn_settlement_sound`: if `Y` is wrong at some entry modulo `p`, at most `p^(4N) / p^4` of the probe tuples
   pass the four-probe check, which is `legAccept p Xp W Y` per probe (`Y r = Xp (W r)` modulo `p`, the Rust
   `LpnSettleKey::settle`).
3. `lpn_output_congr`: given the settled product, the share, mask, hint and correction relations, the output is
   congruent to `X * W` modulo any `p`. `lpn_output_exact`: for `p = M31`, `|x| <= 128` and column `L1` norms of `W`
   at most `l1` with `2 * 128 * l1 < p` (the check in `LpnWeightHint::precompute`; `|x| <= 128` covers every `i8`),
   it equals `X * W`. `centered_wrong_for_entry_at_half_p`: an entry `>= p / 2` comes back wrong, so the bound is needed.
   `lpn_wrong_output_rare` composes the two: if any reconstructed entry differs from `X * W`, then the probe tuples
   that accept number at most `p^(4N) / p^4`.
4. `deployed_dual_ok`: at the deployed `(K, m*, t)`, `prod_{i < m*} (K - t - i) * 2^130 <= prod_{i < m*} (K - i)`, and
   `t - 1` does not satisfy it (`deployed_t_minimal`), as `LpnParams::deployed` and `spikes/lpn_mask_estimate.py`
   compute; `deployed_free_words_ok` gives `2^-148`, `2^-149`, `2^-155` for the free weight-`(n1 + 1)` words. The left-hand ratio is the
   probability that an exact-weight-`t` error misses a fixed `m`-set (`C(K - m, t) / C(K, t)`); that identity is not
   mechanized here, and neither is the first-moment count that places the dual-weight floor `m*`. The Rust test
   `dual_distinguisher_rate_matches_miss_log2` measures the rate at small size.

The pseudorandomness of the masks (decisional LPN) is an assumption and is not stated here.
-/

namespace Hfhss.DarkPouw.LpnMask

open Hfhss.DarkPouw.Settlement

/-! ## 1. `M31` is prime -/

def m31 : Nat := 2 ^ 31 - 1

/-- `M31 - 1 = 2 * 3^2 * 7 * 11 * 31 * 151 * 331`. -/
def m31Factors : List Nat := [2, 3, 3, 7, 11, 31, 151, 331]

set_option maxRecDepth 8192 in
theorem m31Factors_prime : ∀ q ∈ m31Factors, 2 ≤ q ∧ IsPrimeC q :=
  allPrime_of_check m31Factors (by decide)

set_option maxRecDepth 8192 in
theorem m31_is_prime : IsPrimeC m31 :=
  lucas_prime m31 7 m31Factors (by decide) (by decide) m31Factors_prime (by decide) (by decide) (by decide)

/-! ## 2. Settlement -/

/-- **`lpn_settlement_sound`**: a product wrong modulo `M31` at entry `(i0, j0)` passes the four secret probes for at
    most `M31^(4N) / M31^4` of the `M31^(4N)` probe tuples. -/
theorem lpn_settlement_sound {T K N : Nat} (Xp : Mat Int T K) (W : Mat Int K N) (Y : Mat Int T N)
    (i0 : Fin T) (j0 : Fin N) (hD : ¬ ((m31 : Nat) : Int) ∣ Y i0 j0 - (Xp * W) i0 j0) :
    tupleCount m31 N 4 (allProbes (legAccept m31 Xp W Y) 4) * m31 ^ 4 ≤ m31 ^ (N * 4) :=
  leg_k_count_mul_le (by decide) m31_is_prime Xp W Y i0 j0 hD 4

/-! ## 3. Exact output -/

section Congruence

variable {T K N n1 : Nat}

/-- Entrywise congruence modulo `p`. -/
def MEq (p : Int) {m n : Nat} (A B : Mat Int m n) : Prop := ∀ i j, p ∣ A i j - B i j

theorem ringSum_dvd (p : Int) : ∀ (k : Nat) (f : Fin k → Int), (∀ t, p ∣ f t) → p ∣ ringSum k f
  | 0, _, _ => Int.dvd_zero p
  | k + 1, f, h => by
    rw [ringSum_succ]
    exact Int.dvd_add (h _) (ringSum_dvd p k _ (fun t => h _))

theorem mEq_mul_left (p : Int) {m k n : Nat} {A A' : Mat Int m k} (W : Mat Int k n) (h : MEq p A A') :
    MEq p (A * W) (A' * W) := by
  intro i j
  show p ∣ ringSum k (fun t => A i t * W t j) - ringSum k (fun t => A' i t * W t j)
  rw [← ringSum_sub]
  apply ringSum_dvd
  intro t
  rw [← sub_mul' (A i t) (A' i t) (W t j)]
  exact Int.dvd_trans (h i t) (Int.dvd_mul_right _ _)

theorem mEq_mul_right (p : Int) {m k n : Nat} (A : Mat Int m k) {B B' : Mat Int k n} (h : MEq p B B') :
    MEq p (A * B) (A * B') := by
  intro i j
  show p ∣ ringSum k (fun t => A i t * B t j) - ringSum k (fun t => A i t * B' t j)
  rw [← ringSum_sub]
  apply ringSum_dvd
  intro t
  rw [← mul_sub' (A i t) (B t j) (B' t j)]
  exact Int.dvd_trans (h t j) (Int.dvd_mul_left _ _)

theorem masked_row_mul (Xc : Mat Int T K) (Hc : Mat Int T n1) (Lt : Mat Int n1 K) (Sc : Mat Int T K)
    (W : Mat Int K N) (i : Fin T) (j : Fin N) :
    ((Xc + (Hc * Lt + Sc)) * W) i j = (Xc * W) i j + (Hc * (Lt * W)) i j + (Sc * W) i j := by
  rw [mat_add_mul, mat_add_mul, mat_mul_assoc]
  show (Xc * W) i j + ((Hc * (Lt * W)) i j + (Sc * W) i j) = _
  omega

/-- **`lpn_output_congr`**: `Y - C0 - C1 - C2 = X W (mod p)` from

* `hY`: the settled product, `Y = Xp W`;
* `hXp`: `Xp` is the sum of the three masked shares `Xc + (Hc Lt + Sc)`;
* `hLtW`: the hint is `Lt W`;
* `hC`: each correction is `Cc = Hc LtW + Sc W`;
* `hX`: the three input shares sum to `X`. -/
theorem lpn_output_congr (p : Int) (X : Mat Int T K) (W : Mat Int K N) (Lt : Mat Int n1 K) (LtW : Mat Int n1 N)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 : Mat Int T N)
    (hY : MEq p Y (Xp * W))
    (hXp : MEq p Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hLtW : MEq p LtW (Lt * W))
    (hC0 : MEq p C0 (H0 * LtW + S0 * W)) (hC1 : MEq p C1 (H1 * LtW + S1 * W)) (hC2 : MEq p C2 (H2 * LtW + S2 * W))
    (hX : MEq p (X0 + X1 + X2) X) :
    ∀ i j, p ∣ (Y i j - C0 i j - C1 i j - C2 i j) - (X * W) i j := by
  intro i j
  have d1 := hY i j
  have d2 := mEq_mul_left p W hXp i j
  have d40 := mEq_mul_right p H0 hLtW i j
  have d41 := mEq_mul_right p H1 hLtW i j
  have d42 := mEq_mul_right p H2 hLtW i j
  have d50 := hC0 i j
  have d51 := hC1 i j
  have d52 := hC2 i j
  have d7 := mEq_mul_left p W hX i j
  have e3 : ((X0 + (H0 * Lt + S0) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))) * W) i j =
      ((X0 + (H0 * Lt + S0)) * W) i j + ((X1 + (H1 * Lt + S1)) * W) i j + ((X2 + (H2 * Lt + S2)) * W) i j := by
    rw [mat_add_mul, mat_add_mul]; rfl
  have e6 : ((X0 + X1 + X2) * W) i j = (X0 * W) i j + (X1 * W) i j + (X2 * W) i j := by
    rw [mat_add_mul, mat_add_mul]; rfl
  have r0 := masked_row_mul X0 H0 Lt S0 W i j
  have r1 := masked_row_mul X1 H1 Lt S1 W i j
  have r2 := masked_row_mul X2 H2 Lt S2 W i j
  have hc0 : (H0 * LtW + S0 * W) i j = (H0 * LtW) i j + (S0 * W) i j := rfl
  have hc1 : (H1 * LtW + S1 * W) i j = (H1 * LtW) i j + (S1 * W) i j := rfl
  have hc2 : (H2 * LtW + S2 * W) i j = (H2 * LtW) i j + (S2 * W) i j := rfl
  rw [hc0] at d50
  rw [hc1] at d51
  rw [hc2] at d52
  have key : (Y i j - C0 i j - C1 i j - C2 i j) - (X * W) i j =
      (Y i j - (Xp * W) i j)
      + ((Xp * W) i j - ((X0 + (H0 * Lt + S0) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))) * W) i j)
      - ((H0 * LtW) i j - (H0 * (Lt * W)) i j)
      - ((H1 * LtW) i j - (H1 * (Lt * W)) i j)
      - ((H2 * LtW) i j - (H2 * (Lt * W)) i j)
      - (C0 i j - ((H0 * LtW) i j + (S0 * W) i j))
      - (C1 i j - ((H1 * LtW) i j + (S1 * W) i j))
      - (C2 i j - ((H2 * LtW) i j + (S2 * W) i j))
      + (((X0 + X1 + X2) * W) i j - (X * W) i j) := by
    omega
  rw [key]
  exact Int.dvd_add (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub
    (Int.dvd_add d1 d2) d40) d41) d42) d50) d51) d52) d7

end Congruence

/-- `reconstruct`'s centered representative: `s > p / 2 -> s - p`, with `s = z mod p`. -/
def centered (p z : Int) : Int := if z % p > p / 2 then z % p - p else z % p

/-- For `p = M31`, a value with `2 |v| < p` is recovered from any `z = v (mod p)`. -/
theorem centered_m31 (z v : Int) (hd : (2147483647 : Int) ∣ z - v) (hv : 2 * v.natAbs < 2147483647) :
    centered 2147483647 z = v := by
  unfold centered
  split <;> omega

/-- Without the bound, an entry `v = (p + 1) / 2` comes back as `v - p`. -/
theorem centered_wrong_for_entry_at_half_p : centered 2147483647 1073741824 = 1073741824 - 2147483647 := by
  unfold centered; decide

theorem natAbs_ringSum_le : ∀ (k : Nat) (f : Fin k → Int), (ringSum k f).natAbs ≤ ringSum k (fun t => (f t).natAbs)
  | 0, _ => Nat.le_refl 0
  | k + 1, f => by
    rw [ringSum_succ, ringSum_succ]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (natAbs_ringSum_le k _) _)

theorem ringSum_le_nat : ∀ (k : Nat) (f g : Fin k → Nat), (∀ t, f t ≤ g t) → ringSum k f ≤ ringSum k g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, f, g, h => by
    rw [ringSum_succ, ringSum_succ]
    exact Nat.add_le_add (h _) (ringSum_le_nat k _ _ (fun t => h _))

/-- `|(X W)_ij| <= 128 * l1` for `|x| <= 128` and column `L1` norms of `W` at most `l1`. -/
theorem xw_bound {T K N : Nat} (X : Mat Int T K) (W : Mat Int K N) (l1 : Nat)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1) (i : Fin T) (j : Fin N) :
    ((X * W) i j).natAbs ≤ 128 * l1 := by
  show (ringSum K (fun t => X i t * W t j)).natAbs ≤ _
  refine Nat.le_trans (natAbs_ringSum_le K _) ?_
  refine Nat.le_trans (ringSum_le_nat K _ (fun t => 128 * (W t j).natAbs) (fun t => ?_)) ?_
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ (hx i t)
  · rw [← mul_ringSum]; exact Nat.mul_le_mul_left _ (hw j)

/-- **`lpn_output_exact`**: under the hypotheses of `lpn_output_congr` with `p = M31`, `int8` inputs and the hint's
    range check `2 * 128 * l1 < p`, every reconstructed entry is the integer `(X W)_ij`. -/
theorem lpn_output_exact {T K N n1 : Nat} (X : Mat Int T K) (W : Mat Int K N) (Lt : Mat Int n1 K) (LtW : Mat Int n1 N)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 : Mat Int T N) (l1 : Nat)
    (hY : MEq 2147483647 Y (Xp * W))
    (hXp : MEq 2147483647 Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hLtW : MEq 2147483647 LtW (Lt * W))
    (hC0 : MEq 2147483647 C0 (H0 * LtW + S0 * W)) (hC1 : MEq 2147483647 C1 (H1 * LtW + S1 * W))
    (hC2 : MEq 2147483647 C2 (H2 * LtW + S2 * W))
    (hX : MEq 2147483647 (X0 + X1 + X2) X)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647) :
    ∀ i j, centered 2147483647 (Y i j - C0 i j - C1 i j - C2 i j) = (X * W) i j := by
  intro i j
  apply centered_m31
  · exact lpn_output_congr 2147483647 X W Lt LtW X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2
      hY hXp hLtW hC0 hC1 hC2 hX i j
  · have := xw_bound X W l1 hx hw i j
    omega

theorem m31_eq : (m31 : Int) = 2147483647 := by decide

/-- **`lpn_wrong_output_rare`**: with every relation of `lpn_output_exact` except the settled product, a wrong
    reconstructed entry forces some entry of `Y` to differ from `Xp W` modulo `M31`, so the four secret probes accept
    for at most `M31^(4N) / M31^4` of the probe tuples. -/
theorem lpn_wrong_output_rare {T K N n1 : Nat} (X : Mat Int T K) (W : Mat Int K N) (Lt : Mat Int n1 K)
    (LtW : Mat Int n1 N) (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 : Mat Int T N) (l1 : Nat)
    (hXp : MEq 2147483647 Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hLtW : MEq 2147483647 LtW (Lt * W))
    (hC0 : MEq 2147483647 C0 (H0 * LtW + S0 * W)) (hC1 : MEq 2147483647 C1 (H1 * LtW + S1 * W))
    (hC2 : MEq 2147483647 C2 (H2 * LtW + S2 * W))
    (hX : MEq 2147483647 (X0 + X1 + X2) X)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647) (i : Fin T) (j : Fin N)
    (hwrong : centered 2147483647 (Y i j - C0 i j - C1 i j - C2 i j) ≠ (X * W) i j) :
    tupleCount m31 N 4 (allProbes (legAccept m31 Xp W Y) 4) * m31 ^ 4 ≤ m31 ^ (N * 4) := by
  have hbad : ∃ i0 j0, ¬ (2147483647 : Int) ∣ Y i0 j0 - (Xp * W) i0 j0 :=
    Classical.byContradiction (fun hne => hwrong (lpn_output_exact X W Lt LtW X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2 l1
      (fun i0 j0 => Classical.byContradiction (fun hd => hne ⟨i0, j0, hd⟩)) hXp hLtW hC0 hC1 hC2 hX hx hw hl1 i j))
  obtain ⟨i0, j0, hd⟩ := hbad
  exact lpn_settlement_sound Xp W Y i0 j0 (by rw [m31_eq]; exact hd)

/-- **`lpn_masked_y_exact`**: masking `Y` by pair `{1,2}`'s `m12` before Custodian 0 sees it
    (`Y0 = Y + m12`, Custodian 1 subtracts `m12`) leaves the sum of the three unmasked shares identical. -/
theorem lpn_masked_y_exact {T N : Nat} (Y C0 C1 C2 m12 : Mat Int T N) (i : Fin T) (j : Fin N) :
    ((Y i j + m12 i j) - C0 i j) + (-C1 i j - m12 i j) + (-C2 i j) = Y i j - C0 i j - C1 i j - C2 i j := by
  omega

/-- **`lpn_honest_pair_sound`**: even when Miner + corrupt custodian `c` know the two probe sets `S_c, S_{c-1}`,
    the remaining honest pair `S_{(c+1)%3}` holds four independent probes whose soundness bound is `M31^-4`. -/
theorem lpn_honest_pair_sound {T K N : Nat} (Xp : Mat Int T K) (W : Mat Int K N) (Y : Mat Int T N)
    (i0 : Fin T) (j0 : Fin N) (hD : ¬ ((m31 : Nat) : Int) ∣ Y i0 j0 - (Xp * W) i0 j0) :
    tupleCount m31 N 4 (allProbes (legAccept m31 Xp W Y) 4) * m31 ^ 4 ≤ m31 ^ (N * 4) :=
  lpn_settlement_sound Xp W Y i0 j0 hD

/-! ## 4. Deployed dual-distinguisher bound -/

/-- `acc * prod_{i < m} (a - i)`, accumulator form so the kernel evaluates it as a loop. -/
def prodDescAcc (a : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | m + 1, acc => prodDescAcc a m ((a - m) * acc)

/-- `prod_{i < m} (a - i)`. -/
def prodDesc (a m : Nat) : Nat := prodDescAcc a m 1

theorem prodDescAcc_eq (a : Nat) : ∀ m acc, prodDescAcc a m acc = acc * prodDescAcc a m 1
  | 0, acc => (Nat.mul_one acc).symm
  | m + 1, acc => by
    show prodDescAcc a m ((a - m) * acc) = acc * prodDescAcc a m ((a - m) * 1)
    rw [prodDescAcc_eq a m ((a - m) * acc), prodDescAcc_eq a m ((a - m) * 1), Nat.mul_one, ← Nat.mul_assoc,
      Nat.mul_comm acc (a - m)]

/-- The recursive reading: `prod_{i < m + 1} (a - i) = (a - m) * prod_{i < m} (a - i)`. -/
theorem prodDesc_succ (a m : Nat) : prodDesc a (m + 1) = (a - m) * prodDesc a m := by
  show prodDescAcc a m ((a - m) * 1) = (a - m) * prodDescAcc a m 1
  rw [prodDescAcc_eq a m ((a - m) * 1), Nat.mul_one]

/-- `prod_{i < m} (K - t - i) * 2^bits <= prod_{i < m} (K - i)`: a weight-`m` dual word misses an exact-weight-`t`
    error with probability at most `2^-bits`. -/
def dualOk (K m t bits : Nat) : Bool := Nat.ble (prodDesc (K - t) m * 2 ^ bits) (prodDesc K m)

theorem dualOk_iff (K m t bits : Nat) :
    dualOk K m t bits = true ↔ prodDesc (K - t) m * 2 ^ bits ≤ prodDesc K m :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- `prod_{i = lo}^{lo + len - 1} (a - i)`. -/
def prodRange (a lo : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => (a - lo) * prodRange a (lo + 1) len

theorem prodRange_add (a lo m n : Nat) :
    prodRange a lo (m + n) = prodRange a lo m * prodRange a (lo + m) n := by
  induction m generalizing lo with
  | zero => simp [prodRange]
  | succ m ih =>
    rw [Nat.succ_add, prodRange, prodRange, ih (lo + 1), Nat.mul_assoc,
      show lo + 1 + m = lo + (m + 1) by omega]

theorem prodRange_eq_prodDesc (a : Nat) : ∀ m, prodRange a 0 m = prodDesc a m
  | 0 => by simp [prodRange, prodDesc, prodDescAcc]
  | m + 1 => by
    rw [prodRange_add a 0 m 1, prodRange_eq_prodDesc a m, prodDesc_succ]
    simp only [Nat.zero_add, prodRange, Nat.mul_one]
    exact Nat.mul_comm _ _

/-- Fixed-point scale `S = 2^32` for witness-checked ratio certificates (keeps every intermediate `< 2^66`,
    zero `rfl` big-int blowup and zero AST duplication in kernel reduction). -/
def certScale : Nat := 4294967296

theorem certScale_pos : 0 < certScale := by decide

/-- Small power of two (`d ≤ 2`), evaluated without calling `Nat.pow`. -/
def shift2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 4

theorem shift2_eq (d : Nat) (hd : d ≤ 2) : shift2 d = 2 ^ d := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem step_mul_upper {n1 d1 n2 d2 u1 s1 u2 s2 u s : Nat}
    (h1 : n1 * certScale * 2 ^ s1 ≤ d1 * u1)
    (h2 : n2 * certScale * 2 ^ s2 ≤ d2 * u2)
    (hs : s1 + s2 ≤ s) (hd : s - (s1 + s2) ≤ 2)
    (hchk : u1 * u2 * shift2 (s - (s1 + s2)) ≤ certScale * u) :
    (n1 * n2) * certScale * 2 ^ s ≤ (d1 * d2) * u := by
  have hpow : 2 ^ s = 2 ^ s1 * 2 ^ s2 * shift2 (s - (s1 + s2)) := by
    rw [shift2_eq _ hd, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_cancel' hs]
  have hmul := Nat.mul_le_mul_right (shift2 (s - (s1 + s2))) (Nat.mul_le_mul h1 h2)
  have hl : (n1 * n2) * certScale * 2 ^ s * certScale =
      (n1 * certScale * 2 ^ s1) * (n2 * certScale * 2 ^ s2) * shift2 (s - (s1 + s2)) := by
    rw [hpow]; ac_rfl
  have hr : (d1 * u1) * (d2 * u2) * shift2 (s - (s1 + s2)) =
      (d1 * d2) * (u1 * u2 * shift2 (s - (s1 + s2))) := by ac_rfl
  have hr2 : (d1 * d2) * (certScale * u) = (d1 * d2) * u * certScale := by ac_rfl
  have hstep := Nat.le_trans hmul (by rw [hr]; exact Nat.mul_le_mul_left (d1 * d2) hchk)
  rw [← hl, hr2] at hstep
  exact Nat.le_of_mul_le_mul_right hstep certScale_pos

theorem step_mul_lower {n1 d1 n2 d2 l1 s1 l2 s2 l s : Nat}
    (h1 : d1 * l1 ≤ n1 * certScale * 2 ^ s1)
    (h2 : d2 * l2 ≤ n2 * certScale * 2 ^ s2)
    (hs : s1 + s2 ≤ s) (hd : s - (s1 + s2) ≤ 2)
    (hchk : certScale * l ≤ l1 * l2 * shift2 (s - (s1 + s2))) :
    (d1 * d2) * l ≤ (n1 * n2) * certScale * 2 ^ s := by
  have hpow : 2 ^ s = 2 ^ s1 * 2 ^ s2 * shift2 (s - (s1 + s2)) := by
    rw [shift2_eq _ hd, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_cancel' hs]
  have hmul := Nat.mul_le_mul_right (shift2 (s - (s1 + s2))) (Nat.mul_le_mul h1 h2)
  have hl1 : (d1 * d2) * l * certScale = (d1 * d2) * (certScale * l) := by ac_rfl
  have hl2 : (d1 * d2) * (l1 * l2 * shift2 (s - (s1 + s2))) =
      (d1 * l1) * (d2 * l2) * shift2 (s - (s1 + s2)) := by ac_rfl
  have hr : (n1 * certScale * 2 ^ s1) * (n2 * certScale * 2 ^ s2) * shift2 (s - (s1 + s2)) =
      (n1 * n2) * certScale * 2 ^ s * certScale := by
    rw [hpow]; ac_rfl
  have hstep := Nat.le_trans (Nat.mul_le_mul_left (d1 * d2) hchk) (by rw [hl2]; exact hmul)
  rw [← hl1, hr] at hstep
  exact Nat.le_of_mul_le_mul_right hstep certScale_pos

/-- Witness tree for binary exponentiation of a fixed-point bound `(u, s)`: each node stores its own `(u, s)` so
    checking visits every node once with O(1) field projections and 64-bit arithmetic. -/
inductive PowCert where
  | zero
  | dbl (c : PowCert) (u s : Nat)
  | inc (c : PowCert) (u s : Nat)

def PowCert.u : PowCert → Nat
  | .zero => certScale
  | .dbl _ u _ => u
  | .inc _ u _ => u

def PowCert.s : PowCert → Nat
  | .zero => 0
  | .dbl _ _ s => s
  | .inc _ _ s => s

def PowCert.exp : PowCert → Nat
  | .zero => 0
  | .dbl c _ _ => 2 * c.exp
  | .inc c _ _ => c.exp + 1

def PowCert.checkUpper (bu bs : Nat) : PowCert → Bool
  | .zero => true
  | .dbl c u s =>
    Nat.ble (2 * c.s) s && Nat.ble (s - 2 * c.s) 2 &&
    Nat.ble (c.u * c.u * shift2 (s - 2 * c.s)) (certScale * u) &&
    c.checkUpper bu bs
  | .inc c u s =>
    Nat.ble (c.s + bs) s && Nat.ble (s - (c.s + bs)) 2 &&
    Nat.ble (c.u * bu * shift2 (s - (c.s + bs))) (certScale * u) &&
    c.checkUpper bu bs

def PowCert.checkLower (bl bs : Nat) : PowCert → Bool
  | .zero => true
  | .dbl c l s =>
    Nat.ble (2 * c.s) s && Nat.ble (s - 2 * c.s) 2 &&
    Nat.ble (certScale * l) (c.u * c.u * shift2 (s - 2 * c.s)) &&
    c.checkLower bl bs
  | .inc c l s =>
    Nat.ble (c.s + bs) s && Nat.ble (s - (c.s + bs)) 2 &&
    Nat.ble (certScale * l) (c.u * bl * shift2 (s - (c.s + bs))) &&
    c.checkLower bl bs

theorem PowCert.upper_sound {num den bu bs : Nat}
    (hb : num * certScale * 2 ^ bs ≤ den * bu) :
    ∀ c : PowCert, c.checkUpper bu bs = true →
      num ^ c.exp * certScale * 2 ^ c.s ≤ den ^ c.exp * c.u
  | .zero, _ => by simp [PowCert.exp, PowCert.s, PowCert.u]
  | .dbl c u s, hc => by
    simp only [PowCert.checkUpper, Bool.and_eq_true] at hc
    have hih := upper_sound hb c hc.2
    have h2s : 2 * c.s ≤ s := Nat.le_of_ble_eq_true hc.1.1.1
    have hd : s - 2 * c.s ≤ 2 := Nat.le_of_ble_eq_true hc.1.1.2
    have hchk : c.u * c.u * shift2 (s - 2 * c.s) ≤ certScale * u := Nat.le_of_ble_eq_true hc.1.2
    have hst := step_mul_upper (s := s) hih hih (by omega) (by omega) (by simpa [Nat.two_mul] using hchk)
    simpa [PowCert.exp, PowCert.u, PowCert.s, Nat.two_mul, Nat.pow_add] using hst
  | .inc c u s, hc => by
    simp only [PowCert.checkUpper, Bool.and_eq_true] at hc
    have hih := upper_sound hb c hc.2
    have hst := step_mul_upper hih hb (Nat.le_of_ble_eq_true hc.1.1.1)
      (Nat.le_of_ble_eq_true hc.1.1.2) (Nat.le_of_ble_eq_true hc.1.2)
    simpa [PowCert.exp, PowCert.u, PowCert.s, Nat.pow_succ] using hst

theorem PowCert.lower_sound {num den bl bs : Nat}
    (hb : den * bl ≤ num * certScale * 2 ^ bs) :
    ∀ c : PowCert, c.checkLower bl bs = true →
      den ^ c.exp * c.u ≤ num ^ c.exp * certScale * 2 ^ c.s
  | .zero, _ => by simp [PowCert.exp, PowCert.s, PowCert.u]
  | .dbl c l s, hc => by
    simp only [PowCert.checkLower, Bool.and_eq_true] at hc
    have hih := lower_sound hb c hc.2
    have h2s : 2 * c.s ≤ s := Nat.le_of_ble_eq_true hc.1.1.1
    have hd : s - 2 * c.s ≤ 2 := Nat.le_of_ble_eq_true hc.1.1.2
    have hchk : certScale * l ≤ c.u * c.u * shift2 (s - 2 * c.s) := Nat.le_of_ble_eq_true hc.1.2
    have hst := step_mul_lower (s := s) hih hih (by omega) (by omega) (by simpa [Nat.two_mul] using hchk)
    simpa [PowCert.exp, PowCert.u, PowCert.s, Nat.two_mul, Nat.pow_add] using hst
  | .inc c l s, hc => by
    simp only [PowCert.checkLower, Bool.and_eq_true] at hc
    have hih := lower_sound hb c hc.2
    have hst := step_mul_lower hih hb (Nat.le_of_ble_eq_true hc.1.1.1)
      (Nat.le_of_ble_eq_true hc.1.1.2) (Nat.le_of_ble_eq_true hc.1.2)
    simpa [PowCert.exp, PowCert.u, PowCert.s, Nat.pow_succ] using hst

/-- Helper: `(X + t) * (X - t) + t * t = X * X` for `t ≤ X`. -/
private theorem diff_sq_nat (X t : Nat) (ht : t ≤ X) : (X + t) * (X - t) + t * t = X * X := by
  have hX : X = (X - t) + t := by omega
  have h1 : (X + t) * (X - t) = X * (X - t) + t * (X - t) := Nat.add_mul X t (X - t)
  have h2 : X * (X - t) = (X - t) * (X - t) + t * (X - t) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  have h3 : X * X = (X - t) * (X - t) + (X - t) * t + t * (X - t) + t * t := by
    conv => lhs; rw [hX]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hc : (X - t) * t = t * (X - t) := Nat.mul_comm _ _
  omega

/-- Helper: `4 * ((x - p) * (x - q)) + (q - p)^2 = (2 x - (p + q))^2` for `p ≤ q ≤ x`. -/
private theorem pair_sq_id (x p q : Nat) (hpq : p ≤ q) (hqx : q ≤ x) :
    4 * ((x - p) * (x - q)) + (q - p) * (q - p) = (2 * x - (p + q)) * (2 * x - (p + q)) := by
  let X := 2 * x - (p + q)
  let t := q - p
  have htX : t ≤ X := by omega
  have h1 : 2 * (x - p) = X + t := by omega
  have h2 : 2 * (x - q) = X - t := by omega
  have h3 : 4 * ((x - p) * (x - q)) = (2 * (x - p)) * (2 * (x - q)) := by
    calc 4 * ((x - p) * (x - q)) = (2 * 2) * ((x - p) * (x - q)) := rfl
      _ = (2 * (x - p)) * (2 * (x - q)) := by ac_rfl
  rw [h3, h1, h2]
  exact diff_sq_nat X t htX

/-- Exact pairing identity (midpoint concavity of `log (1 - t/x)`): for `a ≤ b` and `i ≤ j ≤ a`,
    `(a - i)(a - j) * (2 b - (i + j))^2 ≤ (b - i)(b - j) * (2 a - (i + j))^2`. -/
theorem pair_mid_upper (a b i j : Nat) (hab : a ≤ b) (hij : i ≤ j) (hja : j ≤ a) :
    (a - i) * (a - j) * (2 * b - (i + j)) ^ 2 ≤ (b - i) * (b - j) * (2 * a - (i + j)) ^ 2 := by
  let A := 2 * a - (i + j)
  let B := 2 * b - (i + j)
  let d := j - i
  have hAB : A ≤ B := by omega
  have hA : 4 * ((a - i) * (a - j)) + d * d = A * A := pair_sq_id a i j hij hja
  have hB : 4 * ((b - i) * (b - j)) + d * d = B * B := pair_sq_id b i j hij (by omega)
  have hd2 : d * d * (A * A) ≤ d * d * (B * B) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hAB hAB)
  have hEq : 4 * ((a - i) * (a - j) * (B * B)) + d * d * (B * B) =
      4 * ((b - i) * (b - j) * (A * A)) + d * d * (A * A) := by
    have l1 : 4 * ((a - i) * (a - j) * (B * B)) + d * d * (B * B) =
        (4 * ((a - i) * (a - j)) + d * d) * (B * B) := by
      rw [Nat.add_mul]; exact congrArg (· + d * d * (B * B)) (by ac_rfl)
    have l2 : 4 * ((b - i) * (b - j) * (A * A)) + d * d * (A * A) =
        (4 * ((b - i) * (b - j)) + d * d) * (A * A) := by
      rw [Nat.add_mul]; exact congrArg (· + d * d * (A * A)) (by ac_rfl)
    rw [l1, l2, hA, hB, Nat.mul_comm]
  have h4 : 4 * ((a - i) * (a - j) * (B * B)) ≤ 4 * ((b - i) * (b - j) * (A * A)) := by omega
  have h2 := Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 4)
  simpa only [Nat.pow_two] using h2

/-- Exact pairing endpoint lower bound: for `a ≤ b`, `lo0 ≤ i ≤ j ≤ hi0 ≤ a` with `i + j = lo0 + hi0`,
    `(a - lo0)(a - hi0) * ((b - i)(b - j)) ≤ (b - lo0)(b - hi0) * ((a - i)(a - j))`. -/
theorem pair_end_lower (a b lo0 hi0 i j : Nat)
    (hab : a ≤ b) (hlo : lo0 ≤ i) (hij : i ≤ j) (_hhi : j ≤ hi0) (hha : hi0 ≤ a)
    (hsum : i + j = lo0 + hi0) :
    (a - lo0) * (a - hi0) * ((b - i) * (b - j)) ≤ (b - lo0) * (b - hi0) * ((a - i) * (a - j)) := by
  let A := 2 * a - (lo0 + hi0)
  let B := 2 * b - (lo0 + hi0)
  let D := hi0 - lo0
  let d := j - i
  have hAB : A ≤ B := by omega
  have hdD : d ≤ D := by omega
  have ha0 : 4 * ((a - lo0) * (a - hi0)) + D * D = A * A := pair_sq_id a lo0 hi0 (by omega) hha
  have hb0 : 4 * ((b - lo0) * (b - hi0)) + D * D = B * B := pair_sq_id b lo0 hi0 (by omega) (by omega)
  have hai : 4 * ((a - i) * (a - j)) + d * d = A * A := by
    have := pair_sq_id a i j hij (by omega); rwa [hsum] at this
  have hbi : 4 * ((b - i) * (b - j)) + d * d = B * B := by
    have := pair_sq_id b i j hij (by omega); rwa [hsum] at this
  let pa0 := 4 * ((a - lo0) * (a - hi0))
  let pb0 := 4 * ((b - lo0) * (b - hi0))
  let pai := 4 * ((a - i) * (a - j))
  let pbi := 4 * ((b - i) * (b - j))
  have hdiff : D * D - d * d + d * d = D * D := Nat.sub_add_cancel (Nat.mul_le_mul hdD hdD)
  have hABsq : B * B - A * A + A * A = B * B := Nat.sub_add_cancel (Nat.mul_le_mul hAB hAB)
  have h1 : (pa0 + D * D) * (pbi + d * d) = (pb0 + D * D) * (pai + d * d) := by
    show (4 * ((a - lo0) * (a - hi0)) + D * D) * (4 * ((b - i) * (b - j)) + d * d) =
         (4 * ((b - lo0) * (b - hi0)) + D * D) * (4 * ((a - i) * (a - j)) + d * d)
    rw [ha0, hb0, hai, hbi, Nat.mul_comm]
  have hgap : d * d * (B * B) + D * D * (A * A) ≤ d * d * (A * A) + D * D * (B * B) := by
    have hL : D * D * (B * B) = (D * D - d * d) * (B * B - A * A) + (D * D - d * d) * (A * A) +
        d * d * (B * B - A * A) + d * d * (A * A) := by
      conv => lhs; rw [← hdiff, ← hABsq]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hA1 : (D * D - d * d) * (A * A) + d * d * (A * A) = D * D * (A * A) := by
      rw [← Nat.add_mul, hdiff]
    have hB1 : d * d * (B * B - A * A) + d * d * (A * A) = d * d * (B * B) := by
      rw [← Nat.mul_add, hABsq]
    omega
  have hpa : pa0 * pbi ≤ pb0 * pai := by
    have hL : (pa0 + D * D) * (pbi + d * d) + D * D * (d * d) =
        pa0 * pbi + D * D * (B * B) + d * d * (A * A) := by
      have he : (pa0 + D * D) * (pbi + d * d) = pa0 * pbi + pa0 * (d * d) + D * D * pbi + D * D * (d * d) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hbi2 : D * D * pbi + D * D * (d * d) = D * D * (B * B) := by rw [← Nat.mul_add]; exact congrArg (D * D * ·) hbi
      have ha02 : pa0 * (d * d) + D * D * (d * d) = d * d * (A * A) := by
        rw [← Nat.add_mul, Nat.mul_comm]; exact congrArg (d * d * ·) ha0
      omega
    have hR : (pb0 + D * D) * (pai + d * d) + D * D * (d * d) =
        pb0 * pai + D * D * (A * A) + d * d * (B * B) := by
      have he : (pb0 + D * D) * (pai + d * d) = pb0 * pai + pb0 * (d * d) + D * D * pai + D * D * (d * d) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hai2 : D * D * pai + D * D * (d * d) = D * D * (A * A) := by rw [← Nat.mul_add]; exact congrArg (D * D * ·) hai
      have hb02 : pb0 * (d * d) + D * D * (d * d) = d * d * (B * B) := by
        rw [← Nat.add_mul, Nat.mul_comm]; exact congrArg (d * d * ·) hb0
      omega
    omega
  have h16 : 16 * ((a - lo0) * (a - hi0) * ((b - i) * (b - j))) ≤
      16 * ((b - lo0) * (b - hi0) * ((a - i) * (a - j))) := by
    have l1 : 16 * ((a - lo0) * (a - hi0) * ((b - i) * (b - j))) = pa0 * pbi := by
      show (4 * 4) * ((a - lo0) * (a - hi0) * ((b - i) * (b - j))) =
        (4 * ((a - lo0) * (a - hi0))) * (4 * ((b - i) * (b - j)))
      ac_rfl
    have l2 : 16 * ((b - lo0) * (b - hi0) * ((a - i) * (a - j))) = pb0 * pai := by
      show (4 * 4) * ((b - lo0) * (b - hi0) * ((a - i) * (a - j))) =
        (4 * ((b - lo0) * (b - hi0))) * (4 * ((a - i) * (a - j)))
      ac_rfl
    rw [l1, l2]; exact hpa
  exact Nat.le_of_mul_le_mul_left h16 (by decide : 0 < 16)

theorem prodRange_peel_ends (a lo len : Nat) :
    prodRange a lo (len + 2) = (a - lo) * (a - (lo + len + 1)) * prodRange a (lo + 1) len := by
  rw [show len + 2 = (1 + len) + 1 by omega, prodRange_add a lo (1 + len) 1, prodRange_add a lo 1 len]
  simp only [prodRange, Nat.mul_one]
  rw [show lo + (1 + len) = lo + len + 1 by omega]
  ac_rfl

/-- Exact midpoint-bound for a whole block `[lo, lo + len)`:
    `prod_{i=lo}^{lo+len-1} (a - i)/(b - i) ≤ ((2a - (2lo + len - 1)) / (2b - (2lo + len - 1)))^len`. -/
theorem prodRange_upper_mid (a b : Nat) (hab : a ≤ b) :
    ∀ (len lo : Nat), lo + len ≤ a →
      prodRange a lo len * (2 * b - (2 * lo + len - 1)) ^ len ≤
      prodRange b lo len * (2 * a - (2 * lo + len - 1)) ^ len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo hle
    match len with
    | 0 => simp [prodRange]
    | 1 =>
      simp only [prodRange, Nat.mul_one, Nat.pow_one]
      have h1 : 2 * b - (2 * lo + 1 - 1) = 2 * (b - lo) := by omega
      have h2 : 2 * a - (2 * lo + 1 - 1) = 2 * (a - lo) := by omega
      rw [h1, h2]
      exact Nat.le_of_eq (by ac_rfl)
    | len' + 2 =>
      rw [prodRange_peel_ends a lo len', prodRange_peel_ends b lo len']
      have hsum : 2 * lo + (len' + 2) - 1 = lo + (lo + len' + 1) := by omega
      have hsum_in : 2 * (lo + 1) + len' - 1 = 2 * lo + (len' + 2) - 1 := by omega
      have hpair := pair_mid_upper a b lo (lo + len' + 1) hab (by omega) (by omega)
      rw [← hsum] at hpair
      have hinner := ih len' (by omega) (lo + 1) (by omega)
      rw [hsum_in] at hinner
      have hmul := Nat.mul_le_mul hpair hinner
      have hadd : len' + 2 = 2 + len' := by omega
      rw [hadd, Nat.pow_add, Nat.pow_add, ← hadd]
      have hl : (a - lo) * (a - (lo + len' + 1)) * prodRange a (lo + 1) len' *
          ((2 * b - (2 * lo + (len' + 2) - 1)) ^ 2 * (2 * b - (2 * lo + (len' + 2) - 1)) ^ len') =
          ((a - lo) * (a - (lo + len' + 1)) * (2 * b - (2 * lo + (len' + 2) - 1)) ^ 2) *
          (prodRange a (lo + 1) len' * (2 * b - (2 * lo + (len' + 2) - 1)) ^ len') := by ac_rfl
      have hr : (b - lo) * (b - (lo + len' + 1)) * prodRange b (lo + 1) len' *
          ((2 * a - (2 * lo + (len' + 2) - 1)) ^ 2 * (2 * a - (2 * lo + (len' + 2) - 1)) ^ len') =
          ((b - lo) * (b - (lo + len' + 1)) * (2 * a - (2 * lo + (len' + 2) - 1)) ^ 2) *
          (prodRange b (lo + 1) len' * (2 * a - (2 * lo + (len' + 2) - 1)) ^ len') := by ac_rfl
      rw [hl, hr]; exact hmul

/-- Exact endpoint-pair lower bound for `[lo, lo + len)` nested inside `[lo0, hi0]` with the same midpoint. -/
theorem prodRange_lower_nested (a b lo0 hi0 : Nat) (hab : a ≤ b) (hha : hi0 ≤ a) :
    ∀ (len lo : Nat), lo0 ≤ lo → lo + len ≤ hi0 + 1 → (0 < len → 2 * lo + len - 1 = lo0 + hi0) →
      prodRange b lo len * ((a - lo0) * (a - hi0)) ^ (len / 2) * (if len % 2 = 1 then a - (lo + len / 2) else 1) ≤
      prodRange a lo len * ((b - lo0) * (b - hi0)) ^ (len / 2) * (if len % 2 = 1 then b - (lo + len / 2) else 1) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo hlo hhi hmid
    match len with
    | 0 => simp [prodRange]
    | 1 =>
      simp only [prodRange, Nat.mul_one]
      simpa using Nat.le_of_eq (Nat.mul_comm (b - lo) (a - lo))
    | len' + 2 =>
      rw [prodRange_peel_ends a lo len', prodRange_peel_ends b lo len']
      have hpair := pair_end_lower a b lo0 hi0 lo (lo + len' + 1) hab hlo (by omega) (by omega) hha
        (by have := hmid (by omega); omega)
      have hinner := ih len' (by omega) (lo + 1) (by omega) (by omega) (fun _ => by have := hmid (by omega); omega)
      have hq : (len' + 2) / 2 = len' / 2 + 1 := by omega
      have hr : (len' + 2) % 2 = len' % 2 := by omega
      have hcent : lo + (len' / 2 + 1) = (lo + 1) + len' / 2 := by omega
      rw [hq, hr, hcent, Nat.pow_succ, Nat.pow_succ]
      have hmul := Nat.mul_le_mul hpair hinner
      have hl : (b - lo) * (b - (lo + len' + 1)) * prodRange b (lo + 1) len' *
          (((a - lo0) * (a - hi0)) ^ (len' / 2) * ((a - lo0) * (a - hi0))) *
          (if len' % 2 = 1 then a - (lo + 1 + len' / 2) else 1) =
          ((a - lo0) * (a - hi0) * ((b - lo) * (b - (lo + len' + 1)))) *
          (prodRange b (lo + 1) len' * ((a - lo0) * (a - hi0)) ^ (len' / 2) *
           (if len' % 2 = 1 then a - (lo + 1 + len' / 2) else 1)) := by ac_rfl
      have hrr : (a - lo) * (a - (lo + len' + 1)) * prodRange a (lo + 1) len' *
          (((b - lo0) * (b - hi0)) ^ (len' / 2) * ((b - lo0) * (b - hi0))) *
          (if len' % 2 = 1 then b - (lo + 1 + len' / 2) else 1) =
          ((b - lo0) * (b - hi0) * ((a - lo) * (a - (lo + len' + 1)))) *
          (prodRange a (lo + 1) len' * ((b - lo0) * (b - hi0)) ^ (len' / 2) *
           (if len' % 2 = 1 then b - (lo + 1 + len' / 2) else 1)) := by ac_rfl
      rw [hl, hrr]; exact hmul

/-- Witness for one block of an upper ratio certificate. -/
structure UpperBlockCert where
  len : Nat
  bu : Nat
  bs : Nat
  pow : PowCert
  nu : Nat
  ns : Nat

def checkUpperBlocks (a b m bits : Nat) : Nat → Nat → Nat → List UpperBlockCert → Bool
  | lo, acc_u, acc_s, [] =>
    Nat.beq lo m && Nat.ble bits acc_s && Nat.ble acc_u certScale
  | lo, acc_u, acc_s, bk :: rest =>
    let num := 2 * a - (2 * lo + bk.len - 1)
    let den := 2 * b - (2 * lo + bk.len - 1)
    Nat.ble 1 bk.len && Nat.ble (lo + bk.len) a &&
    Nat.ble bk.bs 2 && Nat.ble (num * certScale * shift2 bk.bs) (den * bk.bu) &&
    Nat.beq bk.pow.exp bk.len && bk.pow.checkUpper bk.bu bk.bs &&
    Nat.ble (acc_s + bk.pow.s) bk.ns && Nat.ble (bk.ns - (acc_s + bk.pow.s)) 2 &&
    Nat.ble (acc_u * bk.pow.u * shift2 (bk.ns - (acc_s + bk.pow.s))) (certScale * bk.nu) &&
    checkUpperBlocks a b m bits (lo + bk.len) bk.nu bk.ns rest

theorem checkUpperBlocks_sound (a b m bits : Nat) (hab : a ≤ b) :
    ∀ (blocks : List UpperBlockCert) (lo acc_u acc_s : Nat),
      prodRange a 0 lo * certScale * 2 ^ acc_s ≤ prodRange b 0 lo * acc_u →
      checkUpperBlocks a b m bits lo acc_u acc_s blocks = true →
      prodRange a 0 m * 2 ^ bits ≤ prodRange b 0 m
  | [], lo, acc_u, acc_s, hacc, hc => by
    simp only [checkUpperBlocks, Bool.and_eq_true] at hc
    have hlo : lo = m := Nat.eq_of_beq_eq_true hc.1.1
    subst hlo
    have hbits : bits ≤ acc_s := Nat.le_of_ble_eq_true hc.1.2
    have hu : acc_u ≤ certScale := Nat.le_of_ble_eq_true hc.2
    have h1 : prodRange a 0 lo * 2 ^ bits * certScale ≤ prodRange a 0 lo * certScale * 2 ^ acc_s := by
      have := Nat.mul_le_mul_left (prodRange a 0 lo * certScale) (Nat.pow_le_pow_right (by decide : 0 < 2) hbits)
      have heq : prodRange a 0 lo * 2 ^ bits * certScale = prodRange a 0 lo * certScale * 2 ^ bits := by ac_rfl
      rw [heq]; exact this
    have h2 : prodRange b 0 lo * acc_u ≤ prodRange b 0 lo * certScale := Nat.mul_le_mul_left _ hu
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_trans h1 hacc) h2) certScale_pos
  | bk :: rest, lo, acc_u, acc_s, hacc, hc => by
    simp only [checkUpperBlocks, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen1, hle⟩, hbs⟩, hfrac⟩, hexp⟩, hpowc⟩, hns⟩, hnd⟩, hmulc⟩, hrest⟩
    have hlen1' : 1 ≤ bk.len := Nat.le_of_ble_eq_true hlen1
    have hle' : lo + bk.len ≤ a := Nat.le_of_ble_eq_true hle
    have hbs' : bk.bs ≤ 2 := Nat.le_of_ble_eq_true hbs
    have hfrac' : (2 * a - (2 * lo + bk.len - 1)) * certScale * 2 ^ bk.bs ≤
        (2 * b - (2 * lo + bk.len - 1)) * bk.bu := by
      rw [← shift2_eq _ hbs']; exact Nat.le_of_ble_eq_true hfrac
    have hexp' : bk.pow.exp = bk.len := Nat.eq_of_beq_eq_true hexp
    have hpow := PowCert.upper_sound hfrac' bk.pow hpowc
    rw [hexp'] at hpow
    have hmid := prodRange_upper_mid a b hab bk.len lo hle'
    have hblk : prodRange a lo bk.len * certScale * 2 ^ bk.pow.s ≤ prodRange b lo bk.len * bk.pow.u := by
      have hcomb := Nat.mul_le_mul hmid hpow
      let num := 2 * a - (2 * lo + bk.len - 1)
      let den := 2 * b - (2 * lo + bk.len - 1)
      have hl : (prodRange a lo bk.len * certScale * 2 ^ bk.pow.s) * (den ^ bk.len * num ^ bk.len) =
          (prodRange a lo bk.len * den ^ bk.len) * (num ^ bk.len * certScale * 2 ^ bk.pow.s) := by ac_rfl
      have hr : (prodRange b lo bk.len * bk.pow.u) * (den ^ bk.len * num ^ bk.len) =
          (prodRange b lo bk.len * num ^ bk.len) * (den ^ bk.len * bk.pow.u) := by ac_rfl
      have hpos : 0 < den ^ bk.len * num ^ bk.len :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      exact Nat.le_of_mul_le_mul_right (by rw [hl, hr]; exact hcomb) hpos
    have hnext := step_mul_upper hacc hblk (Nat.le_of_ble_eq_true hns)
      (Nat.le_of_ble_eq_true hnd) (Nat.le_of_ble_eq_true hmulc)
    have hpa : prodRange a 0 lo * prodRange a lo bk.len = prodRange a 0 (lo + bk.len) := by
      rw [prodRange_add, Nat.zero_add]
    have hpb : prodRange b 0 lo * prodRange b lo bk.len = prodRange b 0 (lo + bk.len) := by
      rw [prodRange_add, Nat.zero_add]
    rw [hpa, hpb] at hnext
    exact checkUpperBlocks_sound a b m bits hab rest (lo + bk.len) bk.nu bk.ns hnext hrest

theorem dualOk_of_upperBlocks (K m t bits : Nat) (blocks : List UpperBlockCert)
    (hc : checkUpperBlocks (K - t) K m bits 0 certScale 0 blocks = true) :
    dualOk K m t bits = true := by
  rw [dualOk_iff, ← prodRange_eq_prodDesc, ← prodRange_eq_prodDesc]
  exact checkUpperBlocks_sound (K - t) K m bits (Nat.sub_le K t) blocks 0 certScale 0
    (by simp [prodRange]) hc

/-- Witness for one block of a lower ratio certificate. -/
structure LowerBlockCert where
  len : Nat
  bl : Nat
  bs : Nat
  pow : PowCert
  cl : Nat
  cs : Nat
  bl2 : Nat
  bs2 : Nat
  nl : Nat
  ns : Nat

def checkLowerBlocks (a b m bits : Nat) : Nat → Nat → Nat → List LowerBlockCert → Bool
  | lo, acc_l, acc_s, [] =>
    Nat.beq lo m && Nat.ble acc_s bits && Nat.ble (bits - acc_s) 2 &&
    Nat.ble (certScale + 1) (acc_l * shift2 (bits - acc_s))
  | lo, acc_l, acc_s, bk :: rest =>
    let hi := lo + bk.len - 1
    let q := bk.len / 2
    let pnum := (a - lo) * (a - hi)
    let pden := (b - lo) * (b - hi)
    let oddOk :=
      if bk.len % 2 == 1 then
        Nat.ble bk.cs 2 &&
        Nat.ble ((b - (lo + q)) * bk.cl) ((a - (lo + q)) * certScale * shift2 bk.cs) &&
        Nat.ble (bk.pow.s + bk.cs) bk.bs2 && Nat.ble (bk.bs2 - (bk.pow.s + bk.cs)) 2 &&
        Nat.ble (certScale * bk.bl2) (bk.pow.u * bk.cl * shift2 (bk.bs2 - (bk.pow.s + bk.cs)))
      else
        Nat.beq bk.bl2 bk.pow.u && Nat.beq bk.bs2 bk.pow.s
    Nat.ble 1 bk.len && Nat.ble (lo + bk.len) a &&
    Nat.ble bk.bs 2 && Nat.ble (pden * bk.bl) (pnum * certScale * shift2 bk.bs) &&
    Nat.beq bk.pow.exp q && bk.pow.checkLower bk.bl bk.bs &&
    oddOk &&
    Nat.ble (acc_s + bk.bs2) bk.ns && Nat.ble (bk.ns - (acc_s + bk.bs2)) 2 &&
    Nat.ble (certScale * bk.nl) (acc_l * bk.bl2 * shift2 (bk.ns - (acc_s + bk.bs2))) &&
    checkLowerBlocks a b m bits (lo + bk.len) bk.nl bk.ns rest

theorem prodDesc_pos (a : Nat) : ∀ m, m ≤ a → 0 < prodDesc a m
  | 0, _ => by simp [prodDesc, prodDescAcc]
  | m + 1, hm => by
    rw [prodDesc_succ]
    exact Nat.mul_pos (by omega) (prodDesc_pos a m (by omega))

theorem checkLowerBlocks_sound (a b m bits : Nat) (hab : a ≤ b) (hbpos : 0 < prodRange b 0 m) :
    ∀ (blocks : List LowerBlockCert) (lo acc_l acc_s : Nat),
      prodRange b 0 lo * acc_l ≤ prodRange a 0 lo * certScale * 2 ^ acc_s →
      checkLowerBlocks a b m bits lo acc_l acc_s blocks = true →
      prodRange b 0 m < prodRange a 0 m * 2 ^ bits
  | [], lo, acc_l, acc_s, hacc, hc => by
    simp only [checkLowerBlocks, Bool.and_eq_true] at hc
    have hlo : lo = m := Nat.eq_of_beq_eq_true hc.1.1.1
    subst hlo
    have hs : acc_s ≤ bits := Nat.le_of_ble_eq_true hc.1.1.2
    have hd : bits - acc_s ≤ 2 := Nat.le_of_ble_eq_true hc.1.2
    have hgt : certScale < acc_l * 2 ^ (bits - acc_s) := by
      rw [← shift2_eq _ hd]; exact Nat.le_of_ble_eq_true hc.2
    have hpow : 2 ^ bits = 2 ^ acc_s * 2 ^ (bits - acc_s) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hs]
    have hmul : prodRange b 0 lo * (acc_l * 2 ^ (bits - acc_s)) ≤ prodRange a 0 lo * 2 ^ bits * certScale := by
      have h1 := Nat.mul_le_mul_right (2 ^ (bits - acc_s)) hacc
      have hl : prodRange b 0 lo * acc_l * 2 ^ (bits - acc_s) = prodRange b 0 lo * (acc_l * 2 ^ (bits - acc_s)) := by ac_rfl
      have hr : prodRange a 0 lo * certScale * 2 ^ acc_s * 2 ^ (bits - acc_s) = prodRange a 0 lo * 2 ^ bits * certScale := by
        rw [hpow]; ac_rfl
      rwa [hl, hr] at h1
    have hlt := Nat.mul_lt_mul_of_pos_left hgt hbpos
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hlt hmul)
  | bk :: rest, lo, acc_l, acc_s, hacc, hc => by
    simp only [checkLowerBlocks, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen1, hle⟩, hbs⟩, hfrac⟩, hexp⟩, hpowc⟩, hodd⟩, hns⟩, hnd⟩, hmulc⟩, hrest⟩
    have hlen1' : 1 ≤ bk.len := Nat.le_of_ble_eq_true hlen1
    have hle' : lo + bk.len ≤ a := Nat.le_of_ble_eq_true hle
    have hbs' : bk.bs ≤ 2 := Nat.le_of_ble_eq_true hbs
    let hi := lo + bk.len - 1
    let q := bk.len / 2
    have hfrac' : ((b - lo) * (b - hi)) * bk.bl ≤ ((a - lo) * (a - hi)) * certScale * 2 ^ bk.bs := by
      rw [← shift2_eq _ hbs']; exact Nat.le_of_ble_eq_true hfrac
    have hexp' : bk.pow.exp = q := Nat.eq_of_beq_eq_true hexp
    have hpow := PowCert.lower_sound hfrac' bk.pow hpowc
    rw [hexp'] at hpow
    have hnest := prodRange_lower_nested a b lo hi hab (by omega) bk.len lo (Nat.le_refl _) (by omega) (fun _ => by omega)
    have hpos_pair : 0 < ((a - lo) * (a - hi)) ^ q * ((b - lo) * (b - hi)) ^ q :=
      Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))) (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
    have hblk : prodRange b lo bk.len * bk.bl2 ≤ prodRange a lo bk.len * certScale * 2 ^ bk.bs2 := by
      by_cases hmod : bk.len % 2 = 1
      · have hmb : (bk.len % 2 == 1) = true := by simp [hmod]
        simp only [hmb, ite_true, Bool.and_eq_true] at hodd
        simp only [hmod, ite_true] at hnest
        rcases hodd with ⟨⟨⟨⟨hcs, hcfr⟩, hbs2⟩, hbd2⟩, hcmul⟩
        have hcs' : bk.cs ≤ 2 := Nat.le_of_ble_eq_true hcs
        have hcfr' : (b - (lo + q)) * bk.cl ≤ (a - (lo + q)) * certScale * 2 ^ bk.cs := by
          rw [← shift2_eq _ hcs']; exact Nat.le_of_ble_eq_true hcfr
        have hm := step_mul_lower hpow hcfr' (Nat.le_of_ble_eq_true hbs2)
          (Nat.le_of_ble_eq_true hbd2) (Nat.le_of_ble_eq_true hcmul)
        have hcomb := Nat.mul_le_mul hnest hm
        have hl : prodRange b lo bk.len * bk.bl2 *
            ((((a - lo) * (a - hi)) ^ q * ((b - lo) * (b - hi)) ^ q) * ((a - (lo + q)) * (b - (lo + q)))) =
            (prodRange b lo bk.len * ((a - lo) * (a - hi)) ^ q * (a - (lo + q))) *
            (((b - lo) * (b - hi)) ^ q * (b - (lo + q)) * bk.bl2) := by ac_rfl
        have hr : prodRange a lo bk.len * certScale * 2 ^ bk.bs2 *
            ((((a - lo) * (a - hi)) ^ q * ((b - lo) * (b - hi)) ^ q) * ((a - (lo + q)) * (b - (lo + q)))) =
            (prodRange a lo bk.len * ((b - lo) * (b - hi)) ^ q * (b - (lo + q))) *
            (((a - lo) * (a - hi)) ^ q * (a - (lo + q)) * certScale * 2 ^ bk.bs2) := by ac_rfl
        have hpos_c : 0 < (a - (lo + q)) * (b - (lo + q)) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_right (by rw [hl, hr]; exact hcomb) (Nat.mul_pos hpos_pair hpos_c)
      · have hmb : (bk.len % 2 == 1) = false := by
          have : bk.len % 2 = 0 := by omega
          simp [this]
        simp only [hmb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hodd
        simp only [hmod, ite_false, Nat.mul_one] at hnest
        have heq1 : bk.bl2 = bk.pow.u := Nat.eq_of_beq_eq_true hodd.1
        have heq2 : bk.bs2 = bk.pow.s := Nat.eq_of_beq_eq_true hodd.2
        rw [heq1, heq2]
        have hcomb := Nat.mul_le_mul hnest hpow
        have hl : prodRange b lo bk.len * bk.pow.u * (((a - lo) * (a - hi)) ^ q * ((b - lo) * (b - hi)) ^ q) =
            (prodRange b lo bk.len * ((a - lo) * (a - hi)) ^ q) * (((b - lo) * (b - hi)) ^ q * bk.pow.u) := by ac_rfl
        have hr : prodRange a lo bk.len * certScale * 2 ^ bk.pow.s * (((a - lo) * (a - hi)) ^ q * ((b - lo) * (b - hi)) ^ q) =
            (prodRange a lo bk.len * ((b - lo) * (b - hi)) ^ q) * (((a - lo) * (a - hi)) ^ q * certScale * 2 ^ bk.pow.s) := by ac_rfl
        exact Nat.le_of_mul_le_mul_right (by rw [hl, hr]; exact hcomb) hpos_pair
    have hnext := step_mul_lower hacc hblk (Nat.le_of_ble_eq_true hns)
      (Nat.le_of_ble_eq_true hnd) (Nat.le_of_ble_eq_true hmulc)
    have hpa : prodRange a 0 lo * prodRange a lo bk.len = prodRange a 0 (lo + bk.len) := by
      rw [prodRange_add, Nat.zero_add]
    have hpb : prodRange b 0 lo * prodRange b lo bk.len = prodRange b 0 (lo + bk.len) := by
      rw [prodRange_add, Nat.zero_add]
    rw [hpa, hpb] at hnext
    exact checkLowerBlocks_sound a b m bits hab hbpos rest (lo + bk.len) bk.nl bk.ns hnext hrest

theorem dualOk_false_of_lowerBlocks (K m t bits : Nat) (blocks : List LowerBlockCert)
    (hmK : m ≤ K) (hc : checkLowerBlocks (K - t) K m bits 0 certScale 0 blocks = true) :
    dualOk K m t bits = false := by
  have hbpos : 0 < prodRange K 0 m := by rw [prodRange_eq_prodDesc]; exact prodDesc_pos K m hmK
  have hgt := checkLowerBlocks_sound (K - t) K m bits (Nat.sub_le K t) hbpos blocks 0 certScale 0
    (by simp [prodRange]) hc
  rw [prodRange_eq_prodDesc, prodRange_eq_prodDesc] at hgt
  cases hval : dualOk K m t bits
  · rfl
  · have hle := (dualOk_iff K m t bits).mp hval; omega

private def certDual5120 : List UpperBlockCert := [
  ⟨114, 3924294697, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3924294697 0) 3585612604 0) 3276160110 0) 2499023701 0) 2283348110 0) 2427808286 1) 2744725474 3) 3508067658 7) 3205307598 7) 2392101288 14), 2392101288, 14⟩,
  ⟨114, 3915757132, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3915757132 0) 3570028096 0) 3254824081 0) 2466579853 0) 2248801210 0) 2354898902 1) 2582347412 3) 3105270750 7) 2831100972 7) 3732337018 15), 4157483666, 30⟩,
  ⟨114, 3906817010, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3906817010 0) 3553745139 0) 3232581532 0) 2432983220 0) 2213106544 0) 2280734748 1) 2422254064 3) 2732181340 7) 2485265149 7) 2876176900 15), 2784109322, 45⟩,
  ⟨114, 3897445173, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3897445173 0) 3536715842 0) 3209373934 0) 2398174501 0) 2176210665 0) 2205321966 1) 2264718048 3) 2388352454 7) 2167297701 7) 2187294572 15), 2835722272, 61⟩,
  ⟨114, 3887609574, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3887609574 0) 3518887843 0) 3185137657 0) 2362090604 0) 4276114538 1) 4257344535 2) 4220051340 4) 4146442123 8) 3753171325 8) 3279721131 16), 2165413056, 77⟩,
  ⟨114, 3877274917, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3877274917 0) 3500203785 0) 3159803418 0) 2324664416 0) 4197174232 1) 4101607840 2) 3916953428 4) 3572209775 8) 3224806711 8) 2421293949 16), 2441509408, 94⟩,
  ⟨114, 3866402230, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3866402230 0) 3480600707 0) 3133295648 0) 2285824534 0) 4115475844 1) 3943485540 2) 3620767548 4) 3052399875 8) 2747822014 8) 3515987574 17), 3997383984, 112⟩,
  ⟨115, 3854896790, 0, (.inc (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3854896790 0) 3459916744 0) 3105407104 0) 2245314718 0) 4030511016 1) 3782338242 2) 3330894415 4) 2583222838 8) 2318540921 8) 2503223720 17) 2246738664 17), 4182139948, 130⟩
]

private def certDual6144 : List UpperBlockCert := [
  ⟨113, 3914713129, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3914713129 0) 3568124698 0) 3252221412 0) 2462636706 0) 2244607603 0) 2346124172 1) 2563138786 3) 3059245850 7) 2179058542 14) 3972271962 15), 3972271962, 15⟩,
  ⟨113, 3907521711, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3907521711 0) 3555027285 0) 3234331101 0) 2435617538 0) 2215902417 0) 2286501008 1) 2434517658 3) 2759916814 7) 3547007600 15) 3227034865 15), 2984576886, 30⟩,
  ⟨113, 3900053040, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3900053040 0) 3541450416 0) 3215820636 0) 2407818652 0) 2186424205 0) 2226070876 1) 2307534006 3) 2479512800 7) 2862878016 15) 2599641707 15), 3612987024, 46⟩,
  ⟨113, 3892290766, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3892290766 0) 3527367350 0) 3196657488 0) 2379207662 0) 2156144012 0) 2164839302 1) 2182335222 3) 2217752404 7) 2290320456 15) 4151180928 16), 3492031905, 62⟩,
  ⟨113, 3884217230, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3884217230 0) 3512749330 0) 3176806838 0) 2349750532 0) 4250063330 1) 4205628836 2) 4118148682 4) 3948609477 8) 3630182893 16) 3283009618 16), 2669257655, 78⟩,
  ⟨113, 3875813327, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3875813327 0) 3497565386 0) 3156231376 0) 2319411491 0) 4186111488 1) 4080014627 2) 3875819817 4) 3497577099 8) 2848227873 16) 2570263937 16), 3194760854, 95⟩,
  ⟨113, 3867058355, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3867058355 0) 3481782117 0) 3134891071 0) 2288152936 0) 4120367082 1) 3952864765 2) 3638011369 4) 3081543074 8) 2210938306 16) 3981323656 17), 2961460726, 112⟩,
  ⟨114, 3857888589, 0, (.dbl (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3857888589 0) 3465289336 0) 3112643070 0) 2255790607 0) 4052458724 1) 3823643018 2) 3404041271 4) 2697924379 8) 2423369251 8) 2734697670 17), 3771250950, 130⟩
]

private def certDual17408 : List UpperBlockCert := [
  ⟨108, 3878946090, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3878946090 0) 3503221732 0) 3163890969 0) 2330682721 0) 2529510272 1) 2284495621 1) 2430249120 3) 2194849151 3) 2243259362 7) 2343306582 15), 2343306582, 15⟩,
  ⟨108, 3876340907, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3876340907 0) 3498517636 0) 3157520441 0) 2321306462 0) 2509198940 1) 2264629700 1) 2388166114 3) 2155393828 3) 2163333146 7) 2179299622 15), 2378023766, 31⟩,
  ⟨108, 3873702890, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3873702890 0) 3493757472 0) 3151078340 0) 2311844078 0) 2488784046 1) 2244675987 1) 2346267126 3) 4232275182 4) 4170498163 8) 4049636174 16), 2242189615, 47⟩,
  ⟨108, 3871031415, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3871031415 0) 3488940238 0) 3144563471 0) 2302294463 0) 2468265498 1) 2224634701 1) 2304557504 3) 4154171096 4) 4017990431 8) 3758875445 16), 3924645246, 64⟩,
  ⟨108, 3868325841, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3868325841 0) 3484064903 0) 3137974604 0) 2292656483 0) 2447643202 1) 2204506064 1) 2263042604 3) 4076485608 4) 3869117916 8) 3485491837 16), 3184964641, 80⟩,
  ⟨108, 3865585511, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3865585511 0) 3479130414 0) 3131310484 0) 2282928990 0) 2426917094 1) 2184290336 1) 2221727872 3) 3999229090 4) 3723854506 8) 3228684045 16), 2394254441, 96⟩,
  ⟨108, 3862809752, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3862809752 0) 3474135693 0) 3124569831 0) 2273110820 0) 2406087146 1) 2163987815 1) 2180618824 3) 3922412014 4) 3582173029 8) 2987674347 16), 3330992802, 113⟩,
  ⟨108, 3859997870, 0, (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3859997870 0) 3469079630 0) 3117751327 0) 2263200781 0) 2385153332 1) 4287197620 2) 4279442000 4) 3846044887 4) 3444045148 8) 2761708336 16), 4283725560, 130⟩
]

private def certFree5120 : List UpperBlockCert := [
  ⟨128, 3923781554, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3923781554 0) 3584674952 0) 2991849210 0) 4168209478 1) 4045192677 2) 3809943748 4) 3379693107 8) 2659467398 16), 2659467398, 16⟩,
  ⟨128, 3914141344, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3914141344 0) 3567082450 0) 2962555086 0) 4086984620 1) 3889073452 2) 3521538413 4) 2887387014 8) 3882219908 17), 2403891943, 33⟩,
  ⟨128, 3903987043, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3903987043 0) 3548598577 0) 2931931955 0) 4002929196 1) 3730748349 2) 3240649413 4) 2445142861 8) 2784060134 17), 3116475292, 51⟩,
  ⟨128, 3893276401, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3893276401 0) 3529154029 0) 2899888941 0) 3915911480 1) 3570309542 2) 2967917879 4) 4101794464 9) 3917309881 18), 2842442938, 69⟩,
  ⟨128, 3881962410, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3881962410 0) 3508672154 0) 2866326898 0) 3825793922 1) 3407872081 2) 2704000129 4) 3404736844 9) 2699027066 18), 3572474432, 88⟩,
  ⟨128, 3869992609, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3869992609 0) 3487067948 0) 2831137477 0) 3732433270 1) 3243577228 2) 2449563061 4) 2794134986 9) 3635506296 19), 3023946959, 107⟩,
  ⟨128, 3857308276, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3857308276 0) 3464246899 0) 2794202086 0) 3635680908 1) 3077596348 2) 2205278558 4) 2264628894 9) 2388164414 19), 3362857978, 127⟩,
  ⟨129, 3843789242, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3843789242 0) 3440006575 0) 2755235238 0) 3534984412 1) 2909478451 2) 3941853000 5) 3617770289 10) 3047348435 20) 2727230343 20), 4270713924, 148⟩
]

private def certFree6144 : List UpperBlockCert := [
  ⟨128, 3914244104, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3914244104 0) 3567269749 0) 2962866208 0) 4087843080 1) 3890707402 2) 3524498104 4) 2892242485 8) 3895287678 17), 3895287678, 17⟩,
  ⟨128, 3906057196, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3906057196 0) 3552362980 0) 2938155724 0) 4019941698 1) 3762527196 2) 3296092828 4) 2529525182 8) 2979532652 17), 2702264308, 34⟩,
  ⟨128, 3897510455, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3897510455 0) 3536834323 0) 2912524396 0) 3950110804 1) 3632943930 2) 3072964400 4) 2198645427 8) 2251026088 17), 2832555890, 52⟩,
  ⟨128, 3888579625, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3888579625 0) 3520644154 0) 2885920755 0) 3878278008 1) 3502015096 2) 2855460563 4) 3796841498 9) 3356487808 18), 2213623215, 70⟩,
  ⟨128, 3879238218, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3879238218 0) 3503749416 0) 2858289511 0) 3804368400 1) 3369808878 2) 2643934422 4) 3255153648 9) 2467079385 18), 2543062066, 89⟩,
  ⟨128, 3869457257, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3869457257 0) 3486103254 0) 2829571231 0) 3728304688 1) 3236405516 2) 2438742823 4) 2769504934 9) 3571695454 19), 4229621600, 109⟩,
  ⟨128, 3859204968, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3859204968 0) 3467654574 0) 2799701934 0) 3650007268 1) 3101898604 2) 2240244055 4) 2337011242 9) 2543265720 19), 2504571254, 128⟩,
  ⟨129, 3848403374, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3848403374 0) 3448270385 0) 2768488752 0) 3569074894 1) 2965865564 2) 4096123644 5) 3906485836 10) 3553142675 20) 3183709053 20), 3713102162, 149⟩
]

private def certFree17408 : List UpperBlockCert := [
  ⟨128, 3878706232, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3878706232 0) 3502788496 0) 2856721927 0) 3800196652 1) 3362422482 2) 2632356470 4) 3226707032 9) 2424148440 18), 2424148440, 18⟩,
  ⟨128, 3875611445, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3875611445 0) 3497201035 0) 2847615416 0) 3776007126 1) 3319752826 2) 2565970371 4) 3066008886 9) 2188703625 18), 2470678874, 37⟩,
  ⟨128, 3872470294, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3872470294 0) 3491534428 0) 2838394759 0) 3751593088 1) 3276963416 2) 2500249360 4) 2910963662 9) 3945878448 19), 2269865601, 56⟩,
  ⟨128, 3869281732, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3869281732 0) 3485786990 0) 2829057849 0) 3726951924 1) 3234057372 2) 2435205292 4) 2761476122 9) 3551016736 19), 3753383988, 76⟩,
  ⟨128, 3866044675, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3866044675 0) 3479956982 0) 2819602517 0) 3702080974 1) 3191037928 2) 2370849964 4) 2617449292 9) 3190264478 19), 2787981092, 95⟩,
  ⟨128, 3862758010, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3862758010 0) 3474042622 0) 2810026552 0) 3676977580 1) 3147908516 2) 2307195223 4) 2478784788 9) 2861197120 19), 3714563080, 115⟩,
  ⟨128, 3859420587, 0, (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3859420587 0) 3468042069 0) 2800327678 0) 3651639030 1) 3104672676 2) 2244252811 4) 2345382554 9) 2561518608 19), 2215365519, 134⟩,
  ⟨129, 3856017879, 0, (.inc (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.dbl (.inc .zero 3856017879 0) 3461929477 0) 2790464951 0) 3625962252 1) 3061164696 2) 2181792934 4) 2216650364 9) 2288044820 19) 4108409274 20), 4238275926, 155⟩
]

private def certMin5120 : List LowerBlockCert := [
  ⟨114, 3587074664, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3587074664 0) 2995856256 0) 2502081932 0) 2915232438 1) 2434746459 1) 2760435602 3) 3548341202 7) 2931506672 14) 2448338389 14), 0, 0, 2448338389, 14, 2448338389, 14⟩,
  ⟨114, 3571516282, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3571516282 0) 2969924489 0) 2469665759 0) 2840184122 1) 2361779062 1) 2597458816 3) 3141719986 7) 2298132625 14) 3822063136 15), 0, 0, 3822063136, 15, 2178760222, 29⟩,
  ⟨114, 3555260222, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3555260222 0) 2942950289 0) 2436096337 0) 2763497346 1) 2287549941 1) 2436751840 3) 2764984746 7) 3560046034 15) 2946911857 15), 0, 0, 2946911857, 15, 2989831534, 45⟩,
  ⟨114, 3538258608, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3538258608 0) 2914870618 0) 2401314223 0) 2685147336 1) 2212064730 1) 2278587952 3) 2417696198 7) 2721908924 15) 2242349479 15), 0, 0, 2242349479, 15, 3121908372, 61⟩,
  ⟨114, 3520459092, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3520459092 0) 2885617366 0) 2365256168 0) 2605112614 1) 4270669252 2) 4246508670 4) 4198596785 8) 4104388636 16) 3364247337 16), 0, 0, 3364247337, 16, 2445390430, 77⟩,
  ⟨114, 3501804323, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3501804323 0) 2855116854 0) 2327854871 0) 2523375814 1) 4114754652 2) 3942103554 4) 3618230212 8) 3048123295 16) 2485218302 16), 0, 0, 2485218302, 16, 2829976868, 94⟩,
  ⟨114, 3482231342, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3482231342 0) 2823289278 0) 2289038712 0) 2439924620 1) 3956436172 2) 3644588213 4) 3092694851 8) 2226969562 16) 3611120956 17), 0, 0, 3611120956, 17, 2379386865, 111⟩,
  ⟨115, 3461575814, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3461575814 0) 2789894844 0) 2248546228 0) 2354364906 1) 3795052234 2) 3353325058 4) 2618131447 8) 3191927574 17) 2572568899 17), 3855903816, 0, 2309581785, 17, 2558989712, 129⟩
]

private def certMin6144 : List LowerBlockCert := [
  ⟨113, 3569349459, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3569349459 0) 2966321902 0) 2465173480 0) 2829861028 1) 2351767134 1) 2575483476 3) 3088784932 7) 2221342259 14), 3915418609, 0, 4050081976, 15, 4050081976, 15⟩,
  ⟨113, 3556270472, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3556270472 0) 2944623043 0) 2438173624 0) 2768212286 1) 2292103975 1) 2446463624 3) 2787068608 7) 3617141128 15), 3908240533, 0, 3291447081, 15, 3103779279, 30⟩,
  ⟨113, 3542712509, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3542712509 0) 2922213618 0) 2410393845 0) 2705491374 1) 2231630062 1) 2319073646 3) 2504374168 7) 2920576358 15), 3900785718, 0, 2652533013, 15, 3833732102, 46⟩,
  ⟨113, 3528648843, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3528648843 0) 2899058781 0) 2381801701 0) 2641686862 1) 2170350702 1) 2193461250 3) 2240423230 7) 2337385084 15), 3893037846, 0, 4237298198, 16, 3782256070, 62⟩,
  ⟨113, 3514050727, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3514050727 0) 2875121429 0) 2352363091 0) 2576788938 1) 4216547608 2) 4139559746 4) 3989775406 8) 3706269848 16), 3884979289, 0, 3352477587, 16, 2952275961, 78⟩,
  ⟨113, 3498887199, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3498887199 0) 2850362013 0) 2322042165 0) 2510789696 1) 4090820404 2) 3896376951 4) 3534777402 8) 2909137700 16), 3876590977, 0, 2625756188, 16, 3609786216, 95⟩,
  ⟨113, 3483124872, 0, (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3483124872 0) 2824738359 0) 2290801246 0) 2443683496 1) 3963548114 2) 3657702741 4) 3114992133 8) 2259196710 16), 3867852248, 0, 4069059654, 17, 3419917880, 112⟩,
  ⟨114, 3466651999, 0, (.inc (.dbl (.dbl (.dbl (.inc (.dbl (.inc (.dbl (.inc .zero 3466651999 0) 2798083257 0) 2258452800 0) 2375156176 1) 3834180488 2) 3422829325 4) 2727788078 8) 3464905450 17) 2796673542 17), 0, 0, 2796673542, 17, 2226883976, 129⟩
]

private def certMin17408 : List LowerBlockCert := [
  ⟨108, 3503661250, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3503661250 0) 2858145664 0) 2331560060 0) 2531414996 1) 2983986344 3) 2434215816 3) 2759232482 7) 2250870672 7) 2359235092 15), 0, 0, 2359235092, 15, 2359235092, 15⟩,
  ⟨108, 3498959510, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3498959510 0) 2850479831 0) 2322186136 0) 2511101052 1) 2936287080 3) 2392090298 3) 2664558586 7) 2170722606 7) 2194213042 15), 0, 0, 2194213042, 15, 2410572212, 31⟩,
  ⟨108, 3494201729, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3494201729 0) 2842733106 0) 2312726093 0) 2490683450 1) 2888731680 3) 2350148565 3) 2571939618 7) 4184840180 8) 4077536829 16), 0, 0, 4077536829, 16, 2288538257, 47⟩,
  ⟨108, 3489386901, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3489386901 0) 2834904227 0) 2303178812 0) 2470162062 1) 2841325762 3) 2308395899 3) 2481365402 7) 4031902146 8) 3784949638 16), 0, 0, 3784949638, 16, 4033559024, 64⟩,
  ⟨108, 3484513997, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3484513997 0) 2826991909 0) 2293543162 0) 2449536804 1) 2794075082 3) 2266837687 3) 2392825250 7) 3882606082 8) 3509835802 16), 0, 0, 3509835802, 16, 3296213660, 80⟩,
  ⟨108, 3479581965, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3479581965 0) 2818994841 0) 2283817997 0) 2428807616 1) 2746985496 3) 2225479388 3) 2306307900 7) 3736925950 8) 3251390428 16), 0, 0, 3251390428, 16, 2495310628, 96⟩,
  ⟨108, 3474589724, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3474589724 0) 2810911682 0) 2274002145 0) 2407974448 1) 2700062906 3) 2184326487 3) 2221801412 7) 3594834522 8) 3008832046 16), 0, 0, 3008832046, 16, 3496171246, 113⟩,
  ⟨108, 3469536171, 0, (.dbl (.inc (.dbl (.inc (.dbl (.dbl (.inc (.dbl (.inc .zero 3469536171 0) 2802741071 0) 2264094428 0) 2387037304 1) 2653313376 3) 4286769186 4) 4278586724 8) 3456303710 8) 2781403096 16), 0, 0, 2781403096, 16, 2264106070, 129⟩
]


/-- The deployed parameters of `LpnParams::deployed` (`K = 5120, 6144, 17408`, `n1 = 1024`; floors `m* = 913, 905,
    864`; `t = 437, 539, 1681`), proved via 8-block witness certificates (64-bit kernel checks). -/
theorem deployed_dual_ok :
    dualOk 5120 913 437 130 = true ∧ dualOk 6144 905 539 130 = true ∧ dualOk 17408 864 1681 130 = true :=
  ⟨dualOk_of_upperBlocks 5120 913 437 130 certDual5120 (by decide),
   dualOk_of_upperBlocks 6144 905 539 130 certDual6144 (by decide),
   dualOk_of_upperBlocks 17408 864 1681 130 certDual17408 (by decide)⟩

/-- The free weight-`(n1 + 1)` words at the deployed `t`: `2^-148`, `2^-149`, `2^-155`. -/
theorem deployed_free_words_ok :
    dualOk 5120 1025 437 148 = true ∧ dualOk 6144 1025 539 149 = true ∧ dualOk 17408 1025 1681 155 = true :=
  ⟨dualOk_of_upperBlocks 5120 1025 437 148 certFree5120 (by decide),
   dualOk_of_upperBlocks 6144 1025 539 149 certFree6144 (by decide),
   dualOk_of_upperBlocks 17408 1025 1681 155 certFree17408 (by decide)⟩

/-- Each deployed `t` is the least one: `t - 1` fails. -/
theorem deployed_t_minimal :
    dualOk 5120 913 436 130 = false ∧ dualOk 6144 905 538 130 = false ∧ dualOk 17408 864 1680 130 = false :=
  ⟨dualOk_false_of_lowerBlocks 5120 913 436 130 certMin5120 (by decide) (by decide),
   dualOk_false_of_lowerBlocks 6144 905 538 130 certMin6144 (by decide) (by decide),
   dualOk_false_of_lowerBlocks 17408 864 1680 130 certMin17408 (by decide) (by decide)⟩

end Hfhss.DarkPouw.LpnMask

/-- info: 'Hfhss.DarkPouw.LpnMask.lpn_wrong_output_rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.lpn_wrong_output_rare

/-- info: 'Hfhss.DarkPouw.LpnMask.deployed_dual_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.deployed_dual_ok

/-- info: 'Hfhss.DarkPouw.LpnMask.deployed_t_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.deployed_t_minimal

namespace Hfhss.DarkPouw.LpnMask

open Hfhss.DarkPouw.Settlement

/-- The zero `1 x l` matrix: a fold compares the residual row against nothing. -/
def zeroRow (l : Nat) : Mat Int 1 l := fun _ _ => 0

/-- **`epoch_fold_sound`** (`crates/dark-pouw/src/epoch_pouw.rs`, `Epoch::finish`): the epoch's residuals as one row
    `E` of `n` integers. Each fold is `sum_i rho_i E_i = 0 mod M31` for a uniform coefficient vector `rho`, which is
    `legAccept m31 (zeroRow l) W E rho` for any `W`. If some residual is non-zero mod `M31`, then `k` independent folds
    all pass for at most `M31^(n k) / M31^k` of the coefficient tuples. With `k = 4` that is `M31^-4 < 2^-123`, on top
    of each product's own `M31^-4` (`lpn_settlement_sound`) for a wrong product whose residual vanishes. -/
theorem epoch_fold_sound {l n : Nat} (W : Mat Int l n) (E : Mat Int 1 n) (j0 : Fin n)
    (hE : ¬ ((m31 : Nat) : Int) ∣ E 0 j0) (k : Nat) :
    tupleCount m31 n k (allProbes (legAccept m31 (zeroRow l) W E) k) * m31 ^ k ≤ m31 ^ (n * k) := by
  apply leg_k_count_mul_le (by decide) m31_is_prime (zeroRow l) W E 0 j0
  have h0 : (zeroRow l * W) 0 j0 = 0 := by
    show ringSum l (fun t => (0 : Int) * W t j0) = 0
    rw [ringSum_congr (fun t => Int.zero_mul (W t j0))]; exact ringSum_zero l
  rw [h0, Int.sub_zero]; exact hE

end Hfhss.DarkPouw.LpnMask

/-- info: 'Hfhss.DarkPouw.LpnMask.epoch_fold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.epoch_fold_sound
