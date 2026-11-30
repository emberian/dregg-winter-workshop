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

set_option maxRecDepth 100000 in
/-- The deployed parameters of `LpnParams::deployed` (`K = 5120, 6144, 17408`, `n1 = 1024`; floors `m* = 913, 905,
    864`; `t = 437, 539, 1681`). -/
theorem deployed_dual_ok :
    dualOk 5120 913 437 130 = true ∧ dualOk 6144 905 539 130 = true ∧ dualOk 17408 864 1681 130 = true :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- The free weight-`(n1 + 1)` words at the deployed `t`: `2^-148`, `2^-149`, `2^-155`. -/
theorem deployed_free_words_ok :
    dualOk 5120 1025 437 148 = true ∧ dualOk 6144 1025 539 149 = true ∧ dualOk 17408 1025 1681 155 = true :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- Each deployed `t` is the least one: `t - 1` fails. -/
theorem deployed_t_minimal :
    dualOk 5120 913 436 130 = false ∧ dualOk 6144 905 538 130 = false ∧ dualOk 17408 864 1680 130 = false :=
  ⟨rfl, rfl, rfl⟩

end Hfhss.DarkPouw.LpnMask

#print axioms Hfhss.DarkPouw.LpnMask.lpn_wrong_output_rare
#print axioms Hfhss.DarkPouw.LpnMask.deployed_dual_ok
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

#print axioms Hfhss.DarkPouw.LpnMask.epoch_fold_sound
