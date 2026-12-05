import Hfhss.LpnMask

/-!
# Wide weights through the LPN-masked delegation: stacked digit planes

`crates/dark-pouw/src/lpn_digits.rs`. A wide public weight `Wwide` (`K x N`) is written
`Wwide = sum_{d < D} B^d Wd d` (the Rust code uses balanced base-`255` digits in `[-127, 127]`), and the planes `Wd d`
are stacked as columns of one weight `W` (`K x M`): column `ix d j` of `W` is column `j` of `Wd d` (`hstack`). That
stacked `W` is what `lpn_mask` delegates, with the range check `2 * 128 * l1 < p` on its own columns, so the
hypotheses below are those of `LpnMask.lpn_output_exact` for `W`, plus `hstack` and `hdig`.

Results:

1. `mul_digit_sum`: `X (sum_d B^d Wd d) = sum_d B^d (X Wd d)` entrywise, over `Int`.
2. `lpn_digits_output_exact`: `sum_d B^d centered (Y - C0 - C1 - C2)` at the columns `ix d j` is `(X Wwide)_ij`
   (`DigitWeight::combine` of `reconstruct`). Exactness is over the integers; no modulus bounds `X Wwide`.
3. `lpn_digits_wrong_output_rare`: if a combined entry differs from `(X Wwide)_ij`, the four secret probes of the one
   settlement of the stacked product accept at most `M31^(4M) / M31^4` of the probe tuples.

The chain link closed: `lpn_output_exact` (one `M31` plane, `int8`-range weight) to the wide weight it encodes.
-/

namespace Hfhss.DarkPouw.LpnDigits

open Hfhss.DarkPouw Hfhss.DarkPouw.Settlement Hfhss.DarkPouw.LpnMask

/-- `sum_d B^d Wd d`. -/
def digitSum {K N D : Nat} (B : Int) (Wd : Fin D → Mat Int K N) : Mat Int K N :=
  fun t c => ringSum D (fun d => B ^ d.val * Wd d t c)

theorem mul_digit_sum {T K N D : Nat} (X : Mat Int T K) (Wd : Fin D → Mat Int K N) (B : Int)
    (i : Fin T) (j : Fin N) :
    (X * digitSum B Wd) i j =
      ringSum D (fun d => B ^ d.val * (X * Wd d) i j) := by
  show ringSum K (fun t => X i t * ringSum D (fun d => B ^ d.val * Wd d t j)) =
    ringSum D (fun d => B ^ d.val * ringSum K (fun t => X i t * Wd d t j))
  rw [ringSum_congr (fun t => mul_ringSum (X i t) D (fun d => B ^ d.val * Wd d t j))]
  rw [ringSum_comm K D (fun t d => X i t * (B ^ d.val * Wd d t j))]
  apply ringSum_congr
  intro d
  rw [mul_ringSum]
  exact ringSum_congr (fun t => Int.mul_left_comm _ _ _)

theorem stacked_col {T K N M D : Nat} (X : Mat Int T K) (W : Mat Int K M) (Wd : Fin D → Mat Int K N)
    (ix : Fin D → Fin N → Fin M) (hstack : ∀ d t j, W t (ix d j) = Wd d t j) (d : Fin D) (i : Fin T) (j : Fin N) :
    (X * W) i (ix d j) = (X * Wd d) i j :=
  ringSum_congr (fun t => by rw [hstack d t j])

/-- **`lpn_digits_output_exact`**: under the hypotheses of `lpn_output_exact` for the stacked weight `W`, with
    `W`'s columns `ix d _` the digit plane `Wd d` and `Wwide = sum_d B^d Wd d`, the digit-weighted sum of the
    reconstructed stacked outputs is `X Wwide`. -/
theorem lpn_digits_output_exact {T K N M D n1 : Nat} (B : Int) (X : Mat Int T K) (Wwide : Mat Int K N)
    (Wd : Fin D → Mat Int K N) (W : Mat Int K M) (ix : Fin D → Fin N → Fin M)
    (hstack : ∀ d t j, W t (ix d j) = Wd d t j)
    (hdig : ∀ t j, Wwide t j = ringSum D (fun d => B ^ d.val * Wd d t j))
    (Lt : Mat Int n1 K) (LtW : Mat Int n1 M)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 : Mat Int T M) (l1 : Nat)
    (hY : MEq 2147483647 Y (Xp * W))
    (hXp : MEq 2147483647 Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hLtW : MEq 2147483647 LtW (Lt * W))
    (hC0 : MEq 2147483647 C0 (H0 * LtW + S0 * W)) (hC1 : MEq 2147483647 C1 (H1 * LtW + S1 * W))
    (hC2 : MEq 2147483647 C2 (H2 * LtW + S2 * W))
    (hX : MEq 2147483647 (X0 + X1 + X2) X)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ c, ringSum K (fun t => (W t c).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647) :
    ∀ i j, ringSum D (fun d => B ^ d.val *
      centered 2147483647 (Y i (ix d j) - C0 i (ix d j) - C1 i (ix d j) - C2 i (ix d j))) = (X * Wwide) i j := by
  intro i j
  have hex := lpn_output_exact X W Lt LtW X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2 l1
    hY hXp hLtW hC0 hC1 hC2 hX hx hw hl1
  have hW : Wwide = digitSum B Wd := mat_ext (fun t c => hdig t c)
  rw [hW, mul_digit_sum]
  exact ringSum_congr (fun d => by rw [hex i (ix d j), stacked_col X W Wd ix hstack d i j])

/-- **`lpn_digits_wrong_output_rare`**: with every relation of `lpn_digits_output_exact` except the settled product,
    a wrong combined entry forces some entry of the stacked `Y` to differ from `Xp W` modulo `M31`, so the four
    secret probes of that one settlement accept for at most `M31^(4M) / M31^4` of the probe tuples. -/
theorem lpn_digits_wrong_output_rare {T K N M D n1 : Nat} (B : Int) (X : Mat Int T K) (Wwide : Mat Int K N)
    (Wd : Fin D → Mat Int K N) (W : Mat Int K M) (ix : Fin D → Fin N → Fin M)
    (hstack : ∀ d t j, W t (ix d j) = Wd d t j)
    (hdig : ∀ t j, Wwide t j = ringSum D (fun d => B ^ d.val * Wd d t j))
    (Lt : Mat Int n1 K) (LtW : Mat Int n1 M)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 : Mat Int T M) (l1 : Nat)
    (hXp : MEq 2147483647 Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hLtW : MEq 2147483647 LtW (Lt * W))
    (hC0 : MEq 2147483647 C0 (H0 * LtW + S0 * W)) (hC1 : MEq 2147483647 C1 (H1 * LtW + S1 * W))
    (hC2 : MEq 2147483647 C2 (H2 * LtW + S2 * W))
    (hX : MEq 2147483647 (X0 + X1 + X2) X)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ c, ringSum K (fun t => (W t c).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647) (i : Fin T) (j : Fin N)
    (hwrong : ringSum D (fun d => B ^ d.val *
      centered 2147483647 (Y i (ix d j) - C0 i (ix d j) - C1 i (ix d j) - C2 i (ix d j))) ≠ (X * Wwide) i j) :
    tupleCount m31 M 4 (allProbes (legAccept m31 Xp W Y) 4) * m31 ^ 4 ≤ m31 ^ (M * 4) := by
  have hbad : ∃ i0 j0, ¬ (2147483647 : Int) ∣ Y i0 j0 - (Xp * W) i0 j0 :=
    Classical.byContradiction (fun hne => hwrong (lpn_digits_output_exact B X Wwide Wd W ix hstack hdig Lt LtW
      X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2 l1
      (fun i0 j0 => Classical.byContradiction (fun hd => hne ⟨i0, j0, hd⟩)) hXp hLtW hC0 hC1 hC2 hX hx hw hl1 i j))
  obtain ⟨i0, j0, hd⟩ := hbad
  exact lpn_settlement_sound Xp W Y i0 j0 (by rw [m31_eq]; exact hd)

end Hfhss.DarkPouw.LpnDigits
