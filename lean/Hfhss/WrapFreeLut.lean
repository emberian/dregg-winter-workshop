import Hfhss.AuthenticatedShares
import Hfhss.LpnMask

/-!
# The wrap-free table gate over `p61 = 2^61 - 2^54 + 1` (`WrapFreeLut.lean`)

The gate evaluates a public 2,049-entry table on an integer gate value without truncating it first. The
custodians hold authenticated shares of `g' = g 2^c + 2^30`, which is in `[0, 2^31)` for every `int8` input by
`xw_bound` (the public per-column `c` keeps `128 ||W_j||_1 2^c < 2^30`). The dealer deals an authenticated mask in
three ranged parts, `r = r_low + 2^20 r_mid + 2^32 r_high` with `r_low < 2^20`, `r_mid < 2^12` and
`r_high < 2^29 - 2^22`. The evaluators open `g_hat = (g' + r) mod p` through the MAC-checked opening. They retry
with a reserve mask if `g_hat < 2^31`, and otherwise read the table at `lutIndex g_hat r_mid`, which a DPF keyed at
`-r_mid mod 4096` delivers.

Results, all at the real `p61`:

1. `mask_le` and `mask_parts_unique`: the ranged parts give `r <= p - 2`, and they are `r`'s own digits, so
   `r_mid` is a function of `r`.
2. `no_wrap_of_ge`: if `g_hat >= 2^31`, then `g_hat = g' + r` over the integers.
3. `open_injective`: for every `g`, `r -> (g + r) mod p` is injective on `[0, p)`, so a uniform mask gives a
   uniform `g_hat` and the retry bit, a function of `g_hat` alone, is independent of `g`.
4. `lut_index_faithful`: without a retry, the index is `g' / 2^20` plus the carry `[g' mod 2^20 + r_low >= 2^20]`,
   and it is at most `2048`. The carry is the unbiased stochastic rounding of `g' / 2^20`.
5. `index_faithful_unless_forged`: composed with the batched MAC check (`mac_stream_forgery_le_one`), at most one
   value of the unknown key part accepts an opening whose index is not the faithful one.
6. `swiglu_down_bound` and `swiglu_down_no_wrap`: with `|x| <= 128`, table outputs `|s| <= 511`, and column `L1`
   norms `l1u` of `W_up` and `l1d` of `W_down`, the down projection of `s * (x W_up)` is below
   `511 * 128 * l1u * l1d`. If twice that is below `p`, the field value is the integer, so one truncation after
   `down_proj` replaces the per-element ones.

Not covered here: the DPF one-hot and point-binding checks (`ScalarOneHot.lean`, `MaskBinding.lean` cover those
for the spline gates), the range proofs of the mask parts, and the uniformity of the dealt mask.
-/

namespace Hfhss.DarkPouw.WrapFreeLut

open Hfhss.DarkPouw.LpnMask

theorem p61_lit : p61 = 2287828610704211969 := by decide

theorem finCount_all_false : ∀ N : Nat, finCount N (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by simp only [finCount, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact finCount_all_false n

/-- The mask from its parts. -/
def maskOf (rl rm rh : Nat) : Nat := rl + 2 ^ 20 * rm + 2 ^ 32 * rh

/-- **`mask_le`**: the ranged parts give `r <= p - 2`, so the mask never reaches `p - 1`. -/
theorem mask_le (rl rm rh : Nat) (hl : rl < 2 ^ 20) (hm : rm < 2 ^ 12) (hh : rh < 2 ^ 29 - 2 ^ 22) :
    maskOf rl rm rh ≤ p61 - 2 := by
  unfold maskOf; rw [p61_lit]; omega

/-- **`mask_parts_unique`**: the parts are the mask's own digits. -/
theorem mask_parts_unique (rl rm rh : Nat) (hl : rl < 2 ^ 20) (hm : rm < 2 ^ 12) :
    maskOf rl rm rh % 2 ^ 20 = rl ∧ maskOf rl rm rh / 2 ^ 20 % 2 ^ 12 = rm ∧ maskOf rl rm rh / 2 ^ 32 = rh := by
  unfold maskOf; omega

/-- **`no_wrap_of_ge`**: an opened value at or above `2^31` is the integer sum. -/
theorem no_wrap_of_ge (gp r : Nat) (hg : gp < 2 ^ 31) (hr : r < p61) (hge : 2 ^ 31 ≤ (gp + r) % p61) :
    (gp + r) % p61 = gp + r := by
  rw [p61_lit] at *; omega

/-- Without the `2^31` test the sum can wrap (`g' = 2^31 - 1`, `r = p - 1`): the opened value is `2^31 - 2`. -/
theorem wrap_without_test : (2 ^ 31 - 1 + (p61 - 1)) % p61 = 2 ^ 31 - 2 := by
  decide

/-- **`open_injective`**: opening with distinct masks gives distinct values, for every `g`. -/
theorem open_injective (g r1 r2 : Nat) (h1 : r1 < p61) (h2 : r2 < p61) (h : (g + r1) % p61 = (g + r2) % p61) :
    r1 = r2 := by
  rw [p61_lit] at *; omega

/-- The index the evaluators compute from the opened value and the DPF point `-r_mid mod 4096`. -/
def lutIndex (ghat rm : Nat) : Nat := ((ghat / 2 ^ 20) % 4096 + 4096 - rm) % 4096

/-- The carry of the low parts. -/
def carry (gp rl : Nat) : Nat := if 2 ^ 20 ≤ gp % 2 ^ 20 + rl then 1 else 0

/-- **`lut_index_faithful`**: without a retry the index is `g' / 2^20` plus the carry, and at most `2048`. -/
theorem lut_index_faithful (gp rl rm rh : Nat) (hg : gp < 2 ^ 31) (hl : rl < 2 ^ 20) (hm : rm < 2 ^ 12)
    (hh : rh < 2 ^ 29 - 2 ^ 22) (hge : 2 ^ 31 ≤ (gp + maskOf rl rm rh) % p61) :
    lutIndex ((gp + maskOf rl rm rh) % p61) rm = gp / 2 ^ 20 + carry gp rl ∧
      lutIndex ((gp + maskOf rl rm rh) % p61) rm ≤ 2048 := by
  have hr := mask_le rl rm rh hl hm hh
  have hnw := no_wrap_of_ge gp (maskOf rl rm rh) hg (by rw [p61_lit] at *; omega) hge
  rw [hnw]
  unfold lutIndex carry maskOf
  split <;> omega

/-- Indexing with the full `floor(r / 2^20)` instead of `r_mid` alone would still be right modulo 4096, but
    a DPF point at `r_mid + 1` (an off-by-one dealer) moves every index: at `g' = 0`, `r = 0` the index is `4095`. -/
theorem lut_index_wrong_point : lutIndex ((0 + maskOf 0 0 0) % p61) 1 = 4095 := by
  decide

/-- **`index_faithful_unless_forged`**: if the opening `gopen` is checked in a MAC stream that contains its error
    against the true masked value `gtrue` (`gtrue.val = (g' + r) mod p`), then at most one value of the unknown key
    part both accepts the stream and lets an index other than the faithful one through without a retry. -/
theorem index_faithful_unless_forged (K : Fp61) (errs : List (Fp61 × Fp61)) (macErr : Fp61)
    (gopen gtrue : Fp61) (gp rl rm rh : Nat) (hg : gp < 2 ^ 31) (hl : rl < 2 ^ 20) (hm : rm < 2 ^ 12)
    (hh : rh < 2 ^ 29 - 2 ^ 22) (htrue : gtrue.val = (gp + maskOf rl rm rh) % p61)
    (hmem : (fp61Field.sub gopen gtrue, macErr) ∈ errs) :
    finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs &&
      decide (2 ^ 31 ≤ gopen.val) && !decide (lutIndex gopen.val rm = gp / 2 ^ 20 + carry gp rl)) ≤ 1 := by
  by_cases heq : gopen = gtrue
  · subst heq
    have hz : finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs &&
        decide (2 ^ 31 ≤ gopen.val) && !decide (lutIndex gopen.val rm = gp / 2 ^ 20 + carry gp rl)) ≤
        finCount p61 (fun _ => false) := by
      apply finCount_mono
      intro i hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hi
      obtain ⟨⟨_, hge⟩, hne⟩ := hi
      rw [htrue] at hge hne
      exact absurd (lut_index_faithful gp rl rm rh hg hl hm hh hge).1 hne
    have h0 : finCount p61 (fun _ => false) = 0 := finCount_all_false p61
    omega
  · have hne : fp61Field.sub gopen gtrue ≠ fp61Field.zero := fun h0 => heq (FinFieldSpec.eq_of_sub_eq_zero fp61Field h0)
    have hc := FinFieldSpec.mac_stream_forgery_le_one fp61Field K errs _ hmem (Or.inl hne)
    have hc' : finCount p61 (fun x => FinFieldSpec.streamAccepts fp61Field K (fp61Field.ofFin x) errs) ≤ 1 := hc
    refine Nat.le_trans (finCount_mono ?_) hc'
    intro i hi
    simp only [Bool.and_eq_true] at hi
    exact hi.1.1

/-! ## The down projection without per-element truncation -/

/-- Entrywise product. -/
def hadamard {m n : Nat} (A B : Mat Int m n) : Mat Int m n := fun i j => A i j * B i j

/-- `|(Z W)_ij| <= zmax * l1` for `|z| <= zmax` and column `L1` norms of `W` at most `l1` (`xw_bound` with a general
    input bound). -/
theorem zw_bound {T K N : Nat} (Z : Mat Int T K) (W : Mat Int K N) (zmax l1 : Nat)
    (hz : ∀ i t, (Z i t).natAbs ≤ zmax) (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1) (i : Fin T) (j : Fin N) :
    ((Z * W) i j).natAbs ≤ zmax * l1 := by
  show (ringSum K (fun t => Z i t * W t j)).natAbs ≤ _
  refine Nat.le_trans (natAbs_ringSum_le K _) ?_
  refine Nat.le_trans (ringSum_le_nat K _ (fun t => zmax * (W t j).natAbs) (fun t => ?_)) ?_
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ (hz i t)
  · rw [← mul_ringSum]; exact Nat.mul_le_mul_left _ (hw j)

/-- **`swiglu_down_bound`**: `|((s * (x W_up)) W_down)_ij| <= 511 * 128 * l1u * l1d`. -/
theorem swiglu_down_bound {T K N D : Nat} (X : Mat Int T K) (Wu : Mat Int K N) (S : Mat Int T N) (Wd : Mat Int N D)
    (l1u l1d : Nat) (hx : ∀ i t, (X i t).natAbs ≤ 128) (hwu : ∀ j, ringSum K (fun t => (Wu t j).natAbs) ≤ l1u)
    (hs : ∀ i j, (S i j).natAbs ≤ 511) (hwd : ∀ j, ringSum N (fun t => (Wd t j).natAbs) ≤ l1d) (i : Fin T) (j : Fin D) :
    ((hadamard S (X * Wu) * Wd) i j).natAbs ≤ 511 * (128 * l1u) * l1d := by
  apply zw_bound
  · intro a b
    show (S a b * (X * Wu) a b).natAbs ≤ 511 * (128 * l1u)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hs a b) (xw_bound X Wu l1u (fun i t => Nat.le_trans (hx i t) (Nat.le_refl _)) hwu a b)
  · exact hwd

/-- **`swiglu_down_no_wrap`**: under the bounds of `swiglu_down_bound` with `2 * 511 * 128 * l1u * l1d < p`, a field
    value congruent to the down projection modulo `p` has that projection as its centered representative. -/
theorem swiglu_down_no_wrap {T K N D : Nat} (X : Mat Int T K) (Wu : Mat Int K N) (S : Mat Int T N)
    (Wd : Mat Int N D) (l1u l1d : Nat) (hx : ∀ i t, (X i t).natAbs ≤ 128)
    (hwu : ∀ j, ringSum K (fun t => (Wu t j).natAbs) ≤ l1u) (hs : ∀ i j, (S i j).natAbs ≤ 511)
    (hwd : ∀ j, ringSum N (fun t => (Wd t j).natAbs) ≤ l1d) (hp : 2 * (511 * (128 * l1u) * l1d) < p61)
    (y : Int) (i : Fin T) (j : Fin D) (hy : (p61 : Int) ∣ y - (hadamard S (X * Wu) * Wd) i j) :
    (if y % (p61 : Int) > (p61 : Int) / 2 then y % (p61 : Int) - p61 else y % (p61 : Int)) =
      (hadamard S (X * Wu) * Wd) i j := by
  have hb := swiglu_down_bound X Wu S Wd l1u l1d hx hwu hs hwd i j
  rw [p61_lit] at hp hy ⊢
  generalize (hadamard S (X * Wu) * Wd) i j = v at hb hy ⊢
  split <;> omega

/-- The deployed Bonsai layer-0 numbers fit: gate/up column `L1` at most `41,927` (`lq = 12`) and `down_proj` column
    `L1` at most `17408 * 127`. -/
theorem bonsai_layer0_fits : 2 * (511 * (128 * 41927) * (17408 * 127)) < p61 := by
  decide

end Hfhss.DarkPouw.WrapFreeLut

#print axioms Hfhss.DarkPouw.WrapFreeLut.index_faithful_unless_forged
#print axioms Hfhss.DarkPouw.WrapFreeLut.lut_index_faithful
#print axioms Hfhss.DarkPouw.WrapFreeLut.swiglu_down_no_wrap
