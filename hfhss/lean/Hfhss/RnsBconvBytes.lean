/-!
# The arithmetic of the byte-sliced RNS basis conversion

`crates/dark-pouw/src/rns_bconv.rs` and the GPU kernels `bconv.comp` / `bconv_i8.comp` compute the fast basis
conversion `y_j = sum_i c_i M_ij mod p_j` with `c_i` the centred lift of a residue modulo the odd prime `q_i`.
The kernels rest on four facts, stated here.

1. `offset_recovers_centred`: with `h = (q - 1) / 2`, the shifted residue `(v + h) mod q` minus `h` is the
   centred lift of `v`. So the contraction can run on the non-negative `c' = (v + h) mod q` and subtract
   `sum_i h_i M_ij` once.
2. `seven_bytes_recompose`: a word below `2^56` is the sum of its seven bytes at their weights.
3. `byte_diagonals`: the product of two seven-byte words is `sum_d 256^d D_d` with
   `D_d = sum_{u+v=d} x_u y_v`, the 13 diagonal sums the int8 kernel accumulates from packed dot products;
   `word_product_diagonals` applies it to the bytes of two words below `2^56`.
4. `diagonal_fits_u32` and `offset_sum_fits_one_reduction`: for `alpha <= 64` source primes, a
   diagonal sum (at most 7 byte products per source prime) stays below `2^32`, so the saturating dot product
   never saturates, and with primes below `2^55` the offset sum `sum_i c'_i M'_ij < alpha 2^55 p` stays below
   `p 2^64`, the input bound of
   one Montgomery reduction. `diagonal_bound_is_tight` shows the u32 bound fails one source prime past
   `9,435`.
-/

namespace Hfhss.RnsBconvBytes

/-- The centred lift of `v` modulo `q`: `v` if `v <= (q - 1) / 2`, else `v - q`. -/
def centred (q v : Nat) : Int :=
  if v ≤ (q - 1) / 2 then (v : Int) else (v : Int) - q

theorem offset_recovers_centred (q v : Nat) (hq : q % 2 = 1) (hv : v < q) :
    (((v + (q - 1) / 2) % q : Nat) : Int) - (((q - 1) / 2 : Nat) : Int) = centred q v := by
  unfold centred
  split
  · have hlt : v + (q - 1) / 2 < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hge : q ≤ v + (q - 1) / 2 := by omega
    have hlt : v + (q - 1) / 2 - q < q := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    omega

/-- Byte `u` of `x`. -/
def byte (x u : Nat) : Nat := x / 256 ^ u % 256

theorem seven_bytes_recompose (x : Nat) (hx : x < 2 ^ 56) :
    x = byte x 0 + 256 * byte x 1 + 256 ^ 2 * byte x 2 + 256 ^ 3 * byte x 3 + 256 ^ 4 * byte x 4
      + 256 ^ 5 * byte x 5 + 256 ^ 6 * byte x 6 := by
  unfold byte
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_succ, Nat.one_mul] at *
  omega

theorem byte_diagonals (x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : Int) :
    (x0 + 256 * x1 + 256 ^ 2 * x2 + 256 ^ 3 * x3 + 256 ^ 4 * x4 + 256 ^ 5 * x5 + 256 ^ 6 * x6)
      * (y0 + 256 * y1 + 256 ^ 2 * y2 + 256 ^ 3 * y3 + 256 ^ 4 * y4 + 256 ^ 5 * y5 + 256 ^ 6 * y6)
    = x0 * y0
      + 256 * (x0 * y1 + x1 * y0)
      + 256 ^ 2 * (x0 * y2 + x1 * y1 + x2 * y0)
      + 256 ^ 3 * (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0)
      + 256 ^ 4 * (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0)
      + 256 ^ 5 * (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0)
      + 256 ^ 6 * (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0)
      + 256 ^ 7 * (x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1)
      + 256 ^ 8 * (x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2)
      + 256 ^ 9 * (x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3)
      + 256 ^ 10 * (x4 * y6 + x5 * y5 + x6 * y4)
      + 256 ^ 11 * (x5 * y6 + x6 * y5)
      + 256 ^ 12 * (x6 * y6) := by
  grind

/-- The 13 diagonal byte-product sums of two words, `D_d = sum_{u+v=d} byte x u * byte y v`. -/
def diag (x y d : Nat) : Nat :=
  ((List.range 7).map (fun u => if u ≤ d ∧ d - u < 7 then byte x u * byte y (d - u) else 0)).sum

/-- `byte_diagonals` over `Nat`, the form `word_product_diagonals` uses. -/
theorem byte_diagonals_nat (x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : Nat) :
    (x0 + 256 * x1 + 256 ^ 2 * x2 + 256 ^ 3 * x3 + 256 ^ 4 * x4 + 256 ^ 5 * x5 + 256 ^ 6 * x6)
      * (y0 + 256 * y1 + 256 ^ 2 * y2 + 256 ^ 3 * y3 + 256 ^ 4 * y4 + 256 ^ 5 * y5 + 256 ^ 6 * y6)
    = x0 * y0
      + 256 * (x0 * y1 + x1 * y0)
      + 256 ^ 2 * (x0 * y2 + x1 * y1 + x2 * y0)
      + 256 ^ 3 * (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0)
      + 256 ^ 4 * (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0)
      + 256 ^ 5 * (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0)
      + 256 ^ 6 * (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0)
      + 256 ^ 7 * (x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1)
      + 256 ^ 8 * (x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2)
      + 256 ^ 9 * (x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3)
      + 256 ^ 10 * (x4 * y6 + x5 * y5 + x6 * y4)
      + 256 ^ 11 * (x5 * y6 + x6 * y5)
      + 256 ^ 12 * (x6 * y6) := by
  grind

/-- **The kernel's recombination**: for words below `2^56` (the residues and the `M'` table entries), the
    product is `sum_{d < 13} 256^d D_d` of their byte diagonals. -/
theorem word_product_diagonals (x y : Nat) (hx : x < 2 ^ 56) (hy : y < 2 ^ 56) :
    x * y = ((List.range 13).map (fun d => 256 ^ d * diag x y d)).sum := by
  have ex := seven_bytes_recompose x hx
  have ey := seven_bytes_recompose y hy
  conv => lhs; rw [ex, ey]
  rw [byte_diagonals_nat]
  simp [diag, List.range, List.range.loop]
  grind

/-- A diagonal sum over `alpha` source primes has at most `7 alpha` byte products, each at most `255^2`. -/
theorem diagonal_fits_u32 (alpha : Nat) (h : alpha ≤ 64) : 7 * alpha * (255 * 255) < 2 ^ 32 := by
  omega

theorem diagonal_bound_is_tight : ¬ (7 * 9436 * (255 * 255) < 2 ^ 32) ∧ 7 * 9435 * (255 * 255) < 2 ^ 32 := by
  decide

/-- `sum_i c'_i M'_ij` with `alpha <= 64` terms, `c'_i < 2^55`, `M'_ij < p` (`Bconv::new` admits primes below
    `2^55`): below `p 2^64`. -/
theorem offset_sum_fits_one_reduction (alpha p s : Nat) (h : alpha ≤ 64) (hs : s < alpha * 2 ^ 55 * p) :
    s < p * 2 ^ 64 := by
  have : alpha * 2 ^ 55 ≤ 2 ^ 64 := by omega
  have : alpha * 2 ^ 55 * p ≤ 2 ^ 64 * p := Nat.mul_le_mul_right p this
  omega

end Hfhss.RnsBconvBytes
