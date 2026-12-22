theory Sqrt_Bits_3329
  imports Sqrt_Bits
begin

text \<open>The ML-KEM modulus is prime: no number from 2 to 57 divides it, and 58^2 > 3329.\<close>

lemma prime_3329: "prime (3329 :: nat)"
proof -
  have all: "\<forall>q \<in> {2..57::nat}. \<not> q dvd 3329"
    by (simp only: atLeastAtMost_upt) (simp add: upt_rec dvd_eq_mod_eq_0)
  have small: "\<not> q dvd (3329::nat)" if "2 \<le> q" "q \<le> 57" for q
    using all that by auto
  show ?thesis
    unfolding prime_nat_iff'
  proof (intro conjI ballI notI)
    fix m :: nat assume m: "m \<in> {2..<3329}" and dv: "m dvd 3329"
    then obtain k where k: "3329 = m * k" by (auto elim: dvdE)
    have "k \<noteq> 0"
    proof
      assume "k = 0" with k show False by simp
    qed
    moreover have "k \<noteq> 1" using k m by auto
    ultimately have k2: "2 \<le> k" by linarith
    have kd: "k dvd 3329" using k by (metis dvd_triv_right)
    have "m \<le> 57 \<or> k \<le> 57"
    proof (rule ccontr)
      assume "\<not> (m \<le> 57 \<or> k \<le> 57)"
      then have "58 \<le> m" "58 \<le> k" by auto
      then have "58 * 58 \<le> m * k" by (rule mult_le_mono)
      with k show False by simp
    qed
    then show False using small[of m] small[of k] m k2 dv kd by auto
  qed simp
qed

interpretation mlkem_field: odd_prime 3329
proof
  show "prime (3329 :: nat)" by (rule prime_3329)
  show "odd (3329 :: nat)" by simp
qed

lemma mlkem_half: "mlkem_field.half = 1664"
  by (simp add: mlkem_field.half_def)

lemma mlkem_card_squares: "card mlkem_field.squares = 1664"
  by (simp add: mlkem_field.card_squares mlkem_half)

text \<open>Over GF(3329), for x uniform on the nonzero residues, the opened square and the bit are
  independent, the bit is a fair coin, and the square is uniform over the 1664 nonzero squares.\<close>

lemma mlkem_square_and_bit:
  "map_spmf (\<lambda>x. (mlkem_field.sq x, mlkem_field.bit x)) (spmf_of_set {1..<3329})
   = pair_spmf (spmf_of_set mlkem_field.squares) coin_spmf"
  using mlkem_field.square_and_bit by (simp add: mlkem_field.units_def)

text \<open>The ML-KEM-768 secret and error: k = 3 polynomials of 256 coefficients each for s and
  for e, so 1536 coefficients from 6144 bits. Built from square-trick bits, they are i.i.d.
  CBD_2 and independent of the 6144 opened squares.\<close>

theorem mlkem768_secret_and_error_exact:
  "map_spmf (\<lambda>xs. (map mlkem_field.sq xs, cbd_coeffs (map mlkem_field.bit xs)))
      (iid (4 * 1536) (spmf_of_set {1..<3329}))
   = pair_spmf (iid (4 * 1536) (spmf_of_set mlkem_field.squares)) (iid 1536 cbd2)"
  using mlkem_field.mpc_keygen_exact[of cbd_coeffs "4 * 1536"]
  by (simp only: mlkem_field.units_def iid_cbd)

end
