theory Sqrt_Bits
  imports CryptHOL.CryptHOL
begin

text \<open>
  The square-root trick for random bits in an honest-majority MPC over GF(p), p an odd prime.
  A uniformly random nonzero x is shared; y = x^2 is opened; c is the canonical square root of
  y (the one in [1, (p-1)/2]); the bit is 1 if x = c and 0 if x = -c. Field elements are
  represented by their residues in {0..<p}.

  The statement the MPC needs is joint: the opened square and the bit are independent, the
  square is uniform over the nonzero squares and the bit is uniform. So opening y leaks
  nothing about the bit, and the key built from the bits has exactly the distribution of a
  key built from fair coins, independently of everything opened.
\<close>

section \<open>Independent repetition\<close>

primrec iid :: "nat \<Rightarrow> 'a spmf \<Rightarrow> 'a list spmf" where
  "iid 0 q = return_spmf []"
| "iid (Suc k) q = do { x \<leftarrow> q; xs \<leftarrow> iid k q; return_spmf (x # xs) }"

lemma pair_spmf_of_set:
  assumes "finite A" "finite B"
  shows "pair_spmf (spmf_of_set A) (spmf_of_set B) = spmf_of_set (A \<times> B)"
proof (rule spmf_eqI)
  fix ab :: "'a \<times> 'b"
  obtain a b where ab: "ab = (a, b)" by (cases ab)
  show "spmf (pair_spmf (spmf_of_set A) (spmf_of_set B)) ab = spmf (spmf_of_set (A \<times> B)) ab"
    unfolding ab using assms by (simp add: spmf_pair spmf_of_set card_cartesian_product indicator_def)
qed

lemma set_iid_length: "xs \<in> set_spmf (iid k q) \<Longrightarrow> length xs = k"
  by (induction k arbitrary: xs) auto

lemma iid_snoc: "map_spmf (\<lambda>xs. (butlast xs, last xs)) (iid (Suc k) q) = pair_spmf (iid k q) q"
proof (induction k)
  case 0 then show ?case
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
next
  case (Suc k)
  have "map_spmf (\<lambda>xs. (butlast xs, last xs)) (iid (Suc (Suc k)) q)
      = do { x \<leftarrow> q; yz \<leftarrow> map_spmf (\<lambda>xs. (butlast xs, last xs)) (iid (Suc k) q);
             return_spmf (x # fst yz, snd yz) }"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = pair_spmf (iid (Suc k) q) q"
    unfolding Suc.IH by (simp add: pair_spmf_alt_def bind_spmf_assoc)
  finally show ?case .
qed

section \<open>Squares and bits modulo an odd prime\<close>

locale odd_prime =
  fixes p :: nat
  assumes prime_p: "prime p" and odd_p: "odd p"
begin

definition units :: "nat set" where "units = {1..<p}"
definition sq :: "nat \<Rightarrow> nat" where "sq x = x * x mod p"
definition half :: nat where "half = (p - 1) div 2"
definition bit :: "nat \<Rightarrow> bool" where "bit x \<longleftrightarrow> x \<le> half"
definition squares :: "nat set" where "squares = sq ` units"
definition croot :: "nat \<Rightarrow> nat" where "croot y = (THE c. c \<in> {1..half} \<and> sq c = y)"

lemma p_gt_2: "2 < p"
proof -
  have "2 \<le> p" using prime_p by (simp add: prime_ge_2_nat)
  moreover have "p \<noteq> 2" using odd_p by auto
  ultimately show ?thesis by simp
qed

lemma p_eq: "p = 2 * half + 1"
  using odd_p unfolding half_def by presburger

lemma finite_units [simp]: "finite units" by (simp add: units_def)
lemma finite_squares [simp]: "finite squares" by (simp add: squares_def)

lemma sq_neg:
  assumes "x < p"
  shows "sq (p - x) = sq x"
proof -
  have "int (p - x) = int p - int x" using assms by simp
  then have "int ((p - x) * (p - x)) = (int p - int x) * (int p - int x)" by simp
  also have "\<dots> = int x * int x + int p * (int p - 2 * int x)" by (simp add: algebra_simps)
  finally have "int ((p - x) * (p - x)) mod int p = (int x * int x) mod int p"
    by (metis mod_mult_self2 mult.commute)
  then show ?thesis
    unfolding sq_def by (metis of_nat_eq_iff of_nat_mult zmod_int)
qed

lemma bit_neg:
  assumes "0 < x" "x < p"
  shows "bit (p - x) \<longleftrightarrow> \<not> bit x"
  using assms p_eq unfolding bit_def by linarith

lemma sq_eq_cases:
  assumes x: "x \<in> units" and x': "x' \<in> units" and eq: "sq x = sq x'"
  shows "x = x' \<or> x + x' = p"
proof -
  have "int x * int x mod int p = int x' * int x' mod int p"
    using eq unfolding sq_def by (metis of_nat_mult zmod_int)
  then have "int p dvd int x * int x - int x' * int x'"
    by (simp add: mod_eq_dvd_iff)
  moreover have "int x * int x - int x' * int x' = (int x - int x') * (int x + int x')"
    by (simp add: algebra_simps)
  ultimately have "int p dvd (int x - int x') * (int x + int x')" by simp
  moreover have "prime (int p)" using prime_p by simp
  ultimately have "int p dvd int x - int x' \<or> int p dvd int x + int x'"
    using prime_dvd_mult_iff by blast
  then show ?thesis
  proof
    assume d: "int p dvd int x - int x'"
    have "\<bar>int x - int x'\<bar> < int p" using x x' unfolding units_def by auto
    have "int x - int x' = 0"
    proof (rule ccontr)
      assume ne: "int x - int x' \<noteq> 0"
      have "\<bar>int p\<bar> \<le> \<bar>int x - int x'\<bar>" by (rule dvd_imp_le_int[OF ne d])
      with \<open>\<bar>int x - int x'\<bar> < int p\<close> show False by simp
    qed
    then show ?thesis by simp
  next
    assume d: "int p dvd int x + int x'"
    then obtain k where k: "int x + int x' = int p * k" by (auto elim: dvdE)
    have "0 < int x + int x'" "int x + int x' < 2 * int p" using x x' unfolding units_def by auto
    with k have "0 < k" "k < 2"
      by (simp_all add: zero_less_mult_iff) (metis mult_less_cancel_left_pos of_nat_0_less_iff p_gt_2 order.strict_trans zero_less_numeral mult.commute)
    then have "k = 1" by simp
    with k show ?thesis by simp
  qed
qed

lemma sq_bit_inj: "inj_on (\<lambda>x. (sq x, bit x)) units"
proof (rule inj_onI)
  fix x x' assume x: "x \<in> units" and x': "x' \<in> units" and eq: "(sq x, bit x) = (sq x', bit x')"
  then have "x = x' \<or> x + x' = p" using sq_eq_cases by auto
  moreover have "x + x' \<noteq> p"
  proof
    assume "x + x' = p"
    then have "x' = p - x" by simp
    with eq x have "bit x = (\<not> bit x)" using bit_neg[of x] unfolding units_def by auto
    then show False by simp
  qed
  ultimately show "x = x'" by simp
qed

lemma sq_bit_image: "(\<lambda>x. (sq x, bit x)) ` units = squares \<times> UNIV"
proof
  show "(\<lambda>x. (sq x, bit x)) ` units \<subseteq> squares \<times> UNIV" by (auto simp add: squares_def)
next
  show "squares \<times> UNIV \<subseteq> (\<lambda>x. (sq x, bit x)) ` units"
  proof clarify
    fix y and b :: bool assume "y \<in> squares"
    then obtain x where x: "x \<in> units" and y: "y = sq x" by (auto simp add: squares_def)
    have px: "p - x \<in> units" using x unfolding units_def by auto
    show "(y, b) \<in> (\<lambda>x. (sq x, bit x)) ` units"
    proof (cases "bit x = b")
      case True then show ?thesis using x y by (auto intro: image_eqI[where x=x])
    next
      case False
      have "sq (p - x) = y" "bit (p - x) = b"
        using x y False sq_neg[of x] bit_neg[of x] unfolding units_def by auto
      then show ?thesis using px by (auto intro: image_eqI[where x="p - x"])
    qed
  qed
qed

text \<open>The main fact: for x uniform over the nonzero residues, (x^2, bit) is uniform over
  (nonzero squares) \<times> {0, 1}. Hence the bit is a fair coin and independent of the opened square.\<close>

theorem square_and_bit:
  "map_spmf (\<lambda>x. (sq x, bit x)) (spmf_of_set units) = pair_spmf (spmf_of_set squares) coin_spmf"
  by (simp add: sq_bit_inj sq_bit_image pair_spmf_of_set)

corollary bit_uniform: "map_spmf bit (spmf_of_set units) = coin_spmf"
proof -
  have "map_spmf bit (spmf_of_set units) = map_spmf snd (map_spmf (\<lambda>x. (sq x, bit x)) (spmf_of_set units))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = coin_spmf"
    unfolding square_and_bit by (simp add: map_snd_pair_spmf weight_spmf_of_set squares_def units_def)
       (use p_gt_2 in auto)
  finally show ?thesis .
qed

lemma card_squares: "card squares = half"
proof -
  have "card units = card (squares \<times> (UNIV :: bool set))"
    using sq_bit_image card_image[OF sq_bit_inj] by simp
  then have "p - 1 = 2 * card squares" by (simp add: units_def card_cartesian_product)
  then show ?thesis using p_eq by simp
qed

text \<open>The bit is the MPC's bit: 1 exactly when x equals the canonical root of its square.\<close>

lemma croot_unique:
  assumes "c \<in> {1..half}" "c' \<in> {1..half}" "sq c = sq c'"
  shows "c = c'"
proof -
  have "c \<in> units" "c' \<in> units" using assms p_eq unfolding units_def by auto
  then have "c = c' \<or> c + c' = p" using sq_eq_cases assms(3) by blast
  then show ?thesis using assms p_eq by auto
qed

lemma bit_iff_croot:
  assumes "x \<in> units"
  shows "bit x \<longleftrightarrow> x = croot (sq x)"
proof -
  define c where "c = (if bit x then x else p - x)"
  have c: "c \<in> {1..half}" "sq c = sq x"
    using assms bit_neg[of x] sq_neg[of x] p_eq unfolding c_def units_def bit_def by auto
  have "croot (sq x) = c"
    unfolding croot_def
  proof (rule the_equality)
    show "c \<in> {1..half} \<and> sq c = sq x" using c by simp
  next
    fix c' assume "c' \<in> {1..half} \<and> sq c' = sq x"
    then show "c' = c" using croot_unique[of c' c] c by simp
  qed
  then show ?thesis using assms p_eq unfolding c_def bit_def units_def by auto
qed

section \<open>Many bits\<close>

theorem squares_and_bits:
  "map_spmf (\<lambda>xs. (map sq xs, map bit xs)) (iid k (spmf_of_set units))
   = pair_spmf (iid k (spmf_of_set squares)) (iid k coin_spmf)"
proof (induction k)
  case 0 then show ?case by (simp add: pair_spmf_return_spmf)
next
  case (Suc k)
  have "map_spmf (\<lambda>xs. (map sq xs, map bit xs)) (iid (Suc k) (spmf_of_set units))
      = do { yb \<leftarrow> map_spmf (\<lambda>x. (sq x, bit x)) (spmf_of_set units);
             ysbs \<leftarrow> map_spmf (\<lambda>xs. (map sq xs, map bit xs)) (iid k (spmf_of_set units));
             return_spmf (fst yb # fst ysbs, snd yb # snd ysbs) }"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = do { yb \<leftarrow> pair_spmf (spmf_of_set squares) coin_spmf;
             ysbs \<leftarrow> pair_spmf (iid k (spmf_of_set squares)) (iid k coin_spmf);
             return_spmf (fst yb # fst ysbs, snd yb # snd ysbs) }"
    by (simp only: square_and_bit Suc.IH)
  also have "\<dots> = pair_spmf (iid (Suc k) (spmf_of_set squares)) (iid (Suc k) coin_spmf)"
    unfolding pair_spmf_alt_def
    by (simp add: bind_spmf_assoc)
       (rule bind_spmf_cong[OF refl], subst bind_commute_spmf[of coin_spmf], simp)
  finally show ?case .
qed

text \<open>
  Key generation. Let \<open>kf\<close> be any deterministic function from bits to a key (for ML-KEM:
  the coefficients of s and e are CBD sums of disjoint 4-bit groups, \<rho> and z are bytes of bits,
  and (ek, dk) are computed from these). The MPC opens all squares and builds the key from the
  bits. Then (opened squares, key) has the distribution (independent uniform squares) \<times>
  (the key built from fair coins). In particular the key has exactly the ideal distribution
  and is independent of everything opened during bit generation.
\<close>

theorem mpc_keygen_exact:
  "map_spmf (\<lambda>xs. (map sq xs, kf (map bit xs))) (iid k (spmf_of_set units))
   = pair_spmf (iid k (spmf_of_set squares)) (map_spmf kf (iid k coin_spmf))"
proof -
  have "map_spmf (\<lambda>xs. (map sq xs, kf (map bit xs))) (iid k (spmf_of_set units))
      = map_spmf (apsnd kf) (map_spmf (\<lambda>xs. (map sq xs, map bit xs)) (iid k (spmf_of_set units)))"
    by (simp add: spmf.map_comp o_def apsnd_def map_prod_def)
  also have "\<dots> = pair_spmf (iid k (spmf_of_set squares)) (map_spmf kf (iid k coin_spmf))"
    unfolding squares_and_bits by (simp add: pair_map_spmf2 apsnd_def)
  finally show ?thesis .
qed

end

section \<open>The centred binomial distribution with \<eta> = 2\<close>

definition cbd2 :: "int spmf" where
  "cbd2 = do {
     a \<leftarrow> coin_spmf; b \<leftarrow> coin_spmf; c \<leftarrow> coin_spmf; d \<leftarrow> coin_spmf;
     return_spmf (of_bool a + of_bool b - of_bool c - of_bool d) }"

text \<open>FIPS 203 SamplePolyCBD with \<eta> = 2 sets each coefficient to (b0 + b1) - (b2 + b3) for four
  fresh bits; @{term cbd2} is that distribution, and its probabilities are 1/16, 1/4, 3/8, 1/4, 1/16.\<close>

lemma spmf_coin_bind: "spmf (coin_spmf \<bind> g) v = (spmf (g True) v + spmf (g False) v) / 2"
  by (simp add: spmf_bind integral_spmf_of_set UNIV_bool)

lemma spmf_cbd2:
  "spmf cbd2 v = (if v = 0 then 3/8 else if v = 1 \<or> v = -1 then 1/4 else if v = 2 \<or> v = -2 then 1/16 else 0)"
  unfolding cbd2_def
  by (simp only: spmf_coin_bind)
     (auto simp add: pmf_return indicator_def)

fun cbd_coeffs :: "bool list \<Rightarrow> int list" where
  "cbd_coeffs (a # b # c # d # rest) = (of_bool a + of_bool b - of_bool c - of_bool d) # cbd_coeffs rest"
| "cbd_coeffs _ = []"

lemma iid_4: "iid (4 + k) q = do {
    a \<leftarrow> q; b \<leftarrow> q; c \<leftarrow> q; d \<leftarrow> q; xs \<leftarrow> iid k q; return_spmf (a # b # c # d # xs) }"
proof -
  have "4 + k = Suc (Suc (Suc (Suc k)))" by simp
  then show ?thesis by (simp only: iid.simps bind_spmf_assoc return_bind_spmf)
qed

lemma iid_cbd: "map_spmf cbd_coeffs (iid (4 * m) coin_spmf) = iid m cbd2"
proof (induction m)
  case 0 then show ?case by simp
next
  case (Suc m)
  have "map_spmf cbd_coeffs (iid (4 * Suc m) coin_spmf)
      = do { a \<leftarrow> coin_spmf; b \<leftarrow> coin_spmf; c \<leftarrow> coin_spmf; d \<leftarrow> coin_spmf;
             ys \<leftarrow> map_spmf cbd_coeffs (iid (4 * m) coin_spmf);
             return_spmf ((of_bool a + of_bool b - of_bool c - of_bool d) # ys) }"
    by (simp add: iid_4 map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = iid (Suc m) cbd2"
    by (simp add: Suc.IH cbd2_def bind_spmf_assoc)
  finally show ?case .
qed

end
