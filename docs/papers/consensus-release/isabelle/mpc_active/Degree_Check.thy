theory Degree_Check
  imports Check_Sound
begin

text \<open>
  The checks of the key generation as instances of \<open>subspace_test_sound\<close>.

  A check posts, for every party, a blinded combination of its shares with the public
  challenge, and tests the posted vector: it must be the evaluations of one polynomial of
  degree at most k (check C1, k = f), and for C2 and C3 also vanish at 0 (k = 2f). \<open>pt i\<close>
  is the evaluation point of position i; the positions are the honest parties, whose values
  the adversary cannot choose. Both properties are closed under sums and scalar multiples,
  so the general bound applies: if the error vector of some row, on the honest positions, does
  not have the property, the test passes with probability at most \<open>1 / |F| ^ K\<close> over the
  challenge.

  The values of the code (\<open>Party::check\<close> and \<open>check_values\<close> in \<open>protocol.rs\<close>, unpacked key
  generation), in the order in which a party posts them:
  \<^item> the value of the type-0 family: 13 extracted rows as the blind, plus the combination of
    every other extracted row of degree f, which are the bit candidates and then, per key, the
    34 rows of the shared randomness r. Tested for degree f. This is C1.
  \<^item> the value of the type-1 family (zero sharings of degree 2f): 13 rows as the blind, plus
    the combination of the 13 further rows, which are the blind of the square check. Tested
    for degree 2f and value 0 at 0. In \<open>Full_State\<close> the name C2 is a check of dealt masks O
    of the square messages; the code has no such masks any more (square messages are masked
    by pairwise streams), and this value tests the blinds only. No statement below needs it:
    \<open>c3_wrong_square_caught\<close> holds for every blind.
  \<^item> the square value: the second type-1 blind, plus the combination of (share squared minus
    announced square) over the bit candidates. Tested for degree 2f and value 0 at 0. This
    is C3.
  The challenge of the code is one element of GF(3329^13) per row, which multiplies a
  base-field value coordinate by coordinate: K = 13 coordinates over the base field.
\<close>

definition deg_evals :: "nat \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) set" where
  "deg_evals k pt = {v. \<exists>p. degree p \<le> k \<and> v = (\<lambda>i. poly p (pt i))}"

definition deg_evals0 :: "nat \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) set" where
  "deg_evals0 k pt = {v. \<exists>p. degree p \<le> k \<and> poly p 0 = 0 \<and> v = (\<lambda>i. poly p (pt i))}"

lemma deg_evals_add:
  assumes "u \<in> deg_evals k pt" "v \<in> deg_evals k pt"
  shows "(\<lambda>i. u i + v i) \<in> deg_evals k pt"
proof -
  from assms obtain p q where p: "degree p \<le> k" "u = (\<lambda>i. poly p (pt i))"
    and q: "degree q \<le> k" "v = (\<lambda>i. poly q (pt i))"
    by (auto simp add: deg_evals_def)
  have "degree (p + q) \<le> k" using p(1) q(1) by (rule degree_add_le)
  moreover have "(\<lambda>i. u i + v i) = (\<lambda>i. poly (p + q) (pt i))" by (simp add: p(2) q(2))
  ultimately show ?thesis unfolding deg_evals_def by blast
qed

lemma deg_evals_scale:
  assumes "u \<in> deg_evals k pt"
  shows "(\<lambda>i. c * u i) \<in> deg_evals k pt"
proof -
  from assms obtain p where p: "degree p \<le> k" "u = (\<lambda>i. poly p (pt i))"
    by (auto simp add: deg_evals_def)
  have "degree (smult c p) \<le> k" using degree_smult_le[of c p] p(1) by simp
  moreover have "(\<lambda>i. c * u i) = (\<lambda>i. poly (smult c p) (pt i))" by (simp add: p(2))
  ultimately show ?thesis unfolding deg_evals_def by blast
qed

lemma deg_evals0_add:
  assumes "u \<in> deg_evals0 k pt" "v \<in> deg_evals0 k pt"
  shows "(\<lambda>i. u i + v i) \<in> deg_evals0 k pt"
proof -
  from assms obtain p q where p: "degree p \<le> k" "poly p 0 = 0" "u = (\<lambda>i. poly p (pt i))"
    and q: "degree q \<le> k" "poly q 0 = 0" "v = (\<lambda>i. poly q (pt i))"
    by (auto simp add: deg_evals0_def)
  have "degree (p + q) \<le> k" using p(1) q(1) by (rule degree_add_le)
  moreover have "poly (p + q) 0 = 0" by (simp add: p(2) q(2))
  moreover have "(\<lambda>i. u i + v i) = (\<lambda>i. poly (p + q) (pt i))" by (simp add: p(3) q(3))
  ultimately show ?thesis unfolding deg_evals0_def by blast
qed

lemma deg_evals0_scale:
  assumes "u \<in> deg_evals0 k pt"
  shows "(\<lambda>i. c * u i) \<in> deg_evals0 k pt"
proof -
  from assms obtain p where p: "degree p \<le> k" "poly p 0 = 0" "u = (\<lambda>i. poly p (pt i))"
    by (auto simp add: deg_evals0_def)
  have "degree (smult c p) \<le> k" using degree_smult_le[of c p] p(1) by simp
  moreover have "poly (smult c p) 0 = 0" by (simp add: p(2))
  moreover have "(\<lambda>i. c * u i) = (\<lambda>i. poly (smult c p) (pt i))" by (simp add: p(3))
  ultimately show ?thesis unfolding deg_evals0_def by blast
qed

text \<open>If the honest parties' values without the error pass, and with the error pass too, the
  error itself has the property. So "the posted vector passes" implies "the error passes".\<close>

lemma deg_evals_cancel:
  assumes h: "h \<in> deg_evals k pt" and s: "(\<lambda>i. h i + e i) \<in> deg_evals k pt"
  shows "e \<in> deg_evals k pt"
proof -
  have "(\<lambda>i. (h i + e i) + (- 1) * h i) \<in> deg_evals k pt"
    using s deg_evals_scale[OF h, of "- 1"] by (rule deg_evals_add)
  moreover have "(\<lambda>i. (h i + e i) + (- 1) * h i) = e" by (simp add: fun_eq_iff)
  ultimately show ?thesis by simp
qed

lemma deg_evals0_cancel:
  assumes h: "h \<in> deg_evals0 k pt" and s: "(\<lambda>i. h i + e i) \<in> deg_evals0 k pt"
  shows "e \<in> deg_evals0 k pt"
proof -
  have "(\<lambda>i. (h i + e i) + (- 1) * h i) \<in> deg_evals0 k pt"
    using s deg_evals0_scale[OF h, of "- 1"] by (rule deg_evals0_add)
  moreover have "(\<lambda>i. (h i + e i) + (- 1) * h i) = e" by (simp add: fun_eq_iff)
  ultimately show ?thesis by simp
qed

text \<open>The degree test (C1): rows b, positions i, challenge coordinates c.\<close>

theorem degree_check_sound:
  fixes E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::{field,finite}" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "E b0 \<notin> deg_evals k pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. Bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * E b i)) \<in> deg_evals k pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof (rule subspace_test_sound)
  show "(\<lambda>i. u i + v i) \<in> deg_evals k pt" if "u \<in> deg_evals k pt" "v \<in> deg_evals k pt" for u v :: "'i \<Rightarrow> 'f"
    using that by (rule deg_evals_add)
  show "(\<lambda>i. c * u i) \<in> deg_evals k pt" if "u \<in> deg_evals k pt" for c and u :: "'i \<Rightarrow> 'f"
    using that by (rule deg_evals_scale)
  show "E b0 \<notin> deg_evals k pt" by (rule bad)
qed

text \<open>The degree-and-zero test (C2, C3).\<close>

theorem degree_zero_check_sound:
  fixes E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::{field,finite}" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "E b0 \<notin> deg_evals0 k pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. Bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * E b i)) \<in> deg_evals0 k pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof (rule subspace_test_sound)
  show "(\<lambda>i. u i + v i) \<in> deg_evals0 k pt" if "u \<in> deg_evals0 k pt" "v \<in> deg_evals0 k pt" for u v :: "'i \<Rightarrow> 'f"
    using that by (rule deg_evals0_add)
  show "(\<lambda>i. c * u i) \<in> deg_evals0 k pt" if "u \<in> deg_evals0 k pt" for c and u :: "'i \<Rightarrow> 'f"
    using that by (rule deg_evals0_scale)
  show "E b0 \<notin> deg_evals0 k pt" by (rule bad)
qed

section \<open>The tests on the positions of the honest parties\<close>

text \<open>
  The code's check (\<open>check_values\<close> in \<open>protocol.rs\<close>) asks that the values posted by all
  members lie on one polynomial. The corrupted members choose their values after they have
  seen the challenge and the honest members' values, so the only part of the test that binds
  them is its restriction to the set \<open>H\<close> of positions whose values were computed honestly:
  if the whole vector passes, its restriction to \<open>H\<close> passes (\<open>deg_on_mono\<close>). The statements
  below are about that restriction. A vector is a function on all positions; only its values
  on \<open>H\<close> matter.

  \<^item> Type-0 check (C1; rows of bit candidates, the rows of the shared randomness r, the blind):
    degree at most k = f. \<open>c1_error_caught\<close>: if the error of some row on \<open>H\<close> is not on a
    polynomial of degree k, the honest values fail except with probability \<open>|F|^-K\<close>.
  \<^item> Square check (C3): degree at most 2k and value 0 at 0. \<open>c3_wrong_square_caught\<close>: if
    more than 2k positions are honest and some announced square differs from the square of
    the shared value, the honest values fail except with probability \<open>|F|^-K\<close>, for every
    blind, including one that the corrupted dealers chose.
  \<^item> \<open>zero_check_blind\<close>: with at most 2k honest positions the square check tests nothing.
    Every vector of honest values extends to a passing one.
\<close>

definition deg_on :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) set" where
  "deg_on k H pt = {v. \<exists>p. degree p \<le> k \<and> (\<forall>i\<in>H. v i = poly p (pt i))}"

definition deg0_on :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) set" where
  "deg0_on k H pt = {v. \<exists>p. degree p \<le> k \<and> poly p 0 = 0 \<and> (\<forall>i\<in>H. v i = poly p (pt i))}"

lemma deg_on_mono: "H' \<subseteq> H \<Longrightarrow> deg_on k H pt \<subseteq> deg_on k H' pt"
  unfolding deg_on_def by blast

lemma deg0_on_mono: "H' \<subseteq> H \<Longrightarrow> deg0_on k H pt \<subseteq> deg0_on k H' pt"
  unfolding deg0_on_def by blast

lemma deg_evals_deg_on: "deg_evals k pt \<subseteq> deg_on k H pt"
  unfolding deg_evals_def deg_on_def by auto

lemma deg_evals0_deg0_on: "deg_evals0 k pt \<subseteq> deg0_on k H pt"
  unfolding deg_evals0_def deg0_on_def by auto

lemma deg_on_add:
  assumes "u \<in> deg_on k H pt" "v \<in> deg_on k H pt"
  shows "(\<lambda>i. u i + v i) \<in> deg_on k H pt"
proof -
  from assms obtain p q where p: "degree p \<le> k" "\<forall>i\<in>H. u i = poly p (pt i)"
    and q: "degree q \<le> k" "\<forall>i\<in>H. v i = poly q (pt i)"
    by (auto simp add: deg_on_def)
  have "degree (p + q) \<le> k" using p(1) q(1) by (rule degree_add_le)
  moreover have "\<forall>i\<in>H. u i + v i = poly (p + q) (pt i)" using p(2) q(2) by simp
  ultimately show ?thesis unfolding deg_on_def by blast
qed

lemma deg_on_scale:
  assumes "u \<in> deg_on k H pt"
  shows "(\<lambda>i. c * u i) \<in> deg_on k H pt"
proof -
  from assms obtain p where p: "degree p \<le> k" "\<forall>i\<in>H. u i = poly p (pt i)"
    by (auto simp add: deg_on_def)
  have "degree (smult c p) \<le> k" using degree_smult_le[of c p] p(1) by simp
  moreover have "\<forall>i\<in>H. c * u i = poly (smult c p) (pt i)" using p(2) by simp
  ultimately show ?thesis unfolding deg_on_def by blast
qed

lemma deg0_on_add:
  assumes "u \<in> deg0_on k H pt" "v \<in> deg0_on k H pt"
  shows "(\<lambda>i. u i + v i) \<in> deg0_on k H pt"
proof -
  from assms obtain p q where p: "degree p \<le> k" "poly p 0 = 0" "\<forall>i\<in>H. u i = poly p (pt i)"
    and q: "degree q \<le> k" "poly q 0 = 0" "\<forall>i\<in>H. v i = poly q (pt i)"
    by (auto simp add: deg0_on_def)
  have "degree (p + q) \<le> k" using p(1) q(1) by (rule degree_add_le)
  moreover have "poly (p + q) 0 = 0" by (simp add: p(2) q(2))
  moreover have "\<forall>i\<in>H. u i + v i = poly (p + q) (pt i)" using p(3) q(3) by simp
  ultimately show ?thesis unfolding deg0_on_def by blast
qed

lemma deg0_on_scale:
  assumes "u \<in> deg0_on k H pt"
  shows "(\<lambda>i. c * u i) \<in> deg0_on k H pt"
proof -
  from assms obtain p where p: "degree p \<le> k" "poly p 0 = 0" "\<forall>i\<in>H. u i = poly p (pt i)"
    by (auto simp add: deg0_on_def)
  have "degree (smult c p) \<le> k" using degree_smult_le[of c p] p(1) by simp
  moreover have "poly (smult c p) 0 = 0" by (simp add: p(2))
  moreover have "\<forall>i\<in>H. c * u i = poly (smult c p) (pt i)" using p(3) by simp
  ultimately show ?thesis unfolding deg0_on_def by blast
qed

lemma deg_on_zero: "(\<lambda>i. 0) \<in> deg_on k H pt"
  unfolding deg_on_def by (intro CollectI exI[of _ 0]) simp

lemma deg0_on_zero: "(\<lambda>i. 0) \<in> deg0_on k H pt"
  unfolding deg0_on_def by (intro CollectI exI[of _ 0]) simp

text \<open>Rushing in the check round: whatever the other members post, if the whole posted vector
  passes then the values on \<open>H\<close> pass.\<close>

lemma posts_pass_only_if_honest_pass:
  assumes "u \<in> deg_evals k pt" "\<And>i. i \<in> H \<Longrightarrow> u i = v i"
  shows "v \<in> deg_on k H pt"
  using assms unfolding deg_evals_def deg_on_def by auto

lemma posts_pass_only_if_honest_pass0:
  assumes "u \<in> deg_evals0 k pt" "\<And>i. i \<in> H \<Longrightarrow> u i = v i"
  shows "v \<in> deg0_on k H pt"
  using assms unfolding deg_evals0_def deg0_on_def by auto

text \<open>The honest part of a posted vector passes, so the posted vector passes iff its error does.\<close>

lemma deg_on_post_iff:
  assumes h: "h \<in> deg_on k H pt"
  shows "(\<lambda>i. h i + e i) \<in> deg_on k H pt \<longleftrightarrow> e \<in> deg_on k H pt"
proof
  assume s: "(\<lambda>i. h i + e i) \<in> deg_on k H pt"
  have "(\<lambda>i. (h i + e i) + (- 1) * h i) \<in> deg_on k H pt"
    using s deg_on_scale[OF h, of "- 1"] by (rule deg_on_add)
  moreover have "(\<lambda>i. (h i + e i) + (- 1) * h i) = e" by (simp add: fun_eq_iff)
  ultimately show "e \<in> deg_on k H pt" by simp
next
  assume "e \<in> deg_on k H pt"
  with h show "(\<lambda>i. h i + e i) \<in> deg_on k H pt" by (rule deg_on_add)
qed

lemma deg0_on_post_iff:
  assumes h: "h \<in> deg0_on k H pt"
  shows "(\<lambda>i. h i + e i) \<in> deg0_on k H pt \<longleftrightarrow> e \<in> deg0_on k H pt"
proof
  assume s: "(\<lambda>i. h i + e i) \<in> deg0_on k H pt"
  have "(\<lambda>i. (h i + e i) + (- 1) * h i) \<in> deg0_on k H pt"
    using s deg0_on_scale[OF h, of "- 1"] by (rule deg0_on_add)
  moreover have "(\<lambda>i. (h i + e i) + (- 1) * h i) = e" by (simp add: fun_eq_iff)
  ultimately show "e \<in> deg0_on k H pt" by simp
next
  assume "e \<in> deg0_on k H pt"
  with h show "(\<lambda>i. h i + e i) \<in> deg0_on k H pt" by (rule deg0_on_add)
qed

text \<open>A combination of rows that are on a polynomial is on a polynomial.\<close>

lemma deg_on_lincomb:
  fixes f :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::field"
  assumes "\<And>b. f b \<in> deg_on k H pt"
  shows "(\<lambda>i. \<Sum>b\<in>UNIV. g b * f b i) \<in> deg_on k H pt"
proof -
  have "\<exists>P. \<forall>b. degree (P b) \<le> k \<and> (\<forall>i\<in>H. f b i = poly (P b) (pt i))"
    using assms unfolding deg_on_def by (intro choice) auto
  then obtain P where P: "\<And>b. degree (P b) \<le> k" "\<And>b i. i \<in> H \<Longrightarrow> f b i = poly (P b) (pt i)" by blast
  let ?p = "\<Sum>b\<in>UNIV. smult (g b) (P b)"
  have "degree ?p \<le> k"
    by (rule degree_sum_le) (use P(1) degree_smult_le in \<open>auto intro: order_trans\<close>)
  moreover have "\<forall>i\<in>H. (\<Sum>b\<in>UNIV. g b * f b i) = poly ?p (pt i)" by (simp add: poly_sum P(2))
  ultimately show ?thesis unfolding deg_on_def by blast
qed

text \<open>The two tests on a set of positions, as instances of the subspace test.\<close>

theorem degree_check_on_sound:
  fixes E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::{field,finite}" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "E b0 \<notin> deg_on k H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. Bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * E b i)) \<in> deg_on k H pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof (rule subspace_test_sound)
  show "(\<lambda>i. u i + v i) \<in> deg_on k H pt" if "u \<in> deg_on k H pt" "v \<in> deg_on k H pt" for u v :: "'i \<Rightarrow> 'f"
    using that by (rule deg_on_add)
  show "(\<lambda>i. c * u i) \<in> deg_on k H pt" if "u \<in> deg_on k H pt" for c and u :: "'i \<Rightarrow> 'f"
    using that by (rule deg_on_scale)
  show "E b0 \<notin> deg_on k H pt" by (rule bad)
qed

theorem degree_zero_check_on_sound:
  fixes E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::{field,finite}" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "E b0 \<notin> deg0_on k H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. Bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * E b i)) \<in> deg0_on k H pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof (rule subspace_test_sound)
  show "(\<lambda>i. u i + v i) \<in> deg0_on k H pt" if "u \<in> deg0_on k H pt" "v \<in> deg0_on k H pt" for u v :: "'i \<Rightarrow> 'f"
    using that by (rule deg0_on_add)
  show "(\<lambda>i. c * u i) \<in> deg0_on k H pt" if "u \<in> deg0_on k H pt" for c and u :: "'i \<Rightarrow> 'f"
    using that by (rule deg0_on_scale)
  show "E b0 \<notin> deg0_on k H pt" by (rule bad)
qed

subsection \<open>More than k honest positions fix a polynomial of degree k\<close>

lemma poly_eq_on:
  fixes p q :: "'f::field poly"
  assumes fin: "finite H" and inj: "inj_on pt H" and c: "k < card H"
    and dp: "degree p \<le> k" and dq: "degree q \<le> k"
    and ag: "\<And>i. i \<in> H \<Longrightarrow> poly p (pt i) = poly q (pt i)"
  shows "p = q"
proof (rule ccontr)
  assume "p \<noteq> q"
  then have nz: "p - q \<noteq> 0" by simp
  have "pt ` H \<subseteq> {x. poly (p - q) x = 0}" using ag by auto
  then have "card (pt ` H) \<le> card {x. poly (p - q) x = 0}" by (rule card_mono[OF poly_roots_finite[OF nz]])
  also have "\<dots> \<le> degree (p - q)" by (rule poly_roots_degree[OF nz])
  also have "\<dots> \<le> k" using dp dq by (rule degree_diff_le)
  finally show False using c card_image[OF inj] by simp
qed

lemma const_deg0_on:
  fixes c :: "'f::field"
  assumes fin: "finite H" and inj: "inj_on pt H" and k: "k < card H"
  shows "(\<lambda>i. c) \<in> deg0_on k H pt \<longleftrightarrow> c = 0"
proof
  assume "(\<lambda>i. c) \<in> deg0_on k H pt"
  then obtain p where p: "degree p \<le> k" "poly p 0 = 0" "\<And>i. i \<in> H \<Longrightarrow> c = poly p (pt i)"
    by (auto simp add: deg0_on_def)
  have "p = [:c:]" by (rule poly_eq_on[OF fin inj k p(1)]) (use p(3) in simp_all)
  then show "c = 0" using p(2) by simp
next
  assume "c = 0"
  then show "(\<lambda>i. c) \<in> deg0_on k H pt" unfolding deg0_on_def by (intro CollectI exI[of _ 0]) simp
qed

subsection \<open>The honest parts of the posted values\<close>

lemma c1_honest_part:
  fixes X :: "'b::finite \<Rightarrow> 'f::field poly"
  assumes dX: "\<And>b. degree (X b) \<le> k" and dB: "degree B \<le> k"
  shows "(\<lambda>i. poly B (pt i) + (\<Sum>b\<in>UNIV. g b * poly (X b) (pt i))) \<in> deg_on k H pt"
proof -
  let ?p = "B + (\<Sum>b\<in>UNIV. smult (g b) (X b))"
  have "degree (\<Sum>b\<in>UNIV. smult (g b) (X b)) \<le> k"
    by (rule degree_sum_le) (use dX degree_smult_le in \<open>auto intro: order_trans\<close>)
  then have "degree ?p \<le> k" using dB by (intro degree_add_le)
  moreover have "\<forall>i\<in>H. poly B (pt i) + (\<Sum>b\<in>UNIV. g b * poly (X b) (pt i)) = poly ?p (pt i)"
    by (simp add: poly_sum)
  ultimately show ?thesis unfolding deg_on_def by blast
qed

lemma square_term_deg0:
  fixes X :: "'f::field poly"
  assumes dX: "degree X \<le> k"
  shows "(\<lambda>i. poly X (pt i) * poly X (pt i) - poly X 0 * poly X 0) \<in> deg0_on (2 * k) H pt"
proof -
  define p where "p = X * X - [:poly X 0 * poly X 0:]"
  have "degree (X * X) \<le> degree X + degree X" by (rule degree_mult_le)
  then have "degree (X * X) \<le> 2 * k" using dX by simp
  moreover have "degree [:poly X 0 * poly X 0:] \<le> 2 * k" by simp
  ultimately have "degree p \<le> 2 * k" unfolding p_def by (rule degree_diff_le)
  moreover have "poly p 0 = 0" by (simp add: p_def)
  moreover have "\<forall>i\<in>H. poly X (pt i) * poly X (pt i) - poly X 0 * poly X 0 = poly p (pt i)"
    by (simp add: p_def)
  ultimately show ?thesis unfolding deg0_on_def by blast
qed

lemma deg0_on_lincomb:
  fixes f :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::field"
  assumes "\<And>b. f b \<in> deg0_on k H pt"
  shows "(\<lambda>i. \<Sum>b\<in>UNIV. g b * f b i) \<in> deg0_on k H pt"
proof -
  have "\<exists>P. \<forall>b. degree (P b) \<le> k \<and> poly (P b) 0 = 0 \<and> (\<forall>i\<in>H. f b i = poly (P b) (pt i))"
    using assms unfolding deg0_on_def by (intro choice) auto
  then obtain P where P: "\<And>b. degree (P b) \<le> k" "\<And>b. poly (P b) 0 = 0"
      "\<And>b i. i \<in> H \<Longrightarrow> f b i = poly (P b) (pt i)" by blast
  let ?p = "\<Sum>b\<in>UNIV. smult (g b) (P b)"
  have "degree ?p \<le> k"
    by (rule degree_sum_le) (use P(1) degree_smult_le in \<open>auto intro: order_trans\<close>)
  moreover have "poly ?p 0 = 0" by (simp add: poly_sum P(2))
  moreover have "\<forall>i\<in>H. (\<Sum>b\<in>UNIV. g b * f b i) = poly ?p (pt i)" by (simp add: poly_sum P(3))
  ultimately show ?thesis unfolding deg0_on_def by blast
qed

text \<open>The square term of a row with announced square y: it passes iff y is the square of the
  shared value. This needs more than 2k honest positions.\<close>

lemma square_row_iff:
  fixes X :: "'f::field poly"
  assumes fin: "finite H" and inj: "inj_on pt H" and c: "2 * k < card H" and dX: "degree X \<le> k"
  shows "(\<lambda>i. poly X (pt i) * poly X (pt i) - y) \<in> deg0_on (2 * k) H pt \<longleftrightarrow> y = poly X 0 * poly X 0"
proof -
  let ?h = "\<lambda>i. poly X (pt i) * poly X (pt i) - poly X 0 * poly X 0"
  have e: "(\<lambda>i. poly X (pt i) * poly X (pt i) - y) = (\<lambda>i. ?h i + (poly X 0 * poly X 0 - y))"
    by (simp add: fun_eq_iff)
  have "(\<lambda>i. ?h i + (poly X 0 * poly X 0 - y)) \<in> deg0_on (2 * k) H pt
      \<longleftrightarrow> (\<lambda>i. poly X 0 * poly X 0 - y) \<in> deg0_on (2 * k) H pt"
    by (rule deg0_on_post_iff[OF square_term_deg0[OF dX]])
  also have "\<dots> \<longleftrightarrow> poly X 0 * poly X 0 - y = 0" by (rule const_deg0_on[OF fin inj c])
  finally show ?thesis unfolding e by auto
qed

subsection \<open>What the two checks catch\<close>

text \<open>
  C1. The rows are sharings \<open>X b\<close> of degree at most k (bit candidates and rows of r alike),
  the blind is a sharing \<open>B c\<close> per challenge coordinate, and the honest party at position i
  holds the value of row b with the error \<open>err b i\<close> and the blind with the error \<open>eb i c\<close>
  (what corrupted dealers added to its shares, whatever that is). If the error of one row
  is not on a polynomial of degree k over the honest positions, the honest values pass with
  probability at most \<open>|F|^-K\<close>. The corrupted members' own values do not enter.
\<close>

theorem c1_error_caught:
  fixes X :: "'b::finite \<Rightarrow> 'f::{field,finite} poly" and B :: "'k::finite \<Rightarrow> 'f poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> 'f" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> 'f"
  assumes dX: "\<And>b. degree (X b) \<le> k" and dB: "\<And>c. degree (B c) \<le> k"
    and bad: "err b0 \<notin> deg_on k H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i))) \<in> deg_on k H pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof -
  have eq: "(\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i)))
      = (\<lambda>i. (poly (B c) (pt i) + (\<Sum>b\<in>UNIV. \<gamma> c b * poly (X b) (pt i))) + (eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * err b i)))"
    for \<gamma> :: "'k \<Rightarrow> 'b \<Rightarrow> 'f" and c
    by (simp add: fun_eq_iff distrib_left sum.distrib)
  have iff: "(\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i))) \<in> deg_on k H pt
      \<longleftrightarrow> (\<lambda>i. eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * err b i)) \<in> deg_on k H pt"
    for \<gamma> :: "'k \<Rightarrow> 'b \<Rightarrow> 'f" and c
    unfolding eq by (rule deg_on_post_iff[OF c1_honest_part[OF dX dB]])
  show ?thesis unfolding iff
    by (rule degree_check_on_sound[where E = err and Bl = eb and ?b0.0 = b0 and k = k and H = H and pt = pt, OF bad])
qed

text \<open>
  C3. The rows are sharings \<open>X b\<close> of degree at most k (after C1), \<open>y b\<close> is the square that was
  announced for row b, and \<open>bl\<close> is what the honest parties hold as their blind, with no
  assumption on it. If more than 2k positions are honest and one announced square is not the
  square of the shared value, the honest values pass with probability at most \<open>|F|^-K\<close>.
\<close>

theorem c3_wrong_square_caught:
  fixes X :: "'b::finite \<Rightarrow> 'f::{field,finite} poly" and bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f" and y :: "'b \<Rightarrow> 'f"
  assumes fin: "finite H" and inj: "inj_on pt H" and c: "2 * k < card H"
    and dX: "\<And>b. degree (X b) \<le> k"
    and bad: "y b0 \<noteq> poly (X b0) 0 * poly (X b0) 0"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. bl i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) * poly (X b) (pt i) - y b))) \<in> deg0_on (2 * k) H pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof (rule degree_zero_check_on_sound[where E = "\<lambda>b i. poly (X b) (pt i) * poly (X b) (pt i) - y b" and ?b0.0 = b0])
  show "(\<lambda>i. poly (X b0) (pt i) * poly (X b0) (pt i) - y b0) \<notin> deg0_on (2 * k) H pt"
    using bad by (simp add: square_row_iff[OF fin inj c dX])
qed

subsection \<open>With at most 2k honest positions the square check tests nothing\<close>

lemma interp_zero_exists:
  fixes pt :: "'i \<Rightarrow> 'f::field"
  assumes fin: "finite H" and inj: "inj_on pt H" and nz: "\<And>i. i \<in> H \<Longrightarrow> pt i \<noteq> 0"
  shows "\<exists>p. degree p \<le> card H \<and> poly p 0 = 0 \<and> (\<forall>i\<in>H. poly p (pt i) = v i)"
  using fin inj nz
proof (induction H)
  case empty
  show ?case by (intro exI[of _ 0]) simp
next
  case (insert a H)
  have injH: "inj_on pt H" using insert.prems(1) by (simp add: inj_on_def)
  have nzH: "\<And>i. i \<in> H \<Longrightarrow> pt i \<noteq> 0" using insert.prems(2) by simp
  from insert.IH[OF injH nzH] obtain q where q: "degree q \<le> card H" "poly q 0 = 0" "\<forall>i\<in>H. poly q (pt i) = v i"
    by blast
  define Z where "Z = [:0, 1:] * (\<Prod>i\<in>H. [:- pt i, 1:])"
  have dprod: "degree (\<Prod>i\<in>H. [:- pt i, 1:]) \<le> card H"
  proof -
    have "degree (\<Prod>i\<in>H. [:- pt i, 1:]) \<le> (\<Sum>i\<in>H. (degree \<circ> (\<lambda>i. [:- pt i, 1:])) i)"
      by (rule degree_prod_sum_le[OF insert.hyps(1)])
    also have "\<dots> = card H" by simp
    finally show ?thesis .
  qed
  have "degree Z \<le> degree [:0, 1 :: 'f:] + degree (\<Prod>i\<in>H. [:- pt i, 1:])" unfolding Z_def by (rule degree_mult_le)
  then have dZ: "degree Z \<le> Suc (card H)" using dprod by simp
  have Z0: "poly Z 0 = 0" by (simp add: Z_def)
  have ZH: "poly Z (pt i) = 0" if "i \<in> H" for i
  proof -
    have "(\<Prod>j\<in>H. pt i - pt j) = 0" using insert.hyps(1) that by (auto simp add: prod_zero_iff)
    then show ?thesis by (simp add: Z_def poly_prod)
  qed
  have Za: "poly Z (pt a) \<noteq> 0"
  proof -
    have "pt a \<noteq> pt j" if "j \<in> H" for j
      using insert.prems(1) insert.hyps(2) that by (auto simp add: inj_on_def)
    then have "(\<Prod>j\<in>H. pt a - pt j) \<noteq> 0" using insert.hyps(1) by (simp add: prod_zero_iff)
    moreover have "pt a \<noteq> 0" using insert.prems(2) by simp
    ultimately show ?thesis by (simp add: Z_def poly_prod)
  qed
  define p where "p = q + smult ((v a - poly q (pt a)) / poly Z (pt a)) Z"
  have "degree (smult ((v a - poly q (pt a)) / poly Z (pt a)) Z) \<le> Suc (card H)"
    using degree_smult_le[of "(v a - poly q (pt a)) / poly Z (pt a)" Z] dZ by simp
  moreover have "degree q \<le> Suc (card H)" using q(1) by simp
  ultimately have "degree p \<le> Suc (card H)" unfolding p_def by (intro degree_add_le)
  then have dp: "degree p \<le> card (insert a H)" using insert.hyps by simp
  have p0: "poly p 0 = 0" by (simp add: p_def q(2) Z0)
  have pH: "poly p (pt i) = v i" if "i \<in> insert a H" for i
  proof (cases "i = a")
    case True
    then show ?thesis using Za by (simp add: p_def)
  next
    case False
    then have "i \<in> H" using that by simp
    then show ?thesis using q(3) ZH by (simp add: p_def)
  qed
  from dp p0 pH show ?case by blast
qed

text \<open>
  If the honest positions are at most k (for the square check: k = 2f), every vector of honest
  values is on a polynomial of degree k with value 0 at 0, and that polynomial gives the
  other members values that make the whole posted vector pass. So a wrong square passes with
  certainty once the corrupted members have read the honest values.
\<close>

theorem zero_check_blind:
  fixes pt :: "'i \<Rightarrow> 'f::field"
  assumes fin: "finite H" and inj: "inj_on pt H" and nz: "\<And>i. i \<in> H \<Longrightarrow> pt i \<noteq> 0" and c: "card H \<le> k"
  shows "\<exists>u\<in>deg_evals0 k pt. \<forall>i\<in>H. u i = v i"
proof -
  from interp_zero_exists[OF fin inj nz, of v] obtain p
    where p: "degree p \<le> card H" "poly p 0 = 0" "\<forall>i\<in>H. poly p (pt i) = v i" by blast
  have "degree p \<le> k" using p(1) c by simp
  then have m: "(\<lambda>i. poly p (pt i)) \<in> deg_evals0 k pt" unfolding deg_evals0_def using p(2) by blast
  show ?thesis by (rule bexI[OF _ m]) (use p(3) in simp)
qed

corollary zero_check_blind_on:
  fixes pt :: "'i \<Rightarrow> 'f::field"
  assumes "finite H" "inj_on pt H" "\<And>i. i \<in> H \<Longrightarrow> pt i \<noteq> 0" "card H \<le> k"
  shows "deg0_on k H pt = UNIV"
proof -
  have "v \<in> deg0_on k H pt" for v :: "'i \<Rightarrow> 'f"
  proof -
    from zero_check_blind[OF assms, of v] obtain u where u: "u \<in> deg_evals0 k pt" "\<forall>i\<in>H. u i = v i" by blast
    from u(1) obtain p where "degree p \<le> k" "poly p 0 = 0" "u = (\<lambda>i. poly p (pt i))" by (auto simp add: deg_evals0_def)
    then show ?thesis using u(2) unfolding deg0_on_def by auto
  qed
  then show ?thesis by auto
qed

text \<open>The two facts at the code's parameters, GF(3329) and points 1, 2, ...: four members
  of which three are honest, degree 2 (f = 1), pass only a right square; with two honest
  members every pair of honest values is completed.\<close>

lemma zero_check_blind_instance:
  fixes v :: "nat \<Rightarrow> gf3329"
  shows "\<exists>u\<in>deg_evals0 2 (\<lambda>i. gf_points 4 ! i). \<forall>i\<in>{1, 2}. u i = v i"
proof (rule zero_check_blind)
  have d: "distinct (gf_points 4)" and z: "0 \<notin> set (gf_points 4)" and l: "length (gf_points 4) = 4"
    by (rule gf_points; simp)+
  show "finite {1, 2 :: nat}" by simp
  show "inj_on (\<lambda>i. gf_points 4 ! i) {1, 2}" using d l by (auto simp add: inj_on_def nth_eq_iff_index_eq)
  show "gf_points 4 ! i \<noteq> 0" if "i \<in> {1, 2}" for i :: nat
  proof -
    have "i < length (gf_points 4)" using that l by auto
    then have "gf_points 4 ! i \<in> set (gf_points 4)" by (rule nth_mem)
    then show ?thesis using z by metis
  qed
  show "card {1, 2 :: nat} \<le> 2" by simp
qed

text \<open>
  The same for the rows of the shared randomness r. In the code they are rows of the family the
  first check combines (\<open>Party::check\<close>: bit candidates, then 34 rows of r per key, one blind,
  one challenge vector over all of them), and nothing else ever tests them: r is not squared and
  not opened. So this is the statement that a dealer cannot give the honest members shares of a
  row of r that are off the degree: such an error \<open>rerr w0\<close> on the honest positions passes with
  probability at most \<open>|F|^-K\<close>, whatever the errors on the other rows and on the blind are.
\<close>

corollary c1_error_caught_r_rows:
  fixes X :: "'b::finite \<Rightarrow> 'f::{field,finite} poly" and R :: "'w::finite \<Rightarrow> 'f poly" and B :: "'k::finite \<Rightarrow> 'f poly"
    and xerr :: "'b \<Rightarrow> 'i \<Rightarrow> 'f" and rerr :: "'w \<Rightarrow> 'i \<Rightarrow> 'f" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> 'f"
  assumes dX: "\<And>b. degree (X b) \<le> k" and dR: "\<And>w. degree (R w) \<le> k" and dB: "\<And>c. degree (B c) \<le> k"
    and bad: "rerr w0 \<notin> deg_on k H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b + 'w \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c
                 + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (case_sum X R b) (pt i) + case_sum xerr rerr b i))) \<in> deg_on k H pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof -
  have dXR: "degree (case_sum X R b) \<le> k" for b by (cases b) (simp_all add: dX dR)
  have bad': "case_sum xerr rerr (Inr w0) \<notin> deg_on k H pt" using bad by simp
  show ?thesis
    using c1_error_caught[of "case_sum X R" k B "case_sum xerr rerr" "Inr w0" H pt eb, OF dXR dB bad'] .
qed

end
