theory Check_Sound
  imports Threshold_MLKEM_Release.MLKEM_Keygen
begin

text \<open>
  Soundness of the public tests of an MPC key generation. The parties post a blinded random
  linear combination of their vectors and a public test is applied to the posted vector. The
  challenge is drawn uniformly after everything it tests is fixed. For each of the B rows the
  challenge is a vector in F^K; if some row is outside the tested subspace, the test passes
  with probability at most |F|^(-K).

  The second part holds two probability tools: two binds that agree off a bad event differ by
  at most the probability of the event, and union bounds for independent repetitions and pairs.
\<close>

section \<open>Counting\<close>

lemma card_fun_UNIV: "CARD('a::finite \<Rightarrow> 'c::finite) = CARD('c) ^ CARD('a)"
proof -
  have "(UNIV :: ('a \<Rightarrow> 'c) set) = PiE (UNIV :: 'a set) (\<lambda>_. (UNIV :: 'c set))"
    by (simp add: PiE_UNIV_domain Pi_def)
  then have "CARD('a \<Rightarrow> 'c) = card (PiE (UNIV :: 'a set) (\<lambda>_. (UNIV :: 'c set)))"
    by (rule arg_cong[where f = card])
  also have "\<dots> = (\<Prod>i\<in>(UNIV :: 'a set). CARD('c))" by (rule card_PiE) simp
  also have "\<dots> = CARD('c) ^ CARD('a)" by simp
  finally show ?thesis .
qed

lemma nat_frac_le:
  fixes a c n :: nat
  assumes "a * c \<le> n" "0 < n" "0 < c"
  shows "real a / real n \<le> 1 / real c"
proof -
  have "real a * real c \<le> real n" using assms(1) by (metis of_nat_mult of_nat_le_iff)
  then show ?thesis using assms(2,3) by (simp add: field_simps)
qed

lemma sum_single_diff:
  fixes g g' e :: "'b::finite \<Rightarrow> 'f::comm_ring"
  assumes off: "\<And>b. b \<noteq> b0 \<Longrightarrow> g b = g' b"
  shows "(\<Sum>b\<in>UNIV. g b * e b) - (\<Sum>b\<in>UNIV. g' b * e b) = (g b0 - g' b0) * e b0"
proof -
  have "(\<Sum>b\<in>UNIV. g b * e b) - (\<Sum>b\<in>UNIV. g' b * e b) = (\<Sum>b\<in>UNIV. (g b - g' b) * e b)"
    by (simp add: sum_subtractf left_diff_distrib)
  also have "\<dots> = (\<Sum>b\<in>UNIV. if b = b0 then (g b0 - g' b0) * e b0 else 0)"
    by (rule sum.cong) (auto simp add: off)
  also have "\<dots> = (g b0 - g' b0) * e b0" by simp
  finally show ?thesis .
qed

section \<open>The subspace test\<close>

text \<open>
  One coordinate of the challenge. \<open>S\<close> is the tested subspace, \<open>E b\<close> the error vector of row
  \<open>b\<close>, \<open>w\<close> the error of the blind. Two passing challenges that agree off \<open>b0\<close> agree at \<open>b0\<close>
  as well, so a passing challenge together with a free value for position \<open>b0\<close> determines an
  arbitrary challenge injectively.
\<close>

lemma subspace_row_card:
  fixes S :: "('i \<Rightarrow> 'f::{field,finite}) set" and E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f" and w :: "'i \<Rightarrow> 'f"
  assumes add: "\<And>u v. u \<in> S \<Longrightarrow> v \<in> S \<Longrightarrow> (\<lambda>i. u i + v i) \<in> S"
    and scale: "\<And>c u. u \<in> S \<Longrightarrow> (\<lambda>i. c * u i) \<in> S"
    and bad: "E b0 \<notin> S"
  shows "card {g :: 'b \<Rightarrow> 'f. (\<lambda>i. w i + (\<Sum>b\<in>UNIV. g b * E b i)) \<in> S} * CARD('f) \<le> CARD('f) ^ CARD('b)"
proof -
  define P where "P = {g :: 'b \<Rightarrow> 'f. (\<lambda>i. w i + (\<Sum>b\<in>UNIV. g b * E b i)) \<in> S}"
  have agree: "g b0 = g' b0"
    if g: "g \<in> P" and g': "g' \<in> P" and off: "\<And>b. b \<noteq> b0 \<Longrightarrow> g b = g' b" for g g'
  proof (rule ccontr)
    assume ne: "g b0 \<noteq> g' b0"
    define d where "d = g b0 - g' b0"
    have d0: "d \<noteq> 0" using ne by (simp add: d_def)
    let ?u = "\<lambda>i. w i + (\<Sum>b\<in>UNIV. g b * E b i)"
    let ?v = "\<lambda>i. w i + (\<Sum>b\<in>UNIV. g' b * E b i)"
    have u: "?u \<in> S" using g by (simp add: P_def)
    have v: "?v \<in> S" using g' by (simp add: P_def)
    have uv: "(\<lambda>i. ?u i + (- 1) * ?v i) \<in> S" by (rule add[OF u scale[OF v]])
    have eq: "(\<lambda>i. ?u i + (- 1) * ?v i) = (\<lambda>i. d * E b0 i)"
    proof (rule ext)
      fix i
      have "?u i + (- 1) * ?v i = (\<Sum>b\<in>UNIV. g b * E b i) - (\<Sum>b\<in>UNIV. g' b * E b i)"
        by (simp add: algebra_simps)
      also have "\<dots> = d * E b0 i"
        unfolding d_def by (rule sum_single_diff[where e = "\<lambda>b. E b i", OF off])
      finally show "?u i + (- 1) * ?v i = d * E b0 i" .
    qed
    have dE: "(\<lambda>i. d * E b0 i) \<in> S" using uv by (simp only: eq)
    have sE: "(\<lambda>i. inverse d * (d * E b0 i)) \<in> S" by (rule scale[OF dE])
    have eqE: "(\<lambda>i. inverse d * (d * E b0 i)) = E b0"
      using d0 by (simp add: fun_eq_iff mult.assoc[symmetric])
    have "E b0 \<in> S" using sE by (simp only: eqE)
    with bad show False by simp
  qed
  have inj: "inj_on (\<lambda>z. (fst z)(b0 := snd z)) (P \<times> (UNIV :: 'f set))"
  proof (rule inj_onI)
    fix x y :: "('b \<Rightarrow> 'f) \<times> 'f"
    assume x: "x \<in> P \<times> UNIV" and y: "y \<in> P \<times> UNIV"
      and eq: "(fst x)(b0 := snd x) = (fst y)(b0 := snd y)"
    have s: "snd x = snd y" using fun_cong[OF eq, of b0] by simp
    have off: "fst x b = fst y b" if "b \<noteq> b0" for b using fun_cong[OF eq, of b] that by simp
    have at: "fst x b0 = fst y b0" by (rule agree[OF _ _ off]) (use x y in auto)
    have "fst x = fst y"
    proof (rule ext)
      fix b show "fst x b = fst y b" using off[of b] at by (cases "b = b0") simp_all
    qed
    with s show "x = y" by (simp add: prod_eq_iff)
  qed
  have "card (P \<times> (UNIV :: 'f set)) \<le> card (UNIV :: ('b \<Rightarrow> 'f) set)"
    by (rule card_inj_on_le[OF inj]) simp_all
  then have "card P * CARD('f) \<le> CARD('f) ^ CARD('b)"
    by (simp add: card_cartesian_product card_fun_UNIV)
  then show ?thesis unfolding P_def .
qed

theorem subspace_test_sound:
  fixes S :: "('i \<Rightarrow> 'f::{field,finite}) set" and E :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f" and Bl :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes add: "\<And>u v. u \<in> S \<Longrightarrow> v \<in> S \<Longrightarrow> (\<lambda>i. u i + v i) \<in> S"
    and scale: "\<And>c u. u \<in> S \<Longrightarrow> (\<lambda>i. c * u i) \<in> S"
    and bad: "E b0 \<notin> S"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<forall>k. (\<lambda>i. Bl i k + (\<Sum>b\<in>UNIV. \<gamma> k b * E b i)) \<in> S}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof -
  define P where "P k = {g :: 'b \<Rightarrow> 'f. (\<lambda>i. Bl i k + (\<Sum>b\<in>UNIV. g b * E b i)) \<in> S}" for k
  have row: "card (P k) * CARD('f) \<le> CARD('f) ^ CARD('b)" for k
    unfolding P_def by (rule subspace_row_card[where E = E and ?b0.0 = b0, OF add scale bad])
  let ?A = "{\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<forall>k. (\<lambda>i. Bl i k + (\<Sum>b\<in>UNIV. \<gamma> k b * E b i)) \<in> S}"
  have A: "?A = PiE UNIV P" by (simp add: PiE_UNIV_domain Pi_def P_def)
  have cA: "card ?A = (\<Prod>k\<in>(UNIV :: 'k set). card (P k))" unfolding A by (rule card_PiE) simp
  have "card ?A * CARD('f) ^ CARD('k) = (\<Prod>k\<in>(UNIV :: 'k set). card (P k) * CARD('f))"
    unfolding cA by (simp add: prod.distrib)
  also have "\<dots> \<le> (\<Prod>k\<in>(UNIV :: 'k set). CARD('f) ^ CARD('b))"
    by (rule prod_mono) (simp add: row)
  also have "\<dots> = CARD('k \<Rightarrow> 'b \<Rightarrow> 'f)" by (simp add: card_fun_UNIV)
  finally have le: "card ?A * CARD('f) ^ CARD('k) \<le> CARD('k \<Rightarrow> 'b \<Rightarrow> 'f)" .
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set))) ?A
      = real (card ?A) / real CARD('k \<Rightarrow> 'b \<Rightarrow> 'f)"
    by (simp add: measure_spmf_of_set)
  also have "\<dots> \<le> 1 / real (CARD('f) ^ CARD('k))"
    by (rule nat_frac_le[OF le]) (simp_all add: card_gt_0_iff)
  finally show ?thesis .
qed

text \<open>The scalar case: the tested subspace is zero and the posted vector has one position.\<close>

corollary linear_test_sound:
  fixes e :: "'b::finite \<Rightarrow> 'f::{field,finite}" and eb :: "'k::finite \<Rightarrow> 'f"
  assumes "e b0 \<noteq> 0"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set))) {\<gamma>. \<forall>k. eb k + (\<Sum>b\<in>UNIV. \<gamma> k b * e b) = 0}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
proof -
  let ?S = "{\<lambda>_::unit. (0::'f)}"
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
          {\<gamma>. \<forall>k. (\<lambda>i::unit. eb k + (\<Sum>b\<in>UNIV. \<gamma> k b * e b)) \<in> ?S}
        \<le> 1 / real (CARD('f) ^ CARD('k))"
    by (rule subspace_test_sound[where S = ?S and E = "\<lambda>b (_::unit). e b" and ?b0.0 = b0])
       (use assms in \<open>simp_all add: fun_eq_iff\<close>)
  then show ?thesis by (simp add: fun_eq_iff)
qed

section \<open>Identical until bad\<close>

lemma spmf_bind_until_bad:
  assumes "\<And>z. z \<in> set_spmf p \<Longrightarrow> \<not> bad z \<Longrightarrow> F z = G z"
  shows "\<bar>spmf (p \<bind> F) x - spmf (p \<bind> G) x\<bar> \<le> measure (measure_spmf p) {z. bad z}"
proof -
  let ?m = "measure (measure_spmf p) {z. bad z}"
  let ?I = "\<lambda>z. indicator {z. bad z} z :: real"
  have bdF: "\<bar>spmf (F z) x - spmf (G z) x\<bar> \<le> 1" for z
    using pmf_le_1[of "F z" "Some x"] pmf_le_1[of "G z" "Some x"]
      pmf_nonneg[of "F z" "Some x"] pmf_nonneg[of "G z" "Some x"] by linarith
  have bdG: "\<bar>spmf (G z) x - spmf (F z) x\<bar> \<le> 1" for z using bdF[of z] by linarith
  have ptw: "\<bar>spmf (F z) x - spmf (G z) x\<bar> \<le> ?I z" if "z \<in> set_spmf p" for z
    using assms[OF that] bdF[of z] by (cases "bad z") simp_all
  have iF: "integrable (measure_spmf p) (\<lambda>z. spmf (F z) x)"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: pmf_le_1)
  have iG: "integrable (measure_spmf p) (\<lambda>z. spmf (G z) x)"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: pmf_le_1)
  have iFG: "integrable (measure_spmf p) (\<lambda>z. spmf (F z) x - spmf (G z) x)"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: bdF)
  have iGF: "integrable (measure_spmf p) (\<lambda>z. spmf (G z) x - spmf (F z) x)"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: bdG)
  have iI: "integrable (measure_spmf p) ?I"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: indicator_def)
  have mI: "(\<integral>z. ?I z \<partial>measure_spmf p) = ?m" by (simp add: space_measure_spmf)
  have "(\<integral>z. spmf (F z) x - spmf (G z) x \<partial>measure_spmf p) \<le> (\<integral>z. ?I z \<partial>measure_spmf p)"
  proof (rule integral_mono_AE[OF iFG iI])
    show "AE z in measure_spmf p. spmf (F z) x - spmf (G z) x \<le> ?I z"
      unfolding AE_measure_spmf_iff
    proof
      fix z assume "z \<in> set_spmf p"
      from ptw[OF this] show "spmf (F z) x - spmf (G z) x \<le> ?I z" by linarith
    qed
  qed
  then have up: "(\<integral>z. spmf (F z) x - spmf (G z) x \<partial>measure_spmf p) \<le> ?m" unfolding mI .
  have "(\<integral>z. spmf (G z) x - spmf (F z) x \<partial>measure_spmf p) \<le> (\<integral>z. ?I z \<partial>measure_spmf p)"
  proof (rule integral_mono_AE[OF iGF iI])
    show "AE z in measure_spmf p. spmf (G z) x - spmf (F z) x \<le> ?I z"
      unfolding AE_measure_spmf_iff
    proof
      fix z assume "z \<in> set_spmf p"
      from ptw[OF this] show "spmf (G z) x - spmf (F z) x \<le> ?I z" by linarith
    qed
  qed
  then have lo: "(\<integral>z. spmf (G z) x - spmf (F z) x \<partial>measure_spmf p) \<le> ?m" unfolding mI .
  have dF: "spmf (p \<bind> F) x - spmf (p \<bind> G) x = (\<integral>z. spmf (F z) x - spmf (G z) x \<partial>measure_spmf p)"
    unfolding spmf_bind by (rule Bochner_Integration.integral_diff[OF iF iG, symmetric])
  have dG: "spmf (p \<bind> G) x - spmf (p \<bind> F) x = (\<integral>z. spmf (G z) x - spmf (F z) x \<partial>measure_spmf p)"
    unfolding spmf_bind by (rule Bochner_Integration.integral_diff[OF iG iF, symmetric])
  show ?thesis using up[folded dF] lo[folded dG] by linarith
qed

section \<open>Union bounds\<close>

text \<open>The first component is fixed before the second is drawn.\<close>

lemma pair_dep_bound:
  assumes bnd: "\<And>x. x \<in> set_spmf p \<Longrightarrow> measure (measure_spmf q) {y. bad x y} \<le> \<epsilon>"
    and eps: "0 \<le> \<epsilon>"
  shows "measure (measure_spmf (pair_spmf p q)) {z. bad (fst z) (snd z)} \<le> \<epsilon>"
proof -
  let ?g = "\<lambda>x. measure (measure_spmf q) {y. bad x y}"
  have m: "map_spmf (\<lambda>z. bad (fst z) (snd z)) (pair_spmf p q) = p \<bind> (\<lambda>x. map_spmf (bad x) q)"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  have v1: "(\<lambda>z. bad (fst z) (snd z)) -` {True} = {z. bad (fst z) (snd z)}" by auto
  have v2: "bad x -` {True} = {y. bad x y}" for x by auto
  have "measure (measure_spmf (pair_spmf p q)) {z. bad (fst z) (snd z)}
      = spmf (map_spmf (\<lambda>z. bad (fst z) (snd z)) (pair_spmf p q)) True"
    by (simp only: spmf_map v1)
  also have "\<dots> = (\<integral>x. ?g x \<partial>measure_spmf p)"
    by (simp only: m spmf_bind spmf_map v2)
  also have "\<dots> \<le> (\<integral>x. \<epsilon> \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) ?g"
      by (rule measure_spmf.integrable_const_bound[where B=1])
         (auto simp add: measure_spmf.subprob_measure_le_1)
    show "integrable (measure_spmf p) (\<lambda>x. \<epsilon>)" by simp
    show "AE x in measure_spmf p. ?g x \<le> \<epsilon>" using bnd by simp
  qed
  also have "\<dots> = measure (measure_spmf p) (space (measure_spmf p)) * \<epsilon>"
    by (simp only: lebesgue_integral_const real_scaleR_def)
  also have "\<dots> \<le> 1 * \<epsilon>" by (rule mult_right_mono[OF measure_spmf.subprob_measure_le_1 eps])
  finally show ?thesis by simp
qed

lemma pair_snd_bound:
  fixes p :: "'a spmf" and q :: "'b spmf"
  shows "measure (measure_spmf (pair_spmf p q)) {z. bad (snd z)} \<le> measure (measure_spmf q) {y. bad y}"
  by (rule pair_dep_bound[where bad = "\<lambda>(_::'a) y. bad y"]) simp_all

lemma pair_fst_bound:
  fixes p :: "'a spmf" and q :: "'b spmf"
  shows "measure (measure_spmf (pair_spmf p q)) {z. bad (fst z)} \<le> measure (measure_spmf p) {x. bad x}"
proof -
  have sw: "(\<lambda>(y :: 'b, x :: 'a). (x, y)) -` {z. bad (fst z)} = {z. bad (snd z)}" by auto
  have eq: "measure (measure_spmf (pair_spmf p q)) {z. bad (fst z)}
      = measure (measure_spmf (pair_spmf q p)) {z. bad (snd z)}"
    by (subst pair_commute_spmf[where p = p and q = q]) (simp only: measure_map_spmf sw)
  show ?thesis unfolding eq by (rule pair_snd_bound)
qed

lemma iid_union_bound:
  "measure (measure_spmf (iid N p)) {xs. \<exists>x\<in>set xs. bad x} \<le> real N * measure (measure_spmf p) {x. bad x}"
proof (induction N)
  case 0
  show ?case by (simp add: measure_spmf_return_spmf measure_return)
next
  case (Suc N)
  let ?B = "{xs. \<exists>x\<in>set xs. bad x}"
  let ?pq = "pair_spmf p (iid N p)"
  have eq: "iid (Suc N) p = map_spmf (\<lambda>z. fst z # snd z) ?pq"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  have pre: "(\<lambda>z. fst z # snd z) -` ?B = {z. bad (fst z)} \<union> {z. \<exists>x\<in>set (snd z). bad x}" by auto
  have "measure (measure_spmf (iid (Suc N) p)) ?B
      = measure (measure_spmf ?pq) ({z. bad (fst z)} \<union> {z. \<exists>x\<in>set (snd z). bad x})"
    by (simp only: eq measure_map_spmf pre)
  also have "\<dots> \<le> measure (measure_spmf ?pq) {z. bad (fst z)}
      + measure (measure_spmf ?pq) {z. \<exists>x\<in>set (snd z). bad x}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> measure (measure_spmf p) {x. bad x} + measure (measure_spmf (iid N p)) ?B"
    by (rule add_mono[OF pair_fst_bound[where bad = bad]
          pair_snd_bound[where bad = "\<lambda>xs. \<exists>x\<in>set xs. bad x"]])
  also have "\<dots> \<le> measure (measure_spmf p) {x. bad x} + real N * measure (measure_spmf p) {x. bad x}"
    using Suc.IH by simp
  also have "\<dots> = real (Suc N) * measure (measure_spmf p) {x. bad x}" by (simp add: algebra_simps)
  finally show ?case .
qed

section \<open>An instance of the subspace test\<close>

text \<open>
  GF(3329), a challenge of two coordinates per row, two rows, positions indexed by the
  naturals. The tested subspace is the constant vectors; the row \<open>True\<close> has error 1 at
  position 0 and nothing elsewhere.
\<close>

lemma subspace_test_sound_instance:
  fixes Bl :: "nat \<Rightarrow> bool \<Rightarrow> gf3329"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: (bool \<Rightarrow> bool \<Rightarrow> gf3329) set)))
           {\<gamma>. \<forall>k. (\<lambda>i. Bl i k + (\<Sum>b\<in>UNIV. \<gamma> k b * (if b \<and> i = 0 then 1 else 0))) \<in> {u. \<exists>c. \<forall>i. u i = c}}
         \<le> 1 / 3329 ^ 2"
proof -
  define E :: "bool \<Rightarrow> nat \<Rightarrow> gf3329" where "E b i = (if b \<and> i = 0 then 1 else 0)" for b i
  let ?S = "{u :: nat \<Rightarrow> gf3329. \<exists>c. \<forall>i. u i = c}"
  have bad: "E True \<notin> ?S"
  proof
    assume "E True \<in> ?S"
    then obtain c where c: "\<And>i. E True i = c" by auto
    from c[of 0] c[of 1] have "E True 0 = E True 1" by simp
    then show False by (simp add: E_def)
  qed
  have "measure (measure_spmf (spmf_of_set (UNIV :: (bool \<Rightarrow> bool \<Rightarrow> gf3329) set)))
          {\<gamma>. \<forall>k. (\<lambda>i. Bl i k + (\<Sum>b\<in>UNIV. \<gamma> k b * E b i)) \<in> ?S}
        \<le> 1 / real (CARD(gf3329) ^ CARD(bool))"
    by (rule subspace_test_sound[where S = ?S and E = E and ?b0.0 = True, OF _ _ bad]) auto
  also have "1 / real (CARD(gf3329) ^ CARD(bool)) = 1 / 3329 ^ 2" by (simp add: card_gf3329)
  finally show ?thesis by (simp add: E_def)
qed

end
