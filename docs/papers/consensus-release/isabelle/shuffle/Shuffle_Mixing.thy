theory Shuffle_Mixing
  imports Consensus_Release_Libs.Libs
begin

text \<open>
  Conditioned mixing foundations, Schur-averaged Fourier identity (Theorem B1),
  exact single-item and pair block-permutation / radix-pass decay (Lemmas B2 and B8),
  ballot first-row counts (Lemma 4 / Lemma B3 denominator), elementary log-depth
  network concentration (Proposition 13), and the 15-layer M = 4096, B = 16
  conditioned total-variation deduction (Theorem B2).
\<close>

section \<open>1. Conditioned Total Variation, Chi-Square, Collision & Coupling Bounds\<close>

definition tv_unif :: "('g::finite \<Rightarrow> real) \<Rightarrow> real" where
  "tv_unif p = (1 / 2) * (\<Sum>g\<in>UNIV. \<bar>p g - 1 / real CARD('g)\<bar>)"

definition chi2_unif :: "('g::finite \<Rightarrow> real) \<Rightarrow> real" where
  "chi2_unif p = real CARD('g) * (\<Sum>g\<in>UNIV. (p g - 1 / real CARD('g))\<^sup>2)"

definition tv_pmf_unif :: "'g::finite pmf \<Rightarrow> real" where
  "tv_pmf_unif P = tv_unif (pmf P)"

definition chi2_pmf_unif :: "'g::finite pmf \<Rightarrow> real" where
  "chi2_pmf_unif P = chi2_unif (pmf P)"

lemma tv_unif_nonneg: "0 \<le> tv_unif p"
  unfolding tv_unif_def by (simp add: sum_nonneg)

lemma chi2_unif_nonneg: "0 \<le> chi2_unif p"
  unfolding chi2_unif_def by (simp add: sum_nonneg)

lemma sum_sq_cauchy_schwarz:
  fixes u v :: "'a \<Rightarrow> real"
  assumes fin: "finite A"
  shows "(\<Sum>x\<in>A. u x * v x)\<^sup>2 \<le> (\<Sum>x\<in>A. (u x)\<^sup>2) * (\<Sum>x\<in>A. (v x)\<^sup>2)"
proof -
  have s1: "(\<Sum>x\<in>A. \<Sum>y\<in>A. (u x)\<^sup>2 * (v y)\<^sup>2) = (\<Sum>x\<in>A. (u x)\<^sup>2) * (\<Sum>y\<in>A. (v y)\<^sup>2)"
    by (simp add: sum_product)
  have s2: "(\<Sum>x\<in>A. \<Sum>y\<in>A. (u y)\<^sup>2 * (v x)\<^sup>2) = (\<Sum>x\<in>A. (u x)\<^sup>2) * (\<Sum>y\<in>A. (v y)\<^sup>2)"
    by (subst sum.swap) (simp add: sum_product)
  have s3: "(\<Sum>x\<in>A. \<Sum>y\<in>A. 2 * ((u x * v x) * (u y * v y))) = 2 * (\<Sum>x\<in>A. u x * v x)\<^sup>2"
    by (simp add: power2_eq_square sum_product flip: sum_distrib_left)
  have "0 \<le> (\<Sum>x\<in>A. \<Sum>y\<in>A. (u x * v y - u y * v x)\<^sup>2)"
    by (intro sum_nonneg) simp
  also have "\<dots> = (\<Sum>x\<in>A. \<Sum>y\<in>A. (u x)\<^sup>2 * (v y)\<^sup>2 + (u y)\<^sup>2 * (v x)\<^sup>2 - 2 * ((u x * v x) * (u y * v y)))"
    by (intro sum.cong refl) (simp add: power2_eq_square algebra_simps)
  also have "\<dots> = 2 * ((\<Sum>x\<in>A. (u x)\<^sup>2) * (\<Sum>y\<in>A. (v y)\<^sup>2)) - 2 * (\<Sum>x\<in>A. u x * v x)\<^sup>2"
    by (simp add: sum.distrib sum_subtractf s1 s2 s3)
  finally show ?thesis by linarith
qed

lemma chi2_unif_alt:
  fixes p :: "'g::finite \<Rightarrow> real"
  assumes sum1: "(\<Sum>g\<in>UNIV. p g) = 1"
  shows "chi2_unif p = real CARD('g) * (\<Sum>g\<in>UNIV. (p g)\<^sup>2) - 1"
proof -
  let ?N = "real CARD('g)"
  have N0: "?N > 0" by simp
  have "(\<Sum>g\<in>UNIV. (p g - 1 / ?N)\<^sup>2) = (\<Sum>g\<in>UNIV. (p g)\<^sup>2 - (2 / ?N) * p g + 1 / ?N\<^sup>2)"
    by (intro sum.cong refl) (simp add: power2_eq_square field_simps)
  also have "\<dots> = (\<Sum>g\<in>UNIV. (p g)\<^sup>2) - (2 / ?N) * (\<Sum>g\<in>UNIV. p g) + ?N / ?N\<^sup>2"
    by (simp add: sum.distrib sum_subtractf sum_distrib_left)
  also have "\<dots> = (\<Sum>g\<in>UNIV. (p g)\<^sup>2) - 1 / ?N"
    using sum1 N0 by (simp add: power2_eq_square field_simps)
  finally show ?thesis
    using N0 unfolding chi2_unif_def by (simp add: field_simps)
qed

theorem tv_le_half_sqrt_chi2:
  fixes p :: "'g::finite \<Rightarrow> real"
  shows "tv_unif p \<le> (1 / 2) * sqrt (chi2_unif p)"
proof -
  let ?N = "real CARD('g)"
  have N0: "?N > 0" by simp
  have cs: "(\<Sum>g\<in>(UNIV::'g set). 1 * \<bar>p g - 1 / ?N\<bar>)\<^sup>2 \<le>
            (\<Sum>g\<in>(UNIV::'g set). (1::real)\<^sup>2) * (\<Sum>g\<in>UNIV. \<bar>p g - 1 / ?N\<bar>\<^sup>2)"
    by (rule sum_sq_cauchy_schwarz) simp
  then have "(2 * tv_unif p)\<^sup>2 \<le> chi2_unif p"
    unfolding tv_unif_def chi2_unif_def by (simp add: power_divide power_mult_distrib)
  from real_le_rsqrt[OF this] show ?thesis by linarith
qed

lemma pmf_sum_UNIV_one:
  fixes P :: "'a::finite pmf"
  shows "(\<Sum>x\<in>UNIV. pmf P x) = 1"
  using measure_measure_pmf_finite[of "UNIV :: 'a set" P] by simp

lemma expectation_finite_pmf:
  fixes T :: "'t::finite pmf" and f :: "'t \<Rightarrow> real"
  shows "measure_pmf.expectation T f = (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * f \<tau>)"
  by (simp add: integral_measure_pmf[of UNIV] ac_simps)

theorem expected_conditioned_tv_le_chi2:
  fixes T :: "'t::finite pmf" and P :: "'t \<Rightarrow> 'g::finite pmf"
  shows "measure_pmf.expectation T (\<lambda>\<tau>. tv_pmf_unif (P \<tau>)) \<le>
         (1 / 2) * sqrt (measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>)))"
proof -
  let ?E_tv = "measure_pmf.expectation T (\<lambda>\<tau>. tv_pmf_unif (P \<tau>))"
  let ?E_chi = "measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>))"
  have e_nonneg: "0 \<le> ?E_tv"
    unfolding expectation_finite_pmf tv_pmf_unif_def
    by (intro sum_nonneg mult_nonneg_nonneg pmf_nonneg tv_unif_nonneg)
  have rw: "pmf T \<tau> * tv_pmf_unif (P \<tau>) = sqrt (pmf T \<tau>) * (sqrt (pmf T \<tau>) * tv_pmf_unif (P \<tau>))" for \<tau>
    using pmf_nonneg[of T \<tau>] by (simp flip: mult.assoc)
  have "?E_tv\<^sup>2 = (\<Sum>\<tau>\<in>UNIV. sqrt (pmf T \<tau>) * (sqrt (pmf T \<tau>) * tv_pmf_unif (P \<tau>)))\<^sup>2"
    unfolding expectation_finite_pmf by (simp only: rw)
  also have "\<dots> \<le> (\<Sum>\<tau>\<in>UNIV. (sqrt (pmf T \<tau>))\<^sup>2) * (\<Sum>\<tau>\<in>UNIV. (sqrt (pmf T \<tau>) * tv_pmf_unif (P \<tau>))\<^sup>2)"
    by (rule sum_sq_cauchy_schwarz) simp
  also have "\<dots> = (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * (tv_pmf_unif (P \<tau>))\<^sup>2)"
    using pmf_nonneg[of T] pmf_sum_UNIV_one[of T] by (simp add: power_mult_distrib)
  also have "\<dots> \<le> (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * ((1 / 4) * chi2_pmf_unif (P \<tau>)))"
  proof (intro sum_mono mult_left_mono pmf_nonneg)
    fix \<tau>
    have le_tau: "tv_pmf_unif (P \<tau>) \<le> (1 / 2) * sqrt (chi2_pmf_unif (P \<tau>))"
      unfolding tv_pmf_unif_def chi2_pmf_unif_def by (rule tv_le_half_sqrt_chi2)
    have nn_tau: "0 \<le> tv_pmf_unif (P \<tau>)"
      unfolding tv_pmf_unif_def by (rule tv_unif_nonneg)
    from power_mono[OF le_tau nn_tau, of 2] chi2_unif_nonneg[of "pmf (P \<tau>)"]
    show "(tv_pmf_unif (P \<tau>))\<^sup>2 \<le> (1 / 4) * chi2_pmf_unif (P \<tau>)"
      by (simp add: chi2_pmf_unif_def power_mult_distrib power_divide)
  qed
  also have "\<dots> = (1 / 4) * ?E_chi"
    unfolding expectation_finite_pmf by (simp add: sum_distrib_left mult_ac)
  finally have "(2 * ?E_tv)\<^sup>2 \<le> ?E_chi" by (simp add: power_mult_distrib)
  from real_le_rsqrt[OF this] show ?thesis by linarith
qed

lemma prob_finite_pmf:
  fixes P :: "'a::finite pmf"
  shows "measure_pmf.prob P A = (\<Sum>x\<in>A. pmf P x)"
  by (simp add: measure_measure_pmf_finite)

theorem collision_chi2_identity:
  fixes T :: "'t::finite pmf" and P :: "'t \<Rightarrow> 'g::finite pmf"
  shows "1 + measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>)) =
         real CARD('g) * measure_pmf.prob (T \<bind> (\<lambda>\<tau>. pair_pmf (P \<tau>) (P \<tau>))) {(\<pi>, \<pi>'). \<pi> = \<pi>'}"
proof -
  let ?C = "T \<bind> (\<lambda>\<tau>. pair_pmf (P \<tau>) (P \<tau>))"
  let ?D = "{(\<pi>::'g, \<pi>'::'g). \<pi> = \<pi>'}"
  have bij_diag: "bij_betw (\<lambda>g::'g. (g, g)) UNIV ?D"
    by (auto simp: bij_betw_def inj_on_def)
  have pmf_diag: "pmf ?C (g, g) = (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * (pmf (P \<tau>) g)\<^sup>2)" for g
    by (simp add: pmf_bind pmf_pair expectation_finite_pmf power2_eq_square)
  have "measure_pmf.prob ?C ?D = (\<Sum>p\<in>?D. pmf ?C p)"
    by (rule prob_finite_pmf)
  also have "\<dots> = (\<Sum>g\<in>UNIV. pmf ?C (g, g))"
    using sum.reindex_bij_betw[OF bij_diag, of "pmf ?C"] by simp
  also have "\<dots> = (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * (\<Sum>g\<in>UNIV. (pmf (P \<tau>) g)\<^sup>2))"
    by (simp add: pmf_diag sum_distrib_left) (rule sum.swap)
  finally have prob_eq: "measure_pmf.prob ?C ?D = (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * (\<Sum>g\<in>UNIV. (pmf (P \<tau>) g)\<^sup>2))" .
  have chi_rw: "chi2_pmf_unif (P \<tau>) = real CARD('g) * (\<Sum>g\<in>UNIV. (pmf (P \<tau>) g)\<^sup>2) - 1" for \<tau>
    unfolding chi2_pmf_unif_def by (rule chi2_unif_alt[OF pmf_sum_UNIV_one])
  have "1 + measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>)) =
        1 + (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * (real CARD('g) * (\<Sum>g\<in>UNIV. (pmf (P \<tau>) g)\<^sup>2) - 1))"
    unfolding expectation_finite_pmf by (simp only: chi_rw)
  also have "\<dots> = real CARD('g) * (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * (\<Sum>g\<in>UNIV. (pmf (P \<tau>) g)\<^sup>2))"
    using pmf_sum_UNIV_one[of T]
    by (simp add: right_diff_distrib sum_subtractf sum_distrib_left mult_ac)
  also have "\<dots> = real CARD('g) * measure_pmf.prob ?C ?D"
    by (simp only: prob_eq)
  finally show ?thesis .
qed

lemma card_bij_betw_eq_fact:
  assumes "finite A" "finite B" "card A = card B"
  shows "card {f \<in> A \<rightarrow>\<^sub>E B. bij_betw f A B} = fact (card A)"
  using assms
proof (induction A arbitrary: B rule: finite_induct)
  case empty
  then have "B = {}" by simp
  then have eq_f: "{f \<in> {} \<rightarrow>\<^sub>E B. bij_betw f {} B} = {\<lambda>_. undefined}"
    by (auto simp: PiE_def extensional_def bij_betw_def)
  show ?case by (simp only: eq_f card.insert card.empty) simp
next
  case (insert a A)
  let ?F = "\<lambda>b. (\<lambda>g. g(a := b)) ` {g \<in> A \<rightarrow>\<^sub>E (B - {b}). bij_betw g A (B - {b})}"
  have decomp: "{f \<in> insert a A \<rightarrow>\<^sub>E B. bij_betw f (insert a A) B} = (\<Union>b\<in>B. ?F b)"
  proof (intro equalityI subsetI)
    fix f assume f: "f \<in> {f \<in> insert a A \<rightarrow>\<^sub>E B. bij_betw f (insert a A) B}"
    define b where "b = f a"
    define g where "g = restrict f A"
    have bB: "b \<in> B" using f unfolding b_def by auto
    have g_in: "g \<in> A \<rightarrow>\<^sub>E (B - {b})"
      using f insert.hyps(2) unfolding g_def b_def
      by (auto simp: PiE_def bij_betw_def inj_on_def)
    have g_bij: "bij_betw g A (B - {b})"
      using f insert.hyps(2) unfolding g_def b_def
      by (auto simp: bij_betw_def inj_on_def restrict_def image_iff)
    have f_eq: "f = g(a := b)"
      using f unfolding g_def b_def by (auto simp: fun_eq_iff restrict_def PiE_def extensional_def)
    show "f \<in> (\<Union>b\<in>B. ?F b)" using bB g_in g_bij f_eq by blast
  next
    fix f assume "f \<in> (\<Union>b\<in>B. ?F b)"
    then obtain b g where bB: "b \<in> B" and g: "g \<in> A \<rightarrow>\<^sub>E (B - {b})" "bij_betw g A (B - {b})"
      and f_eq: "f = g(a := b)" by blast
    have "f \<in> insert a A \<rightarrow>\<^sub>E B" using bB g(1) unfolding f_eq by (auto simp: PiE_def extensional_def)
    moreover have "bij_betw f (insert a A) B"
      using bB g insert.hyps(2) unfolding f_eq by (auto simp: bij_betw_def inj_on_def image_iff)
    ultimately show "f \<in> {f \<in> insert a A \<rightarrow>\<^sub>E B. bij_betw f (insert a A) B}" by simp
  qed
  have fin_part: "finite {g \<in> A \<rightarrow>\<^sub>E (B - {b}). bij_betw g A (B - {b})}" for b
    by (rule finite_subset[of _ "A \<rightarrow>\<^sub>E (B - {b})"]) (use insert.hyps(1) insert.prems(1) in \<open>auto intro: finite_PiE\<close>)
  have card_Fb: "card (?F b) = fact (card A)" if bB: "b \<in> B" for b
  proof -
    have inj_upd: "inj_on (\<lambda>g. g(a := b)) {g \<in> A \<rightarrow>\<^sub>E (B - {b}). bij_betw g A (B - {b})}"
    proof (rule inj_onI)
      fix g1 g2 assume g1: "g1 \<in> {g \<in> A \<rightarrow>\<^sub>E (B - {b}). bij_betw g A (B - {b})}"
        and g2: "g2 \<in> {g \<in> A \<rightarrow>\<^sub>E (B - {b}). bij_betw g A (B - {b})}"
        and eq: "g1(a := b) = g2(a := b)"
      show "g1 = g2"
      proof (rule ext)
        fix x show "g1 x = g2 x"
          using fun_cong[OF eq, of x] g1 g2 insert.hyps(2)
          by (cases "x = a") (auto simp: PiE_def extensional_def)
      qed
    qed
    have cB': "card A = card (B - {b})"
      using insert.prems insert.hyps bB by simp
    show ?thesis
      using card_image[OF inj_upd] insert.IH[of "B - {b}", OF _ cB'] insert.prems(1) by simp
  qed
  have disj_F: "?F b1 \<inter> ?F b2 = {}" if "b1 \<in> B" "b2 \<in> B" "b1 \<noteq> b2" for b1 b2
    using that by (auto dest: fun_cong[where x = a])
  have "card {f \<in> insert a A \<rightarrow>\<^sub>E B. bij_betw f (insert a A) B} = (\<Sum>b\<in>B. card (?F b))"
    unfolding decomp using insert.prems(1) fin_part disj_F by (subst card_UN_disjoint) auto
  also have "\<dots> = card B * fact (card A)" using card_Fb by simp
  also have "\<dots> = fact (card (insert a A))"
    using insert.hyps insert.prems(2)[symmetric] by simp
  finally show ?case .
qed

lemma perm_group_card:
  "card {\<pi> :: 'x::finite \<Rightarrow> 'x. bij \<pi>} = fact CARD('x)"
proof -
  have "{\<pi> :: 'x \<Rightarrow> 'x. bij \<pi>} = {f \<in> (UNIV::'x set) \<rightarrow>\<^sub>E UNIV. bij_betw f UNIV UNIV}"
    by auto
  then show ?thesis using card_bij_betw_eq_fact[of "UNIV::'x set" "UNIV::'x set"] by simp
qed

theorem tv_pmf_coupling_bound:
  fixes P Q :: "'g::finite pmf" and C :: "('g \<times> 'g) pmf"
  assumes fst_C: "map_pmf fst C = P" and snd_C: "map_pmf snd C = Q"
  shows "(1 / 2) * (\<Sum>g\<in>UNIV. \<bar>pmf P g - pmf Q g\<bar>) \<le> measure_pmf.prob C {(x, y). x \<noteq> y}"
proof -
  let ?S = "{g::'g. pmf Q g \<le> pmf P g}"
  have p_row: "pmf P g = (\<Sum>y\<in>UNIV. pmf C (g, y))" for g
  proof -
    have "pmf P g = pmf (map_pmf fst C) g" using fst_C by simp
    also have "\<dots> = measure_pmf.prob C (fst -` {g})" by (simp add: pmf_map)
    also have "\<dots> = (\<Sum>p\<in>fst -` {g}. pmf C p)" by (rule prob_finite_pmf)
    also have "\<dots> = (\<Sum>y\<in>UNIV. pmf C (g, y))"
    proof -
      have b: "bij_betw (\<lambda>y::'g. (g, y)) UNIV (fst -` {g})"
        by (auto simp: bij_betw_def inj_on_def)
      show ?thesis using sum.reindex_bij_betw[OF b, of "pmf C"] by simp
    qed
    finally show ?thesis .
  qed
  have q_col: "pmf Q g = (\<Sum>x\<in>UNIV. pmf C (x, g))" for g
  proof -
    have "pmf Q g = pmf (map_pmf snd C) g" using snd_C by simp
    also have "\<dots> = measure_pmf.prob C (snd -` {g})" by (simp add: pmf_map)
    also have "\<dots> = (\<Sum>p\<in>snd -` {g}. pmf C p)" by (rule prob_finite_pmf)
    also have "\<dots> = (\<Sum>x\<in>UNIV. pmf C (x, g))"
    proof -
      have b: "bij_betw (\<lambda>x::'g. (x, g)) UNIV (snd -` {g})"
        by (auto simp: bij_betw_def inj_on_def)
      show ?thesis using sum.reindex_bij_betw[OF b, of "pmf C"] by simp
    qed
    finally show ?thesis .
  qed
  have finU: "finite (UNIV :: 'g set)" by simp
  have zero_diff: "(\<Sum>g\<in>UNIV. (pmf P g - pmf Q g)) = 0"
    by (simp add: sum_subtractf pmf_sum_UNIV_one)
  have "(\<Sum>g\<in>?S. (pmf P g - pmf Q g)) + (\<Sum>g\<in>UNIV - ?S. (pmf P g - pmf Q g)) = 0"
    using sum.Int_Diff[OF finU, of "\<lambda>g. pmf P g - pmf Q g" ?S] zero_diff by simp
  then have neg_part: "(\<Sum>g\<in>UNIV - ?S. (pmf Q g - pmf P g)) = (\<Sum>g\<in>?S. (pmf P g - pmf Q g))"
    by (simp add: sum_subtractf)
  have "(\<Sum>g\<in>UNIV. \<bar>pmf P g - pmf Q g\<bar>) = (\<Sum>g\<in>?S. \<bar>pmf P g - pmf Q g\<bar>) + (\<Sum>g\<in>UNIV - ?S. \<bar>pmf P g - pmf Q g\<bar>)"
    using sum.Int_Diff[OF finU, of "\<lambda>g. \<bar>pmf P g - pmf Q g\<bar>" ?S] by simp
  also have "(\<Sum>g\<in>?S. \<bar>pmf P g - pmf Q g\<bar>) = (\<Sum>g\<in>?S. (pmf P g - pmf Q g))"
    by (intro sum.cong refl) auto
  also have "(\<Sum>g\<in>UNIV - ?S. \<bar>pmf P g - pmf Q g\<bar>) = (\<Sum>g\<in>UNIV - ?S. (pmf Q g - pmf P g))"
    by (intro sum.cong refl) auto
  also have "(\<Sum>g\<in>?S. (pmf P g - pmf Q g)) + (\<Sum>g\<in>UNIV - ?S. (pmf Q g - pmf P g)) = 2 * (\<Sum>g\<in>?S. (pmf P g - pmf Q g))"
    using neg_part by linarith
  finally have l1_eq: "(1 / 2) * (\<Sum>g\<in>UNIV. \<bar>pmf P g - pmf Q g\<bar>) = (\<Sum>g\<in>?S. (pmf P g - pmf Q g))" by simp

  have row_le: "pmf P g - pmf Q g \<le> (\<Sum>y\<in>UNIV - {g}. pmf C (g, y))" for g
  proof -
    have g_le: "pmf C (g, g) \<le> (\<Sum>x\<in>UNIV. pmf C (x, g))"
      by (rule member_le_sum) (simp_all add: pmf_nonneg)
    have "(\<Sum>y\<in>UNIV. pmf C (g, y)) = pmf C (g, g) + (\<Sum>y\<in>UNIV - {g}. pmf C (g, y))"
      by (simp add: sum.remove[of UNIV g])
    then show ?thesis using p_row[of g] q_col[of g] g_le by linarith
  qed
  have "(\<Sum>g\<in>?S. (pmf P g - pmf Q g)) \<le> (\<Sum>g\<in>?S. (\<Sum>y\<in>UNIV - {g}. pmf C (g, y)))"
    by (rule sum_mono[OF row_le])
  also have "\<dots> \<le> (\<Sum>g\<in>UNIV. (\<Sum>y\<in>UNIV - {g}. pmf C (g, y)))"
    by (intro sum_mono2) (auto simp: sum_nonneg pmf_nonneg)
  also have "\<dots> = (\<Sum>p\<in>{(x::'g, y::'g). x \<noteq> y}. pmf C p)"
  proof -
    have eq_set: "{(x::'g, y::'g). x \<noteq> y} = Sigma UNIV (\<lambda>g. UNIV - {g})" by auto
    show ?thesis unfolding eq_set by (simp add: sum.Sigma)
  qed
  also have "\<dots> = measure_pmf.prob C {(x, y). x \<noteq> y}"
    by (simp add: prob_finite_pmf)
  finally show ?thesis using l1_eq by linarith
qed

theorem almost_every_schedule_mixes:
  fixes T :: "'t::finite pmf" and P :: "'t \<Rightarrow> 'g::finite pmf" and \<alpha> :: real
  assumes \<alpha>_pos: "0 < \<alpha>"
  shows "measure_pmf.prob T {\<tau>. \<alpha> \<le> tv_pmf_unif (P \<tau>)} \<le>
         sqrt (measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>))) / (2 * \<alpha>)"
proof -
  let ?B = "{\<tau>::'t. \<alpha> \<le> tv_pmf_unif (P \<tau>)}"
  have "\<alpha> * measure_pmf.prob T ?B = (\<Sum>\<tau>\<in>?B. pmf T \<tau> * \<alpha>)"
    by (simp add: prob_finite_pmf sum_distrib_left mult_ac)
  also have "\<dots> \<le> (\<Sum>\<tau>\<in>?B. pmf T \<tau> * tv_pmf_unif (P \<tau>))"
    by (intro sum_mono mult_left_mono pmf_nonneg) auto
  also have "\<dots> \<le> (\<Sum>\<tau>\<in>UNIV. pmf T \<tau> * tv_pmf_unif (P \<tau>))"
    by (intro sum_mono2) (auto simp: mult_nonneg_nonneg pmf_nonneg tv_pmf_unif_def tv_unif_nonneg)
  also have "\<dots> = measure_pmf.expectation T (\<lambda>\<tau>. tv_pmf_unif (P \<tau>))"
    by (simp add: expectation_finite_pmf)
  also have "\<dots> \<le> (1 / 2) * sqrt (measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>)))"
    by (rule expected_conditioned_tv_le_chi2)
  finally show ?thesis using \<alpha>_pos by (simp add: field_simps)
qed

section \<open>2. Elementary Logarithmic-Depth Network Concentration (Proposition 13)\<close>

lemma bernoulli_two_le:
  assumes "1 \<le> (m :: nat)"
  shows "2 \<le> (1 + 1 / real m) ^ m"
proof -
  have m_ge: "-1 \<le> 1 / real m"
  proof -
    have "0 \<le> 1 / real m" using assms by simp
    then show ?thesis by linarith
  qed
  have "1 + real m * (1 / real m) \<le> (1 + 1 / real m) ^ m"
    by (rule Bernoulli_inequality[OF m_ge])
  then show ?thesis using assms by simp
qed

lemma fact_le_half_pow:
  assumes "6 \<le> (M :: nat)"
  shows "real (fact M) \<le> (real M / 2) ^ M"
  using assms
proof (induction M rule: nat_induct_at_least)
  case base
  show ?case by (simp add: fact_numeral)
next
  case (Suc M)
  have M1: "1 \<le> M" using Suc.hyps by simp
  have "real (fact (Suc M)) = real (Suc M) * real (fact M)"
    unfolding fact_Suc of_nat_mult of_nat_id ..
  also have "\<dots> \<le> real (Suc M) * (real M / 2) ^ M"
    using Suc.IH by (intro mult_left_mono) simp_all
  also have "\<dots> \<le> (real (Suc M) / 2) ^ Suc M"
  proof -
    have "2 * (real M) ^ M \<le> (real (Suc M)) ^ M"
    proof -
      have "2 \<le> (1 + 1 / real M) ^ M" by (rule bernoulli_two_le[OF M1])
      moreover have "1 + 1 / real M = real (Suc M) / real M" using M1 by (simp add: field_simps)
      ultimately have "2 \<le> (real (Suc M) / real M) ^ M" by simp
      then show "2 * (real M) ^ M \<le> (real (Suc M)) ^ M"
        using M1 by (simp add: power_divide field_simps)
    qed
    then have "real (Suc M) * (2 * (real M) ^ M) \<le> real (Suc M) * (real (Suc M)) ^ M"
      by (intro mult_left_mono) simp_all
    then show ?thesis by (simp add: power_divide field_simps)
  qed
  finally show ?case .
qed

lemma thirteen_fourteenths_150:
  "(13 / 14 :: real) ^ 150 \<le> (1 / 2) ^ 16"
proof -
  have "(13::nat) ^ 150 * 2 ^ 16 < 14 ^ 150" by simp
  then have "real ((13::nat) ^ 150 * 2 ^ 16) \<le> real ((14::nat) ^ 150)"
    by linarith
  then show ?thesis by (simp add: power_divide field_simps)
qed

theorem proposition_13_three_regime_sum:
  fixes M R s :: nat
  assumes M8: "8 \<le> M"
    and R_ge: "real R \<ge> 150 * (log 2 (real M) + real s)"
  shows "(real M - 1)\<^sup>2 * (2 powr (- real R)) +
         (\<Sum>j = 2..(M div 4). (real M ^ 2 * (2 powr (- real R / 7))) ^ j) +
         real (fact M) * (2 powr (- real M * real R / 150)) \<le> (1 / 2) ^ (2 * s)"
proof -
  have M_pos: "real M > 0" and lM_ge3: "3 \<le> log 2 (real M)"
  proof -
    show "real M > 0" using M8 by simp
    have "log 2 (2 ^ 3) \<le> log 2 (real M)" using M8 by simp
    then show "3 \<le> log 2 (real M)" using log_nat_power[of 2 2 3] by simp
  qed
  have powr_lM: "2 powr (log 2 (real M)) = real M"
    using M_pos by simp
  have powr_2lM: "2 powr (2 * log 2 (real M)) = (real M)\<^sup>2"
  proof -
    have "2 powr (2 * log 2 (real M)) = 2 powr (log 2 (real M) + log 2 (real M))" by simp
    also have "\<dots> = (2 powr log 2 (real M)) * (2 powr log 2 (real M))" by (rule powr_add)
    also have "\<dots> = (real M)\<^sup>2" using powr_lM by (simp add: power2_eq_square)
    finally show ?thesis .
  qed
  have powr_2_eq: "2 powr (2::real) = 4" by simp
  have s_nn: "0 \<le> real s" by simp
  have R_exp: "150 * log 2 (real M) + 150 * real s \<le> real R"
    using R_ge by (simp add: ring_distribs)

  \<comment> \<open>Part 1: j = 1\<close>
  have p1: "(real M - 1)\<^sup>2 * (2 powr (- real R)) \<le> (1 / 4) * (1 / 2) ^ (2 * s)"
  proof -
    have "real R \<ge> 2 * log 2 (real M) + 2 + 2 * real s"
      using R_exp lM_ge3 s_nn by linarith
    then have "2 powr (- real R) \<le> 2 powr (- (2 * log 2 (real M) + 2 + 2 * real s))"
      by simp
    also have "\<dots> = 1 / (2 powr (2 * log 2 (real M)) * 2 powr (2::real) * 2 powr (2 * real s))"
      by (simp only: powr_minus_divide powr_add)
    also have "\<dots> = (1 / (real M)\<^sup>2) * (1 / 4) * (1 / (2 powr (2 * real s)))"
      using powr_2lM powr_2_eq by simp
    also have "1 / (2 powr (2 * real s)) = (1 / 2) ^ (2 * s)"
    proof -
      have "2 powr (2 * real s) = (2::real) ^ (2 * s)"
        by (subst powr_realpow[symmetric]) simp_all
      then show ?thesis by (simp add: power_divide)
    qed
    finally have "2 powr (- real R) \<le> (1 / (real M)\<^sup>2) * (1 / 4) * ((1 / 2) ^ (2 * s))" .
    moreover have "0 \<le> (real M - 1)\<^sup>2" "(real M - 1)\<^sup>2 \<le> (real M)\<^sup>2"
      using M8 by (auto intro: power_mono)
    ultimately have "(real M - 1)\<^sup>2 * (2 powr (- real R)) \<le> (real M)\<^sup>2 * ((1 / (real M)\<^sup>2) * (1 / 4) * ((1 / 2) ^ (2 * s)))"
      by (intro mult_mono) auto
    then show ?thesis using M_pos by simp
  qed

  \<comment> \<open>Part 2: 2 \<le> j \<le> M div 4\<close>
  let ?q = "real M ^ 2 * (2 powr (- real R / 7))"
  have q_nonneg: "0 \<le> ?q" by simp
  have q_le: "?q \<le> (1 / 4) * ((1 / 2) ^ s)"
  proof -
    have "real R / 7 \<ge> 2 * log 2 (real M) + 2 + real s"
      using R_exp lM_ge3 s_nn by linarith
    then have "2 powr (- real R / 7) \<le> 2 powr (- (2 * log 2 (real M) + 2 + real s))"
      by simp
    also have "\<dots> = 1 / (2 powr (2 * log 2 (real M)) * 2 powr (2::real) * 2 powr (real s))"
      by (simp only: powr_minus_divide powr_add)
    also have "\<dots> = (1 / (real M)\<^sup>2) * (1 / 4) * ((1 / 2) ^ s)"
      using powr_2lM powr_2_eq by (simp add: powr_realpow power_divide)
    finally show ?thesis using M_pos by (simp add: field_simps)
  qed
  have q_half: "?q \<le> 1 / 2"
  proof -
    have "(1 / 2 :: real) ^ s \<le> 1" by (simp add: power_le_one)
    then show ?thesis using q_le by linarith
  qed
  have p2: "(\<Sum>j = 2..(M div 4). ?q ^ j) \<le> (1 / 4) * (1 / 2) ^ (2 * s)"
  proof (cases "2 \<le> M div 4")
    case False then show ?thesis by simp
  next
    case True
    let ?K = "M div 4 - 1"
    have "(1 - ?q) * (\<Sum>j = 2..(M div 4). ?q ^ j) = ?q\<^sup>2 * (1 - ?q ^ ?K)"
    proof -
      have gp_eq: "(1 - x) * (\<Sum>i<k. x ^ i) = 1 - x ^ k" for x :: real and k :: nat
      proof (induction k)
        case 0 show ?case by simp
      next
        case (Suc k)
        have "(1 - x) * (\<Sum>i<Suc k. x ^ i) = (1 - x) * (\<Sum>i<k. x ^ i) + (1 - x) * x ^ k"
          by (simp add: ring_distribs)
        also have "\<dots> = (1 - x ^ k) + (x ^ k - x * x ^ k)"
          using Suc.IH by (simp add: left_diff_distrib)
        also have "\<dots> = 1 - x ^ Suc k" by simp
        finally show ?case .
      qed
      have bij2: "bij_betw (\<lambda>i::nat. i + 2) {..<?K} {2..(M div 4)}"
        using True by (intro bij_betwI[where g = "\<lambda>j. j - 2"]) auto
      have "(\<Sum>j = 2..(M div 4). ?q ^ j) = (\<Sum>i<?K. ?q ^ (i + 2))"
        using sum.reindex_bij_betw[OF bij2, of "\<lambda>j. ?q ^ j"] by simp
      also have "\<dots> = ?q\<^sup>2 * (\<Sum>i<?K. ?q ^ i)"
        by (simp add: power2_eq_square sum_distrib_left mult_ac)
      finally have "(1 - ?q) * (\<Sum>j = 2..(M div 4). ?q ^ j) = ?q\<^sup>2 * ((1 - ?q) * (\<Sum>i<?K. ?q ^ i))"
        by (simp add: mult_ac)
      then show ?thesis by (simp only: gp_eq)
    qed
    also have "\<dots> \<le> ?q\<^sup>2"
    proof -
      have "0 \<le> ?q\<^sup>2 * ?q ^ ?K" using q_nonneg by simp
      then show ?thesis by (simp add: right_diff_distrib)
    qed
    finally have one_minus_q_le: "(1 - ?q) * (\<Sum>j = 2..(M div 4). ?q ^ j) \<le> ?q\<^sup>2" .
    have sum_nn: "0 \<le> (\<Sum>j = 2..(M div 4). ?q ^ j)"
      using q_nonneg by (intro sum_nonneg) simp
    have half_le: "1 / 2 \<le> 1 - ?q" using q_half by linarith
    have "(1 / 2) * (\<Sum>j = 2..(M div 4). ?q ^ j) \<le> (1 - ?q) * (\<Sum>j = 2..(M div 4). ?q ^ j)"
      by (rule mult_right_mono[OF half_le sum_nn])
    with one_minus_q_le have "(1 / 2) * (\<Sum>j = 2..(M div 4). ?q ^ j) \<le> ?q\<^sup>2" by linarith
    then have "(\<Sum>j = 2..(M div 4). ?q ^ j) \<le> 2 * ?q\<^sup>2" by linarith
    also have "2 * ?q\<^sup>2 \<le> 2 * ((1 / 4) * ((1 / 2) ^ s))\<^sup>2"
      using q_nonneg q_le by (intro mult_left_mono power_mono) simp_all
    also have "\<dots> = (1 / 8) * (1 / 2) ^ (2 * s)"
      by (simp add: power_divide power_mult_distrib power_even_eq)
    also have "\<dots> \<le> (1 / 4) * (1 / 2) ^ (2 * s)" by (simp add: power_divide field_simps)
    finally show ?thesis .
  qed

  \<comment> \<open>Part 3: j > M div 4 (bulk)\<close>
  have p3: "real (fact M) * (2 powr (- real M * real R / 150)) \<le> (1 / 4) * (1 / 2) ^ (2 * s)"
  proof -
    have fM: "real (fact M) \<le> (real M) ^ M * ((1 / 2) ^ M)"
      using fact_le_half_pow[of M] M8 by (simp add: power_divide field_simps)
    have "150 * (real M * log 2 (real M) + real M * real s) = real M * (150 * (log 2 (real M) + real s))"
      by (simp add: ring_distribs)
    also have "\<dots> \<le> real M * real R"
      using R_ge by (intro mult_left_mono) simp_all
    finally have "real M * real R / 150 \<ge> real M * log 2 (real M) + real M * real s"
      by simp
    then have "2 powr (- real M * real R / 150) \<le> 2 powr (- (real M * log 2 (real M) + real M * real s))"
      by simp
    also have "\<dots> = (1 / (real M) ^ M) * ((1 / 2) ^ (M * s))"
    proof -
      have 1: "2 powr (real M * log 2 (real M)) = (real M) ^ M"
      proof -
        have "2 powr (real M * log 2 (real M)) = (2 powr (log 2 (real M))) powr (real M)"
          by (simp add: powr_powr mult_ac)
        also have "\<dots> = (real M) ^ M" using M_pos powr_lM by (simp add: powr_realpow)
        finally show ?thesis .
      qed
      have 2: "2 powr (real M * real s) = (2::real) ^ (M * s)"
      proof -
        have "real M * real s = real (M * s)" by simp
        also have "2 powr real (M * s) = (2::real) ^ (M * s)"
          using powr_realpow[of 2 "M * s"] by simp
        finally show ?thesis .
      qed
      have "2 powr (- (real M * log 2 (real M) + real M * real s)) =
            1 / (2 powr (real M * log 2 (real M)) * 2 powr (real M * real s))"
        by (simp only: powr_minus_divide powr_add)
      also have "\<dots> = (1 / (real M) ^ M) * ((1 / 2) ^ (M * s))"
        using 1 2 by (simp add: power_divide)
      finally show ?thesis .
    qed
    finally have "real (fact M) * (2 powr (- real M * real R / 150)) \<le>
                  ((real M) ^ M * (1 / 2) ^ M) * ((1 / (real M) ^ M) * (1 / 2) ^ (M * s))"
      using fM by (intro mult_mono) auto
    also have "\<dots> = (1 / 2) ^ M * (1 / 2) ^ (M * s)" using M_pos by (simp add: field_simps)
    also have "\<dots> \<le> (1 / 2 :: real) ^ 8 * (1 / 2) ^ (2 * s)"
    proof -
      have a: "(1 / 2 :: real) ^ M \<le> (1 / 2) ^ 8"
        using M8 by (intro power_decreasing) simp_all
      have "2 * s \<le> M * s" using M8 by simp
      then have b: "(1 / 2 :: real) ^ (M * s) \<le> (1 / 2) ^ (2 * s)"
        by (intro power_decreasing) simp_all
      show ?thesis using a b by (intro mult_mono) simp_all
    qed
    also have "\<dots> \<le> (1 / 4) * (1 / 2) ^ (2 * s)" by (simp add: power_divide field_simps)
    finally show ?thesis .
  qed

  have nn_s: "0 \<le> (1 / 2 :: real) ^ (2 * s)" by simp
  show ?thesis using p1 p2 p3 nn_s by linarith
qed

section \<open>3. Schur-Averaged Conditioned Chi-Square Product Identity (Theorem B1)\<close>

definition mat_mul :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "mat_mul d A B i j = (\<Sum>k<d. A i k * B k j)"

definition mat_tr :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "mat_tr A i j = A j i"

definition mat_id :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "mat_id i j = (if i = j then 1 else 0)"

definition frob_sq :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "frob_sq d A = (\<Sum>i<d. \<Sum>j<d. (A i j)\<^sup>2)"

definition mat_trace :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "mat_trace d A = (\<Sum>i<d. A i i)"

lemma mat_mul_assoc:
  "mat_mul d (mat_mul d A B) C i j = mat_mul d A (mat_mul d B C) i j"
  unfolding mat_mul_def
  by (simp add: sum_distrib_left sum_distrib_right mult.assoc) (rule sum.swap)

lemma frob_sq_conv_trace:
  "frob_sq d A = mat_trace d (mat_mul d A (mat_tr A))"
  unfolding frob_sq_def mat_trace_def mat_mul_def mat_tr_def power2_eq_square ..

lemma mat_trace_mul_comm:
  "mat_trace d (mat_mul d A B) = mat_trace d (mat_mul d B A)"
  unfolding mat_trace_def mat_mul_def
  by (subst sum.swap) (simp add: mult.commute)

locale finite_group_irreps =
  fixes one_g :: "'g::finite"
    and mul_g :: "'g \<Rightarrow> 'g \<Rightarrow> 'g"
    and inv_g :: "'g \<Rightarrow> 'g"
    and Irreps :: "'r set"
    and ir0 :: 'r
    and dim_r :: "'r \<Rightarrow> nat"
    and \<rho> :: "'r \<Rightarrow> 'g \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real"
  assumes fin_irreps: "finite Irreps"
    and triv_in: "ir0 \<in> Irreps"
    and mul_assoc: "\<And>x y z. mul_g (mul_g x y) z = mul_g x (mul_g y z)"
    and mul_one_l: "\<And>x. mul_g one_g x = x"
    and mul_one_r: "\<And>x. mul_g x one_g = x"
    and mul_inv_l: "\<And>x. mul_g (inv_g x) x = one_g"
    and mul_inv_r: "\<And>x. mul_g x (inv_g x) = one_g"
    and dim_pos: "\<And>ir. ir \<in> Irreps \<Longrightarrow> 0 < dim_r ir"
    and triv_dim: "dim_r ir0 = 1"
    and triv_rho: "\<And>g. \<rho> ir0 g 0 0 = 1"
    and rho_mul: "\<And>ir g h i j. \<lbrakk>ir \<in> Irreps; i < dim_r ir; j < dim_r ir\<rbrakk> \<Longrightarrow>
          \<rho> ir (mul_g g h) i j = mat_mul (dim_r ir) (\<rho> ir g) (\<rho> ir h) i j"
    and rho_inv: "\<And>ir g i j. \<lbrakk>ir \<in> Irreps; i < dim_r ir; j < dim_r ir\<rbrakk> \<Longrightarrow>
          \<rho> ir (inv_g g) i j = \<rho> ir g j i"
    and schur_entry_orth: "\<And>ir i j a b. \<lbrakk>ir \<in> Irreps; i < dim_r ir; j < dim_r ir; a < dim_r ir; b < dim_r ir\<rbrakk> \<Longrightarrow>
          (\<Sum>\<tau>\<in>UNIV. \<rho> ir \<tau> i a * \<rho> ir \<tau> j b) =
          (if i = j \<and> a = b then real CARD('g) / real (dim_r ir) else 0)"
    and plancherel: "\<And>p. real CARD('g) * (\<Sum>g\<in>UNIV. (p g)\<^sup>2) =
          (\<Sum>ir\<in>Irreps. real (dim_r ir) * frob_sq (dim_r ir) (\<lambda>i j. \<Sum>g\<in>UNIV. p g * \<rho> ir g i j))"
begin

definition fourier_hat :: "'r \<Rightarrow> ('g \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "fourier_hat ir p i j = (\<Sum>g\<in>UNIV. p g * \<rho> ir g i j)"

definition conv_dist :: "('g \<Rightarrow> real) \<Rightarrow> ('g \<Rightarrow> real) \<Rightarrow> 'g \<Rightarrow> real" where
  "conv_dist p q g = (\<Sum>x\<in>UNIV. p x * q (mul_g (inv_g x) g))"

definition round_dist :: "('g \<Rightarrow> real) \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> real" where
  "round_dist \<nu> \<tau> g = \<nu> (mul_g (inv_g \<tau>) (mul_g g \<tau>))"

fun sched_dist :: "('g \<Rightarrow> real) list \<Rightarrow> 'g list \<Rightarrow> 'g \<Rightarrow> real" where
  "sched_dist [] _ = (\<lambda>g. if g = one_g then 1 else 0)"
| "sched_dist (\<nu> # \<nu>s) [] = (\<lambda>g. if g = one_g then 1 else 0)"
| "sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s) = conv_dist (round_dist \<nu> \<tau>) (sched_dist \<nu>s \<tau>s)"

lemma inv_inv_g: "inv_g (inv_g x) = x"
  by (metis mul_assoc mul_inv_l mul_inv_r mul_one_r)

lemma bij_mul_left: "bij (mul_g a)"
  by (rule o_bij[of "mul_g (inv_g a)"]) (auto simp: mul_assoc[symmetric] mul_inv_l mul_inv_r mul_one_l)

lemma conj_cancel_l: "mul_g (inv_g \<tau>) (mul_g (mul_g \<tau> (mul_g u (inv_g \<tau>))) \<tau>) = u"
proof -
  have "mul_g (mul_g \<tau> (mul_g u (inv_g \<tau>))) \<tau> = mul_g \<tau> (mul_g u (mul_g (inv_g \<tau>) \<tau>))"
    by (simp only: mul_assoc)
  also have "\<dots> = mul_g \<tau> u" by (simp only: mul_inv_l mul_one_r)
  finally show ?thesis by (metis mul_assoc mul_inv_l mul_one_l)
qed

lemma conj_cancel_r: "mul_g \<tau> (mul_g (mul_g (inv_g \<tau>) (mul_g g \<tau>)) (inv_g \<tau>)) = g"
proof -
  have "mul_g (mul_g (inv_g \<tau>) (mul_g g \<tau>)) (inv_g \<tau>) = mul_g (inv_g \<tau>) (mul_g g (mul_g \<tau> (inv_g \<tau>)))"
    by (simp only: mul_assoc)
  also have "\<dots> = mul_g (inv_g \<tau>) g" by (simp only: mul_inv_r mul_one_r)
  finally show ?thesis by (metis mul_assoc mul_inv_r mul_one_l)
qed

lemma bij_conj: "bij (\<lambda>u. mul_g \<tau> (mul_g u (inv_g \<tau>)))"
  by (rule o_bij[of "\<lambda>g. mul_g (inv_g \<tau>) (mul_g g \<tau>)"])
     (auto simp: conj_cancel_l conj_cancel_r)

lemma round_dist_sum:
  "(\<Sum>g\<in>UNIV. round_dist \<nu> \<tau> g) = (\<Sum>u\<in>UNIV. \<nu> u)"
proof -
  have b: "bij_betw (\<lambda>g. mul_g (inv_g \<tau>) (mul_g g \<tau>)) UNIV UNIV"
    by (rule o_bij[of "\<lambda>u. mul_g \<tau> (mul_g u (inv_g \<tau>))"])
       (auto simp: conj_cancel_l conj_cancel_r)
  show ?thesis unfolding round_dist_def using sum.reindex_bij_betw[OF b, of \<nu>] by simp
qed

lemma conv_dist_sum:
  "(\<Sum>g\<in>UNIV. conv_dist p q g) = (\<Sum>x\<in>UNIV. p x) * (\<Sum>y\<in>UNIV. q y)"
proof -
  have row: "(\<Sum>g\<in>UNIV. q (mul_g (inv_g x) g)) = (\<Sum>y\<in>UNIV. q y)" for x
    using sum.reindex_bij_betw[OF bij_mul_left[of "inv_g x"], of q] by simp
  have "(\<Sum>g\<in>UNIV. conv_dist p q g) = (\<Sum>x\<in>UNIV. p x * (\<Sum>g\<in>UNIV. q (mul_g (inv_g x) g)))"
    unfolding conv_dist_def by (subst sum.swap) (simp add: sum_distrib_left)
  also have "\<dots> = (\<Sum>x\<in>UNIV. p x) * (\<Sum>y\<in>UNIV. q y)"
    by (simp add: row sum_distrib_right)
  finally show ?thesis .
qed

lemma sched_dist_sum_one:
  assumes "length \<tau>s = length \<nu>s" "\<forall>\<nu>\<in>set \<nu>s. (\<Sum>u\<in>UNIV. \<nu> u) = 1"
  shows "(\<Sum>g\<in>UNIV. sched_dist \<nu>s \<tau>s g) = 1"
  using assms
proof (induction \<nu>s arbitrary: \<tau>s)
  case Nil then show ?case by simp
next
  case (Cons \<nu> \<nu>s)
  from Cons.prems(1) obtain \<tau> \<tau>s' where ts: "\<tau>s = \<tau> # \<tau>s'" "length \<tau>s' = length \<nu>s"
    by (cases \<tau>s) auto
  show ?case using Cons.IH[OF ts(2)] Cons.prems(2)
    by (simp add: ts(1) conv_dist_sum round_dist_sum)
qed

lemma sum_swap3:
  "(\<Sum>x\<in>X. \<Sum>a\<in>A. \<Sum>b\<in>B. f x a b) = (\<Sum>a\<in>A. \<Sum>b\<in>B. \<Sum>x\<in>X. f x a b)"
proof -
  have "(\<Sum>x\<in>X. \<Sum>a\<in>A. \<Sum>b\<in>B. f x a b) = (\<Sum>a\<in>A. \<Sum>x\<in>X. \<Sum>b\<in>B. f x a b)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>a\<in>A. \<Sum>b\<in>B. \<Sum>x\<in>X. f x a b)"
    by (intro sum.cong refl sum.swap)
  finally show ?thesis .
qed

lemma rho_one:
  assumes ir: "ir \<in> Irreps" and i: "i < dim_r ir" and j: "j < dim_r ir"
  shows "\<rho> ir one_g i j = mat_id i j"
proof -
  have "(\<Sum>\<tau>\<in>UNIV. \<rho> ir \<tau> i j * \<rho> ir \<tau> j j) = (\<Sum>\<tau>\<in>UNIV. \<rho> ir (mul_g one_g \<tau>) i j * \<rho> ir \<tau> j j)"
    by (simp add: mul_one_l)
  also have "\<dots> = (\<Sum>k<dim_r ir. \<rho> ir one_g i k * (\<Sum>\<tau>\<in>UNIV. \<rho> ir \<tau> k j * \<rho> ir \<tau> j j))"
    using rho_mul[OF ir i j, of one_g] unfolding mat_mul_def
    by (simp add: sum_distrib_right sum_distrib_left mult.assoc) (subst sum.swap, simp)
  finally have "(if i = j then real CARD('g) / real (dim_r ir) else 0) =
                (\<Sum>k<dim_r ir. \<rho> ir one_g i k * (if k = j then real CARD('g) / real (dim_r ir) else 0))"
    using schur_entry_orth[OF ir, of _ j _ j] i j by simp
  also have "\<dots> = (\<Sum>k<dim_r ir. if k = j then \<rho> ir one_g i k * (real CARD('g) / real (dim_r ir)) else 0)"
    by (intro sum.cong refl) simp
  also have "\<dots> = \<rho> ir one_g i j * (real CARD('g) / real (dim_r ir))"
    using j by simp
  finally show ?thesis
    by (cases "i = j") (use dim_pos[OF ir] in \<open>simp_all add: mat_id_def field_simps\<close>)
qed

lemma conv_hat_eq:
  assumes ir: "ir \<in> Irreps" and i: "i < dim_r ir" and j: "j < dim_r ir"
  shows "fourier_hat ir (conv_dist p q) i j = mat_mul (dim_r ir) (fourier_hat ir p) (fourier_hat ir q) i j"
proof -
  have step_x: "(\<Sum>g\<in>UNIV. q (mul_g (inv_g x) g) * \<rho> ir g i j) =
                (\<Sum>k<dim_r ir. \<rho> ir x i k * fourier_hat ir q k j)" for x
  proof -
    have "(\<Sum>g\<in>UNIV. q (mul_g (inv_g x) g) * \<rho> ir g i j) =
          (\<Sum>y\<in>UNIV. q y * \<rho> ir (mul_g x y) i j)"
      using sum.reindex_bij_betw[OF bij_mul_left[of x], of "\<lambda>g. q (mul_g (inv_g x) g) * \<rho> ir g i j"]
      by (simp add: mul_assoc[symmetric] mul_inv_l mul_one_l)
    also have "\<dots> = (\<Sum>k<dim_r ir. \<rho> ir x i k * fourier_hat ir q k j)"
      using rho_mul[OF ir i j] unfolding mat_mul_def fourier_hat_def
      by (simp add: sum_distrib_left mult_ac) (rule sum.swap)
    finally show ?thesis .
  qed
  have "fourier_hat ir (conv_dist p q) i j = (\<Sum>g\<in>UNIV. \<Sum>x\<in>UNIV. p x * (q (mul_g (inv_g x) g) * \<rho> ir g i j))"
    unfolding fourier_hat_def conv_dist_def by (simp add: sum_distrib_right mult.assoc)
  also have "\<dots> = (\<Sum>x\<in>UNIV. p x * (\<Sum>g\<in>UNIV. q (mul_g (inv_g x) g) * \<rho> ir g i j))"
    by (subst sum.swap) (simp add: sum_distrib_left)
  also have "\<dots> = (\<Sum>x\<in>UNIV. \<Sum>k<dim_r ir. (p x * \<rho> ir x i k) * fourier_hat ir q k j)"
    by (simp add: step_x sum_distrib_left mult.assoc)
  also have "\<dots> = (\<Sum>k<dim_r ir. (\<Sum>x\<in>UNIV. p x * \<rho> ir x i k) * fourier_hat ir q k j)"
    by (subst sum.swap) (simp add: sum_distrib_right)
  also have "\<dots> = mat_mul (dim_r ir) (fourier_hat ir p) (fourier_hat ir q) i j"
    unfolding mat_mul_def fourier_hat_def ..
  finally show ?thesis .
qed

lemma round_hat_eq:
  assumes ir: "ir \<in> Irreps" and i: "i < dim_r ir" and j: "j < dim_r ir"
  shows "fourier_hat ir (round_dist \<nu> \<tau>) i j =
         mat_mul (dim_r ir) (\<rho> ir \<tau>) (mat_mul (dim_r ir) (fourier_hat ir \<nu>) (mat_tr (\<rho> ir \<tau>))) i j"
proof -
  let ?d = "dim_r ir"
  have "fourier_hat ir (round_dist \<nu> \<tau>) i j = (\<Sum>u\<in>UNIV. \<nu> u * \<rho> ir (mul_g \<tau> (mul_g u (inv_g \<tau>))) i j)"
    unfolding fourier_hat_def round_dist_def
    using sum.reindex_bij_betw[OF bij_conj[of \<tau>], of "\<lambda>g. \<nu> (mul_g (inv_g \<tau>) (mul_g g \<tau>)) * \<rho> ir g i j"]
    by (simp add: conj_cancel_l)
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<nu> u * (\<Sum>a<?d. \<rho> ir \<tau> i a * (\<Sum>b<?d. \<rho> ir u a b * \<rho> ir \<tau> j b)))"
  proof (intro sum.cong refl)
    fix u
    have "\<rho> ir (mul_g \<tau> (mul_g u (inv_g \<tau>))) i j =
          (\<Sum>a<?d. \<rho> ir \<tau> i a * \<rho> ir (mul_g u (inv_g \<tau>)) a j)"
      using rho_mul[OF ir i j] unfolding mat_mul_def by simp
    also have "\<dots> = (\<Sum>a<?d. \<rho> ir \<tau> i a * (\<Sum>b<?d. \<rho> ir u a b * \<rho> ir \<tau> j b))"
      using rho_mul[OF ir _ j, of _ u "inv_g \<tau>"] rho_inv[OF ir _ j, of _ \<tau>]
      unfolding mat_mul_def by simp
    finally show "\<nu> u * \<rho> ir (mul_g \<tau> (mul_g u (inv_g \<tau>))) i j =
                  \<nu> u * (\<Sum>a<?d. \<rho> ir \<tau> i a * (\<Sum>b<?d. \<rho> ir u a b * \<rho> ir \<tau> j b))" by simp
  qed
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>a<?d. \<Sum>b<?d. \<rho> ir \<tau> i a * (\<nu> u * \<rho> ir u a b) * \<rho> ir \<tau> j b)"
    by (simp add: sum_distrib_left mult_ac)
  also have "\<dots> = (\<Sum>a<?d. \<Sum>b<?d. \<Sum>u\<in>UNIV. \<rho> ir \<tau> i a * (\<nu> u * \<rho> ir u a b) * \<rho> ir \<tau> j b)"
    by (rule sum_swap3)
  also have "\<dots> = mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d (fourier_hat ir \<nu>) (mat_tr (\<rho> ir \<tau>))) i j"
    unfolding mat_mul_def fourier_hat_def mat_tr_def
    by (simp add: sum_distrib_left sum_distrib_right mult_ac)
  finally show ?thesis .
qed

lemma schur_conjugation_avg:
  assumes ir: "ir \<in> Irreps" and i: "i < dim_r ir" and j: "j < dim_r ir"
  shows "(\<Sum>\<tau>\<in>UNIV. mat_mul (dim_r ir) (\<rho> ir \<tau>) (mat_mul (dim_r ir) M (mat_tr (\<rho> ir \<tau>))) i j) / real CARD('g) =
         (mat_trace (dim_r ir) M / real (dim_r ir)) * mat_id i j"
proof -
  let ?d = "dim_r ir"
  have "(\<Sum>\<tau>\<in>UNIV. mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d M (mat_tr (\<rho> ir \<tau>))) i j) =
        (\<Sum>\<tau>\<in>UNIV. \<Sum>a<?d. \<Sum>b<?d. M a b * (\<rho> ir \<tau> i a * \<rho> ir \<tau> j b))"
    unfolding mat_mul_def mat_tr_def by (simp add: sum_distrib_left sum_distrib_right mult_ac)
  also have "\<dots> = (\<Sum>a<?d. \<Sum>b<?d. \<Sum>\<tau>\<in>UNIV. M a b * (\<rho> ir \<tau> i a * \<rho> ir \<tau> j b))"
    by (rule sum_swap3)
  also have "\<dots> = (\<Sum>a<?d. \<Sum>b<?d. M a b * (\<Sum>\<tau>\<in>UNIV. \<rho> ir \<tau> i a * \<rho> ir \<tau> j b))"
    by (simp add: sum_distrib_left)
  also have "\<dots> = (\<Sum>a<?d. \<Sum>b<?d. M a b * (if i = j \<and> a = b then real CARD('g) / real ?d else 0))"
    using schur_entry_orth[OF ir i j] by simp
  also have "\<dots> = (\<Sum>a<?d. \<Sum>b<?d. if i = j \<and> a = b then M a b * (real CARD('g) / real ?d) else 0)"
    by (intro sum.cong refl) simp
  also have "\<dots> = (if i = j then (real CARD('g) / real ?d) * mat_trace ?d M else 0)"
    unfolding mat_trace_def by (simp add: sum_distrib_left mult_ac)
  finally show ?thesis unfolding mat_id_def by simp
qed

lemma expected_irrep_frob_product:
  assumes ir: "ir \<in> Irreps"
  shows "(\<Sum>\<tau>s \<in> {ts. length ts = length \<nu>s}. frob_sq (dim_r ir) (fourier_hat ir (sched_dist \<nu>s \<tau>s))) /
         (real CARD('g)) ^ length \<nu>s =
         real (dim_r ir) * (\<Prod>\<nu>\<leftarrow>\<nu>s. frob_sq (dim_r ir) (fourier_hat ir \<nu>) / real (dim_r ir))"
proof (induction \<nu>s)
  case Nil
  let ?d = "dim_r ir"
  have "{ts :: 'g list. length ts = 0} = {[]}" by auto
  moreover have hat_nil: "fourier_hat ir (sched_dist [] []) i j = mat_id i j" if "i < ?d" "j < ?d" for i j
  proof -
    have "fourier_hat ir (sched_dist [] []) i j = (\<Sum>g\<in>UNIV. if g = one_g then \<rho> ir g i j else 0)"
      unfolding fourier_hat_def by (intro sum.cong refl) simp
    also have "\<dots> = mat_id i j" using rho_one[OF ir that] by simp
    finally show ?thesis .
  qed
  moreover have "frob_sq ?d (fourier_hat ir (sched_dist [] [])) = real ?d"
  proof -
    have "frob_sq ?d (fourier_hat ir (sched_dist [] [])) =
          (\<Sum>i<?d. \<Sum>j<?d. (if i = j then (1::real) else 0))"
      using hat_nil unfolding frob_sq_def mat_id_def
      by (intro sum.cong refl) auto
    also have "\<dots> = (\<Sum>i<?d. (1::real))"
      by (intro sum.cong refl) simp
    also have "\<dots> = real ?d" by simp
    finally show ?thesis .
  qed
  ultimately show ?case by simp
next
  case (Cons \<nu> \<nu>s)
  let ?d = "dim_r ir"
  let ?N = "real CARD('g)"
  let ?S = "{ts :: 'g list. length ts = length \<nu>s}"
  have finS: "finite ?S" using finite_lists_length_eq[of "UNIV::'g set" "length \<nu>s"] by simp
  have bij_cons: "bij_betw (\<lambda>(\<tau>, \<tau>s). \<tau> # \<tau>s) (UNIV \<times> ?S) {ts :: 'g list. length ts = Suc (length \<nu>s)}"
    by (auto simp: bij_betw_def inj_on_def length_Suc_conv)
  have step_tau:
    "(\<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)))) / ?N =
     (frob_sq ?d (fourier_hat ir \<nu>) / real ?d) * frob_sq ?d (fourier_hat ir (sched_dist \<nu>s \<tau>s))"
    for \<tau>s
  proof -
    let ?Q = "fourier_hat ir (sched_dist \<nu>s \<tau>s)"
    let ?V = "fourier_hat ir \<nu>"
    let ?M = "mat_mul ?d (mat_tr ?V) ?V"
    have hat_c: "fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)) i j =
                 mat_mul ?d (mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?V (mat_tr (\<rho> ir \<tau>)))) ?Q i j"
      if "i < ?d" "j < ?d" for \<tau> i j
    proof -
      have "fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)) i j =
            mat_mul ?d (fourier_hat ir (round_dist \<nu> \<tau>)) ?Q i j"
        using conv_hat_eq[OF ir that, of "round_dist \<nu> \<tau>" "sched_dist \<nu>s \<tau>s"] by simp
      also have "\<dots> = mat_mul ?d (mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?V (mat_tr (\<rho> ir \<tau>)))) ?Q i j"
        using round_hat_eq[OF ir that(1), of _ \<nu> \<tau>] unfolding mat_mul_def
        by (intro sum.cong refl) auto
      finally show ?thesis .
    qed
    have frob_tau: "frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s))) =
          (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. ?Q a j * ?Q b j *
             mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b)" for \<tau>
    proof -
      define W where "W = mat_mul ?d ?V (mat_tr (\<rho> ir \<tau>))"
      define R where "R = mat_mul ?d (\<rho> ir \<tau>) W"
      have rtr_r: "(\<Sum>i<?d. R i a * R i b) =
                   mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b"
        if "a < ?d" "b < ?d" for a b
      proof -
        have r_orth: "(\<Sum>i<?d. \<rho> ir \<tau> i x * \<rho> ir \<tau> i y) = mat_id x y" if "x < ?d" "y < ?d" for x y
        proof -
          have "(\<Sum>i<?d. \<rho> ir \<tau> i x * \<rho> ir \<tau> i y) = (\<Sum>i<?d. \<rho> ir (inv_g \<tau>) x i * \<rho> ir \<tau> i y)"
            using rho_inv[OF ir that(1), of _ \<tau>] by (intro sum.cong refl) auto
          also have "\<dots> = \<rho> ir (mul_g (inv_g \<tau>) \<tau>) x y"
            using rho_mul[OF ir that, of "inv_g \<tau>" \<tau>] unfolding mat_mul_def by simp
          also have "\<dots> = mat_id x y"
            using rho_one[OF ir that] by (simp add: mul_inv_l)
          finally show ?thesis .
        qed
        have "(\<Sum>i<?d. R i a * R i b) =
              (\<Sum>i<?d. \<Sum>x<?d. \<Sum>y<?d. W x a * W y b * (\<rho> ir \<tau> i x * \<rho> ir \<tau> i y))"
          unfolding R_def mat_mul_def sum_product by (simp add: mult_ac)
        also have "\<dots> = (\<Sum>x<?d. \<Sum>y<?d. \<Sum>i<?d. W x a * W y b * (\<rho> ir \<tau> i x * \<rho> ir \<tau> i y))"
          by (rule sum_swap3)
        also have "\<dots> = (\<Sum>x<?d. \<Sum>y<?d. W x a * W y b * (\<Sum>i<?d. \<rho> ir \<tau> i x * \<rho> ir \<tau> i y))"
          by (simp add: sum_distrib_left)
        also have "\<dots> = (\<Sum>x<?d. W x a * W x b)"
        proof -
          have "(\<Sum>x<?d. \<Sum>y<?d. W x a * W y b * (\<Sum>i<?d. \<rho> ir \<tau> i x * \<rho> ir \<tau> i y)) =
                (\<Sum>x<?d. \<Sum>y<?d. if y = x then W x a * W x b else 0)"
            by (intro sum.cong refl) (auto simp: r_orth mat_id_def)
          also have "\<dots> = (\<Sum>x<?d. W x a * W x b)"
            by (intro sum.cong refl) simp
          finally show ?thesis .
        qed
        also have "\<dots> = (\<Sum>x<?d. \<Sum>u<?d. \<Sum>w<?d. \<rho> ir \<tau> a u * (?V x u * ?V x w) * \<rho> ir \<tau> b w)"
          unfolding W_def mat_mul_def mat_tr_def sum_product by (simp add: mult_ac)
        also have "\<dots> = (\<Sum>u<?d. \<Sum>w<?d. \<Sum>x<?d. \<rho> ir \<tau> a u * (?V x u * ?V x w) * \<rho> ir \<tau> b w)"
          by (rule sum_swap3)
        also have "\<dots> = mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b"
          unfolding mat_mul_def mat_tr_def by (simp add: sum_distrib_left sum_distrib_right mult_ac)
        finally show ?thesis .
      qed
      have hat_c_R: "fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)) i j = mat_mul ?d R ?Q i j"
        if "i < ?d" "j < ?d" for i j
        using hat_c[OF that, of \<tau>] unfolding R_def W_def .
      have "frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s))) =
            (\<Sum>i<?d. \<Sum>j<?d. (mat_mul ?d R ?Q i j)\<^sup>2)"
        unfolding frob_sq_def by (intro sum.cong refl) (auto simp: hat_c_R[simplified])
      also have "\<dots> = (\<Sum>j<?d. \<Sum>i<?d. \<Sum>a<?d. \<Sum>b<?d. ?Q a j * ?Q b j * (R i a * R i b))"
        unfolding mat_mul_def power2_eq_square sum_product
        by (subst sum.swap) (simp add: mult_ac)
      also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. \<Sum>i<?d. ?Q a j * ?Q b j * (R i a * R i b))"
        by (intro sum.cong refl sum_swap3)
      also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. ?Q a j * ?Q b j * (\<Sum>i<?d. R i a * R i b))"
        by (simp add: sum_distrib_left)
      also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. ?Q a j * ?Q b j *
                        mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b)"
        by (intro sum.cong refl) (auto simp: rtr_r)
      finally show ?thesis .
    qed
    have "(\<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)))) / ?N =
          (\<Sum>\<tau>\<in>UNIV. \<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. (?Q a j * ?Q b j) *
             (mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b / ?N))"
      by (simp add: frob_tau[simplified] sum_divide_distrib mult_ac)
    also have "\<dots> = (\<Sum>j<?d. \<Sum>\<tau>\<in>UNIV. \<Sum>a<?d. \<Sum>b<?d. (?Q a j * ?Q b j) *
             (mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b / ?N))"
      by (rule sum.swap)
    also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. \<Sum>\<tau>\<in>UNIV. (?Q a j * ?Q b j) *
             (mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b / ?N))"
      by (intro sum.cong refl sum_swap3)
    also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. (?Q a j * ?Q b j) *
             ((\<Sum>\<tau>\<in>UNIV. mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b) / ?N))"
      by (simp add: sum_distrib_left sum_divide_distrib)
    also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. (?Q a j)\<^sup>2 * (mat_trace ?d ?M / real ?d))"
    proof -
      have "(\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. (?Q a j * ?Q b j) *
               ((\<Sum>\<tau>\<in>UNIV. mat_mul ?d (\<rho> ir \<tau>) (mat_mul ?d ?M (mat_tr (\<rho> ir \<tau>))) a b) / ?N)) =
            (\<Sum>j<?d. \<Sum>a<?d. \<Sum>b<?d. if b = a then (?Q a j)\<^sup>2 * (mat_trace ?d ?M / real ?d) else 0)"
        by (intro sum.cong refl) (auto simp: schur_conjugation_avg[OF ir] mat_id_def power2_eq_square)
      also have "\<dots> = (\<Sum>j<?d. \<Sum>a<?d. (?Q a j)\<^sup>2 * (mat_trace ?d ?M / real ?d))"
        by (intro sum.cong refl) simp
      finally show ?thesis .
    qed
    also have "\<dots> = (mat_trace ?d ?M / real ?d) * frob_sq ?d ?Q"
      unfolding frob_sq_def by (subst sum.swap) (simp add: sum_distrib_left mult_ac)
    also have "mat_trace ?d ?M = frob_sq ?d ?V"
      by (simp only: mat_trace_mul_comm[of ?d "mat_tr ?V" ?V] frob_sq_conv_trace[symmetric])
    finally show ?thesis .
  qed
  have sum_cons_eq:
    "(\<Sum>ts \<in> {ts. length ts = Suc (length \<nu>s)}. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) ts))) =
     (\<Sum>\<tau>s \<in> ?S. \<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s))))"
  proof -
    have "(\<Sum>ts \<in> {ts. length ts = Suc (length \<nu>s)}. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) ts))) =
          (\<Sum>x \<in> UNIV \<times> ?S. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (case x of (\<tau>, \<tau>s) \<Rightarrow> \<tau> # \<tau>s))))"
      by (rule sum.reindex_bij_betw[symmetric, OF bij_cons])
    also have "\<dots> = (\<Sum>(\<tau>, \<tau>s) \<in> UNIV \<times> ?S. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s))))"
      by (intro sum.cong refl) (auto split: prod.splits)
    also have "\<dots> = (\<Sum>\<tau>\<in>UNIV. \<Sum>\<tau>s \<in> ?S. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s))))"
      using finS by (simp add: sum.cartesian_product)
    also have "\<dots> = (\<Sum>\<tau>s \<in> ?S. \<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s))))"
      by (rule sum.swap)
    finally show ?thesis .
  qed
  have "(\<Sum>ts \<in> {ts. length ts = Suc (length \<nu>s)}. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) ts))) /
        ?N ^ Suc (length \<nu>s) =
        ((\<Sum>\<tau>s \<in> ?S. \<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)))) / ?N) / ?N ^ length \<nu>s"
    by (simp only: sum_cons_eq power_Suc divide_divide_eq_left)
  also have "((\<Sum>\<tau>s \<in> ?S. \<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)))) / ?N) =
             (\<Sum>\<tau>s \<in> ?S. ((\<Sum>\<tau>\<in>UNIV. frob_sq ?d (fourier_hat ir (sched_dist (\<nu> # \<nu>s) (\<tau> # \<tau>s)))) / ?N))"
    by (rule sum_divide_distrib)
  also have "\<dots> = (\<Sum>\<tau>s \<in> ?S. (frob_sq ?d (fourier_hat ir \<nu>) / real ?d) * frob_sq ?d (fourier_hat ir (sched_dist \<nu>s \<tau>s)))"
    by (simp only: step_tau)
  also have "\<dots> / ?N ^ length \<nu>s =
             (frob_sq ?d (fourier_hat ir \<nu>) / real ?d) *
             ((\<Sum>\<tau>s \<in> ?S. frob_sq ?d (fourier_hat ir (sched_dist \<nu>s \<tau>s))) / ?N ^ length \<nu>s)"
    by (simp only: sum_distrib_left[symmetric] times_divide_eq_right)
  also have "\<dots> = real ?d * (\<Prod>v\<leftarrow>(\<nu> # \<nu>s). frob_sq ?d (fourier_hat ir v) / real ?d)"
    using Cons.IH by simp
  finally show ?case by simp
qed

theorem theorem_B1_schur_conditioned_chi2:
  assumes valid: "\<forall>\<nu>\<in>set \<nu>s. (\<Sum>u\<in>UNIV. \<nu> u) = 1"
  shows "(\<Sum>\<tau>s \<in> {ts. length ts = length \<nu>s}. chi2_unif (sched_dist \<nu>s \<tau>s)) / (real CARD('g)) ^ length \<nu>s =
         (\<Sum>ir \<in> Irreps - {ir0}. (real (dim_r ir))\<^sup>2 *
            (\<Prod>\<nu>\<leftarrow>\<nu>s. frob_sq (dim_r ir) (fourier_hat ir \<nu>) / real (dim_r ir)))"
proof -
  let ?S = "{ts :: 'g list. length ts = length \<nu>s}"
  let ?N = "real CARD('g)"
  have finS: "finite ?S" using finite_lists_length_eq[of "UNIV::'g set" "length \<nu>s"] by simp
  have triv_term: "real (dim_r ir0) * frob_sq (dim_r ir0) (fourier_hat ir0 (sched_dist \<nu>s \<tau>s)) = 1"
    if "\<tau>s \<in> ?S" for \<tau>s
    using sched_dist_sum_one[OF _ valid, of \<tau>s] that
    by (simp add: triv_dim frob_sq_def fourier_hat_def triv_rho)
  have chi_ts: "chi2_unif (sched_dist \<nu>s \<tau>s) =
                (\<Sum>ir\<in>Irreps - {ir0}. real (dim_r ir) * frob_sq (dim_r ir) (fourier_hat ir (sched_dist \<nu>s \<tau>s)))"
    if "\<tau>s \<in> ?S" for \<tau>s
  proof -
    have s1: "(\<Sum>g\<in>UNIV. sched_dist \<nu>s \<tau>s g) = 1"
      using sched_dist_sum_one[OF _ valid] that by simp
    have "chi2_unif (sched_dist \<nu>s \<tau>s) = ?N * (\<Sum>g\<in>UNIV. (sched_dist \<nu>s \<tau>s g)\<^sup>2) - 1"
      by (rule chi2_unif_alt[OF s1])
    also have "?N * (\<Sum>g\<in>UNIV. (sched_dist \<nu>s \<tau>s g)\<^sup>2) =
               (\<Sum>ir\<in>Irreps. real (dim_r ir) * frob_sq (dim_r ir) (fourier_hat ir (sched_dist \<nu>s \<tau>s)))"
      using plancherel[of "sched_dist \<nu>s \<tau>s"] unfolding fourier_hat_def .
    also have "\<dots> - 1 = (\<Sum>ir\<in>Irreps - {ir0}. real (dim_r ir) * frob_sq (dim_r ir) (fourier_hat ir (sched_dist \<nu>s \<tau>s)))"
      using sum.remove[OF fin_irreps triv_in, of "\<lambda>ir. real (dim_r ir) * frob_sq (dim_r ir) (fourier_hat ir (sched_dist \<nu>s \<tau>s))"]
            triv_term[OF that] by simp
    finally show ?thesis .
  qed
  have "(\<Sum>\<tau>s \<in> ?S. chi2_unif (sched_dist \<nu>s \<tau>s)) / ?N ^ length \<nu>s =
        (\<Sum>ir\<in>Irreps - {ir0}. real (dim_r ir) *
           ((\<Sum>\<tau>s \<in> ?S. frob_sq (dim_r ir) (fourier_hat ir (sched_dist \<nu>s \<tau>s))) / ?N ^ length \<nu>s))"
    by (simp add: chi_ts sum_divide_distrib sum_distrib_left)
       (subst sum.swap, simp)
  also have "\<dots> = (\<Sum>ir\<in>Irreps - {ir0}. (real (dim_r ir))\<^sup>2 *
                     (\<Prod>\<nu>\<leftarrow>\<nu>s. frob_sq (dim_r ir) (fourier_hat ir \<nu>) / real (dim_r ir)))"
    using expected_irrep_frob_product by (intro sum.cong refl) (auto simp: power2_eq_square)
  finally show ?thesis .
qed

theorem subgroup_projector_first_power:
  fixes ir :: 'r and H :: "'g set"
  assumes ir: "ir \<in> Irreps"
    and H_one: "one_g \<in> H"
    and H_mul: "\<And>x y. \<lbrakk>x \<in> H; y \<in> H\<rbrakk> \<Longrightarrow> mul_g x y \<in> H"
    and H_inv: "\<And>x. x \<in> H \<Longrightarrow> inv_g x \<in> H"
  defines "\<nu>_H \<equiv> (\<lambda>g. if g \<in> H then 1 / real (card H) else 0)"
  shows "frob_sq (dim_r ir) (fourier_hat ir \<nu>_H) = mat_trace (dim_r ir) (fourier_hat ir \<nu>_H)"
proof -
  let ?d = "dim_r ir"
  have finH: "finite H" by simp
  have cH: "card H > 0" using finH H_one by (auto simp: card_gt_0_iff)
  have bij_H_inv: "bij_betw inv_g H H"
    by (rule bij_betwI[where g = inv_g]) (auto simp: H_inv inv_inv_g)
  have hat_H: "fourier_hat ir \<nu>_H a b = (\<Sum>h\<in>H. \<rho> ir h a b) / real (card H)" for a b
  proof -
    have "fourier_hat ir \<nu>_H a b = (\<Sum>g\<in>UNIV. if g \<in> H then \<rho> ir g a b / real (card H) else 0)"
      unfolding fourier_hat_def \<nu>_H_def by (intro sum.cong refl) simp
    also have "\<dots> = (\<Sum>h\<in>H. \<rho> ir h a b) / real (card H)"
      by (simp add: sum.If_cases Int_absorb1 sum_divide_distrib)
    finally show ?thesis .
  qed
  have sym_H: "fourier_hat ir \<nu>_H j i = fourier_hat ir \<nu>_H i j" if "i < ?d" "j < ?d" for i j
  proof -
    have "fourier_hat ir \<nu>_H j i = (\<Sum>h\<in>H. \<rho> ir h j i) / real (card H)"
      by (rule hat_H)
    also have "(\<Sum>h\<in>H. \<rho> ir h j i) = (\<Sum>h\<in>H. \<rho> ir (inv_g h) j i)"
      using sum.reindex_bij_betw[OF bij_H_inv, of "\<lambda>h. \<rho> ir h j i"] by simp
    also have "\<dots> = (\<Sum>h\<in>H. \<rho> ir h i j)"
      using rho_inv[OF ir that(2) that(1)] by simp
    also have "\<dots> / real (card H) = fourier_hat ir \<nu>_H i j"
      by (simp add: hat_H)
    finally show ?thesis .
  qed
  have conv_H: "conv_dist \<nu>_H \<nu>_H = \<nu>_H"
  proof (rule ext)
    fix g
    show "conv_dist \<nu>_H \<nu>_H g = \<nu>_H g"
    proof (cases "g \<in> H")
      case True
      have inH: "mul_g (inv_g x) g \<in> H" if "x \<in> H" for x
        using that True H_mul H_inv by blast
      have "conv_dist \<nu>_H \<nu>_H g = (\<Sum>x\<in>UNIV. if x \<in> H then (1 / real (card H)) * (1 / real (card H)) else 0)"
        unfolding conv_dist_def \<nu>_H_def using inH by (intro sum.cong refl) auto
      also have "\<dots> = (\<Sum>x\<in>H. (1 / real (card H)) * (1 / real (card H)))"
        by (simp add: sum.If_cases Int_absorb1)
      also have "\<dots> = \<nu>_H g"
        using True cH unfolding \<nu>_H_def by (simp add: field_simps)
      finally show ?thesis .
    next
      case False
      have no_in: "\<not> (x \<in> H \<and> mul_g (inv_g x) g \<in> H)" for x
        using False H_mul by (metis mul_assoc mul_inv_r mul_one_l)
      have term0: "(if x \<in> H then 1 / real (card H) else 0) *
                   (if mul_g (inv_g x) g \<in> H then 1 / real (card H) else 0) = 0" for x
        using no_in[of x] by simp
      have "conv_dist \<nu>_H \<nu>_H g = 0"
        unfolding conv_dist_def \<nu>_H_def by (simp add: term0)
      also have "(0::real) = \<nu>_H g" using False unfolding \<nu>_H_def by simp
      finally show ?thesis .
    qed
  qed
  have idem_H: "mat_mul ?d (fourier_hat ir \<nu>_H) (mat_tr (fourier_hat ir \<nu>_H)) i i = fourier_hat ir \<nu>_H i i"
    if "i < ?d" for i
  proof -
    have "mat_mul ?d (fourier_hat ir \<nu>_H) (mat_tr (fourier_hat ir \<nu>_H)) i i =
          mat_mul ?d (fourier_hat ir \<nu>_H) (fourier_hat ir \<nu>_H) i i"
      using sym_H that unfolding mat_mul_def mat_tr_def by simp
    also have "\<dots> = fourier_hat ir (conv_dist \<nu>_H \<nu>_H) i i"
      using conv_hat_eq[OF ir that that, of \<nu>_H \<nu>_H] by simp
    also have "\<dots> = fourier_hat ir \<nu>_H i i" by (simp only: conv_H)
    finally show ?thesis .
  qed
  show ?thesis unfolding frob_sq_conv_trace mat_trace_def using idem_H by simp
qed

end

subsection \<open>Non-Vacuous Kernel Instance: Full Orthogonal Irrep Decomposition of \<open>S\<^sub>3\<close>\<close>

datatype s3 = S3_E | S3_R1 | S3_R2 | S3_T0 | S3_T1 | S3_T2
datatype s3_irrep = S3_Triv | S3_Sign | S3_Std

lemma UNIV_s3: "(UNIV :: s3 set) = {S3_E, S3_R1, S3_R2, S3_T0, S3_T1, S3_T2}"
  using s3.exhaust by auto

instance s3 :: finite
  by standard (simp add: UNIV_s3)

lemma card_s3 [simp]: "CARD(s3) = 6"
  by (simp add: UNIV_s3)

fun s3_perm :: "s3 \<Rightarrow> nat \<Rightarrow> nat" where
  "s3_perm S3_E  = (\<lambda>x. x)"
| "s3_perm S3_R1 = (\<lambda>x. if x = 0 then 1 else if x = 1 then 2 else 0)"
| "s3_perm S3_R2 = (\<lambda>x. if x = 0 then 2 else if x = 1 then 0 else 1)"
| "s3_perm S3_T0 = (\<lambda>x. if x = 0 then 0 else if x = 1 then 2 else 1)"
| "s3_perm S3_T1 = (\<lambda>x. if x = 0 then 2 else if x = 1 then 1 else 0)"
| "s3_perm S3_T2 = (\<lambda>x. if x = 0 then 1 else if x = 1 then 0 else 2)"

lemma s3_perm_eq:
  "(g = h) \<longleftrightarrow> (s3_perm g 0 = s3_perm h 0 \<and> s3_perm g 1 = s3_perm h 1 \<and> s3_perm g 2 = s3_perm h 2)"
  by (cases g; cases h) auto

fun s3_from_01 :: "nat \<Rightarrow> nat \<Rightarrow> s3" where
  "s3_from_01 y0 y1 =
     (if y0 = 0 then (if y1 = 1 then S3_E else S3_T0)
      else if y0 = 1 then (if y1 = 2 then S3_R1 else S3_T2)
      else (if y1 = 0 then S3_R2 else S3_T1))"

definition s3_mul :: "s3 \<Rightarrow> s3 \<Rightarrow> s3" where
  "s3_mul g h = s3_from_01 (s3_perm g (s3_perm h 0)) (s3_perm g (s3_perm h 1))"

fun s3_inv :: "s3 \<Rightarrow> s3" where
  "s3_inv S3_E  = S3_E"
| "s3_inv S3_R1 = S3_R2"
| "s3_inv S3_R2 = S3_R1"
| "s3_inv S3_T0 = S3_T0"
| "s3_inv S3_T1 = S3_T1"
| "s3_inv S3_T2 = S3_T2"

lemma s3_mul_eval [simp]:
  "s3_mul S3_E h = h" "s3_mul g S3_E = g"
  "s3_mul S3_R1 S3_R1 = S3_R2" "s3_mul S3_R1 S3_R2 = S3_E"
  "s3_mul S3_R1 S3_T0 = S3_T2" "s3_mul S3_R1 S3_T1 = S3_T0" "s3_mul S3_R1 S3_T2 = S3_T1"
  "s3_mul S3_R2 S3_R1 = S3_E"  "s3_mul S3_R2 S3_R2 = S3_R1"
  "s3_mul S3_R2 S3_T0 = S3_T1" "s3_mul S3_R2 S3_T1 = S3_T2" "s3_mul S3_R2 S3_T2 = S3_T0"
  "s3_mul S3_T0 S3_R1 = S3_T1" "s3_mul S3_T0 S3_R2 = S3_T2"
  "s3_mul S3_T0 S3_T0 = S3_E"  "s3_mul S3_T0 S3_T1 = S3_R1" "s3_mul S3_T0 S3_T2 = S3_R2"
  "s3_mul S3_T1 S3_R1 = S3_T2" "s3_mul S3_T1 S3_R2 = S3_T0"
  "s3_mul S3_T1 S3_T0 = S3_R2" "s3_mul S3_T1 S3_T1 = S3_E"  "s3_mul S3_T1 S3_T2 = S3_R1"
  "s3_mul S3_T2 S3_R1 = S3_T0" "s3_mul S3_T2 S3_R2 = S3_T1"
  "s3_mul S3_T2 S3_T0 = S3_R1" "s3_mul S3_T2 S3_T1 = S3_R2" "s3_mul S3_T2 S3_T2 = S3_E"
  by (cases h; cases g; simp add: s3_mul_def)+

fun s3_dim :: "s3_irrep \<Rightarrow> nat" where
  "s3_dim S3_Triv = 1" | "s3_dim S3_Sign = 1" | "s3_dim S3_Std = 2"

fun s3_sgn :: "s3 \<Rightarrow> real" where
  "s3_sgn S3_E = 1" | "s3_sgn S3_R1 = 1" | "s3_sgn S3_R2 = 1"
| "s3_sgn S3_T0 = -1" | "s3_sgn S3_T1 = -1" | "s3_sgn S3_T2 = -1"

fun s3_std :: "s3 \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "s3_std S3_E  i j = (if i = 0 \<and> j = 0 then 1 else if i = 1 \<and> j = 1 then 1 else 0)"
| "s3_std S3_R1 i j = (if i = 0 \<and> j = 0 then -1/2 else if i = 0 \<and> j = 1 then -sqrt 3 / 2
                       else if i = 1 \<and> j = 0 then sqrt 3 / 2 else if i = 1 \<and> j = 1 then -1/2 else 0)"
| "s3_std S3_R2 i j = (if i = 0 \<and> j = 0 then -1/2 else if i = 0 \<and> j = 1 then sqrt 3 / 2
                       else if i = 1 \<and> j = 0 then -sqrt 3 / 2 else if i = 1 \<and> j = 1 then -1/2 else 0)"
| "s3_std S3_T0 i j = (if i = 0 \<and> j = 0 then 1 else if i = 1 \<and> j = 1 then -1 else 0)"
| "s3_std S3_T1 i j = (if i = 0 \<and> j = 0 then -1/2 else if i = 0 \<and> j = 1 then -sqrt 3 / 2
                       else if i = 1 \<and> j = 0 then -sqrt 3 / 2 else if i = 1 \<and> j = 1 then 1/2 else 0)"
| "s3_std S3_T2 i j = (if i = 0 \<and> j = 0 then -1/2 else if i = 0 \<and> j = 1 then sqrt 3 / 2
                       else if i = 1 \<and> j = 0 then sqrt 3 / 2 else if i = 1 \<and> j = 1 then 1/2 else 0)"

fun s3_rho :: "s3_irrep \<Rightarrow> s3 \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "s3_rho S3_Triv g i j = (if i = 0 \<and> j = 0 then 1 else 0)"
| "s3_rho S3_Sign g i j = (if i = 0 \<and> j = 0 then s3_sgn g else 0)"
| "s3_rho S3_Std  g i j = s3_std g i j"

lemma less_2_cases: "(k::nat) < 2 \<longleftrightarrow> (k = 0 \<or> k = 1)" by auto
lemma sum_less_1 [simp]: "(\<Sum>k<(1::nat). f k) = f 0" by simp
lemma sum_less_2 [simp]: "(\<Sum>k<(2::nat). f k) = f 0 + f 1" by (simp add: numeral_2_eq_2)

interpretation s3_irreps: finite_group_irreps S3_E s3_mul s3_inv "{S3_Triv, S3_Sign, S3_Std}" S3_Triv s3_dim s3_rho
proof
  show "finite {S3_Triv, S3_Sign, S3_Std}" by simp
  show "S3_Triv \<in> {S3_Triv, S3_Sign, S3_Std}" by simp
  show "s3_mul (s3_mul x y) z = s3_mul x (s3_mul y z)" for x y z
    by (cases x; cases y; cases z) simp_all
  show "s3_mul S3_E x = x" for x by simp
  show "s3_mul x S3_E = x" for x by simp
  show "s3_mul (s3_inv x) x = S3_E" for x by (cases x) simp_all
  show "s3_mul x (s3_inv x) = S3_E" for x by (cases x) simp_all
  show "ir \<in> {S3_Triv, S3_Sign, S3_Std} \<Longrightarrow> 0 < s3_dim ir" for ir by (cases ir) auto
  show "s3_dim S3_Triv = 1" by simp
  show "s3_rho S3_Triv g 0 0 = 1" for g by simp
  show "\<lbrakk>ir \<in> {S3_Triv, S3_Sign, S3_Std}; i < s3_dim ir; j < s3_dim ir\<rbrakk> \<Longrightarrow>
        s3_rho ir (s3_mul g h) i j = mat_mul (s3_dim ir) (s3_rho ir g) (s3_rho ir h) i j" for ir g h i j
    by (cases ir; simp only: s3_dim.simps less_2_cases Nat.less_one;
        safe; cases g; cases h; simp add: mat_mul_def ring_distribs)
  show "\<lbrakk>ir \<in> {S3_Triv, S3_Sign, S3_Std}; i < s3_dim ir; j < s3_dim ir\<rbrakk> \<Longrightarrow>
        s3_rho ir (s3_inv g) i j = s3_rho ir g j i" for ir g i j
    by (cases ir; simp only: s3_dim.simps less_2_cases Nat.less_one; safe; cases g; simp)
  show "\<lbrakk>ir \<in> {S3_Triv, S3_Sign, S3_Std}; i < s3_dim ir; j < s3_dim ir; a < s3_dim ir; b < s3_dim ir\<rbrakk> \<Longrightarrow>
        (\<Sum>\<tau>\<in>UNIV. s3_rho ir \<tau> i a * s3_rho ir \<tau> j b) =
        (if i = j \<and> a = b then real CARD(s3) / real (s3_dim ir) else 0)" for ir i j a b
    by (cases ir; simp only: s3_dim.simps less_2_cases Nat.less_one; safe; simp add: UNIV_s3 ring_distribs)
  show "real CARD(s3) * (\<Sum>g\<in>UNIV. (p g)\<^sup>2) =
        (\<Sum>ir\<in>{S3_Triv, S3_Sign, S3_Std}. real (s3_dim ir) * frob_sq (s3_dim ir) (\<lambda>i j. \<Sum>g\<in>UNIV. p g * s3_rho ir g i j))"
    for p
  proof -
    let ?e = "p S3_E" and ?r1 = "p S3_R1" and ?r2 = "p S3_R2"
    and ?t0 = "p S3_T0" and ?t1 = "p S3_T1" and ?t2 = "p S3_T2"
    have sq01: "(\<Sum>g\<in>UNIV. p g * s3_std g 0 (Suc 0)) = (sqrt 3 / 2) * (- ?r1 + ?r2 - ?t1 + ?t2)"
      by (simp add: UNIV_s3 algebra_simps)
    have sq10: "(\<Sum>g\<in>UNIV. p g * s3_std g (Suc 0) 0) = (sqrt 3 / 2) * (?r1 - ?r2 - ?t1 + ?t2)"
      by (simp add: UNIV_s3 algebra_simps)
    have sq00: "(\<Sum>g\<in>UNIV. p g * s3_std g 0 0) = ?e - ?r1 / 2 - ?r2 / 2 + ?t0 - ?t1 / 2 - ?t2 / 2"
      by (simp add: UNIV_s3)
    have sq11: "(\<Sum>g\<in>UNIV. p g * s3_std g (Suc 0) (Suc 0)) = ?e - ?r1 / 2 - ?r2 / 2 - ?t0 + ?t1 / 2 + ?t2 / 2"
      by (simp add: UNIV_s3)
    have std_frob:
      "frob_sq 2 (\<lambda>i j. \<Sum>g\<in>UNIV. p g * s3_rho S3_Std g i j) =
       (?e - ?r1 / 2 - ?r2 / 2 + ?t0 - ?t1 / 2 - ?t2 / 2)\<^sup>2 +
       (3 / 4) * (- ?r1 + ?r2 - ?t1 + ?t2)\<^sup>2 +
       (3 / 4) * (?r1 - ?r2 - ?t1 + ?t2)\<^sup>2 +
       (?e - ?r1 / 2 - ?r2 / 2 - ?t0 + ?t1 / 2 + ?t2 / 2)\<^sup>2"
      unfolding frob_sq_def
      by (simp add: sq00 sq01 sq10 sq11 power_mult_distrib power_divide)
    have tr0: "sum p UNIV = ?e + ?r1 + ?r2 + ?t0 + ?t1 + ?t2"
      by (simp add: UNIV_s3 algebra_simps)
    have sg0: "(\<Sum>g\<in>UNIV. p g * s3_sgn g) = ?e + ?r1 + ?r2 - ?t0 - ?t1 - ?t2"
      by (simp add: UNIV_s3 algebra_simps)
    have "(\<Sum>ir\<in>{S3_Triv, S3_Sign, S3_Std}. real (s3_dim ir) * frob_sq (s3_dim ir) (\<lambda>i j. \<Sum>g\<in>UNIV. p g * s3_rho ir g i j)) =
          (?e + ?r1 + ?r2 + ?t0 + ?t1 + ?t2)\<^sup>2 +
          (?e + ?r1 + ?r2 - ?t0 - ?t1 - ?t2)\<^sup>2 +
          2 * frob_sq 2 (\<lambda>i j. \<Sum>g\<in>UNIV. p g * s3_rho S3_Std g i j)"
      by (simp add: frob_sq_def tr0 sg0)
    also have "\<dots> = 6 * (?e\<^sup>2 + ?r1\<^sup>2 + ?r2\<^sup>2 + ?t0\<^sup>2 + ?t1\<^sup>2 + ?t2\<^sup>2)"
    proof -
      define Z1 where "Z1 = 2 * ?e - ?r1 - ?r2 + 2 * ?t0 - ?t1 - ?t2"
      define Z2 where "Z2 = 2 * ?e - ?r1 - ?r2 - 2 * ?t0 + ?t1 + ?t2"
      define Y1 where "Y1 = - ?r1 + ?r2 - ?t1 + ?t2"
      define Y2 where "Y2 = ?r1 - ?r2 - ?t1 + ?t2"
      define A1 where "A1 = ?e + ?r1 + ?r2 + ?t0 + ?t1 + ?t2"
      define A2 where "A2 = ?e + ?r1 + ?r2 - ?t0 - ?t1 - ?t2"
      have e1: "?e - ?r1 / 2 - ?r2 / 2 + ?t0 - ?t1 / 2 - ?t2 / 2 = Z1 / 2"
        unfolding Z1_def by (simp add: field_simps)
      have e2: "?e - ?r1 / 2 - ?r2 / 2 - ?t0 + ?t1 / 2 + ?t2 / 2 = Z2 / 2"
        unfolding Z2_def by (simp add: field_simps)
      define LHS where "LHS = (?e + ?r1 + ?r2 + ?t0 + ?t1 + ?t2)\<^sup>2 +
                              (?e + ?r1 + ?r2 - ?t0 - ?t1 - ?t2)\<^sup>2 +
                              2 * frob_sq 2 (\<lambda>i j. \<Sum>g\<in>UNIV. p g * s3_rho S3_Std g i j)"
      define RHS where "RHS = 6 * (?e\<^sup>2 + ?r1\<^sup>2 + ?r2\<^sup>2 + ?t0\<^sup>2 + ?t1\<^sup>2 + ?t2\<^sup>2)"
      have "4 * (A1\<^sup>2 + A2\<^sup>2 + 2 * ((Z1 / 2)\<^sup>2 + (3 / 4) * Y1\<^sup>2 + (3 / 4) * Y2\<^sup>2 + (Z2 / 2)\<^sup>2)) =
            4 * A1\<^sup>2 + 4 * A2\<^sup>2 + 2 * Z1\<^sup>2 + 6 * Y1\<^sup>2 + 6 * Y2\<^sup>2 + 2 * Z2\<^sup>2"
        by (simp add: power2_eq_square field_simps)
      also have "\<dots> = 4 * RHS"
        unfolding RHS_def A1_def A2_def Z1_def Z2_def Y1_def Y2_def by algebra
      finally have "4 * LHS = 4 * RHS"
        unfolding LHS_def std_frob e1 e2 A1_def A2_def Y1_def Y2_def .
      then have "LHS = RHS" by linarith
      then show ?thesis unfolding LHS_def RHS_def .
    qed
    also have "\<dots> = real CARD(s3) * (\<Sum>g\<in>UNIV. (p g)\<^sup>2)"
      by (simp add: UNIV_s3 power2_eq_square)
    finally show ?thesis ..
  qed
qed

section \<open>4. Exact Single-Item, Pair, and Radix-Pass Decay (Lemmas B2 and B8)\<close>

definition ordered_pairs :: "nat \<Rightarrow> (nat \<times> nat) set" where
  "ordered_pairs M = {(x, y). x < M \<and> y < M \<and> x \<noteq> y}"

lemma card_ordered_pairs:
  "card (ordered_pairs M) = M * (M - 1)"
proof -
  have eq: "ordered_pairs M = Sigma {..<M} (\<lambda>x. {..<M} - {x})"
    unfolding ordered_pairs_def by auto
  have c_diff: "x < M \<Longrightarrow> card ({..<M} - {x}) = M - 1" for x by simp
  show ?thesis unfolding eq by (simp add: card_SigmaI c_diff)
qed

definition block_pair_kernel :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<Rightarrow> (nat \<times> nat) \<Rightarrow> real" where
  "block_pair_kernel m B src dst =
     (let (x, y) = src; (u, v) = dst in
      if x < m * B \<and> y < m * B \<and> x \<noteq> y \<and> u < m * B \<and> v < m * B \<and> u \<noteq> v then
        (if x div B = y div B then
           (if u div B = x div B \<and> v div B = x div B then 1 / real (B * (B - 1)) else 0)
         else
           (if u div B = x div B \<and> v div B = y div B then 1 / real (B * B) else 0))
      else 0)"

lemma block_slice_eq:
  fixes B m c :: nat
  assumes B2: "2 \<le> B" and c_lt: "c < m"
  shows "{u. u < m * B \<and> u div B = c} = {c * B ..< c * B + B}"
proof (intro equalityI subsetI)
  fix u assume "u \<in> {u. u < m * B \<and> u div B = c}"
  then have u_div: "u div B = c" by simp
  have "u = (u div B) * B + (u mod B)" by simp
  moreover have "u mod B < B" using B2 by simp
  ultimately show "u \<in> {c * B ..< c * B + B}" using u_div by simp
next
  fix u assume u_in: "u \<in> {c * B ..< c * B + B}"
  define r where "r = u - c * B"
  have u_eq: "u = r + c * B" and r_lt: "r < B" using u_in unfolding r_def by auto
  have "u div B = r div B + c" using B2 unfolding u_eq by simp
  also have "r div B = 0" using r_lt by simp
  finally have d_eq: "u div B = c" by simp
  have "c * B + B = Suc c * B" by simp
  also have "\<dots> \<le> m * B" using c_lt by (intro mult_le_mono1) simp
  finally show "u \<in> {u. u < m * B \<and> u div B = c}" using u_in d_eq by simp
qed

lemma card_intra_block_pairs:
  fixes B m a :: nat
  assumes B2: "2 \<le> B" and a_lt: "a < m"
  shows "card {(u, v). u < m * B \<and> v < m * B \<and> u \<noteq> v \<and> u div B = a \<and> v div B = a} = B * (B - 1)"
proof -
  let ?Blk = "{a * B ..< a * B + B}"
  have blk_eq: "{u. u < m * B \<and> u div B = a} = ?Blk"
    by (rule block_slice_eq[OF B2 a_lt])
  have set_eq: "{(u, v). u < m * B \<and> v < m * B \<and> u \<noteq> v \<and> u div B = a \<and> v div B = a} =
                Sigma ?Blk (\<lambda>u. ?Blk - {u})"
    using blk_eq by auto
  have c1: "u \<in> ?Blk \<Longrightarrow> card (?Blk - {u}) = B - 1" for u by simp
  show ?thesis unfolding set_eq by (simp add: card_SigmaI c1)
qed

lemma card_inter_block_pairs:
  fixes B m a b :: nat
  assumes B2: "2 \<le> B" and a_lt: "a < m" and b_lt: "b < m" and ab: "a \<noteq> b"
  shows "card {(u, v). u < m * B \<and> v < m * B \<and> u \<noteq> v \<and> u div B = a \<and> v div B = b} = B * B"
proof -
  define A where "A = {a * B ..< a * B + B}"
  define B_set where "B_set = {b * B ..< b * B + B}"
  have in_A: "u \<in> A \<longleftrightarrow> u < m * B \<and> u div B = a" for u
    using block_slice_eq[OF B2 a_lt] unfolding A_def by blast
  have in_B: "v \<in> B_set \<longleftrightarrow> v < m * B \<and> v div B = b" for v
    using block_slice_eq[OF B2 b_lt] unfolding B_set_def by blast
  have set_eq: "{(u, v). u < m * B \<and> v < m * B \<and> u \<noteq> v \<and> u div B = a \<and> v div B = b} = A \<times> B_set"
  proof (intro equalityI subsetI)
    fix p assume "p \<in> {(u, v). u < m * B \<and> v < m * B \<and> u \<noteq> v \<and> u div B = a \<and> v div B = b}"
    then show "p \<in> A \<times> B_set" using in_A in_B by auto
  next
    fix p assume "p \<in> A \<times> B_set"
    then obtain u v where "p = (u, v)" "u \<in> A" "v \<in> B_set" by auto
    then have "u < m * B" "u div B = a" "v < m * B" "v div B = b"
      using in_A in_B by auto
    moreover from this ab have "u \<noteq> v" by auto
    ultimately show "p \<in> {(u, v). u < m * B \<and> v < m * B \<and> u \<noteq> v \<and> u div B = a \<and> v div B = b}"
      using \<open>p = (u, v)\<close> by simp
  qed
  show ?thesis unfolding set_eq A_def B_set_def by simp
qed

theorem lemma_B2_ordered_pair_frobenius:
  assumes B2: "2 \<le> B" and m1: "1 \<le> m"
  shows "(\<Sum>src \<in> ordered_pairs (m * B). \<Sum>dst \<in> ordered_pairs (m * B). (block_pair_kernel m B src dst)\<^sup>2) = real (m * m)"
proof -
  let ?M = "m * B"
  let ?OP = "ordered_pairs ?M"
  have fin_OP: "finite ?OP"
    unfolding ordered_pairs_def by (rule finite_subset[of _ "{..<?M} \<times> {..<?M}"]) auto
  have row_sq: "(\<Sum>dst \<in> ?OP. (block_pair_kernel m B src dst)\<^sup>2) =
                (if fst src div B = snd src div B then 1 / real (B * (B - 1)) else 1 / real (B * B))"
    if src: "src \<in> ?OP" for src
  proof -
    obtain x y where xy: "src = (x, y)" "x < ?M" "y < ?M" "x \<noteq> y"
      using src unfolding ordered_pairs_def by auto
    have xa: "x div B < m" and yb: "y div B < m"
      using xy(2,3) B2 by (simp_all add: less_mult_imp_div_less mult.commute)
    show ?thesis
    proof (cases "x div B = y div B")
      case True
      let ?T = "{(u, v). u < ?M \<and> v < ?M \<and> u \<noteq> v \<and> u div B = x div B \<and> v div B = x div B}"
      have "(\<Sum>dst \<in> ?OP. (block_pair_kernel m B src dst)\<^sup>2) = (\<Sum>dst \<in> ?T. (1 / real (B * (B - 1)))\<^sup>2)"
        using xy True fin_OP unfolding block_pair_kernel_def ordered_pairs_def
        by (intro sum.mono_neutral_cong_right) (auto split: prod.splits)
      also have "\<dots> = 1 / real (B * (B - 1))"
        using card_intra_block_pairs[OF B2 xa] B2 by (simp add: power2_eq_square)
      finally show ?thesis using xy True by simp
    next
      case False
      let ?T = "{(u, v). u < ?M \<and> v < ?M \<and> u \<noteq> v \<and> u div B = x div B \<and> v div B = y div B}"
      have "(\<Sum>dst \<in> ?OP. (block_pair_kernel m B src dst)\<^sup>2) = (\<Sum>dst \<in> ?T. (1 / real (B * B))\<^sup>2)"
        using xy False fin_OP unfolding block_pair_kernel_def ordered_pairs_def
        by (intro sum.mono_neutral_cong_right) (auto split: prod.splits)
      also have "\<dots> = 1 / real (B * B)"
        using card_inter_block_pairs[OF B2 xa yb False] B2 by (simp add: power2_eq_square)
      finally show ?thesis using xy False by simp
    qed
  qed
  let ?Intra = "{(x, y) \<in> ?OP. x div B = y div B}"
  let ?Inter = "{(x, y) \<in> ?OP. x div B \<noteq> y div B}"
  let ?Fib = "\<lambda>a. {(u, v). u < ?M \<and> v < ?M \<and> u \<noteq> v \<and> u div B = a \<and> v div B = a}"
  have bij_Intra: "bij_betw snd (Sigma {..<m} ?Fib) ?Intra"
    using B2 unfolding ordered_pairs_def
    by (intro bij_betwI[where g = "\<lambda>(u, v). (u div B, (u, v))"])
       (auto simp: less_mult_imp_div_less mult.commute)
  have fin_Fib: "a < m \<Longrightarrow> finite (?Fib a)" for a
    by (rule finite_subset[of _ "{..<?M} \<times> {..<?M}"]) auto
  have card_Intra: "card ?Intra = m * (B * (B - 1))"
  proof -
    have "card ?Intra = card (Sigma {..<m} ?Fib)"
      using bij_betw_same_card[OF bij_Intra] by simp
    also have "\<dots> = m * (B * (B - 1))"
      by (simp add: card_SigmaI fin_Fib card_intra_block_pairs[OF B2])
    finally show ?thesis .
  qed
  have sub_Intra: "?Intra \<subseteq> ?OP" by auto
  have card_Inter: "card ?Inter = m * (m - 1) * (B * B)"
  proof -
    have "?Inter = ?OP - ?Intra" by auto
    then have "card ?Inter = ?M * (?M - 1) - m * (B * (B - 1))"
      using card_Diff_subset[OF finite_subset[OF sub_Intra fin_OP] sub_Intra]
            card_ordered_pairs[of ?M] card_Intra by simp
    also have "\<dots> = m * (m - 1) * (B * B)"
      using B2 m1 by (simp add: algebra_simps right_diff_distrib left_diff_distrib)
    finally show ?thesis .
  qed
  have "(\<Sum>src \<in> ?OP. \<Sum>dst \<in> ?OP. (block_pair_kernel m B src dst)\<^sup>2) =
        (\<Sum>src \<in> ?Intra. 1 / real (B * (B - 1))) + (\<Sum>src \<in> ?Inter. 1 / real (B * B))"
    using fin_OP by (simp add: row_sq sum.If_cases case_prod_unfold Int_def conj_commute)
  also have "\<dots> = real m + real (m * (m - 1))"
    using card_Intra card_Inter B2 by simp
  also have "\<dots> = real (m * m)"
    using m1 by (simp add: right_diff_distrib)
  finally show ?thesis .
qed

theorem lemma_B2_exact_eigenvalues:
  fixes m B M :: nat and c1 c2 c11 :: real
  assumes M_eq: "M = m * B" and m2: "2 \<le> m" and B2: "2 \<le> B"
    and mod_pos:   "1 + real (M - 1) * c1 = real m"
    and mod_upair: "1 + real (M - 1) * c1 + (real M * real (M - 3) / 2) * c2 = real m + real m * real (m - 1) / 2"
    and mod_opair: "1 + 2 * real (M - 1) * c1 + (real M * real (M - 3) / 2) * c2 + (real (M - 1) * real (M - 2) / 2) * c11 = real (m * m)"
  shows "c1 = real (m - 1) / real (M - 1)"
    and "c2 = real (m * (m - 1)) / real (M * (M - 3))"
    and "c11 = real ((m - 1) * (m - 2)) / real ((M - 1) * (M - 2))"
proof -
  have M4: "4 \<le> M"
  proof -
    have "(2::nat) * 2 \<le> m * B" using m2 B2 by (intro mult_mono) auto
    then show ?thesis using M_eq by simp
  qed
  show c1_eq: "c1 = real (m - 1) / real (M - 1)"
    using mod_pos M4 m2 by (simp add: field_simps)
  have f2_c2: "(real M * real (M - 3) / 2) * c2 = real m * real (m - 1) / 2"
    using mod_upair mod_pos by linarith
  then show "c2 = real (m * (m - 1)) / real (M * (M - 3))"
    using M4 by (simp add: field_simps)
  have "real (M - 1) * c1 = real m - 1" using mod_pos by linarith
  then have two_c1: "2 * real (M - 1) * c1 = 2 * real m - 2" by linarith
  have "(real (M - 1) * real (M - 2) / 2) * c11 = real (m * m) - 2 * real m + 1 - real m * real (m - 1) / 2"
    using mod_opair two_c1 f2_c2 by linarith
  also have "\<dots> = real ((m - 1) * (m - 2)) / 2"
  proof -
    obtain k where "m = k + 2" using m2 by (metis add.commute le_iff_add)
    then show ?thesis by (simp add: algebra_simps)
  qed
  finally have c11_half: "(real (M - 1) * real (M - 2) / 2) * c11 = real ((m - 1) * (m - 2)) / 2" .
  show "c11 = real ((m - 1) * (m - 2)) / real ((M - 1) * (M - 2))"
  proof -
    define D where "D = real (M - 1) * real (M - 2)"
    define N where "N = real ((m - 1) * (m - 2))"
    have D_eq: "real ((M - 1) * (M - 2)) = D" unfolding D_def by simp
    have D_pos: "0 < D" using M4 unfolding D_def by simp
    from c11_half have "(D / 2) * c11 = N / 2" unfolding D_def N_def .
    with D_pos have "c11 = N / D" by (simp add: field_simps)
    then show ?thesis unfolding D_eq N_def .
  qed
qed

lemma mixed_radix_telescoping:
  shows "(\<Sum>h < length Bs. (int (Bs ! h) - 1) * int (prod_list (take h Bs))) = int (prod_list Bs) - 1"
proof (induction Bs rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc B Bs)
  have "(\<Sum>h < length (Bs @ [B]). (int ((Bs @ [B]) ! h) - 1) * int (prod_list (take h (Bs @ [B])))) =
        (\<Sum>h < length Bs. (int (Bs ! h) - 1) * int (prod_list (take h Bs))) + (int B - 1) * int (prod_list Bs)"
    by (simp add: nth_append)
  also have "\<dots> = int (prod_list (Bs @ [B])) - 1"
    using snoc.IH by (simp add: algebra_simps)
  finally show ?case .
qed

theorem lemma_B8_radix_pass_frobenius_and_b2:
  fixes Bs :: "nat list" and b2 b11 :: real
  defines "M \<equiv> prod_list Bs" and "D \<equiv> length Bs"
  assumes digits_ge2: "\<forall>B \<in> set Bs. 2 \<le> B" and D_ge2: "2 \<le> D"
    and opair_decomp: "1 + (real M * real (M - 3) / 2) * b2 + (real (M - 1) * real (M - 2) / 2) * b11 =
          (\<Sum>h < D. real (M * (Bs ! h - 1) * prod_list (take h Bs)) *
             ((1 / (real M)\<^sup>2) * (1 + 1 / real (prod_list (take h Bs) * (Bs ! h - 1)))))"
    and upair_decomp: "1 + (real M * real (M - 3) / 2) * b2 =
          (\<Sum>h < D. real (M * (Bs ! h - 1) * prod_list (take h Bs)) *
             ((1 / (real M)\<^sup>2) * (1 + 1 / real (prod_list (take h Bs) * (Bs ! h - 1)))))"
  shows "(\<Sum>h < D. real (M * (Bs ! h - 1) * prod_list (take h Bs)) *
            ((1 / (real M)\<^sup>2) * (1 + 1 / real (prod_list (take h Bs) * (Bs ! h - 1))))) =
         real (M - 1 + D) / real M"
    and "b2 = 2 * real (D - 1) / ((real M)\<^sup>2 * real (M - 3))"
    and "b11 = 0"
proof -
  have M_ge4: "4 \<le> M"
  proof -
    obtain B0 B1 Bs' where Bs_eq: "Bs = B0 # B1 # Bs'"
      using D_ge2 unfolding D_def by (cases Bs; cases "tl Bs") auto
    have "1 \<le> prod_list Bs'" using digits_ge2 unfolding Bs_eq
      by (induction Bs') (auto intro!: mult_ge1_I simp: Suc_le_eq)
    moreover have "2 \<le> B0" "2 \<le> B1" using digits_ge2 unfolding Bs_eq by auto
    ultimately have "2 * 2 * 1 \<le> B0 * B1 * prod_list Bs'"
      by (intro mult_mono) auto
    then show ?thesis unfolding M_def Bs_eq by simp
  qed
  have Ph_pos: "0 < prod_list (take h Bs) * (Bs ! h - 1)" if "h < D" for h
  proof -
    have "Bs ! h \<in> set Bs" using that unfolding D_def by simp
    then have "2 \<le> Bs ! h" using digits_ge2 by blast
    moreover have "0 < prod_list (take h Bs)"
    proof -
      have pos_pl: "(\<forall>x \<in> set xs. (2::nat) \<le> x) \<Longrightarrow> 0 < prod_list xs" for xs
        by (induction xs) auto
      have "\<forall>x \<in> set (take h Bs). 2 \<le> x" using digits_ge2 by (meson in_set_takeD)
      then show ?thesis by (rule pos_pl)
    qed
    ultimately show ?thesis by simp
  qed
  have term_rw: "real (M * (Bs ! h - 1) * prod_list (take h Bs)) *
                 ((1 / (real M)\<^sup>2) * (1 + 1 / real (prod_list (take h Bs) * (Bs ! h - 1)))) =
                 (real ((Bs ! h - 1) * prod_list (take h Bs)) + 1) / real M"
    if "h < D" for h
  proof -
    define K where "K = (Bs ! h - 1) * prod_list (take h Bs)"
    have K_pos: "0 < K" using Ph_pos[OF that] unfolding K_def by (simp add: mult.commute)
    have "real (M * K) * ((1 / (real M)\<^sup>2) * (1 + 1 / real K)) = (real K + 1) / real M"
      using M_ge4 K_pos by (simp add: power2_eq_square field_simps)
    then show ?thesis unfolding K_def by (simp add: mult_ac)
  qed
  have sum_int: "(\<Sum>h < D. real ((Bs ! h - 1) * prod_list (take h Bs))) = real (M - 1)"
  proof -
    have eq_i: "int (\<Sum>h < D. (Bs ! h - 1) * prod_list (take h Bs)) = int M - 1"
    proof -
      have "int (\<Sum>h < D. (Bs ! h - 1) * prod_list (take h Bs)) =
            (\<Sum>h < length Bs. (int (Bs ! h) - 1) * int (prod_list (take h Bs)))"
        unfolding D_def of_nat_sum
      proof (rule sum.cong[OF refl])
        fix h assume "h \<in> {..<length Bs}"
        then have "Bs ! h \<in> set Bs" by simp
        then have "2 \<le> Bs ! h" using digits_ge2 by blast
        then show "int ((Bs ! h - 1) * prod_list (take h Bs)) =
                   (int (Bs ! h) - 1) * int (prod_list (take h Bs))"
          by (simp add: of_nat_diff)
      qed
      also have "\<dots> = int M - 1" unfolding M_def by (rule mixed_radix_telescoping)
      finally show ?thesis .
    qed
    then have "(\<Sum>h < D. (Bs ! h - 1) * prod_list (take h Bs)) = M - 1"
      using M_ge4 by linarith
    then show ?thesis by (metis of_nat_sum)
  qed
  show frob_eq: "(\<Sum>h < D. real (M * (Bs ! h - 1) * prod_list (take h Bs)) *
                    ((1 / (real M)\<^sup>2) * (1 + 1 / real (prod_list (take h Bs) * (Bs ! h - 1))))) =
                 real (M - 1 + D) / real M"
    using term_rw sum_int M_ge4 by (simp add: sum_divide_distrib[symmetric] sum.distrib)
  have upair_eq: "1 + (real M * real (M - 3) / 2) * b2 = real (M - 1 + D) / real M"
    by (rule trans[OF upair_decomp frob_eq])
  have f2_b2: "(real M * real (M - 3) / 2) * b2 = real (D - 1) / real M"
  proof -
    have "1 + real (D - 1) / real M = real (M - 1 + D) / real M"
      using M_ge4 D_ge2 by (simp add: field_simps)
    with upair_eq show ?thesis by linarith
  qed
  show "b2 = 2 * real (D - 1) / ((real M)\<^sup>2 * real (M - 3))"
  proof -
    define A where "A = real M * real (M - 3) / 2"
    define C where "C = real (D - 1) / real M"
    have A_pos: "0 < A" using M_ge4 unfolding A_def by simp
    from f2_b2 have "A * b2 = C" unfolding A_def C_def .
    with A_pos have "b2 = C / A" by (simp add: field_simps)
    also have "\<dots> = 2 * real (D - 1) / ((real M)\<^sup>2 * real (M - 3))"
      unfolding A_def C_def by (simp add: power2_eq_square mult_ac)
    finally show ?thesis .
  qed
  show "b11 = 0"
  proof -
    from opair_decomp upair_decomp have "(real (M - 1) * real (M - 2) / 2) * b11 = 0"
      by linarith
    with M_ge4 show ?thesis by simp
  qed
qed

section \<open>5. First-Row Subset & Ballot Combinatorics (Lemma 4 / Lemma B3 Denominator)\<close>

definition first_row_subsets :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set set" where
  "first_row_subsets M j b =
     {S. S \<subseteq> {1..M} \<and> card S = j \<and> (\<forall>c < b. 2 * Suc c \<le> sorted_list_of_set S ! c)}"

lemma finite_first_row_subsets [simp]: "finite (first_row_subsets M j b)"
  unfolding first_row_subsets_def by (rule finite_subset[of _ "Pow {1..M}"]) auto

lemma first_row_subsets_antimono:
  assumes "b \<le> b'"
  shows "card (first_row_subsets M j b') \<le> card (first_row_subsets M j b)"
  by (rule card_mono) (use assms in \<open>auto simp: first_row_subsets_def\<close>)

lemma first_row_subsets_b1:
  assumes "1 \<le> j" "1 \<le> M"
  shows "card (first_row_subsets M j 1) = (M - 1) choose j"
proof -
  have eq: "first_row_subsets M j 1 = {S. S \<subseteq> {2..M} \<and> card S = j}"
    apply (intro equalityI subsetI)
  proof goal_cases
    case (1 S)
    then have finS: "finite S" and S_sub: "S \<subseteq> {1..M}" and cS: "card S = j"
      and s0: "2 \<le> sorted_list_of_set S ! 0"
      using finite_subset[of S "{1..M}"] unfolding first_row_subsets_def by auto
    have "1 \<notin> S"
    proof
      assume "1 \<in> S"
      then have "1 \<in> set (sorted_list_of_set S)" using finS by simp
      then obtain k where k: "k < length (sorted_list_of_set S)" "sorted_list_of_set S ! k = 1"
        by (auto simp: in_set_conv_nth)
      have "sorted_list_of_set S ! 0 \<le> sorted_list_of_set S ! k"
        using sorted_nth_mono[of "sorted_list_of_set S" 0 k] k(1) by simp
      with k(2) s0 show False by linarith
    qed
    have "S \<subseteq> {2..M}"
    proof
      fix x assume "x \<in> S"
      then have "1 \<le> x" "x \<le> M" "x \<noteq> 1" using S_sub \<open>1 \<notin> S\<close> by auto
      then show "x \<in> {2..M}" by simp
    qed
    with cS show ?case by simp
  next
    case (2 S)
    then have finS: "finite S" and S_sub: "S \<subseteq> {2..M}" and cS: "card S = j"
      using finite_subset[of S "{2..M}"] by auto
    have ne: "sorted_list_of_set S \<noteq> []" using finS cS assms(1) by auto
    then have "sorted_list_of_set S ! 0 \<in> S"
      using finS by (metis hd_conv_nth hd_in_set set_sorted_list_of_set)
    with S_sub cS show ?case unfolding first_row_subsets_def by auto
  qed
  show ?thesis unfolding eq using n_subsets[of "{2..M}" j] assms(2) by simp
qed

lemma sorted_list_insert_max:
  assumes "finite S" "\<forall>x\<in>S. x < M"
  shows "sorted_list_of_set (insert M S) = sorted_list_of_set S @ [M]"
proof (rule sorted_distinct_set_unique)
  define T where "T = insert M S"
  have finT: "finite T" using assms(1) unfolding T_def by simp
  have "sorted (sorted_list_of_set T)" "distinct (sorted_list_of_set T)"
    using finT by simp_all
  then show "sorted (sorted_list_of_set (insert M S))" "distinct (sorted_list_of_set (insert M S))"
    unfolding T_def .
  show "sorted (sorted_list_of_set S @ [M])"
    using assms by (simp add: sorted_append less_imp_le)
  show "distinct (sorted_list_of_set S @ [M])"
    using assms by auto
  have "set (sorted_list_of_set T) = T" using finT by simp
  then show "set (sorted_list_of_set (insert M S)) = set (sorted_list_of_set S @ [M])"
    using assms(1) unfolding T_def by auto
qed

lemma choose_eq_0_if_lt:
  "n < k \<Longrightarrow> n choose k = 0"
proof (induction n arbitrary: k)
  case 0 then show ?case by (cases k) simp_all
next
  case (Suc n) then show ?case by (cases k) simp_all
qed

lemma Suc_times_choose_eq:
  "Suc k * (N choose Suc k) = (N - k) * (N choose k)"
proof (induction N arbitrary: k)
  case 0 then show ?case by simp
next
  case (Suc N)
  show ?case
  proof (cases k)
    case 0
    then show ?thesis using Suc.IH[of 0] by simp
  next
    case (Suc k')
    show ?thesis
    proof (cases "k' < N")
      case True
      have ih1: "Suc k' * (N choose Suc k') = (N - k') * (N choose k')"
        using Suc.IH[of k'] .
      have ih2: "Suc (Suc k') * (N choose Suc (Suc k')) = (N - Suc k') * (N choose Suc k')"
        using Suc.IH[of "Suc k'"] .
      have d_eq: "Suc (N - Suc k') = N - k'" using True by linarith
      have "Suc (Suc k') * (Suc N choose Suc (Suc k')) =
            Suc (Suc k') * (N choose Suc k') + Suc (Suc k') * (N choose Suc (Suc k'))"
        by (simp add: algebra_simps)
      also have "\<dots> = Suc (Suc k') * (N choose Suc k') + (N - Suc k') * (N choose Suc k')"
        unfolding ih2 ..
      also have "\<dots> = Suc k' * (N choose Suc k') + Suc (N - Suc k') * (N choose Suc k')"
        by (simp add: algebra_simps)
      also have "\<dots> = (N - k') * (N choose k') + (N - k') * (N choose Suc k')"
        unfolding ih1 d_eq ..
      also have "\<dots> = (Suc N - Suc k') * (Suc N choose Suc k')"
        by (simp add: algebra_simps)
      finally show ?thesis unfolding Suc .
    next
      case False
      have "N < Suc k'" "Suc N < Suc (Suc k')" "Suc N - Suc k' = 0"
        using False by linarith+
      then show ?thesis unfolding Suc by (simp add: choose_eq_0_if_lt)
    qed
  qed
qed

lemma first_row_subsets_empty_above_half:
  assumes "M < 2 * j"
  shows "first_row_subsets M j j = {}"
proof (rule ccontr)
  assume "first_row_subsets M j j \<noteq> {}"
  then obtain S where S: "S \<subseteq> {1..M}" "card S = j" "\<forall>c < j. 2 * Suc c \<le> sorted_list_of_set S ! c"
    unfolding first_row_subsets_def by blast
  have j_pos: "0 < j" using assms by linarith
  have finS: "finite S" using S(1) finite_subset by blast
  have len: "length (sorted_list_of_set S) = j" using finS S(2) by simp
  have "sorted_list_of_set S ! (j - 1) \<in> S"
    using j_pos len finS by (metis diff_less less_numeral_extra(1) nth_mem set_sorted_list_of_set)
  then have "sorted_list_of_set S ! (j - 1) \<le> M" using S(1) by auto
  moreover have "2 * j \<le> sorted_list_of_set S ! (j - 1)"
    using S(3)[rule_format, of "j - 1"] j_pos by simp
  ultimately show False using assms by linarith
qed

theorem first_row_subsets_ballot:
  assumes "1 \<le> j" "2 * j \<le> M"
  shows "card (first_row_subsets M j j) = (M choose j) - (M choose (j - 1))"
  using assms
proof (induction M arbitrary: j)
  case 0 then show ?case by linarith
next
  case (Suc M)
  let ?A = "first_row_subsets (Suc M) j j"
  let ?Out = "{S \<in> ?A. Suc M \<notin> S}"
  let ?In  = "{S \<in> ?A. Suc M \<in> S}"
  have part_A: "?A = ?Out \<union> ?In" and disj_A: "?Out \<inter> ?In = {}" by auto
  have out_eq: "?Out = first_row_subsets M j j"
  proof (intro equalityI subsetI)
    fix S assume "S \<in> ?Out"
    then have "S \<subseteq> {1..Suc M}" "Suc M \<notin> S" "card S = j"
              "\<forall>c<j. 2 * Suc c \<le> sorted_list_of_set S ! c"
      unfolding first_row_subsets_def by auto
    moreover have "S \<subseteq> {1..M}"
    proof
      fix x assume "x \<in> S"
      with \<open>S \<subseteq> {1..Suc M}\<close> \<open>Suc M \<notin> S\<close> have "1 \<le> x" "x \<le> Suc M" "x \<noteq> Suc M"
        by auto
      then have "1 \<le> x" "x \<le> M" by linarith+
      then show "x \<in> {1..M}" by simp
    qed
    ultimately show "S \<in> first_row_subsets M j j"
      unfolding first_row_subsets_def by simp
  next
    fix S assume "S \<in> first_row_subsets M j j"
    then show "S \<in> ?Out" unfolding first_row_subsets_def by auto
  qed
  have card_Out: "card ?Out = (M choose j) - (M choose (j - 1))"
  proof (cases "2 * j \<le> M")
    case True
    show ?thesis unfolding out_eq by (rule Suc.IH[OF Suc.prems(1) True])
  next
    case False
    with Suc.prems(2) have M_eq: "M = 2 * j - 1" by linarith
    have "?Out = {}" unfolding out_eq by (rule first_row_subsets_empty_above_half) (use False in linarith)
    moreover have "(M choose j) = (M choose (j - 1))"
    proof -
      have "j - 1 \<le> M" and "M - (j - 1) = j" using Suc.prems(1) M_eq by linarith+
      then show ?thesis using binomial_symmetric[of "j - 1" M] by simp
    qed
    ultimately show ?thesis by simp
  qed
  have card_In: "card ?In = (if j = 1 then 1 else (M choose (j - 1)) - (M choose (j - 2)))"
  proof (cases "j = 1")
    case True
    have "?In = {{Suc M}}"
      apply (intro equalityI subsetI)
    proof goal_cases
      case (1 S)
      then have "finite S" "card S = 1" "Suc M \<in> S"
        using finite_subset[of S "{1..Suc M}"] True unfolding first_row_subsets_def by auto
      then show ?case by (metis card_1_singletonE insert_iff singletonD)
    next
      case (2 S)
      then show ?case using Suc.prems(2) True unfolding first_row_subsets_def by auto
    qed
    then show ?thesis using True by simp
  next
    case False
    with Suc.prems(1) have j2: "2 \<le> j" by linarith
    have j1_le: "2 * (j - 1) \<le> M" using Suc.prems(2) by linarith
    have bij_in: "bij_betw (insert (Suc M)) (first_row_subsets M (j - 1) (j - 1)) ?In"
      apply (rule bij_betwI[where g = "\<lambda>S. S - {Suc M}"])
    proof goal_cases
      case 1
      show ?case
      proof
        fix S' assume S': "S' \<in> first_row_subsets M (j - 1) (j - 1)"
        then have fin': "finite S'" and sub': "S' \<subseteq> {1..M}" and card': "card S' = j - 1"
          and cond': "\<forall>c < j - 1. 2 * Suc c \<le> sorted_list_of_set S' ! c"
          using finite_subset[of S' "{1..M}"] unfolding first_row_subsets_def by auto
        have lt_M: "\<forall>x\<in>S'. x < Suc M" and nIn: "Suc M \<notin> S'" using sub' by auto
        have sl: "sorted_list_of_set (insert (Suc M) S') = sorted_list_of_set S' @ [Suc M]"
          by (rule sorted_list_insert_max[OF fin' lt_M])
        have len': "length (sorted_list_of_set S') = j - 1" using fin' card' by simp
        have "\<forall>c < j. 2 * Suc c \<le> sorted_list_of_set (insert (Suc M) S') ! c"
        proof (intro allI impI)
          fix c assume "c < j"
          then consider "c < j - 1" | "c = j - 1" using j2 by linarith
          then show "2 * Suc c \<le> sorted_list_of_set (insert (Suc M) S') ! c"
          proof cases
            case 1 then show ?thesis using cond' len' by (simp add: sl nth_append)
          next
            case 2
            obtain j0 where j0: "j = Suc (Suc j0)" using j2 by (cases j; cases "j - 1") auto
            have "Suc c = j" using 2 j0 by simp
            moreover have "sorted_list_of_set (insert (Suc M) S') ! c = Suc M"
              using 2 len' by (simp add: sl nth_append)
            ultimately show ?thesis using Suc.prems(2) by simp
          qed
        qed
        moreover have "card (insert (Suc M) S') = j"
        proof -
          have "card (insert (Suc M) S') = Suc (j - 1)" using fin' card' nIn by simp
          with j2 show ?thesis by linarith
        qed
        ultimately show "insert (Suc M) S' \<in> ?In"
          using sub' fin' nIn j2 unfolding first_row_subsets_def by auto
      qed
    next
      case 2
      show ?case
      proof
        fix S assume S: "S \<in> ?In"
        then have finS: "finite S" and subS: "S \<subseteq> {1..Suc M}" and cardS: "card S = j"
          and inS: "Suc M \<in> S" and condS: "\<forall>c < j. 2 * Suc c \<le> sorted_list_of_set S ! c"
          using finite_subset[of S "{1..Suc M}"] unfolding first_row_subsets_def by auto
        let ?S' = "S - {Suc M}"
        have fin': "finite ?S'" using finS by simp
        have sub': "?S' \<subseteq> {1..M}" and lt': "\<forall>x\<in>?S'. x < Suc M"
        proof -
          have bd: "\<lbrakk>x \<in> S; x \<noteq> Suc M\<rbrakk> \<Longrightarrow> 1 \<le> x \<and> x \<le> M \<and> x < Suc M" for x
          proof -
            fix x assume "x \<in> S" "x \<noteq> Suc M"
            with subS have "1 \<le> x" "x \<le> Suc M" by auto
            with \<open>x \<noteq> Suc M\<close> show "1 \<le> x \<and> x \<le> M \<and> x < Suc M" by linarith
          qed
          show "?S' \<subseteq> {1..M}"
          proof
            fix x assume "x \<in> ?S'"
            then have "x \<in> S" "x \<noteq> Suc M" by auto
            from bd[OF this] show "x \<in> {1..M}" by simp
          qed
          show "\<forall>x\<in>?S'. x < Suc M"
          proof
            fix x assume "x \<in> ?S'"
            then have "x \<in> S" "x \<noteq> Suc M" by auto
            from bd[OF this] show "x < Suc M" by simp
          qed
        qed
        have S_eq: "S = insert (Suc M) ?S'" using inS by auto
        have sl: "sorted_list_of_set S = sorted_list_of_set ?S' @ [Suc M]"
          using S_eq sorted_list_insert_max[OF fin' lt'] by simp
        have len': "length (sorted_list_of_set ?S') = j - 1"
          using finS cardS inS fin' by simp
        have "2 * Suc c \<le> sorted_list_of_set ?S' ! c" if "c < j - 1" for c
        proof -
          have "c < j" using that j2 by linarith
          with condS[rule_format, of c] that len' show ?thesis by (simp add: sl nth_append)
        qed
        then show "?S' \<in> first_row_subsets M (j - 1) (j - 1)"
          using sub' cardS inS finS unfolding first_row_subsets_def by auto
      qed
    next
      case (3 S')
      then have "Suc M \<notin> S'" unfolding first_row_subsets_def by auto
      then show "insert (Suc M) S' - {Suc M} = S'" by simp
    next
      case (4 S)
      then show "insert (Suc M) (S - {Suc M}) = S" by auto
    qed
    have j1_ge1: "1 \<le> j - 1" using j2 by linarith
    have "card ?In = card (first_row_subsets M (j - 1) (j - 1))"
      using bij_betw_same_card[OF bij_in] by simp
    also have "\<dots> = (M choose (j - 1)) - (M choose (j - 2))"
      using Suc.IH[OF j1_ge1 j1_le] by (simp add: numeral_2_eq_2)
    finally show ?thesis using False by simp
  qed
  have fin_Out: "finite ?Out" and fin_In: "finite ?In"
    by (auto intro: finite_subset[OF _ finite_first_row_subsets[of "Suc M" j j]])
  have "card ?A = card ?Out + card ?In"
    using card_Un_disjoint[OF fin_Out fin_In disj_A] part_A by simp
  also have "\<dots> = (Suc M choose j) - (Suc M choose (j - 1))"
  proof (cases "j = 1")
    case True
    have "card ?Out = M - 1" and "card ?In = 1" and "(Suc M choose j) - (Suc M choose (j - 1)) = M"
      using card_Out card_In True by simp_all
    moreover have "1 \<le> M" using Suc.prems(2) True by linarith
    ultimately show ?thesis by linarith
  next
    case False
    with Suc.prems(1) obtain j' where j_eq: "j = Suc (Suc j')"
      by (cases j; cases "j - 1") auto
    have le1: "(M choose Suc j') \<le> (M choose Suc (Suc j'))"
    proof (cases "2 * j \<le> M")
      case True
      define K1 where "K1 = Suc (Suc j')"
      have K1_pos: "0 < K1" unfolding K1_def by simp
      have "j' + j' + 4 \<le> M" using True unfolding j_eq by simp
      then have "K1 \<le> M - Suc j'" unfolding K1_def by linarith
      then have "K1 * (M choose Suc j') \<le> (M - Suc j') * (M choose Suc j')"
        by (rule mult_le_mono1)
      also have "\<dots> = K1 * (M choose Suc (Suc j'))"
        unfolding K1_def by (rule Suc_times_choose_eq[symmetric])
      finally show ?thesis using K1_pos by simp
    next
      case False
      have "\<not> (j' + j' + 4 \<le> M)" and "j' + j' + 4 \<le> Suc M"
        using False Suc.prems(2) unfolding j_eq by simp_all
      then have M_eq: "M = j' + j' + 3" by linarith
      have "Suc j' \<le> M" and "M - Suc j' = Suc (Suc j')" using M_eq by linarith+
      then show ?thesis using binomial_symmetric[of "Suc j'" M] by simp
    qed
    have le2: "(M choose j') \<le> (M choose Suc j')"
    proof -
      define K2 where "K2 = Suc j'"
      have K2_pos: "0 < K2" unfolding K2_def by simp
      have "j' + j' + 4 \<le> Suc M" using Suc.prems(2) unfolding j_eq by simp
      then have "K2 \<le> M - j'" unfolding K2_def by linarith
      then have "K2 * (M choose j') \<le> (M - j') * (M choose j')"
        by (rule mult_le_mono1)
      also have "\<dots> = K2 * (M choose Suc j')"
        unfolding K2_def by (rule Suc_times_choose_eq[symmetric])
      finally show ?thesis using K2_pos by simp
    qed
    have c_out_eq: "card ?Out = (M choose Suc (Suc j')) - (M choose Suc j')"
      using card_Out unfolding j_eq by simp
    have c_in_eq: "card ?In = (M choose Suc j') - (M choose j')"
      using card_In False unfolding j_eq by (simp add: numeral_2_eq_2)
    have rhs_eq: "(Suc M choose j) - (Suc M choose (j - 1)) =
                  ((M choose Suc j') + (M choose Suc (Suc j'))) - ((M choose j') + (M choose Suc j'))"
      unfolding j_eq by simp
    have "((M choose Suc (Suc j')) - (M choose Suc j')) + ((M choose Suc j') - (M choose j')) =
          ((M choose Suc j') + (M choose Suc (Suc j'))) - ((M choose j') + (M choose Suc j'))"
      using le1 le2 by linarith
    then show ?thesis unfolding c_out_eq c_in_eq rhs_eq .
  qed
  finally show ?case .
qed

section \<open>6. 15-Layer \<open>M = 4096, B = 16\<close> Bound Deduction Inside Isabelle (Theorem B2)\<close>

text \<open>
  We isolate the classical representation-theoretic upper bounds of Young's rule,
  Robinson-Schensted-Knuth mass (Lemma 8), and Stanley's Hook-Content formula
  (Lemmas B3 and B4) on the level-\<open>j\<close> (\<open>j = M - \<lambda>\<^sub>1 \<ge> 3\<close>) contributions in a clean
  locale, exhibit a kernel-checked instance, and deduce inside Isabelle2026 in
  exact integer/rational arithmetic that 15 layers (3 radix-16 pass layers + 12
  uniform random block-16 partition layers) achieve \<open>E_\<tau>[TV(P_\<tau>, U)] \<le> 2\<^sup>-\<^sup>4\<^sup>0\<close> at \<open>M = 4096\<close>.
\<close>

definition hc_three_row :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "hc_three_row m a b s =
     (fact (m + a - 1) div fact (m - 1)) *
     (fact (m + b - 2) div fact (m - 2)) *
     (fact (m + s - 3) div fact (m - 3))"

definition b3_level_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "b3_level_bound M m r j =
     real ((M choose j)\<^sup>2 * fact j) *
     (real ((m - 2 + j) choose j) / real ((M - 1) choose j)) ^ r"

lemma choose_3_eq: "6 * (N choose 3) = N * (N - 1) * (N - 2)"
proof -
  have c1: "N choose 1 = N" using Suc_times_choose_eq[of 0 N] by simp
  have c2: "2 * (N choose 2) = (N - 1) * N"
    using Suc_times_choose_eq[of 1 N] c1 by (simp add: numeral_2_eq_2)
  have "3 * (N choose 3) = (N - 2) * (N choose 2)"
    using Suc_times_choose_eq[of 2 N] by (simp add: eval_nat_numeral)
  then have "6 * (N choose 3) = (N - 2) * (2 * (N choose 2))" by linarith
  also have "\<dots> = N * (N - 1) * (N - 2)" unfolding c2 by (simp add: mult_ac)
  finally show ?thesis .
qed

lemma choose_4_eq: "24 * (N choose 4) = N * (N - 1) * (N - 2) * (N - 3)"
proof -
  have "4 * (N choose 4) = (N - 3) * (N choose 3)"
    using Suc_times_choose_eq[of 3 N] by (simp add: eval_nat_numeral)
  then have "24 * (N choose 4) = (N - 3) * (6 * (N choose 3))" by linarith
  also have "\<dots> = N * (N - 1) * (N - 2) * (N - 3)"
    unfolding choose_3_eq by (simp add: mult_ac)
  finally show ?thesis .
qed

lemma b3_box_le:
  fixes a b j :: nat
  assumes aj: "a \<le> j" and jb: "j \<le> b" and b_le: "b \<le> 4095"
    and box: "(4096 - a)\<^sup>2 * (255 + b) ^ 13 \<le> Suc a * (4095 - b) ^ 13"
  shows "(4096 - j)\<^sup>2 * (255 + j) ^ 13 \<le> Suc j * (4095 - j) ^ 13"
proof -
  have u1: "4096 - j \<le> 4096 - a" and u2: "255 + j \<le> 255 + b"
    and u3: "Suc a \<le> Suc j" and u4: "4095 - b \<le> 4095 - j"
    using aj jb by linarith+
  have "(4096 - j)\<^sup>2 * (255 + j) ^ 13 \<le> (4096 - a)\<^sup>2 * (255 + b) ^ 13"
    using u1 u2 by (intro mult_le_mono power_mono) simp_all
  moreover have "Suc a * (4095 - b) ^ 13 \<le> Suc j * (4095 - j) ^ 13"
    using u3 u4 by (intro mult_le_mono power_mono) simp_all
  ultimately show ?thesis using box by linarith
qed

lemma b3_box_ge:
  fixes a b j :: nat
  assumes aj: "a \<le> j" and jb: "j \<le> b" and b_le: "b \<le> 4095"
    and box: "Suc b * (4095 - a) ^ 13 \<le> (4096 - b)\<^sup>2 * (255 + a) ^ 13"
  shows "Suc j * (4095 - j) ^ 13 \<le> (4096 - j)\<^sup>2 * (255 + j) ^ 13"
proof -
  have u1: "Suc j \<le> Suc b" and u2: "4095 - j \<le> 4095 - a"
    and u3: "4096 - b \<le> 4096 - j" and u4: "255 + a \<le> 255 + j"
    using aj jb by linarith+
  have "Suc j * (4095 - j) ^ 13 \<le> Suc b * (4095 - a) ^ 13"
    using u1 u2 by (intro mult_le_mono power_mono) simp_all
  moreover have "(4096 - b)\<^sup>2 * (255 + a) ^ 13 \<le> (4096 - j)\<^sup>2 * (255 + j) ^ 13"
    using u3 u4 by (intro mult_le_mono power_mono) simp_all
  ultimately show ?thesis using box by linarith
qed

lemma exp1_bounds:
  shows "271 / 100 \<le> exp (1 :: real)"
    and "exp (1 :: real) \<le> 3"
proof -
  have e_lo_step: "(257 / 256 :: real) \<le> exp (1 / 256)"
    using exp_ge_add_one_self[of "1 / 256 :: real"] by simp
  have "(8719 / 8192 :: real) \<le> (257 / 256) ^ 16"
    by (simp add: power_divide)
  also have "\<dots> \<le> (exp (1 / 256)) ^ 16"
    using e_lo_step by (intro power_mono) simp_all
  finally have e16: "(8719 / 8192 :: real) \<le> (exp (1 / 256)) ^ 16" .
  have "(271 / 100 :: real) \<le> (8719 / 8192) ^ 16"
    by (simp add: power_divide)
  also have "\<dots> \<le> ((exp (1 / 256)) ^ 16) ^ 16"
    using e16 by (intro power_mono) simp_all
  also have "\<dots> = (exp (1 / 256)) ^ 256"
    by (simp flip: power_mult)
  also have "\<dots> = exp 1"
    by (simp flip: exp_of_nat_mult)
  finally show "271 / 100 \<le> exp (1 :: real)" .

  define r8 where "r8 = (7 / 8 :: real) ^ 8"
  have "(7 / 8 :: real) \<le> exp (- 1 / 8)"
    using exp_ge_add_one_self[of "- 1 / 8 :: real"] by simp
  then have "r8 \<le> (exp (- 1 / 8)) ^ 8"
    unfolding r8_def by (intro power_mono) simp_all
  also have "\<dots> = exp (real (8 :: nat) * (- 1 / 8))"
    by (rule exp_of_nat_mult[symmetric])
  also have "\<dots> = 1 / exp 1"
    by (simp add: exp_minus')
  finally have r8_le: "r8 \<le> 1 / exp 1" .
  have "(1 / 3 :: real) \<le> r8" unfolding r8_def by (simp add: power_divide)
  with r8_le have "(1 / 3 :: real) \<le> 1 / exp 1" by linarith
  with exp_gt_zero[of "1 :: real"] show "exp (1 :: real) \<le> 3"
    by (simp add: field_simps)
qed

lemma fact_lower_exp:
  "(real n) ^ n \<le> real (fact n) * (exp 1) ^ n"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "n = 0")
    case True
    then show ?thesis using exp_ge_add_one_self[of "1 :: real"] by simp
  next
    case False
    then have n_pos: "0 < n" by simp
    define Pn where "Pn = (real n) ^ n"
    have Pn_pos: "0 < Pn" using n_pos unfolding Pn_def by simp
    have "real (Suc n) / real n = 1 + 1 / real n"
      using n_pos by (simp add: field_simps)
    also have "\<dots> \<le> exp (1 / real n)"
      by (rule exp_ge_add_one_self)
    finally have "(real (Suc n) / real n) ^ n \<le> (exp (1 / real n)) ^ n"
      by (intro power_mono) simp_all
    also have "\<dots> = exp 1"
      using n_pos by (simp flip: exp_of_nat_mult)
    finally have "(real (Suc n)) ^ n / Pn \<le> exp 1"
      unfolding Pn_def by (simp add: power_divide)
    with Pn_pos have "(real (Suc n)) ^ n \<le> Pn * exp 1"
      by (simp add: field_simps)
    also have "\<dots> \<le> (real (fact n) * (exp 1) ^ n) * exp 1"
      unfolding Pn_def using Suc.IH by (intro mult_right_mono) simp_all
    finally have "(real (Suc n)) ^ n \<le> real (fact n) * (exp 1) ^ Suc n"
      by (simp add: algebra_simps)
    then have "real (Suc n) * (real (Suc n)) ^ n \<le> real (Suc n) * (real (fact n) * (exp 1) ^ Suc n)"
      by (intro mult_left_mono) simp_all
    then show ?thesis by (simp add: algebra_simps)
  qed
qed

lemma fact_upper_exp:
  "real (fact n) * (exp 1) ^ n \<le> (real (Suc n)) ^ Suc n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have step_up: "(real m) ^ Suc m * exp 1 \<le> (real (Suc m)) ^ Suc m" for m :: nat
  proof -
    define k where "k = Suc m"
    have k_pos: "0 < k" unfolding k_def by simp
    define Pm where "Pm = (real k) ^ k"
    have Pm_pos: "0 < Pm" using k_pos unfolding Pm_def by simp
    have "real m / real k = 1 + (- 1 / real k)"
      unfolding k_def by (simp add: field_simps)
    also have "\<dots> \<le> exp (- 1 / real k)"
      by (rule exp_ge_add_one_self)
    finally have "(real m / real k) ^ k \<le> (exp (- 1 / real k)) ^ k"
      by (intro power_mono) simp_all
    also have "\<dots> = exp (real k * (- 1 / real k))"
      by (rule exp_of_nat_mult[symmetric])
    also have "\<dots> = 1 / exp 1"
      using k_pos by (simp add: exp_minus')
    finally have "(real m) ^ k / Pm \<le> 1 / exp 1"
      unfolding Pm_def by (simp add: power_divide)
    with Pm_pos exp_gt_zero[of "1 :: real"] show ?thesis
      unfolding Pm_def k_def by (simp add: field_simps)
  qed
  have "real (fact (Suc n)) * (exp 1) ^ Suc n =
        (real (Suc n) * exp 1) * (real (fact n) * (exp 1) ^ n)"
    by (simp add: algebra_simps)
  also have "\<dots> \<le> (real (Suc n) * exp 1) * (real (Suc n)) ^ Suc n"
    using Suc.IH by (intro mult_left_mono) simp_all
  also have "\<dots> = (real (Suc n)) ^ Suc (Suc n) * exp 1"
    by (simp only: power_Suc mult_ac)
  also have "\<dots> \<le> (real (Suc (Suc n))) ^ Suc (Suc n)"
    by (rule step_up[of "Suc n"])
  finally show ?case .
qed

definition boxr :: "real \<Rightarrow> real" where "boxr x = x"

lemma boxr_pos [simp]: "0 < x \<Longrightarrow> 0 < boxr x" unfolding boxr_def by simp
lemma boxr_nn [simp]: "0 \<le> x \<Longrightarrow> 0 \<le> boxr x" unfolding boxr_def by simp
lemma boxr_nz [simp]: "x \<noteq> 0 \<Longrightarrow> boxr x \<noteq> 0" unfolding boxr_def by simp

lemma fact_lower_boxr: "(boxr (real n)) ^ n \<le> real (fact n) * (exp 1) ^ n"
  unfolding boxr_def by (rule fact_lower_exp)

lemma fact_upper_boxr:
  "real (fact n) * (exp 1) ^ n \<le> real (Suc n) * (boxr (real (Suc n))) ^ n"
proof -
  have "real (fact n) * (exp 1) ^ n \<le> (real (Suc n)) ^ Suc n"
    by (rule fact_upper_exp)
  also have "\<dots> = real (Suc n) * (boxr (real (Suc n))) ^ n"
    unfolding boxr_def by simp
  finally show ?thesis .
qed

lemma pow2_to_boxr: "m = c \<Longrightarrow> (2 :: real) ^ m = boxr 2 ^ c"
  unfolding boxr_def by simp

lemma inv2_to_boxr: "m = c \<Longrightarrow> (1 / 2 :: real) ^ m = boxr (1 / 2) ^ c"
  unfolding boxr_def by simp
lemma fact_le_dvd_nat:
  "a \<le> b \<Longrightarrow> (fact a :: nat) dvd fact b"
proof (induction b)
  case 0 then show ?case by simp
next
  case (Suc b)
  then consider "a = Suc b" | "a \<le> b" by linarith
  then show ?case
  proof cases
    case 1 then show ?thesis by simp
  next
    case 2
    from Suc.IH[OF 2] show ?thesis by simp
  qed
qed

lemma pow_le_inv2pow_block:
  fixes r :: real and m q k N :: nat
  assumes r0: "0 \<le> r" and r1: "r \<le> 1"
    and step: "r ^ m \<le> (1 / 2) ^ k"
    and n_ge: "m * q \<le> N"
  shows "r ^ N \<le> (1 / 2) ^ (k * q)"
proof -
  have "r ^ N \<le> r ^ (m * q)" using r0 r1 n_ge by (intro power_decreasing)
  also have "\<dots> = (r ^ m) ^ q" by (simp add: power_mult)
  also have "\<dots> \<le> ((1 / 2) ^ k) ^ q" using step r0 by (intro power_mono) simp_all
  also have "\<dots> = (1 / 2) ^ (k * q)" by (simp flip: power_mult)
  finally show ?thesis .
qed

lemma pow_le_inv2pow_qr:
  fixes r :: real and m q rem k kr N :: nat
  assumes r0: "0 \<le> r"
    and step1: "r ^ m \<le> (1 / 2) ^ k"
    and step2: "r ^ rem \<le> (1 / 2) ^ kr"
    and n_eq: "m * q + rem = N"
  shows "r ^ N \<le> (1 / 2) ^ (k * q + kr)"
proof -
  have "r ^ N = (r ^ m) ^ q * r ^ rem"
    unfolding n_eq[symmetric] by (simp add: power_add power_mult)
  also have "\<dots> \<le> ((1 / 2) ^ k) ^ q * (1 / 2) ^ kr"
    using step1 step2 r0 by (intro mult_mono power_mono) simp_all
  also have "\<dots> = (1 / 2) ^ (k * q + kr)"
    by (simp flip: power_mult power_add)
  finally show ?thesis .
qed

lemma pow_le_2pow_block:
  fixes r :: real and m q k N :: nat
  assumes r1: "1 \<le> r"
    and step: "r ^ m \<le> 2 ^ k"
    and n_le: "N \<le> m * q"
  shows "r ^ N \<le> (2 :: real) ^ (k * q)"
proof -
  have "r ^ N \<le> r ^ (m * q)" using r1 n_le by (intro power_increasing)
  also have "\<dots> = (r ^ m) ^ q" by (simp add: power_mult)
  also have "\<dots> \<le> ((2 :: real) ^ k) ^ q" using step r1 by (intro power_mono) simp_all
  also have "\<dots> = 2 ^ (k * q)" by (simp flip: power_mult)
  finally show ?thesis .
qed

lemma pow_le_2pow_qr:
  fixes r :: real and m q rem k kr N :: nat
  assumes r0: "0 \<le> r"
    and step1: "r ^ m \<le> 2 ^ k"
    and step2: "r ^ rem \<le> 2 ^ kr"
    and n_eq: "m * q + rem = N"
  shows "r ^ N \<le> (2 :: real) ^ (k * q + kr)"
proof -
  have "r ^ N = (r ^ m) ^ q * r ^ rem"
    unfolding n_eq[symmetric] by (simp add: power_add power_mult)
  also have "\<dots> \<le> ((2 :: real) ^ k) ^ q * 2 ^ kr"
    using step1 step2 r0 by (intro mult_mono power_mono) simp_all
  also have "\<dots> = 2 ^ (k * q + kr)"
    by (simp flip: power_mult power_add)
  finally show ?thesis .
qed

lemma pow2_cancel_half_gen:
  "((2 :: real) ^ a) * ((1 / 2) ^ (a + b)) = (1 / 2) ^ b"
proof (induction a)
  case 0 then show ?case by simp
next
  case (Suc a)
  have "((2 :: real) ^ Suc a) * ((1 / 2) ^ (Suc a + b)) =
        ((2 :: real) ^ a) * ((1 / 2) ^ (a + b))"
    by (simp add: field_simps)
  also have "\<dots> = (1 / 2) ^ b" by (rule Suc.IH)
  finally show ?case .
qed

lemma pow2_combine2:
  "a + b = d \<Longrightarrow> ((2 :: real) ^ a) * (2 ^ b) = 2 ^ d"
  by (auto simp: power_add)

lemma pow2_combine3:
  "a + b + c = d \<Longrightarrow> ((2 :: real) ^ a) * (2 ^ b) * (2 ^ c) = 2 ^ d"
  by (auto simp: power_add)

lemma pow2_mixed_2_2:
  assumes "c + d = (a + b) + rem"
  shows "((2 :: real) ^ a) * (2 ^ b) * ((1 / 2) ^ c) * ((1 / 2) ^ d) = (1 / 2) ^ rem"
proof -
  have s1: "((2 :: real) ^ a) * (2 ^ b) = 2 ^ (a + b)" by (simp flip: power_add)
  have s2: "((1 / 2 :: real) ^ c) * ((1 / 2) ^ d) = (1 / 2) ^ ((a + b) + rem)"
    using assms[symmetric] by (simp add: power_add)
  have "((2 :: real) ^ a) * (2 ^ b) * ((1 / 2) ^ c) * ((1 / 2) ^ d) =
        (((2 :: real) ^ a) * (2 ^ b)) * (((1 / 2) ^ c) * ((1 / 2) ^ d))"
    by (simp add: mult.assoc)
  also have "\<dots> = (1 / 2) ^ rem"
    unfolding s1 s2 by (rule pow2_cancel_half_gen)
  finally show ?thesis .
qed

lemma pow2_mixed_4_2:
  assumes "e + f = (a + b + c + d) + rem"
  shows "((2 :: real) ^ a) * (2 ^ b) * (2 ^ c) * (2 ^ d) * ((1 / 2) ^ e) * ((1 / 2) ^ f) = (1 / 2) ^ rem"
proof -
  have s1: "((2 :: real) ^ a) * (2 ^ b) * (2 ^ c) * (2 ^ d) = 2 ^ (a + b + c + d)"
    by (simp flip: power_add)
  have s2: "((1 / 2 :: real) ^ e) * ((1 / 2) ^ f) = (1 / 2) ^ ((a + b + c + d) + rem)"
    using assms[symmetric] by (simp add: power_add)
  have "((2 :: real) ^ a) * (2 ^ b) * (2 ^ c) * (2 ^ d) * ((1 / 2) ^ e) * ((1 / 2) ^ f) =
        (((2 :: real) ^ a) * (2 ^ b) * (2 ^ c) * (2 ^ d)) * (((1 / 2) ^ e) * ((1 / 2) ^ f))"
    by (simp add: mult.assoc)
  also have "\<dots> = (1 / 2) ^ rem"
    unfolding s1 s2 by (rule pow2_cancel_half_gen)
  finally show ?thesis .
qed

lemma real_pow2_ratio_bound:
  fixes X C :: real and e1 e2 r rem target :: nat
  assumes x0: "0 \<le> X" and c0: "0 \<le> C"
    and x_le: "X \<le> (2 :: real) ^ e1"
    and c_le: "C \<le> (1 / 2) ^ e2"
    and exp_eq: "e2 * r = e1 + rem"
    and target_lt: "target < rem"
  shows "X * C ^ r < (1 / 2) ^ target"
proof -
  have "C ^ r \<le> ((1 / 2) ^ e2) ^ r"
    using c_le c0 by (intro power_mono) simp_all
  also have "\<dots> = (1 / 2) ^ (e1 + rem)"
    by (simp add: exp_eq flip: power_mult)
  finally have cr_le: "C ^ r \<le> (1 / 2) ^ (e1 + rem)" .
  have "X * C ^ r \<le> ((2 :: real) ^ e1) * ((1 / 2) ^ (e1 + rem))"
    using x_le cr_le c0 by (intro mult_mono) simp_all
  also have "\<dots> = (1 / 2) ^ rem"
    by (rule pow2_cancel_half_gen)
  also have "\<dots> < (1 / 2) ^ target"
    using target_lt by (intro power_strict_decreasing) simp_all
  finally show ?thesis .
qed

lemma pow_split_2_2:
  assumes "a + b = c + d"
  shows "(x :: real) ^ a * x ^ b = x ^ c * x ^ d"
  using assms by (metis power_add)

lemma pow_split_4_4:
  assumes "a + b + c + d = e + f + g + h"
  shows "(x :: real) ^ a * x ^ b * x ^ c * x ^ d = x ^ e * x ^ f * x ^ g * x ^ h"
  using assms by (metis power_add)

locale block_16_4096_spectrum =
  fixes E_chi2 :: real
    and level_term :: "nat \<Rightarrow> real"
  assumes level_nonneg: "\<And>j. \<lbrakk>3 \<le> j; j < 4096\<rbrakk> \<Longrightarrow> 0 \<le> level_term j"
    and chi2_decomp_4096_B16:
      "E_chi2 \<le> (real (4096 - 3) * real (3 - 1) / 2) *
                (real (256 * 255) / real (4096 * 4093)) ^ 12 +
                (\<Sum>j = 3..4095. level_term j)"
    and lemma_B3_first_row:
      "\<And>j. \<lbrakk>3 \<le> j; j \<le> 2600\<rbrakk> \<Longrightarrow> level_term j \<le> b3_level_bound 4096 256 13 j"
    and lemma_B4_hook_content_1495:
      "\<And>j. \<lbrakk>2601 \<le> j; j \<le> 4095\<rbrakk> \<Longrightarrow>
           level_term j \<le> real (fact 4096) * (real (hc_three_row 256 1495 1495 1106) / real (fact 4096)) ^ 13"
begin

lemma pair_term_4096_B16_lt:
  "(real (4096 - 3) * real (3 - 1) / 2) * (real (256 * 255) / real (4096 * 4093)) ^ 12 < (1 / 2) ^ 84"
proof -
  have "(255::nat) ^ 12 * 2 ^ 84 < 16 ^ 12 * 4093 ^ 11" by simp
  then have "real ((255::nat) ^ 12 * 2 ^ 84) < real ((16::nat) ^ 12 * 4093 ^ 11)"
    by linarith
  then show ?thesis by (simp add: power_divide field_simps)
qed

lemma b3_level_step_ratio:
  assumes j_ge: "3 \<le> j" and j_lt: "j < 4095"
  shows "b3_level_bound 4096 256 13 (Suc j) =
         b3_level_bound 4096 256 13 j *
         ((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13"
proof -
  have c1: "real (4096 choose Suc j) = real (4096 choose j) * real (4096 - j) / real (Suc j)"
  proof -
    have "Suc j * (4096 choose Suc j) = (4096 - j) * (4096 choose j)"
      by (rule Suc_times_choose_eq)
    then have "real (Suc j) * real (4096 choose Suc j) = real (4096 - j) * real (4096 choose j)"
      by (metis of_nat_mult)
    then show ?thesis by (simp add: field_simps)
  qed
  have c2: "real ((254 + Suc j) choose Suc j) = real ((254 + j) choose j) * real (255 + j) / real (Suc j)"
  proof -
    define N where "N = 254 + j"
    have SN: "254 + Suc j = Suc N" and SN2: "255 + j = Suc N" unfolding N_def by simp_all
    have "Suc j * (Suc N choose Suc j) =
          Suc j * (N choose j) + Suc j * (N choose Suc j)"
      by (simp add: algebra_simps)
    also have "\<dots> = Suc j * (N choose j) + (N - j) * (N choose j)"
      unfolding Suc_times_choose_eq[of j N] ..
    also have "\<dots> = Suc N * (N choose j)"
      unfolding N_def by (simp add: algebra_simps)
    finally have "Suc j * ((254 + Suc j) choose Suc j) = (255 + j) * ((254 + j) choose j)"
      unfolding SN SN2 N_def .
    then have "real (Suc j) * real ((254 + Suc j) choose Suc j) = real (255 + j) * real ((254 + j) choose j)"
      by (metis of_nat_mult)
    then show ?thesis by (simp add: field_simps)
  qed
  have c3: "real (4095 choose Suc j) = real (4095 choose j) * real (4095 - j) / real (Suc j)"
  proof -
    have "Suc j * (4095 choose Suc j) = (4095 - j) * (4095 choose j)"
      by (rule Suc_times_choose_eq)
    then have "real (Suc j) * real (4095 choose Suc j) = real (4095 - j) * real (4095 choose j)"
      by (metis of_nat_mult)
    then show ?thesis by (simp add: field_simps)
  qed
  have pos_c3: "0 < real (4095 choose j)" "0 < real (4095 - j)"
    using j_lt by (simp_all add: zero_less_binomial_iff)
  have ratio_base:
    "real ((254 + Suc j) choose Suc j) / real (4095 choose Suc j) =
     (real ((254 + j) choose j) / real (4095 choose j)) * (real (255 + j) / real (4095 - j))"
  proof -
    define A where "A = real ((254 + j) choose j)"
    define B where "B = real (4095 choose j)"
    define U where "U = real (255 + j)"
    define V where "V = real (4095 - j)"
    define S where "S = real (Suc j)"
    have nz: "B \<noteq> 0" "V \<noteq> 0" "S \<noteq> 0" using pos_c3 by (simp_all add: B_def V_def S_def)
    have "(A * U / S) / (B * V / S) = (A / B) * (U / V)"
      using nz by (simp add: field_simps)
    then show ?thesis unfolding c2 c3 A_def B_def U_def V_def S_def .
  qed
  have ratio_13:
    "(real ((254 + Suc j) choose Suc j) / real (4095 choose Suc j)) ^ 13 =
     (real ((254 + j) choose j) / real (4095 choose j)) ^ 13 * (real (255 + j) / real (4095 - j)) ^ 13"
    by (simp only: ratio_base power_mult_distrib)
  have mass_step:
    "real ((4096 choose Suc j)\<^sup>2 * fact (Suc j)) =
     real ((4096 choose j)\<^sup>2 * fact j) * ((real (4096 - j))\<^sup>2 / real (Suc j))"
  proof -
    define X where "X = real (4096 choose j)"
    define Y where "Y = real (4096 - j)"
    define S where "S = real (Suc j)"
    define F where "F = real (fact j)"
    have S_nz: "S \<noteq> 0" unfolding S_def by simp
    have "real ((4096 choose Suc j)\<^sup>2 * fact (Suc j)) =
          (real (4096 choose Suc j))\<^sup>2 * (real (Suc j) * real (fact j))"
      by (simp add: algebra_simps)
    also have "\<dots> = (X * Y / S)\<^sup>2 * (S * F)"
      unfolding c1 X_def Y_def S_def F_def ..
    also have "\<dots> = (X\<^sup>2 * F) * (Y\<^sup>2 / S)"
      using S_nz by (simp add: power2_eq_square field_simps)
    also have "\<dots> = real ((4096 choose j)\<^sup>2 * fact j) * ((real (4096 - j))\<^sup>2 / real (Suc j))"
      unfolding X_def Y_def S_def F_def by simp
    finally show ?thesis .
  qed
  have b_suc: "b3_level_bound 4096 256 13 (Suc j) =
               real ((4096 choose Suc j)\<^sup>2 * fact (Suc j)) *
               (real ((254 + Suc j) choose Suc j) / real (4095 choose Suc j)) ^ 13"
    unfolding b3_level_bound_def by simp
  have b_j: "b3_level_bound 4096 256 13 j =
             real ((4096 choose j)\<^sup>2 * fact j) *
             (real ((254 + j) choose j) / real (4095 choose j)) ^ 13"
    unfolding b3_level_bound_def by simp
  show ?thesis
    unfolding b_suc b_j mass_step ratio_13 by (simp add: mult_ac)
qed

lemma b3_ratio_le_one_3_to_1207:
  assumes "3 \<le> j" "j \<le> 1207"
  shows "(4096 - j)\<^sup>2 * (255 + j) ^ 13 \<le> Suc j * (4095 - j) ^ 13"
proof (cases "j \<le> 773")
  case True then show ?thesis using assms(1) by (intro b3_box_le[of 3 j 773]) simp_all
next
  case False
  then have j1: "774 \<le> j" by linarith
  show ?thesis
  proof (cases "j \<le> 1154")
    case True then show ?thesis using j1 by (intro b3_box_le[of 774 j 1154]) simp_all
  next
    case False
    then have j2: "1155 \<le> j" by linarith
    show ?thesis
    proof (cases "j \<le> 1201")
      case True then show ?thesis using j2 by (intro b3_box_le[of 1155 j 1201]) simp_all
    next
      case False
      then have j3: "1202 \<le> j" by linarith
      show ?thesis using j3 assms(2) by (intro b3_box_le[of 1202 j 1207]) simp_all
    qed
  qed
qed

lemma b3_ratio_ge_one_1208_to_2599:
  assumes "1208 \<le> j" "j \<le> 2599"
  shows "Suc j * (4095 - j) ^ 13 \<le> (4096 - j)\<^sup>2 * (255 + j) ^ 13"
proof (cases "j \<le> 1209")
  case True then show ?thesis using assms(1) by (intro b3_box_ge[of 1208 j 1209]) simp_all
next
  case False
  then have j1: "1210 \<le> j" by linarith
  show ?thesis
  proof (cases "j \<le> 1227")
    case True then show ?thesis using j1 by (intro b3_box_ge[of 1210 j 1227]) simp_all
  next
    case False
    then have j2: "1228 \<le> j" by linarith
    show ?thesis
    proof (cases "j \<le> 1389")
      case True then show ?thesis using j2 by (intro b3_box_ge[of 1228 j 1389]) simp_all
    next
      case False
      then have j3: "1390 \<le> j" by linarith
      show ?thesis using j3 assms(2) by (intro b3_box_ge[of 1390 j 2599]) simp_all
    qed
  qed
qed

lemma b3_decreasing_3_to_1207:
  assumes "3 \<le> j" "j \<le> 1207"
  shows "b3_level_bound 4096 256 13 (Suc j) \<le> b3_level_bound 4096 256 13 j"
proof -
  have b_nonneg: "0 \<le> b3_level_bound 4096 256 13 j"
    unfolding b3_level_bound_def by simp
  have j_lt: "j < 4095" using assms by simp
  define Num where "Num = (real (4096 - j))\<^sup>2 * (real (255 + j)) ^ 13"
  define Den where "Den = real (Suc j) * (real (4095 - j)) ^ 13"
  have Den_pos: "0 < Den" using j_lt unfolding Den_def by simp
  from b3_ratio_le_one_3_to_1207[OF assms]
  have "real ((4096 - j)\<^sup>2 * (255 + j) ^ 13) \<le> real (Suc j * (4095 - j) ^ 13)"
    by linarith
  then have "Num \<le> Den" unfolding Num_def Den_def by (simp add: algebra_simps)
  with Den_pos have "Num / Den \<le> 1" by (simp add: field_simps)
  moreover have "((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13 = Num / Den"
    unfolding Num_def Den_def by (simp add: power_divide)
  ultimately have r_le: "((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13 \<le> 1"
    by simp
  have "b3_level_bound 4096 256 13 (Suc j) =
        b3_level_bound 4096 256 13 j *
        (((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13)"
    using b3_level_step_ratio[OF assms(1) j_lt] by (simp add: mult.assoc)
  also have "\<dots> \<le> b3_level_bound 4096 256 13 j * 1"
    by (rule mult_left_mono[OF r_le b_nonneg])
  finally show ?thesis by simp
qed

lemma b3_increasing_1208_to_2599:
  assumes "1208 \<le> j" "j \<le> 2599"
  shows "b3_level_bound 4096 256 13 j \<le> b3_level_bound 4096 256 13 (Suc j)"
proof -
  have b_nonneg: "0 \<le> b3_level_bound 4096 256 13 j"
    unfolding b3_level_bound_def by simp
  have j3: "3 \<le> j" and j_lt: "j < 4095" using assms by simp_all
  define Num where "Num = (real (4096 - j))\<^sup>2 * (real (255 + j)) ^ 13"
  define Den where "Den = real (Suc j) * (real (4095 - j)) ^ 13"
  have Den_pos: "0 < Den" using j_lt unfolding Den_def by simp
  from b3_ratio_ge_one_1208_to_2599[OF assms]
  have "real (Suc j * (4095 - j) ^ 13) \<le> real ((4096 - j)\<^sup>2 * (255 + j) ^ 13)"
    by linarith
  then have "Den \<le> Num" unfolding Num_def Den_def by (simp add: algebra_simps)
  with Den_pos have "1 \<le> Num / Den" by (simp add: field_simps)
  moreover have "((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13 = Num / Den"
    unfolding Num_def Den_def by (simp add: power_divide)
  ultimately have r_ge: "1 \<le> ((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13"
    by simp
  have "b3_level_bound 4096 256 13 j = b3_level_bound 4096 256 13 j * 1" by simp
  also have "\<dots> \<le> b3_level_bound 4096 256 13 j *
                   (((real (4096 - j))\<^sup>2 / real (Suc j)) * (real (255 + j) / real (4095 - j)) ^ 13)"
    by (rule mult_left_mono[OF r_ge b_nonneg])
  also have "\<dots> = b3_level_bound 4096 256 13 (Suc j)"
    using b3_level_step_ratio[OF j3 j_lt] by (simp add: mult.assoc)
  finally show ?thesis .
qed

lemma b3_le_at_4_on_4_to_1208:
  assumes "4 \<le> j" "j \<le> 1208"
  shows "b3_level_bound 4096 256 13 j \<le> b3_level_bound 4096 256 13 4"
  using assms(2) assms(1)
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases "Suc j = 4")
    case True then show ?thesis by simp
  next
    case False
    with Suc.prems have j4: "4 \<le> j" and j_le: "j \<le> 1207" by linarith+
    have "b3_level_bound 4096 256 13 (Suc j) \<le> b3_level_bound 4096 256 13 j"
      by (rule b3_decreasing_3_to_1207) (use j4 j_le in auto)
    also have "\<dots> \<le> b3_level_bound 4096 256 13 4"
      using Suc.IH j4 j_le by linarith
    finally show ?thesis .
  qed
qed

lemma b3_le_at_2600_on_1208_to_2600:
  assumes "1208 \<le> j" "j \<le> 2600"
  shows "b3_level_bound 4096 256 13 j \<le> b3_level_bound 4096 256 13 2600"
proof -
  define k where "k = 2600 - j"
  have j_eq: "j = 2600 - k" and k_le: "k \<le> 2600 - 1208"
    using assms unfolding k_def by linarith+
  from k_le have "b3_level_bound 4096 256 13 (2600 - k) \<le> b3_level_bound 4096 256 13 2600"
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have "1208 \<le> 2600 - Suc k" "2600 - Suc k \<le> 2599" and eq_s: "Suc (2600 - Suc k) = 2600 - k"
      using Suc.prems by linarith+
    have "b3_level_bound 4096 256 13 (2600 - Suc k) \<le> b3_level_bound 4096 256 13 (2600 - k)"
      using b3_increasing_1208_to_2599[OF \<open>1208 \<le> 2600 - Suc k\<close> \<open>2600 - Suc k \<le> 2599\<close>] eq_s by simp
    also have "\<dots> \<le> b3_level_bound 4096 256 13 2600"
      using Suc.IH Suc.prems by linarith
    finally show ?case .
  qed
  with j_eq show ?thesis by simp
qed

lemma b3_at_3_lt: "b3_level_bound 4096 256 13 3 < (1 / 2) ^ 86"
proof -
  have "6 * ((4096::nat) choose 3) = 6 * 11444858880"
   and "6 * ((257::nat) choose 3) = 6 * 2796160"
   and "6 * ((4095::nat) choose 3) = 6 * 11436476415"
    unfolding choose_3_eq by simp_all
  then have c1: "((4096::nat) choose 3) = 11444858880"
        and c2: "((257::nat) choose 3) = 2796160"
        and c3: "((4095::nat) choose 3) = 11436476415"
    by linarith+
  have f3: "fact (3::nat) = 6" by (simp add: eval_nat_numeral)
  have "((4096::nat) choose 3)\<^sup>2 * fact 3 * ((257 choose 3) ^ 13) * 2 ^ 86 < (4095 choose 3) ^ 13"
    unfolding c1 c2 c3 f3 by simp
  then have "real (((4096::nat) choose 3)\<^sup>2 * fact 3 * ((257 choose 3) ^ 13) * 2 ^ 86) <
             real ((4095 choose 3) ^ 13)"
    by linarith
  moreover have "0 < real ((4095::nat) choose 3)" by (simp add: zero_less_binomial_iff)
  ultimately show ?thesis
    unfolding b3_level_bound_def by (simp add: power_divide field_simps)
qed

lemma b3_at_4_lt: "b3_level_bound 4096 256 13 4 < (1 / 2) ^ 116"
proof -
  have "24 * ((4096::nat) choose 4) = 24 * 11710951848960"
   and "24 * ((258::nat) choose 4) = 24 * 180352320"
   and "24 * ((4095::nat) choose 4) = 24 * 11699515372545"
    unfolding choose_4_eq by simp_all
  then have c1: "((4096::nat) choose 4) = 11710951848960"
        and c2: "((258::nat) choose 4) = 180352320"
        and c3: "((4095::nat) choose 4) = 11699515372545"
    by linarith+
  have f4: "fact (4::nat) = 24" by (simp add: eval_nat_numeral)
  have "((4096::nat) choose 4)\<^sup>2 * fact 4 * ((258 choose 4) ^ 13) * 2 ^ 116 < (4095 choose 4) ^ 13"
    unfolding c1 c2 c3 f4 by simp
  then have "real (((4096::nat) choose 4)\<^sup>2 * fact 4 * ((258 choose 4) ^ 13) * 2 ^ 116) <
             real ((4095 choose 4) ^ 13)"
    by linarith
  moreover have "0 < real ((4095::nat) choose 4)" by (simp add: zero_less_binomial_iff)
  ultimately show ?thesis
    unfolding b3_level_bound_def by (simp add: power_divide field_simps)
qed

lemma b3_at_2600_lt: "b3_level_bound 4096 256 13 2600 < (1 / 2) ^ 116"
proof -
  define X where "X = real (((4096::nat) choose 2600)\<^sup>2 * fact 2600)"
  define C where "C = real ((2854::nat) choose 2600) / real ((4095::nat) choose 2600)"
  have X_nn: "0 \<le> X" and C_nn: "0 \<le> C" unfolding X_def C_def by simp_all
  have eq_b: "b3_level_bound 4096 256 13 2600 = X * C ^ 13"
    unfolding b3_level_bound_def X_def C_def by simp

  have X_le: "X \<le> boxr 2 ^ 33566"
  proof -
    have bf: "(fact 2600 :: nat) * fact 1496 * (4096 choose 2600) = fact 4096"
      using binomial_fact_lemma[of 2600 4096] by simp
    then have "(real ((fact 2600 :: nat) * fact 1496 * (4096 choose 2600)))\<^sup>2 = (real (fact 4096 :: nat))\<^sup>2"
      by metis
    then have x_id:
      "X * ((real (fact 1496 :: nat))\<^sup>2 * real (fact 2600 :: nat)) = (real (fact 4096 :: nat))\<^sup>2"
      unfolding X_def by (simp add: power2_eq_square algebra_simps)

    define E where "E = exp (1 :: real)"
    have E_pos: "0 < E" and E_lo: "boxr (271 / 100) \<le> E"
      unfolding E_def boxr_def using exp1_bounds by simp_all
    have e_split: "E ^ 4096 * E ^ 4096 = E ^ 1496 * E ^ 1496 * E ^ 2600 * E ^ 2600"
      by (simp flip: power_add)

    define Den where "Den = (real (fact 1496 :: nat) * E ^ 1496)\<^sup>2 * (real (fact 2600 :: nat) * E ^ 2600) * E ^ 2600"
    have Den_pos: "0 < Den" using E_pos unfolding Den_def by simp
    have "X * Den = (X * ((real (fact 1496 :: nat))\<^sup>2 * real (fact 2600 :: nat))) * (E ^ 1496 * E ^ 1496 * E ^ 2600 * E ^ 2600)"
      unfolding Den_def by (simp add: power2_eq_square mult_ac)
    also have "\<dots> = (real (fact 4096 :: nat) * E ^ 4096)\<^sup>2"
      unfolding x_id e_split[symmetric] by (simp add: power2_eq_square mult_ac)
    also have "\<dots> \<le> (4097 * (boxr 4097) ^ 4096)\<^sup>2"
      using fact_upper_boxr[of 4096] E_pos unfolding E_def by (intro power_mono) simp_all
    also have "\<dots> = 4097\<^sup>2 * ((boxr 4097) ^ 4096)\<^sup>2"
      by (simp only: power_mult_distrib)
    also have "((boxr 4097) ^ 4096)\<^sup>2 = (boxr 4097) ^ 2992 * (((boxr 4097)\<^sup>2) ^ 2600)"
    proof -
      have "((boxr 4097) ^ 4096)\<^sup>2 = (boxr 4097) ^ 8192"
        by (simp flip: power_mult)
      also have "\<dots> = (boxr 4097) ^ 2992 * (boxr 4097) ^ 5200"
        by (simp flip: power_add)
      also have "(boxr 4097) ^ 5200 = ((boxr 4097)\<^sup>2) ^ 2600"
        by (simp flip: power_mult)
      finally show ?thesis .
    qed
    finally have num_bound: "X * Den \<le> 4097\<^sup>2 * (boxr 4097) ^ 2992 * (((boxr 4097)\<^sup>2) ^ 2600)"
      by (simp add: mult_ac)

    define Low where "Low = (boxr 1496) ^ 2992 * ((boxr 2600 * boxr (271 / 100)) ^ 2600)"
    have Low_pos: "0 < Low" unfolding Low_def by simp
    have f1496_lo: "((boxr 1496) ^ 1496)\<^sup>2 \<le> (real (fact 1496 :: nat) * E ^ 1496)\<^sup>2"
      using fact_lower_boxr[of 1496] unfolding E_def by (intro power_mono) simp_all
    have "Low = ((boxr 1496) ^ 1496)\<^sup>2 * ((boxr 2600) ^ 2600) * ((boxr (271 / 100)) ^ 2600)"
      unfolding Low_def by (simp add: power_mult_distrib mult.assoc flip: power_mult)
    also have "\<dots> \<le> (real (fact 1496 :: nat) * E ^ 1496)\<^sup>2 * (real (fact 2600 :: nat) * E ^ 2600) * (E ^ 2600)"
      using f1496_lo fact_lower_boxr[of 2600] power_mono[OF E_lo, of 2600]
      unfolding E_def by (intro mult_mono) simp_all
    finally have Low_le_Den: "Low \<le> Den" unfolding Den_def .

    have "X * Low \<le> X * Den" using X_nn Low_le_Den by (intro mult_left_mono)
    with num_bound have "X * Low \<le> 4097\<^sup>2 * (boxr 4097) ^ 2992 * (((boxr 4097)\<^sup>2) ^ 2600)" by linarith
    with Low_pos have "X \<le> (4097\<^sup>2 * (boxr 4097) ^ 2992 * (((boxr 4097)\<^sup>2) ^ 2600)) / Low"
      by (simp add: field_simps)
    also have "\<dots> = 4097\<^sup>2 * (boxr 4097 / boxr 1496) ^ 2992 * (((boxr 4097)\<^sup>2 / (boxr 2600 * boxr (271 / 100))) ^ 2600)"
      unfolding Low_def by (simp add: power_divide field_simps)
    also have "\<dots> \<le> (boxr 2 ^ 25) * (boxr 2 ^ 4352) * (boxr 2 ^ 29189)"
    proof -
      have p0: "(4097\<^sup>2 :: real) \<le> boxr 2 ^ 25" unfolding boxr_def by simp
      have "(boxr 4097 / boxr 1496) ^ 2992 \<le> (2 :: real) ^ (16 * 272)"
        by (rule pow_le_2pow_block[of "boxr 4097 / boxr 1496" 11 16 2992 272])
           (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr 2 ^ 4352"
        by (rule pow2_to_boxr) simp
      finally have p1: "(boxr 4097 / boxr 1496) ^ 2992 \<le> boxr 2 ^ 4352" .
      have "((boxr 4097)\<^sup>2 / (boxr 2600 * boxr (271 / 100))) \<le> boxr 2383"
        unfolding boxr_def by simp
      then have "(((boxr 4097)\<^sup>2 / (boxr 2600 * boxr (271 / 100)))) ^ 2600 \<le> (boxr 2383) ^ 2600"
        by (intro power_mono) simp_all
      also have "\<dots> \<le> (2 :: real) ^ (101 * 289)"
        by (rule pow_le_2pow_block[of "boxr 2383" 9 101 2600 289]) (simp_all add: boxr_def)
      also have "\<dots> = boxr 2 ^ 29189"
        by (rule pow2_to_boxr) simp
      finally have p2: "(((boxr 4097)\<^sup>2 / (boxr 2600 * boxr (271 / 100)))) ^ 2600 \<le> boxr 2 ^ 29189" .
      show ?thesis using p0 p1 p2 by (intro mult_mono) simp_all
    qed
    also have "\<dots> = boxr 2 ^ 33566"
      by (simp flip: power_add)
    finally show ?thesis .
  qed

  have C_le: "C \<le> boxr (1 / 2) ^ 2607"
  proof -
    have bf1: "(fact 2600 :: nat) * fact 254 * (2854 choose 2600) = fact 2854"
      using binomial_fact_lemma[of 2600 2854] by simp
    have bf2: "(fact 2600 :: nat) * fact 1495 * (4095 choose 2600) = fact 4095"
      using binomial_fact_lemma[of 2600 4095] by simp
    have c4095_pos: "0 < real ((4095::nat) choose 2600)" by (simp add: zero_less_binomial_iff)
    have f2600_pos: "0 < real (fact 2600 :: nat)" by simp
    have "real (fact 2600 :: nat) * (C * (real (fact 254 :: nat) * real (fact 4095 :: nat))) =
          real (fact 2600 :: nat) * (real (fact 2854 :: nat) * real (fact 1495 :: nat))"
    proof -
      from arg_cong[OF bf1, of real] have r1:
        "real (fact 2600 :: nat) * real (fact 254 :: nat) * real ((2854::nat) choose 2600) = real (fact 2854 :: nat)"
        by (simp only: of_nat_mult)
      from arg_cong[OF bf2, of real] have r2:
        "real (fact 2600 :: nat) * real (fact 1495 :: nat) * real ((4095::nat) choose 2600) = real (fact 4095 :: nat)"
        by (simp only: of_nat_mult)
      show ?thesis unfolding C_def using c4095_pos r1[symmetric] r2[symmetric]
        by (simp add: field_simps)
    qed
    with f2600_pos have c_id:
      "C * (real (fact 254 :: nat) * real (fact 4095 :: nat)) =
       real (fact 2854 :: nat) * real (fact 1495 :: nat)"
      by simp

    define E where "E = exp (1 :: real)"
    have E_pos: "0 < E"
      unfolding E_def using exp_gt_zero by simp
    have e_split: "E ^ 254 * E ^ 4095 = E ^ 2854 * E ^ 1495"
      by (simp flip: power_add)

    define Den where "Den = (real (fact 254 :: nat) * E ^ 254) * (real (fact 4095 :: nat) * E ^ 4095)"
    have Den_pos: "0 < Den" using E_pos unfolding Den_def by simp
    have "C * Den = (C * (real (fact 254 :: nat) * real (fact 4095 :: nat))) * (E ^ 254 * E ^ 4095)"
      unfolding Den_def by (simp add: mult_ac)
    also have "\<dots> = (real (fact 2854 :: nat) * E ^ 2854) * (real (fact 1495 :: nat) * E ^ 1495)"
      unfolding c_id e_split by (simp add: mult_ac)
    also have "\<dots> \<le> (2855 * (boxr 2855) ^ 2854) * (1496 * (boxr 1496) ^ 1495)"
      by (rule mult_mono) (use fact_upper_boxr[of 2854] fact_upper_boxr[of 1495] in \<open>simp_all add: E_def\<close>)
    also have "\<dots> = (2855 * 1496) * (boxr 2855) ^ 2854 * (boxr 1496) ^ 1495"
      by (simp add: mult_ac)
    finally have num_le: "C * Den \<le> (2855 * 1496) * (boxr 2855) ^ 2854 * (boxr 1496) ^ 1495" .

    define Low where "Low = (boxr 254) ^ 254 * (boxr 4095) ^ 4095"
    have Low_pos: "0 < Low" unfolding Low_def by simp
    have Low_le_Den: "Low \<le> Den"
      unfolding Low_def Den_def E_def
      using fact_lower_boxr[of 254] fact_lower_boxr[of 4095]
      by (intro mult_mono) simp_all
    have p4095: "(boxr 4095) ^ 254 * (boxr 4095) ^ 4095 =
                 (boxr 4095) ^ 2854 * (boxr 4095) ^ 1495"
      by (simp flip: power_add)
    have Low_rw: "Low = ((boxr 254 / boxr 4095) ^ 254) * ((boxr 4095) ^ 2854 * (boxr 4095) ^ 1495)"
      unfolding Low_def p4095[symmetric] by (simp add: power_divide field_simps)

    have "C * Low \<le> C * Den" using C_nn Low_le_Den by (intro mult_left_mono)
    with num_le have "C * Low \<le> (2855 * 1496) * (boxr 2855) ^ 2854 * (boxr 1496) ^ 1495" by linarith
    with Low_pos have "C \<le> ((2855 * 1496) * (boxr 2855) ^ 2854 * (boxr 1496) ^ 1495) / Low"
      by (simp add: field_simps)
    also have "\<dots> = (2855 * 1496) * (boxr 4095 / boxr 254) ^ 254 * (boxr 2855 / boxr 4095) ^ 2854 * (boxr 1496 / boxr 4095) ^ 1495"
      unfolding Low_rw by (simp add: power_divide field_simps)
    also have "\<dots> \<le> (boxr 2 ^ 23) * (boxr 2 ^ 1024) * (boxr (1 / 2) ^ 1484) * (boxr (1 / 2) ^ 2170)"
    proof -
      have q0: "(2855 * 1496 :: real) \<le> boxr 2 ^ 23" unfolding boxr_def by simp
      have "(boxr 4095 / boxr 254) ^ 254 \<le> (2 :: real) ^ (129 * 7 + 121)"
        by (rule pow_le_2pow_qr[of "boxr 4095 / boxr 254" 32 129 30 121 7 254]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr 2 ^ 1024" by (rule pow2_to_boxr) simp
      finally have q1: "(boxr 4095 / boxr 254) ^ 254 \<le> boxr 2 ^ 1024" .
      have "(boxr 2855 / boxr 4095) ^ 2854 \<le> (1 / 2) ^ (13 * 114 + 2)"
        by (rule pow_le_inv2pow_qr[of "boxr 2855 / boxr 4095" 25 13 4 2 114 2854]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr (1 / 2) ^ 1484" by (rule inv2_to_boxr) simp
      finally have q2: "(boxr 2855 / boxr 4095) ^ 2854 \<le> boxr (1 / 2) ^ 1484" .
      have "(boxr 1496 / boxr 4095) ^ 1495 \<le> (1 / 2) ^ (45 * 48 + 10)"
        by (rule pow_le_inv2pow_qr[of "boxr 1496 / boxr 4095" 31 45 7 10 48 1495]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr (1 / 2) ^ 2170" by (rule inv2_to_boxr) simp
      finally have q3: "(boxr 1496 / boxr 4095) ^ 1495 \<le> boxr (1 / 2) ^ 2170" .
      show ?thesis using q0 q1 q2 q3 by (intro mult_mono) simp_all
    qed
    also have "\<dots> = boxr (1 / 2) ^ 2607"
      unfolding boxr_def by (rule pow2_mixed_2_2) simp
    finally show ?thesis .
  qed

  from X_le C_le have X_le': "X \<le> (2 :: real) ^ 33566" and C_le': "C \<le> (1 / 2) ^ 2607"
    unfolding boxr_def .
  show ?thesis unfolding eq_b
    by (rule real_pow2_ratio_bound[where rem = 325, OF X_nn C_nn X_le' C_le']) simp_all
qed

lemma b4_tail_1495_lt:
  "real (fact 4096) * (real (hc_three_row 256 1495 1495 1106) / real (fact 4096)) ^ 13 < (1 / 2) ^ 116"
proof -
  define F where "F = real (fact 4096 :: nat)"
  define R where "R = real (hc_three_row 256 1495 1495 1106) / real (fact 4096 :: nat)"
  have F_nn: "0 \<le> F" and F_pos: "0 < F" and R_nn: "0 \<le> R"
    unfolding F_def R_def by simp_all

  define E where "E = exp (1 :: real)"
  have E_pos: "0 < E" and E_lo: "boxr (271 / 100) \<le> E"
    unfolding E_def boxr_def using exp1_bounds by simp_all

  have F_le: "F \<le> boxr 2 ^ 43277"
  proof -
    define E4 where "E4 = E ^ 4096"
    have E4_pos: "0 < E4" using E_pos unfolding E4_def by simp
    have lo_e4: "(boxr (271 / 100)) ^ 4096 \<le> E4"
      unfolding E4_def using E_lo by (intro power_mono) simp_all
    have "F * ((boxr (271 / 100)) ^ 4096) \<le> F * E4"
      using F_nn lo_e4 by (intro mult_left_mono)
    also have "\<dots> \<le> 4097 * (boxr 4097) ^ 4096"
      using fact_upper_boxr[of 4096] unfolding F_def E4_def E_def by simp
    finally have "F * ((boxr (271 / 100)) ^ 4096) \<le> 4097 * (boxr 4097) ^ 4096" .
    moreover have "0 < (boxr (271 / 100)) ^ 4096" by simp
    ultimately have "F \<le> (4097 * (boxr 4097) ^ 4096) / ((boxr (271 / 100)) ^ 4096)"
      by (simp add: field_simps)
    also have "\<dots> = 4097 * (boxr 4097 / boxr (271 / 100)) ^ 4096"
      by (simp add: power_divide)
    also have "\<dots> \<le> (boxr 2 ^ 13) * (boxr 2 ^ 43264)"
    proof -
      have p0: "(4097 :: real) \<le> boxr 2 ^ 13" unfolding boxr_def by simp
      have "(boxr 4097 / boxr (271 / 100)) \<le> boxr 1512" unfolding boxr_def by simp
      then have "(boxr 4097 / boxr (271 / 100)) ^ 4096 \<le> (boxr 1512) ^ 4096"
        by (intro power_mono) simp_all
      also have "\<dots> \<le> (2 :: real) ^ (169 * 256)"
        by (rule pow_le_2pow_block[of "boxr 1512" 16 169 4096 256]) (simp_all add: boxr_def)
      also have "\<dots> = boxr 2 ^ 43264"
        by (rule pow2_to_boxr) simp
      finally show ?thesis using p0 by (intro mult_mono) simp_all
    qed
    also have "\<dots> = boxr 2 ^ 43277"
      by (simp flip: power_add)
    finally show ?thesis .
  qed

  have R_le: "R \<le> boxr (1 / 2) ^ 3343"
  proof -
    have hc_prod: "hc_three_row 256 1495 1495 1106 * (fact 255 * fact 254 * fact 253) =
                   (fact 1750 :: nat) * fact 1749 * fact 1359"
    proof -
      have d1: "(fact 255 :: nat) dvd fact 1750"
       and d2: "(fact 254 :: nat) dvd fact 1749"
       and d3: "(fact 253 :: nat) dvd fact 1359"
        by (intro fact_le_dvd_nat; simp)+
      have eq_hc: "hc_three_row 256 1495 1495 1106 =
                   (fact 1750 div fact 255) * (fact 1749 div fact 254) * (fact 1359 div fact 253)"
        unfolding hc_three_row_def by simp
      from d1 d2 d3 show ?thesis unfolding eq_hc by (elim dvdE) (simp add: mult_ac)
    qed
    have "real (hc_three_row 256 1495 1495 1106 * (fact 255 * fact 254 * fact 253)) =
          real ((fact 1750 :: nat) * fact 1749 * fact 1359)"
      unfolding hc_prod ..
    then have "real (hc_three_row 256 1495 1495 1106) *
               (real (fact 255 :: nat) * real (fact 254 :: nat) * real (fact 253 :: nat)) =
               real (fact 1750 :: nat) * real (fact 1749 :: nat) * real (fact 1359 :: nat)"
      by (simp only: of_nat_mult)
    with F_pos have r_id:
      "R * (real (fact 255 :: nat) * real (fact 254 :: nat) * real (fact 253 :: nat) * real (fact 4096 :: nat)) =
       real (fact 1750 :: nat) * real (fact 1749 :: nat) * real (fact 1359 :: nat)"
      unfolding R_def F_def by (simp add: field_simps)

    have e_split: "E ^ 255 * E ^ 254 * E ^ 253 * E ^ 4096 = E ^ 1750 * E ^ 1749 * E ^ 1359"
      by (simp flip: power_add)

    define Den where "Den = (real (fact 255 :: nat) * E ^ 255) * (real (fact 254 :: nat) * E ^ 254) *
                            (real (fact 253 :: nat) * E ^ 253) * (real (fact 4096 :: nat) * E ^ 4096)"
    have Den_pos: "0 < Den" using E_pos unfolding Den_def by simp
    have "R * Den = (R * (real (fact 255 :: nat) * real (fact 254 :: nat) * real (fact 253 :: nat) * real (fact 4096 :: nat))) *
                    (E ^ 255 * E ^ 254 * E ^ 253 * E ^ 4096)"
      unfolding Den_def by (simp add: mult_ac)
    also have "\<dots> = (real (fact 1750 :: nat) * E ^ 1750) * (real (fact 1749 :: nat) * E ^ 1749) *
                    (real (fact 1359 :: nat) * E ^ 1359)"
      unfolding r_id e_split by (simp add: mult_ac)
    also have "\<dots> \<le> (1751 * (boxr 1751) ^ 1750) * (1750 * (boxr 1750) ^ 1749) * (1360 * (boxr 1360) ^ 1359)"
      by (rule mult_mono, rule mult_mono)
         (use fact_upper_boxr[of 1750] fact_upper_boxr[of 1749] fact_upper_boxr[of 1359] in \<open>simp_all add: E_def\<close>)
    also have "\<dots> \<le> (1751 * (boxr 1751) ^ 1750) * (1750 * (boxr 1751) ^ 1749) * (1360 * (boxr 1360) ^ 1359)"
    proof -
      have "boxr 1750 \<le> boxr 1751" unfolding boxr_def by simp
      then have "(boxr 1750) ^ 1749 \<le> (boxr 1751) ^ 1749" by (intro power_mono) simp_all
      then show ?thesis by (intro mult_mono) simp_all
    qed
    also have "\<dots> = (1751 * 1750 * 1360) * (boxr 1751) ^ 3499 * (boxr 1360) ^ 1359"
    proof -
      have s_pow: "(boxr 1751) ^ 1750 * (boxr 1751) ^ 1749 = (boxr 1751) ^ 3499"
        by (simp flip: power_add)
      have "(1751 * (boxr 1751) ^ 1750) * (1750 * (boxr 1751) ^ 1749) * (1360 * (boxr 1360) ^ 1359) =
            (1751 * 1750 * 1360) * ((boxr 1751) ^ 1750 * (boxr 1751) ^ 1749) * (boxr 1360) ^ 1359"
        by (simp add: mult_ac)
      then show ?thesis unfolding s_pow by (simp add: mult_ac)
    qed
    finally have num_le: "R * Den \<le> (1751 * 1750 * 1360) * (boxr 1751) ^ 3499 * (boxr 1360) ^ 1359" .

    define Low where "Low = (boxr 255) ^ 255 * (boxr 254) ^ 254 * (boxr 253) ^ 253 * (boxr 4096) ^ 4096"
    have Low_pos: "0 < Low" unfolding Low_def by simp
    have Low_le_Den: "Low \<le> Den"
      unfolding Low_def Den_def E_def
      using fact_lower_boxr[of 255] fact_lower_boxr[of 254] fact_lower_boxr[of 253] fact_lower_boxr[of 4096]
      by (intro mult_mono) simp_all
    have p4096: "(boxr 4096) ^ 255 * (boxr 4096) ^ 254 * (boxr 4096) ^ 253 * (boxr 4096) ^ 4096 =
                 (boxr 4096) ^ 3499 * (boxr 4096) ^ 1359"
      by (simp flip: power_add)
    have Low_rw: "Low = (boxr 255 / boxr 4096) ^ 255 * (boxr 254 / boxr 4096) ^ 254 * (boxr 253 / boxr 4096) ^ 253 *
                        ((boxr 4096) ^ 3499 * (boxr 4096) ^ 1359)"
      unfolding Low_def p4096[symmetric] by (simp add: power_divide field_simps)

    have "R * Low \<le> R * Den" using R_nn Low_le_Den by (intro mult_left_mono)
    with num_le have "R * Low \<le> (1751 * 1750 * 1360) * (boxr 1751) ^ 3499 * (boxr 1360) ^ 1359" by linarith
    with Low_pos have "R \<le> ((1751 * 1750 * 1360) * (boxr 1751) ^ 3499 * (boxr 1360) ^ 1359) / Low"
      by (simp add: field_simps)
    also have "\<dots> = (1751 * 1750 * 1360) * (boxr 4096 / boxr 255) ^ 255 * (boxr 4096 / boxr 254) ^ 254 * (boxr 4096 / boxr 253) ^ 253 *
                    (boxr 1751 / boxr 4096) ^ 3499 * (boxr 1360 / boxr 4096) ^ 1359"
      unfolding Low_rw by (simp add: power_divide field_simps)
    also have "\<dots> \<le> (boxr 2 ^ 32) * (boxr 2 ^ 1028) * (boxr 2 ^ 1024) * (boxr 2 ^ 1020) *
                    (boxr (1 / 2) ^ 4289) * (boxr (1 / 2) ^ 2158)"
    proof -
      have q0: "(1751 * 1750 * 1360 :: real) \<le> boxr 2 ^ 32" unfolding boxr_def by simp
      have "(boxr 4096 / boxr 255) ^ 255 \<le> (2 :: real) ^ (129 * 7 + 125)"
        by (rule pow_le_2pow_qr[of "boxr 4096 / boxr 255" 32 129 31 125 7 255]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr 2 ^ 1028" by (rule pow2_to_boxr) simp
      finally have q1: "(boxr 4096 / boxr 255) ^ 255 \<le> boxr 2 ^ 1028" .
      have "(boxr 4096 / boxr 254) ^ 254 \<le> (2 :: real) ^ (129 * 7 + 121)"
        by (rule pow_le_2pow_qr[of "boxr 4096 / boxr 254" 32 129 30 121 7 254]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr 2 ^ 1024" by (rule pow2_to_boxr) simp
      finally have q2: "(boxr 4096 / boxr 254) ^ 254 \<le> boxr 2 ^ 1024" .
      have "(boxr 4096 / boxr 253) ^ 253 \<le> (2 :: real) ^ (129 * 7 + 117)"
        by (rule pow_le_2pow_qr[of "boxr 4096 / boxr 253" 32 129 29 117 7 253]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr 2 ^ 1020" by (rule pow2_to_boxr) simp
      finally have q3: "(boxr 4096 / boxr 253) ^ 253 \<le> boxr 2 ^ 1020" .
      have "(boxr 1751 / boxr 4096) ^ 3499 \<le> (1 / 2) ^ (38 * 112 + 33)"
        by (rule pow_le_inv2pow_qr[of "boxr 1751 / boxr 4096" 31 38 27 33 112 3499]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr (1 / 2) ^ 4289" by (rule inv2_to_boxr) simp
      finally have q4: "(boxr 1751 / boxr 4096) ^ 3499 \<le> boxr (1 / 2) ^ 4289" .
      have "(boxr 1360 / boxr 4096) ^ 1359 \<le> (1 / 2) ^ (27 * 79 + 25)"
        by (rule pow_le_inv2pow_qr[of "boxr 1360 / boxr 4096" 17 27 16 25 79 1359]) (simp_all add: boxr_def power_divide)
      also have "\<dots> = boxr (1 / 2) ^ 2158" by (rule inv2_to_boxr) simp
      finally have q5: "(boxr 1360 / boxr 4096) ^ 1359 \<le> boxr (1 / 2) ^ 2158" .
      show ?thesis using q0 q1 q2 q3 q4 q5 by (intro mult_mono) simp_all
    qed
    also have "\<dots> = boxr (1 / 2) ^ 3343"
      unfolding boxr_def by (rule pow2_mixed_4_2) simp
    finally show ?thesis .
  qed

  from F_le R_le have F_le': "F \<le> (2 :: real) ^ 43277" and R_le': "R \<le> (1 / 2) ^ 3343"
    unfolding boxr_def .
  have eq_f: "real (fact 4096) * (real (hc_three_row 256 1495 1495 1106) / real (fact 4096)) ^ 13 = F * R ^ 13"
    unfolding F_def R_def by simp
  show ?thesis unfolding eq_f
    by (rule real_pow2_ratio_bound[where rem = 182, OF F_nn R_nn F_le' R_le']) simp_all
qed

theorem theorem_B2_15_layer_4096_B16_chi2:
  "E_chi2 < (1 / 2) ^ 83"
  "E_chi2 \<le> (1 / 2) ^ 78"
proof -
  have level_4_4095: "level_term j \<le> (1 / 2) ^ 116" if "4 \<le> j" "j \<le> 4095" for j
  proof (cases "j \<le> 1208")
    case True
    have j3: "3 \<le> j" and j2600: "j \<le> 2600" using that(1) True by linarith+
    have "level_term j \<le> b3_level_bound 4096 256 13 j"
      by (rule lemma_B3_first_row[OF j3 j2600])
    also have "\<dots> \<le> b3_level_bound 4096 256 13 4"
      by (rule b3_le_at_4_on_4_to_1208[OF that(1) True])
    also have "\<dots> \<le> (1 / 2) ^ 116" using b3_at_4_lt by linarith
    finally show ?thesis .
  next
    case False
    then have j1208: "1208 \<le> j" by linarith
    show ?thesis
    proof (cases "j \<le> 2600")
      case True
      have j3: "3 \<le> j" using that(1) by linarith
      have "level_term j \<le> b3_level_bound 4096 256 13 j"
        by (rule lemma_B3_first_row[OF j3 True])
      also have "\<dots> \<le> b3_level_bound 4096 256 13 2600"
        by (rule b3_le_at_2600_on_1208_to_2600[OF j1208 True])
      also have "\<dots> \<le> (1 / 2) ^ 116" using b3_at_2600_lt by linarith
      finally show ?thesis .
    next
      case False
      then have j2601: "2601 \<le> j" by linarith
      have "level_term j \<le> real (fact 4096) * (real (hc_three_row 256 1495 1495 1106) / real (fact 4096)) ^ 13"
        by (rule lemma_B4_hook_content_1495[OF j2601 that(2)])
      also have "\<dots> \<le> (1 / 2) ^ 116" using b4_tail_1495_lt by linarith
      finally show ?thesis .
    qed
  qed
  have split_sum: "(\<Sum>j = 3..4095. level_term j) = level_term 3 + (\<Sum>j = 4..4095. level_term j)"
    by (subst sum.atLeast_Suc_atMost) simp_all
  have l3: "level_term 3 < (1 / 2) ^ 86"
    using lemma_B3_first_row[of 3] b3_at_3_lt by linarith
  have rest_le: "(\<Sum>j = 4..4095. level_term j) \<le> 4092 * ((1 / 2) ^ 116)"
  proof -
    have "(\<Sum>j = 4..4095. level_term j) \<le> (\<Sum>j = (4::nat)..4095. (1 / 2 :: real) ^ 116)"
      by (intro sum_mono level_4_4095) auto
    then show ?thesis by simp
  qed
  have "E_chi2 < (1 / 2) ^ 84 + (1 / 2) ^ 86 + 4092 * ((1 / 2) ^ 116)"
    using chi2_decomp_4096_B16 pair_term_4096_B16_lt split_sum l3 rest_le by linarith
  also have "\<dots> < (1 / 2) ^ 83" by (simp add: power_divide field_simps)
  finally show "E_chi2 < (1 / 2) ^ 83" .
  also have "(1 / 2 :: real) ^ 83 \<le> (1 / 2) ^ 78" by (simp add: power_divide field_simps)
  finally show "E_chi2 \<le> (1 / 2) ^ 78" by linarith
qed

corollary theorem_B2_15_layer_4096_B16_tv:
  fixes T :: "'t::finite pmf" and P :: "'t \<Rightarrow> 'g::finite pmf"
  assumes eq_chi2: "measure_pmf.expectation T (\<lambda>\<tau>. chi2_pmf_unif (P \<tau>)) = E_chi2"
  shows "measure_pmf.expectation T (\<lambda>\<tau>. tv_pmf_unif (P \<tau>)) \<le> (1 / 2) ^ 40"
proof -
  define u where "u = (1 / 2 :: real) ^ 39"
  have u_nn: "0 \<le> u" unfolding u_def by simp
  have u_sq: "(1 / 2 :: real) ^ 78 = u\<^sup>2" unfolding u_def by (simp add: power2_eq_square)
  have "measure_pmf.expectation T (\<lambda>\<tau>. tv_pmf_unif (P \<tau>)) \<le> (1 / 2) * sqrt E_chi2"
    using expected_conditioned_tv_le_chi2[of T P] eq_chi2 by simp
  also have "sqrt E_chi2 \<le> sqrt ((1 / 2) ^ 78)"
    using theorem_B2_15_layer_4096_B16_chi2(2) by (rule real_sqrt_le_mono)
  also have "\<dots> = u"
    unfolding u_sq using u_nn by simp
  also have "(1 / 2) * u = (1 / 2) ^ 40"
    unfolding u_def by (simp add: power_divide)
  finally show ?thesis by simp
qed

end

subsection \<open>Non-Vacuous Kernel Instance of \<open>block_16_4096_spectrum\<close>\<close>

definition concrete_level_4096_B16 :: "nat \<Rightarrow> real" where
  "concrete_level_4096_B16 j =
     (if 3 \<le> j \<and> j \<le> 2600 then b3_level_bound 4096 256 13 j
      else if 2601 \<le> j \<and> j \<le> 4095 then
        real (fact 4096) * (real (hc_three_row 256 1495 1495 1106) / real (fact 4096)) ^ 13
      else 0)"

definition concrete_E_chi2_4096_B16 :: real where
  "concrete_E_chi2_4096_B16 =
     (real (4096 - 3) * real (3 - 1) / 2) * (real (256 * 255) / real (4096 * 4093)) ^ 12 +
     (\<Sum>j = 3..4095. concrete_level_4096_B16 j)"

interpretation concrete_4096_B16: block_16_4096_spectrum concrete_E_chi2_4096_B16 concrete_level_4096_B16
  by unfold_locales
     (auto simp: concrete_level_4096_B16_def concrete_E_chi2_4096_B16_def b3_level_bound_def)

theorem concrete_4096_B16_verified:
  "concrete_E_chi2_4096_B16 < (1 / 2) ^ 83"
  "concrete_E_chi2_4096_B16 \<le> (1 / 2) ^ 78"
  using concrete_4096_B16.theorem_B2_15_layer_4096_B16_chi2 .

ML \<open>
  val mixing_check_thms =
    [("tv_le_half_sqrt_chi2", @{thm tv_le_half_sqrt_chi2}),
     ("expected_conditioned_tv_le_chi2", @{thm expected_conditioned_tv_le_chi2}),
     ("collision_chi2_identity", @{thm collision_chi2_identity}),
     ("tv_pmf_coupling_bound", @{thm tv_pmf_coupling_bound}),
     ("almost_every_schedule_mixes", @{thm almost_every_schedule_mixes}),
     ("proposition_13_three_regime_sum", @{thm proposition_13_three_regime_sum}),
     ("theorem_B1_schur_conditioned_chi2", @{thm finite_group_irreps.theorem_B1_schur_conditioned_chi2}),
     ("subgroup_projector_first_power", @{thm finite_group_irreps.subgroup_projector_first_power}),
     ("s3_theorem_B1", @{thm s3_irreps.theorem_B1_schur_conditioned_chi2}),
     ("lemma_B2_ordered_pair_frobenius", @{thm lemma_B2_ordered_pair_frobenius}),
     ("lemma_B2_exact_eigenvalues_c2", @{thm lemma_B2_exact_eigenvalues(2)}),
     ("lemma_B8_radix_pass_b2", @{thm lemma_B8_radix_pass_frobenius_and_b2(2)}),
     ("first_row_subsets_ballot", @{thm first_row_subsets_ballot}),
     ("theorem_B2_15_layer_4096_B16_tv", @{thm block_16_4096_spectrum.theorem_B2_15_layer_4096_B16_tv}),
     ("concrete_4096_B16_verified", @{thm concrete_4096_B16_verified(1)})];
  val oracles = Thm_Deps.all_oracles (map snd mixing_check_thms);
  val _ = if null oracles then ()
    else error ("CHECK: oracle found in Shuffle_Mixing: " ^ commas (map (fn ((n, _), _) => n) oracles));
  val _ = warning ("CHECK Shuffle_Mixing oracles: " ^ string_of_int (length oracles));
\<close>

end

