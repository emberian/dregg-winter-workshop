theory Proximity_Gap
  imports "HOL-Computational_Algebra.Polynomial" "HOL-Library.FuncSet" "HOL-Library.Cardinality"
begin

text \<open>
  A proximity gap for Reed--Solomon codes inside the unique-decoding radius, with the agreement
  set common to all rows.

  \<open>pt\<close> gives the evaluation points of the positions in \<open>H\<close>; a word is a function on positions;
  \<open>agree D u p\<close>: the word \<open>u\<close> is the polynomial \<open>p\<close> of degree at most \<open>k\<close> on the positions \<open>D\<close>;
  \<open>near u\<close>: \<open>u\<close> is such a polynomial outside at most \<open>e\<close> positions of \<open>H\<close>. Throughout,
  \<open>2 * e + k + 1 \<le> card H\<close>, so a near word has one polynomial (\<open>agree_unique\<close>).

  \<^item> \<open>line_gap\<close>: if \<open>ua + z * ub\<close> is near for at least \<open>(2 * e + k + 1) * e + 2\<close> values of \<open>z\<close>,
    then \<open>ua\<close> and \<open>ub\<close> are polynomials of degree at most \<open>k\<close> outside one set of at most \<open>e\<close>
    positions. The proof finds an error locator that is a polynomial in \<open>z\<close> by counting unknowns
    against equations (\<open>bw_core\<close>), not by an algorithm.
  \<^item> \<open>rows_gap\<close>: the same for \<open>w0 + (\<Sum>b\<in>B. \<gamma> b * w b)\<close>, when more than
    \<open>(card B * tau1 + e) / q\<close> of all \<open>\<gamma>\<close> give a near word (\<open>q\<close> the size of the field,
    \<open>tau1 = (2 * e + k + 1) * e + 1\<close>).
  \<^item> \<open>check_gap\<close>: at most \<open>(card B * tau1 + e) / q\<close> of all \<open>\<gamma>\<close> have a set \<open>S\<close> of at most \<open>e\<close>
    positions, which may depend on \<open>\<gamma>\<close>, such that the combination is a polynomial outside \<open>S\<close>
    and some row \<open>w b\<close> is not.
  The counts are stated as inequalities between natural numbers.
\<close>

section \<open>Tools\<close>

lemma homogeneous_solution:
  fixes a :: "'u \<Rightarrow> 'm \<Rightarrow> 'a::field"
  assumes "finite M" "finite U" "card M < card U"
  shows "\<exists>c. (\<exists>u\<in>U. c u \<noteq> 0) \<and> (\<forall>m\<in>M. (\<Sum>u\<in>U. c u * a u m) = 0)"
  using assms
proof (induction M arbitrary: U a rule: finite_induct)
  case empty
  then have "U \<noteq> {}" by auto
  then obtain u where "u \<in> U" by auto
  then show ?case by (intro exI[of _ "\<lambda>_. 1"]) auto
next
  case (insert m M)
  show ?case
  proof (cases "\<forall>u\<in>U. a u m = 0")
    case True
    have "card M < card U" using insert.prems insert.hyps by simp
    from insert.IH[OF insert.prems(1) this, of a]
    obtain c where c: "\<exists>u\<in>U. c u \<noteq> 0" "\<forall>m\<in>M. (\<Sum>u\<in>U. c u * a u m) = 0" by blast
    have "(\<Sum>u\<in>U. c u * a u m) = 0" using True by simp
    with c show ?thesis by (intro exI[of _ c]) auto
  next
    case False
    then obtain u0 where u0: "u0 \<in> U" "a u0 m \<noteq> 0" by blast
    define U' where "U' = U - {u0}"
    define a' where "a' u m' = a u m' - a u m * (a u0 m' / a u0 m)" for u m'
    have fU': "finite U'" using insert.prems(1) by (simp add: U'_def)
    have UU': "U = insert u0 U'" and u0U': "u0 \<notin> U'" using u0 by (auto simp add: U'_def)
    have "card U = Suc (card U')" unfolding UU' using fU' u0U' by simp
    then have cU': "card M < card U'" using insert.prems(2) insert.hyps by simp
    from insert.IH[OF fU' cU', of a']
    obtain c' where c': "\<exists>u\<in>U'. c' u \<noteq> 0" "\<forall>m'\<in>M. (\<Sum>u\<in>U'. c' u * a' u m') = 0" by blast
    define s where "s = (\<Sum>u\<in>U'. c' u * a u m)"
    define c where "c u = (if u = u0 then - (s / a u0 m) else c' u)" for u
    have csum: "(\<Sum>u\<in>U'. c u * a u m') = (\<Sum>u\<in>U'. c' u * a u m')" for m'
      by (rule sum.cong) (use u0U' in \<open>auto simp add: c_def\<close>)
    have split: "(\<Sum>u\<in>U. c u * a u m') = - (s / a u0 m) * a u0 m' + (\<Sum>u\<in>U'. c' u * a u m')" for m'
    proof -
      have "(\<Sum>u\<in>U. c u * a u m') = c u0 * a u0 m' + (\<Sum>u\<in>U'. c u * a u m')"
        unfolding UU' using fU' u0U' by simp
      moreover have "c u0 = - (s / a u0 m)" by (simp add: c_def)
      ultimately show ?thesis by (simp only: csum)
    qed
    have m0: "(\<Sum>u\<in>U. c u * a u m) = 0"
      unfolding split using u0(2) by (simp add: s_def)
    have m1: "(\<Sum>u\<in>U. c u * a u m') = 0" if "m' \<in> M" for m'
    proof -
      have "(\<Sum>u\<in>U'. c' u * a' u m') = (\<Sum>u\<in>U'. c' u * a u m' - c' u * a u m * (a u0 m' / a u0 m))"
        by (rule sum.cong) (simp_all add: a'_def algebra_simps)
      also have "\<dots> = (\<Sum>u\<in>U'. c' u * a u m') - s * (a u0 m' / a u0 m)"
        by (simp add: sum_subtractf s_def sum_distrib_right sum_divide_distrib)
      finally have "(\<Sum>u\<in>U'. c' u * a u m') - s * (a u0 m' / a u0 m) = 0"
        using c'(2) that by simp
      then show ?thesis unfolding split by simp
    qed
    obtain u1 where u1: "u1 \<in> U'" "c' u1 \<noteq> 0" using c'(1) by blast
    then have "u1 \<in> U" "c u1 \<noteq> 0" using u0U' by (auto simp add: c_def UU')
    then have "\<exists>u\<in>U. c u \<noteq> 0" by blast
    moreover have "\<forall>m'\<in>insert m M. (\<Sum>u\<in>U. c u * a u m') = 0" using m0 m1 by blast
    ultimately show ?thesis by blast
  qed
qed

lemma kernel_nonzero:
  fixes F :: "('u \<Rightarrow> 'a::field) \<Rightarrow> 'm \<Rightarrow> 'a"
  assumes finM: "finite M" and finU: "finite U" and lt: "card M < card U"
    and add: "\<And>c d m. F (\<lambda>u. c u + d u) m = F c m + F d m"
    and scale: "\<And>r c m. F (\<lambda>u. r * c u) m = r * F c m"
  shows "\<exists>c. (\<exists>u\<in>U. c u \<noteq> 0) \<and> (\<forall>u. u \<notin> U \<longrightarrow> c u = 0) \<and> (\<forall>m\<in>M. F c m = 0)"
proof -
  define ind :: "'u \<Rightarrow> 'u \<Rightarrow> 'a" where "ind v = (\<lambda>u. if u = v then 1 else 0)" for v
  have zero: "F (\<lambda>u. 0) m = 0" for m using scale[of 0 "\<lambda>u. 0" m] by simp
  have lin: "F (\<lambda>u. \<Sum>v\<in>V. r v * ind v u) m = (\<Sum>v\<in>V. r v * F (ind v) m)" if "finite V" for V r m
    using that
  proof (induction V rule: finite_induct)
    case empty
    show ?case by (simp add: zero)
  next
    case (insert x V)
    have "F (\<lambda>u. \<Sum>v\<in>insert x V. r v * ind v u) m = F (\<lambda>u. r x * ind x u + (\<Sum>v\<in>V. r v * ind v u)) m"
      using insert.hyps by simp
    also have "\<dots> = F (\<lambda>u. r x * ind x u) m + F (\<lambda>u. \<Sum>v\<in>V. r v * ind v u) m" by (rule add)
    also have "\<dots> = r x * F (ind x) m + (\<Sum>v\<in>V. r v * F (ind v) m)"
      by (simp only: scale insert.IH)
    finally show ?case using insert.hyps by simp
  qed
  obtain c0 where c0: "\<exists>u\<in>U. c0 u \<noteq> 0" "\<forall>m\<in>M. (\<Sum>u\<in>U. c0 u * F (ind u) m) = 0"
    using homogeneous_solution[OF finM finU lt, of "\<lambda>u m. F (ind u) m"] by blast
  define cc where "cc = (\<lambda>u. \<Sum>v\<in>U. c0 v * ind v u)"
  have cc: "cc u = (if u \<in> U then c0 u else 0)" for u
  proof -
    have "(\<Sum>v\<in>U. c0 v * ind v u) = (\<Sum>v\<in>U. if u = v then c0 v else 0)"
      by (rule sum.cong) (auto simp add: ind_def)
    then show ?thesis using finU by (simp add: cc_def)
  qed
  have Fcc: "F cc m = (\<Sum>v\<in>U. c0 v * F (ind v) m)" for m
    unfolding cc_def by (rule lin[OF finU])
  show ?thesis
  proof (intro exI[of _ cc] conjI)
    show "\<exists>u\<in>U. cc u \<noteq> 0" using c0(1) by (auto simp add: cc)
    show "\<forall>u. u \<notin> U \<longrightarrow> cc u = 0" by (simp add: cc)
    show "\<forall>m\<in>M. F cc m = 0" using c0(2) by (simp add: Fcc)
  qed
qed

lemma poly_eq_points:
  fixes pt :: "'i \<Rightarrow> 'a::field"
  assumes fin: "finite D" and inj: "inj_on pt D" and c: "n < card D"
    and dp: "degree p \<le> n" and dq: "degree q \<le> n"
    and eq: "\<And>i. i \<in> D \<Longrightarrow> poly p (pt i) = poly q (pt i)"
  shows "p = q"
proof (rule ccontr)
  assume ne: "p \<noteq> q"
  have r0: "p - q \<noteq> 0" using ne by simp
  have dr: "degree (p - q) \<le> n" using dp dq by (rule degree_diff_le)
  have sub: "pt ` D \<subseteq> {x. poly (p - q) x = 0}" using eq by auto
  have "card D = card (pt ` D)" using inj by (simp add: card_image)
  also have "\<dots> \<le> card {x. poly (p - q) x = 0}" by (rule card_mono[OF poly_roots_finite[OF r0] sub])
  also have "\<dots> \<le> degree (p - q)" by (rule poly_roots_degree[OF r0])
  finally show False using dr c by simp
qed

lemma coeff_mult_lin:
  "coeff (p * [:c0, c1:]) n = coeff p n * c0 + (case n of 0 \<Rightarrow> 0 | Suc n' \<Rightarrow> coeff p n' * c1)"
  by (cases n) (simp_all add: mult_ac)

lemma two_elems:
  assumes "2 \<le> card A"
  shows "\<exists>a\<in>A. \<exists>b\<in>A. a \<noteq> b"
proof -
  have fin: "finite A" using assms by (cases "finite A") auto
  have "A \<noteq> {}" using assms by auto
  then obtain a where a: "a \<in> A" by blast
  have "card (A - {a}) = card A - 1" using a fin by (simp add: card_Diff_singleton)
  then have "card (A - {a}) \<noteq> 0" using assms by simp
  then have "A - {a} \<noteq> {}" by (metis card.empty)
  then obtain b where "b \<in> A" "b \<noteq> a" by blast
  with a show ?thesis by blast
qed

section \<open>The code\<close>

locale rs_gap =
  fixes pt :: "'i \<Rightarrow> 'a::field" and H :: "'i set" and k e :: nat
  assumes finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
begin

definition agree :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> 'a poly \<Rightarrow> bool" where
  "agree D u p \<longleftrightarrow> degree p \<le> k \<and> (\<forall>i\<in>D. u i = poly p (pt i))"

definition near :: "('i \<Rightarrow> 'a) \<Rightarrow> bool" where
  "near u \<longleftrightarrow> (\<exists>S p. S \<subseteq> H \<and> card S \<le> e \<and> agree (H - S) u p)"

lemma agree_unique:
  assumes S: "S \<subseteq> H" "card S \<le> e" "agree (H - S) u p"
    and S': "S' \<subseteq> H" "card S' \<le> e" "agree (H - S') u p'"
  shows "p = p'"
proof (rule poly_eq_points[where D = "H - (S \<union> S')" and pt = pt and n = k])
  show "finite (H - (S \<union> S'))" using finH by simp
  show "inj_on pt (H - (S \<union> S'))" using inj by (rule inj_on_diff)
  have fS: "finite (S \<union> S')" using S(1) S'(1) finH by (simp add: finite_subset)
  have "card H - card (S \<union> S') \<le> card (H - (S \<union> S'))" by (rule diff_card_le_card_Diff[OF fS])
  moreover have "card (S \<union> S') \<le> card S + card S'" by (rule card_Un_le)
  ultimately show "k < card (H - (S \<union> S'))" using room S(2) S'(2) by arith
  show "degree p \<le> k" using S(3) by (simp add: agree_def)
  show "degree p' \<le> k" using S'(3) by (simp add: agree_def)
  show "poly p (pt i) = poly p' (pt i)" if "i \<in> H - (S \<union> S')" for i
    using S(3) S'(3) that unfolding agree_def by (metis DiffD1 DiffD2 DiffI UnCI UnE)
qed

section \<open>The error locator as a polynomial in the coefficient of the line\<close>

lemma bw_core:
  fixes ua ub :: "'i \<Rightarrow> 'a"
  assumes H0: "H0 \<subseteq> H" and cH0: "card H0 = 2 * e + k + 1"
  shows "\<exists>g Lam Bz bad. (\<forall>j. degree (g j) \<le> e) \<and> (\<forall>z. degree (Lam z) \<le> e) \<and> (\<forall>z. degree (Bz z) \<le> e + k)
     \<and> (\<forall>z j. poly (Lam z) (pt j) = poly (g j) z)
     \<and> (\<forall>z. \<forall>j\<in>H0. poly (Lam z) (pt j) * (ua j + z * ub j) = poly (Bz z) (pt j))
     \<and> finite bad \<and> card bad \<le> e \<and> (\<forall>z. z \<notin> bad \<longrightarrow> Lam z \<noteq> 0)"
proof -
  have fH0: "finite H0" using H0 finH by (rule finite_subset)
  have iH0: "inj_on pt H0" using inj H0 by (rule inj_on_subset)
  define U :: "(nat \<times> nat + nat \<times> nat) set" where
    "U = Inl ` ({..e} \<times> {..e}) \<union> Inr ` ({..e + k} \<times> {..e + 1})"
  define M where "M = H0 \<times> {..e + 1}"
  define F :: "(nat \<times> nat + nat \<times> nat \<Rightarrow> 'a) \<Rightarrow> 'i \<times> nat \<Rightarrow> 'a" where
    "F c jm = (case jm of (j, m) \<Rightarrow>
        (\<Sum>i\<le>e. c (Inl (i, m)) * pt j ^ i) * ua j
      + (case m of 0 \<Rightarrow> 0 | Suc m' \<Rightarrow> (\<Sum>i\<le>e. c (Inl (i, m')) * pt j ^ i) * ub j)
      - (\<Sum>i\<le>e + k. c (Inr (i, m)) * pt j ^ i))" for c jm
  have finU: "finite U" by (simp add: U_def)
  have finM: "finite M" using fH0 by (simp add: M_def)
  have cU: "card U = (e + 1) * (e + 1) + (e + k + 1) * (e + 2)"
  proof -
    have "card U = card (Inl ` ({..e} \<times> {..e}) :: (nat \<times> nat + nat \<times> nat) set)
        + card (Inr ` ({..e + k} \<times> {..e + 1}) :: (nat \<times> nat + nat \<times> nat) set)"
      unfolding U_def by (rule card_Un_disjoint) auto
    then show ?thesis by (simp add: card_image)
  qed
  have cM: "card M = (2 * e + k + 1) * (e + 2)" using cH0 by (simp add: M_def card_cartesian_product)
  have "(2 * e + k + 1) * (e + 2) + 1 = (e + 1) * (e + 1) + (e + k + 1) * (e + 2)"
    by (simp add: algebra_simps)
  then have lt: "card M < card U" unfolding cM cU by simp
  have "\<exists>c. (\<exists>u\<in>U. c u \<noteq> 0) \<and> (\<forall>u. u \<notin> U \<longrightarrow> c u = 0) \<and> (\<forall>m\<in>M. F c m = 0)"
  proof (rule kernel_nonzero[OF finM finU lt])
    show "F (\<lambda>u. c u + d u) jm = F c jm + F d jm" for c d jm
      by (simp add: F_def algebra_simps sum.distrib split: prod.split nat.split)
    show "F (\<lambda>u. r * c u) jm = r * F c jm" for r c jm
      by (simp add: F_def algebra_simps sum_distrib_left sum_distrib_right split: prod.split nat.split)
  qed
  then obtain c where cn: "\<exists>u\<in>U. c u \<noteq> 0" and c0: "\<And>u. u \<notin> U \<Longrightarrow> c u = 0"
    and cF: "\<And>m. m \<in> M \<Longrightarrow> F c m = 0" by blast
  define lam where "lam = (\<lambda>i m. c (Inl (i, m)))"
  define bet where "bet = (\<lambda>i m. c (Inr (i, m)))"
  have lam0: "lam i m = 0" if "e < m \<or> e < i" for i m
    unfolding lam_def by (rule c0) (use that in \<open>auto simp add: U_def\<close>)
  have bet0: "bet i m = 0" if "e + 1 < m \<or> e + k < i" for i m
    unfolding bet_def by (rule c0) (use that in \<open>auto simp add: U_def\<close>)
  define a where "a = (\<lambda>x m. \<Sum>i\<le>e. lam i m * x ^ i)"
  define b where "b = (\<lambda>x m. \<Sum>i\<le>e + k. bet i m * x ^ i)"
  have a0: "a x m = 0" if "e < m" for x m using lam0 that by (simp add: a_def)
  have b0: "b x m = 0" if "e + 1 < m" for x m using bet0 that by (simp add: b_def)
  have eqn: "a (pt j) m * ua j + (case m of 0 \<Rightarrow> 0 | Suc m' \<Rightarrow> a (pt j) m' * ub j) = b (pt j) m"
    if j: "j \<in> H0" for j m
  proof (cases "m \<le> e + 1")
    case True
    then have "(j, m) \<in> M" using j by (simp add: M_def)
    from cF[OF this] show ?thesis by (cases m) (simp_all add: F_def a_def b_def lam_def bet_def)
  next
    case False
    then obtain m' where m': "m = Suc m'" "e < m'" by (cases m) auto
    show ?thesis using m' by (simp add: a0 b0)
  qed
  define g where "g = (\<lambda>j. \<Sum>m\<le>e. monom (a (pt j) m) m)"
  define h where "h = (\<lambda>j. \<Sum>m\<le>e + 1. monom (b (pt j) m) m)"
  have cg: "coeff (g j) m = a (pt j) m" for j m
    by (simp add: g_def coeff_sum a0)
  have ch: "coeff (h j) m = b (pt j) m" for j m
    by (simp add: h_def coeff_sum b0)
  have gh: "g j * [:ua j, ub j:] = h j" if "j \<in> H0" for j
  proof (rule poly_eqI)
    fix n
    show "coeff (g j * [:ua j, ub j:]) n = coeff (h j) n"
      unfolding coeff_mult_lin cg ch by (rule eqn[OF that])
  qed
  define Lam where "Lam = (\<lambda>z. \<Sum>i\<le>e. monom (\<Sum>m\<le>e. lam i m * z ^ m) i)"
  define Bz where "Bz = (\<lambda>z. \<Sum>i\<le>e + k. monom (\<Sum>m\<le>e + 1. bet i m * z ^ m) i)"
  have dg: "degree (g j) \<le> e" for j
    unfolding g_def by (rule degree_sum_le) (auto intro: order_trans[OF degree_monom_le])
  have dL: "degree (Lam z) \<le> e" for z
    unfolding Lam_def by (rule degree_sum_le) (auto intro: order_trans[OF degree_monom_le])
  have dB: "degree (Bz z) \<le> e + k" for z
    unfolding Bz_def by (rule degree_sum_le) (auto intro: order_trans[OF degree_monom_le])
  have Lg: "poly (Lam z) (pt j) = poly (g j) z" for z j
  proof -
    have "poly (Lam z) (pt j) = (\<Sum>i\<le>e. \<Sum>m\<le>e. lam i m * z ^ m * pt j ^ i)"
      by (simp add: Lam_def poly_sum poly_monom sum_distrib_right)
    also have "\<dots> = (\<Sum>m\<le>e. \<Sum>i\<le>e. lam i m * z ^ m * pt j ^ i)" by (rule sum.swap)
    also have "\<dots> = poly (g j) z"
      by (simp add: g_def a_def poly_sum poly_monom sum_distrib_left sum_distrib_right mult_ac)
    finally show ?thesis .
  qed
  have Bh: "poly (Bz z) (pt j) = poly (h j) z" for z j
  proof -
    have "poly (Bz z) (pt j) = (\<Sum>i\<le>e + k. \<Sum>m\<le>e + 1. bet i m * z ^ m * pt j ^ i)"
      by (simp add: Bz_def poly_sum poly_monom sum_distrib_right distrib_right)
    also have "\<dots> = (\<Sum>m\<le>e + 1. \<Sum>i\<le>e + k. bet i m * z ^ m * pt j ^ i)" by (rule sum.swap)
    also have "\<dots> = poly (h j) z"
      by (simp add: h_def b_def poly_sum poly_monom sum_distrib_left sum_distrib_right mult_ac)
    finally show ?thesis .
  qed
  have main: "poly (Lam z) (pt j) * (ua j + z * ub j) = poly (Bz z) (pt j)" if "j \<in> H0" for z j
  proof -
    have "poly (Lam z) (pt j) * (ua j + z * ub j) = poly (g j * [:ua j, ub j:]) z"
      by (simp add: Lg algebra_simps)
    also have "\<dots> = poly (h j) z" using gh[OF that] by simp
    also have "\<dots> = poly (Bz z) (pt j)" by (simp add: Bh)
    finally show ?thesis .
  qed
  have ex_lam: "\<exists>i0 m0. i0 \<le> e \<and> m0 \<le> e \<and> lam i0 m0 \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have A: "\<And>i m. i \<le> e \<Longrightarrow> m \<le> e \<Longrightarrow> lam i m = 0" by blast
    have l0: "lam i m = 0" for i m
      using A[of i m] lam0[of m i] by (cases "i \<le> e"; cases "m \<le> e") auto
    have "a x m = 0" for x m by (simp add: a_def l0)
    then have g0: "g j = 0" for j by (simp add: g_def)
    have b00: "b (pt j) m = 0" if "j \<in> H0" for j m
    proof -
      have "h j = 0" using gh[OF that] by (simp add: g0)
      then show ?thesis using ch[of j m] by simp
    qed
    have bz: "bet i m = 0" for i m
    proof (cases "i \<le> e + k")
      case True
      define q where "q = (\<Sum>i\<le>e + k. monom (bet i m) i)"
      have dq: "degree q \<le> e + k"
        unfolding q_def by (rule degree_sum_le) (auto intro: order_trans[OF degree_monom_le])
      have "q = 0"
      proof (rule poly_eq_points[where D = H0 and pt = pt and n = "e + k"])
        show "finite H0" by (rule fH0)
        show "inj_on pt H0" by (rule iH0)
        show "e + k < card H0" using cH0 by simp
        show "degree q \<le> e + k" by (rule dq)
        show "degree (0 :: 'a poly) \<le> e + k" by simp
        show "poly q (pt j) = poly 0 (pt j)" if "j \<in> H0" for j
          using b00[OF that, of m] by (simp add: q_def b_def poly_sum poly_monom)
      qed
      then have "coeff q i = 0" by simp
      then show ?thesis using True by (simp add: q_def coeff_sum)
    next
      case False
      then show ?thesis using bet0[of m i] by simp
    qed
    have "c u = 0" if "u \<in> U" for u
      using that l0 bz by (auto simp add: U_def lam_def bet_def)
    with cn show False by blast
  qed
  then obtain i0 m0 where im: "i0 \<le> e" "m0 \<le> e" "lam i0 m0 \<noteq> 0" by blast
  define L where "L = (\<Sum>m\<le>e. monom (lam i0 m) m)"
  have cL: "coeff L m0 = lam i0 m0" using im(2) by (simp add: L_def coeff_sum)
  have L0: "L \<noteq> 0"
  proof
    assume "L = 0"
    then have "coeff L m0 = 0" by simp
    with cL im(3) show False by simp
  qed
  have dL': "degree L \<le> e"
    unfolding L_def by (rule degree_sum_le) (auto intro: order_trans[OF degree_monom_le])
  define bad where "bad = {z. poly L z = 0}"
  have fb: "finite bad" unfolding bad_def by (rule poly_roots_finite[OF L0])
  have cb: "card bad \<le> e" unfolding bad_def using poly_roots_degree[OF L0] dL' by simp
  have nz: "Lam z \<noteq> 0" if "z \<notin> bad" for z
  proof
    assume "Lam z = 0"
    then have "coeff (Lam z) i0 = 0" by simp
    moreover have "coeff (Lam z) i0 = poly L z"
      using im(1) by (simp add: Lam_def coeff_sum L_def poly_sum poly_monom)
    ultimately show False using that by (simp add: bad_def)
  qed
  show ?thesis
    apply (rule exI[of _ g])
    apply (rule exI[of _ Lam])
    apply (rule exI[of _ Bz])
    apply (rule exI[of _ bad])
    using dg dL dB Lg main fb cb nz by blast
qed

section \<open>A line\<close>

theorem line_gap:
  fixes ua ub :: "'i \<Rightarrow> 'a"
  assumes finZ: "finite Z" and cZ: "(2 * e + k + 1) * e + 2 \<le> card Z"
    and cl: "\<And>z. z \<in> Z \<Longrightarrow> near (\<lambda>i. ua i + z * ub i)"
  shows "\<exists>T Q0 Q1. T \<subseteq> H \<and> card T \<le> e \<and> agree (H - T) ua Q0 \<and> agree (H - T) ub Q1"
proof -
  have Ne: "(2 * e + k + 1) * e = 2 * e * e + k * e + e" by (simp add: algebra_simps)
  obtain H0 where H0: "H0 \<subseteq> H" "card H0 = 2 * e + k + 1"
    using obtain_subset_with_card_n[OF room] by metis
  have fH0: "finite H0" using H0(1) finH by (rule finite_subset)
  have iH0: "inj_on pt H0" using inj H0(1) by (rule inj_on_subset)
  obtain g Lam Bz bad where
    dg: "\<And>j. degree (g j) \<le> e" and dL: "\<And>z. degree (Lam z) \<le> e" and dB: "\<And>z. degree (Bz z) \<le> e + k"
    and Lg: "\<And>z j. poly (Lam z) (pt j) = poly (g j) z"
    and main: "\<And>z j. j \<in> H0 \<Longrightarrow> poly (Lam z) (pt j) * (ua j + z * ub j) = poly (Bz z) (pt j)"
    and fb: "finite bad" and cb: "card bad \<le> e" and nz: "\<And>z. z \<notin> bad \<Longrightarrow> Lam z \<noteq> 0"
    using bw_core[OF H0, where ua = ua and ub = ub] by blast
  define uz where "uz = (\<lambda>z i. ua i + z * ub i)"
  have "\<forall>z\<in>Z. \<exists>S. \<exists>p. S \<subseteq> H \<and> card S \<le> e \<and> agree (H - S) (uz z) p"
    using cl unfolding near_def uz_def by blast
  from bchoice[OF this] obtain E where "\<forall>z\<in>Z. \<exists>p. E z \<subseteq> H \<and> card (E z) \<le> e \<and> agree (H - E z) (uz z) p"
    by blast
  from bchoice[OF this] obtain P where EP: "\<forall>z\<in>Z. E z \<subseteq> H \<and> card (E z) \<le> e \<and> agree (H - E z) (uz z) (P z)"
    by blast
  have EH: "E z \<subseteq> H" and Ec: "card (E z) \<le> e" and Ecw: "agree (H - E z) (uz z) (P z)" if "z \<in> Z" for z
    using EP that by auto
  have fE: "finite (E z)" if "z \<in> Z" for z using EH[OF that] finH by (rule finite_subset)
  have dP: "degree (P z) \<le> k" if "z \<in> Z" for z using Ecw[OF that] by (simp add: agree_def)
  have Pv: "uz z j = poly (P z) (pt j)" if "z \<in> Z" "j \<in> H" "j \<notin> E z" for z j
    using Ecw[OF that(1)] that by (simp add: agree_def)
  have BLP: "Bz z = Lam z * P z" if z: "z \<in> Z" for z
  proof (rule poly_eq_points[where D = "H0 - E z" and pt = pt and n = "e + k"])
    show "finite (H0 - E z)" using fH0 by simp
    show "inj_on pt (H0 - E z)" using iH0 by (rule inj_on_diff)
    have "card H0 - card (E z) \<le> card (H0 - E z)" by (rule diff_card_le_card_Diff[OF fE[OF z]])
    then show "e + k < card (H0 - E z)" using H0(2) Ec[OF z] by arith
    show "degree (Bz z) \<le> e + k" by (rule dB)
    show "degree (Lam z * P z) \<le> e + k"
      using degree_mult_le[of "Lam z" "P z"] dL[of z] dP[OF z] by simp
    show "poly (Bz z) (pt j) = poly (Lam z * P z) (pt j)" if "j \<in> H0 - E z" for j
    proof -
      have jH: "j \<in> H" "j \<in> H0" "j \<notin> E z" using that H0(1) by auto
      have "ua j + z * ub j = poly (P z) (pt j)" using Pv[OF z jH(1,3)] by (simp add: uz_def)
      then show ?thesis using main[OF jH(2), where z = z] by simp
    qed
  qed
  have root: "poly (g j) z = 0" if "z \<in> Z" "j \<in> H0" "uz z j \<noteq> poly (P z) (pt j)" for z j
  proof -
    have "poly (Lam z) (pt j) * uz z j = poly (Lam z) (pt j) * poly (P z) (pt j)"
      using main[OF that(2), where z = z] BLP[OF that(1)] by (simp add: uz_def)
    then have "poly (Lam z) (pt j) = 0" using that(3) by simp
    then show ?thesis by (simp add: Lg)
  qed
  have "card bad < card Z" using cb cZ Ne by arith
  have "\<not> Z \<subseteq> bad"
  proof
    assume "Z \<subseteq> bad"
    from card_mono[OF fb this] \<open>card bad < card Z\<close> show False by simp
  qed
  then obtain z0 where z0: "z0 \<in> Z" "z0 \<notin> bad" by blast
  define Ss where "Ss = {j \<in> H0. g j = 0}"
  have SsH0: "Ss \<subseteq> H0" by (auto simp add: Ss_def)
  have fSs: "finite Ss" using SsH0 fH0 by (rule finite_subset)
  have cSs: "card Ss \<le> e"
  proof -
    have L0: "Lam z0 \<noteq> 0" by (rule nz[OF z0(2)])
    have sub: "pt ` Ss \<subseteq> {x. poly (Lam z0) x = 0}" by (auto simp add: Ss_def Lg)
    have iSs: "inj_on pt Ss" using iH0 SsH0 by (rule inj_on_subset)
    have "card Ss = card (pt ` Ss)" using iSs by (simp add: card_image)
    also have "\<dots> \<le> card {x. poly (Lam z0) x = 0}" by (rule card_mono[OF poly_roots_finite[OF L0] sub])
    also have "\<dots> \<le> e" using poly_roots_degree[OF L0] dL[of z0] by simp
    finally show ?thesis .
  qed
  define R where "R = (\<Union>j\<in>H0 - Ss. {z. poly (g j) z = 0})"
  have gne: "g j \<noteq> 0" if "j \<in> H0 - Ss" for j using that by (simp add: Ss_def)
  have fR: "finite R" unfolding R_def using fH0 by (auto intro!: poly_roots_finite gne)
  have cR: "card R \<le> (2 * e + k + 1) * e"
  proof -
    have "card R \<le> (\<Sum>j\<in>H0 - Ss. card {z. poly (g j) z = 0})"
      unfolding R_def by (rule card_UN_le) (use fH0 in simp)
    also have "\<dots> \<le> (\<Sum>j\<in>H0 - Ss. e)"
    proof (rule sum_mono)
      fix j assume j: "j \<in> H0 - Ss"
      from poly_roots_degree[OF gne[OF j]] dg[of j] show "card {z. poly (g j) z = 0} \<le> e" by simp
    qed
    also have "\<dots> = card (H0 - Ss) * e" by simp
    also have "\<dots> \<le> card H0 * e" by (rule mult_le_mono1) (rule card_mono[OF fH0], auto)
    finally show ?thesis using H0(2) by simp
  qed
  have good: "uz z j = poly (P z) (pt j)" if "z \<in> Z" "z \<notin> R" "j \<in> H0" "j \<notin> Ss" for z j
  proof (rule ccontr)
    assume "uz z j \<noteq> poly (P z) (pt j)"
    from root[OF that(1,3) this] have "z \<in> R" using that(3,4) by (auto simp add: R_def)
    with that(2) show False ..
  qed
  have "card Z - card R \<le> card (Z - R)" by (rule diff_card_le_card_Diff[OF fR])
  then have "2 \<le> card (Z - R)" using cZ cR by arith
  from two_elems[OF this] obtain z1 z2 where z12: "z1 \<in> Z - R" "z2 \<in> Z - R" "z1 \<noteq> z2" by blast
  have z1: "z1 \<in> Z" "z1 \<notin> R" and z2: "z2 \<in> Z" "z2 \<notin> R" using z12 by auto
  define d where "d = inverse (z1 - z2)"
  have dz: "d * (z1 - z2) = 1" using z12(3) by (simp add: d_def)
  define Q1 where "Q1 = smult d (P z1 - P z2)"
  define Q0 where "Q0 = P z1 - smult z1 Q1"
  have "degree (P z1 - P z2) \<le> k" by (rule degree_diff_le[OF dP[OF z1(1)] dP[OF z2(1)]])
  then have dQ1: "degree Q1 \<le> k" unfolding Q1_def by (rule order_trans[OF degree_smult_le])
  have dQ0: "degree Q0 \<le> k"
    unfolding Q0_def by (rule degree_diff_le[OF dP[OF z1(1)] order_trans[OF degree_smult_le dQ1]])
  have onH0: "ub j = poly Q1 (pt j) \<and> ua j = poly Q0 (pt j)" if "j \<in> H0" "j \<notin> Ss" for j
  proof -
    have e1: "ua j + z1 * ub j = poly (P z1) (pt j)" using good[OF z1 that] by (simp add: uz_def)
    have e2: "ua j + z2 * ub j = poly (P z2) (pt j)" using good[OF z2 that] by (simp add: uz_def)
    have e3: "(z1 - z2) * ub j = poly (P z1) (pt j) - poly (P z2) (pt j)"
      unfolding e1[symmetric] e2[symmetric] by (simp add: algebra_simps)
    have "ub j = d * (z1 - z2) * ub j" by (simp add: dz)
    also have "\<dots> = d * ((z1 - z2) * ub j)" by (simp add: mult.assoc)
    also have "\<dots> = poly Q1 (pt j)" unfolding e3 by (simp add: Q1_def)
    finally have b: "ub j = poly Q1 (pt j)" .
    have "ua j = poly (P z1) (pt j) - z1 * ub j" unfolding e1[symmetric] by simp
    then have "ua j = poly Q0 (pt j)" by (simp add: Q0_def b)
    with b show ?thesis by simp
  qed
  have Paff: "P z = Q0 + smult z Q1" if z: "z \<in> Z" for z
  proof (rule poly_eq_points[where D = "H0 - (Ss \<union> E z)" and pt = pt and n = k])
    show "finite (H0 - (Ss \<union> E z))" using fH0 by simp
    show "inj_on pt (H0 - (Ss \<union> E z))" using iH0 by (rule inj_on_diff)
    have fS: "finite (Ss \<union> E z)" using fE[OF z] fSs by simp
    have "card H0 - card (Ss \<union> E z) \<le> card (H0 - (Ss \<union> E z))" by (rule diff_card_le_card_Diff[OF fS])
    moreover have "card (Ss \<union> E z) \<le> card Ss + card (E z)" by (rule card_Un_le)
    ultimately show "k < card (H0 - (Ss \<union> E z))" using H0(2) cSs Ec[OF z] by arith
    show "degree (P z) \<le> k" by (rule dP[OF z])
    show "degree (Q0 + smult z Q1) \<le> k"
      by (rule degree_add_le[OF dQ0 order_trans[OF degree_smult_le dQ1]])
    show "poly (P z) (pt j) = poly (Q0 + smult z Q1) (pt j)" if "j \<in> H0 - (Ss \<union> E z)" for j
    proof -
      have jH: "j \<in> H" "j \<in> H0" "j \<notin> E z" "j \<notin> Ss" using that H0(1) by auto
      have "ua j + z * ub j = poly (P z) (pt j)" using Pv[OF z jH(1,3)] by (simp add: uz_def)
      then show ?thesis using onH0[OF jH(2,4)] by simp
    qed
  qed
  define T where "T = {j \<in> H. ua j \<noteq> poly Q0 (pt j) \<or> ub j \<noteq> poly Q1 (pt j)}"
  have cT: "card T \<le> e"
  proof (rule ccontr)
    assume "\<not> card T \<le> e"
    then have "e + 1 \<le> card T" by simp
    from obtain_subset_with_card_n[OF this]
    obtain T1 where T1: "T1 \<subseteq> T" "card T1 = e + 1" "finite T1" by metis
    define V where "V = (\<lambda>j. {z. (ua j - poly Q0 (pt j)) + z * (ub j - poly Q1 (pt j)) = 0})"
    have V1: "finite (V j) \<and> card (V j) \<le> 1" if "j \<in> T1" for j
    proof (cases "ub j - poly Q1 (pt j) = 0")
      case True
      then have "ua j - poly Q0 (pt j) \<noteq> 0" using that T1(1) by (auto simp add: T_def)
      then have "V j = {}" using True by (simp add: V_def)
      then show ?thesis by simp
    next
      case False
      define c where "c = (- (ua j - poly Q0 (pt j))) / (ub j - poly Q1 (pt j))"
      have sub: "V j \<subseteq> {c}"
      proof
        fix z assume "z \<in> V j"
        then have "(ua j - poly Q0 (pt j)) + z * (ub j - poly Q1 (pt j)) = 0"
          by (simp only: V_def mem_Collect_eq)
        then have "z * (ub j - poly Q1 (pt j)) = - (ua j - poly Q0 (pt j))"
          by (simp only: add_eq_0_iff)
        then have "z = c" unfolding c_def by (rule iffD2[OF nonzero_eq_divide_eq[OF False]])
        then show "z \<in> {c}" by simp
      qed
      have "finite (V j)" using sub by (rule finite_subset) simp
      moreover have "card (V j) \<le> card {c}" by (rule card_mono[OF _ sub]) simp
      ultimately show ?thesis by simp
    qed
    have ZV: "Z \<subseteq> (\<Union>j\<in>T1. V j)"
    proof
      fix z assume z: "z \<in> Z"
      have "\<not> T1 \<subseteq> E z" using card_mono[OF fE[OF z], of T1] T1(2) Ec[OF z] by auto
      then obtain j where j: "j \<in> T1" "j \<notin> E z" by blast
      then have jH: "j \<in> H" using T1(1) by (auto simp add: T_def)
      have "ua j + z * ub j = poly Q0 (pt j) + z * poly Q1 (pt j)"
        using Pv[OF z jH j(2)] Paff[OF z] by (simp add: uz_def)
      then have "z \<in> V j" by (simp add: V_def algebra_simps)
      with j(1) show "z \<in> (\<Union>j\<in>T1. V j)" by blast
    qed
    have "card Z \<le> card (\<Union>j\<in>T1. V j)" by (rule card_mono[OF _ ZV]) (use T1(3) V1 in auto)
    also have "\<dots> \<le> (\<Sum>j\<in>T1. card (V j))" by (rule card_UN_le[OF T1(3)])
    also have "\<dots> \<le> (\<Sum>j\<in>T1. 1)" by (rule sum_mono) (use V1 in auto)
    also have "\<dots> = e + 1" using T1(2) by simp
    finally show False using cZ Ne by arith
  qed
  have "T \<subseteq> H" by (auto simp add: T_def)
  moreover have "agree (H - T) ua Q0" using dQ0 by (auto simp add: agree_def T_def)
  moreover have "agree (H - T) ub Q1" using dQ1 by (auto simp add: agree_def T_def)
  ultimately show ?thesis using cT by blast
qed

end

section \<open>Rows with independent coefficients, over a finite field\<close>

locale rs_gap_fin = rs_gap pt H k e
  for pt :: "'i \<Rightarrow> 'a::{field,finite}" and H :: "'i set" and k e :: nat
begin

definition lcomb :: "'b set \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'i \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> 'i \<Rightarrow> 'a" where
  "lcomb B w0 w \<gamma> = (\<lambda>i. w0 i + (\<Sum>b\<in>B. \<gamma> b * w b i))"

definition tau1 :: nat where "tau1 = (2 * e + k + 1) * e + 1"

definition pcomb :: "'b set \<Rightarrow> 'a poly \<Rightarrow> ('b \<Rightarrow> 'a poly) \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> 'a poly" where
  "pcomb B p0 pb \<gamma> = p0 + (\<Sum>b\<in>B. smult (\<gamma> b) (pb b))"

lemma lcomb_decomp:
  "lcomb B w0 w \<gamma> j = poly (pcomb B p0 pb \<gamma>) (pt j)
     + ((w0 j - poly p0 (pt j)) + (\<Sum>b\<in>B. \<gamma> b * (w b j - poly (pb b) (pt j))))"
  by (simp add: lcomb_def pcomb_def poly_sum algebra_simps sum_subtractf)

lemma degree_pcomb:
  assumes "finite B" "degree p0 \<le> k" "\<forall>b\<in>B. degree (pb b) \<le> k"
  shows "degree (pcomb B p0 pb \<gamma>) \<le> k"
  unfolding pcomb_def
proof (rule degree_add_le[OF assms(2)])
  show "degree (\<Sum>b\<in>B. smult (\<gamma> b) (pb b)) \<le> k"
  proof (rule degree_sum_le[OF assms(1)])
    fix b assume "b \<in> B"
    then have "degree (pb b) \<le> k" using assms(3) by blast
    then show "degree (smult (\<gamma> b) (pb b)) \<le> k" by (rule order_trans[OF degree_smult_le])
  qed
qed

lemma finite_Gam: "finite B \<Longrightarrow> finite (B \<rightarrow>\<^sub>E (UNIV :: 'a set))"
  by (rule finite_PiE) auto

lemma card_Gam: "finite B \<Longrightarrow> card (B \<rightarrow>\<^sub>E (UNIV :: 'a set)) = CARD('a) ^ card B"
  by (simp add: card_PiE)

lemma affine_zero_count:
  fixes a :: "'b \<Rightarrow> 'a" and a0 :: 'a
  assumes fB: "finite B" and nz: "(\<exists>b\<in>B. a b \<noteq> 0) \<or> a0 \<noteq> 0"
  shows "card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0} * CARD('a) \<le> CARD('a) ^ card B"
proof (cases "\<exists>b\<in>B. a b \<noteq> 0")
  case False
  then have a0: "a0 \<noteq> 0" using nz by blast
  have "(\<Sum>b\<in>B. \<gamma> b * a b) = 0" for \<gamma> :: "'b \<Rightarrow> 'a"
    by (rule sum.neutral) (use False in auto)
  then have e0: "{\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0} = {}" using a0 by simp
  show ?thesis unfolding e0 by simp
next
  case True
  then obtain b where b: "b \<in> B" "a b \<noteq> 0" by blast
  define B' where "B' = B - {b}"
  have BB: "B = insert b B'" and bB': "b \<notin> B'" and fB': "finite B'" using b fB by (auto simp add: B'_def)
  define sol :: "('b \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> 'a" where
    "sol = (\<lambda>\<gamma>'. \<gamma>'(b := (- (a0 + (\<Sum>b'\<in>B'. \<gamma>' b' * a b'))) / a b))"
  have sub: "{\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0} \<subseteq> sol ` (B' \<rightarrow>\<^sub>E UNIV)"
  proof
    fix \<gamma> assume "\<gamma> \<in> {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0}"
    then have g: "\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV" and z: "a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0" by auto
    define \<gamma>' where "\<gamma>' = \<gamma>(b := undefined)"
    have g': "\<gamma>' \<in> B' \<rightarrow>\<^sub>E UNIV" using g by (auto simp add: \<gamma>'_def B'_def PiE_def extensional_def)
    define s where "s = (\<Sum>b'\<in>B'. \<gamma> b' * a b')"
    have s': "(\<Sum>b'\<in>B'. \<gamma>' b' * a b') = s"
      unfolding s_def by (rule sum.cong) (use bB' in \<open>auto simp add: \<gamma>'_def\<close>)
    have "(\<Sum>b\<in>B. \<gamma> b * a b) = \<gamma> b * a b + s" unfolding BB s_def using fB' bB' by simp
    then have z': "a0 + (\<gamma> b * a b + s) = 0" using z by simp
    have "\<gamma> b * a b = (a0 + (\<gamma> b * a b + s)) - (a0 + s)" by (simp add: algebra_simps)
    also have "\<dots> = - (a0 + s)" unfolding z' by simp
    finally have gb: "\<gamma> b = (- (a0 + s)) / a b" by (rule iffD2[OF nonzero_eq_divide_eq[OF b(2)]])
    have "sol \<gamma>' = \<gamma>'(b := (- (a0 + s)) / a b)" by (simp only: sol_def s')
    also have "\<dots> = \<gamma>'(b := \<gamma> b)" by (simp only: gb)
    also have "\<dots> = \<gamma>" by (simp add: \<gamma>'_def)
    finally have "sol \<gamma>' = \<gamma>" .
    with g' show "\<gamma> \<in> sol ` (B' \<rightarrow>\<^sub>E UNIV)" by (metis imageI)
  qed
  have "card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0} \<le> card (sol ` (B' \<rightarrow>\<^sub>E UNIV))"
    by (rule card_mono[OF _ sub]) (intro finite_imageI finite_Gam fB')
  also have "\<dots> \<le> card (B' \<rightarrow>\<^sub>E (UNIV :: 'a set))" by (rule card_image_le[OF finite_Gam[OF fB']])
  also have "\<dots> = CARD('a) ^ card B'" by (rule card_Gam[OF fB'])
  finally have "card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. a0 + (\<Sum>b\<in>B. \<gamma> b * a b) = 0} * CARD('a) \<le> CARD('a) ^ card B' * CARD('a)"
    by (rule mult_le_mono1)
  also have "\<dots> = CARD('a) ^ card B" unfolding BB using fB' bB' by simp
  finally show ?thesis .
qed

lemma count_insert_le:
  fixes Q :: "('b \<Rightarrow> 'a) \<Rightarrow> bool"
  assumes fB: "finite B" and bB: "b \<notin> B"
  shows "card {\<gamma> \<in> insert b B \<rightarrow>\<^sub>E UNIV. Q \<gamma>} \<le> (\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. card {z. Q (\<gamma>'(b := z))})"
proof -
  let ?f = "\<lambda>\<gamma>'. (\<lambda>z. \<gamma>'(b := z)) ` {z. Q (\<gamma>'(b := z))}"
  have fin: "finite (B \<rightarrow>\<^sub>E (UNIV :: 'a set))" by (rule finite_Gam[OF fB])
  have sub: "{\<gamma> \<in> insert b B \<rightarrow>\<^sub>E UNIV. Q \<gamma>} \<subseteq> (\<Union>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. ?f \<gamma>')"
  proof
    fix \<gamma> assume "\<gamma> \<in> {\<gamma> \<in> insert b B \<rightarrow>\<^sub>E UNIV. Q \<gamma>}"
    then have g: "\<gamma> \<in> insert b B \<rightarrow>\<^sub>E UNIV" and q: "Q \<gamma>" by auto
    define \<gamma>' where "\<gamma>' = \<gamma>(b := undefined)"
    have g': "\<gamma>' \<in> B \<rightarrow>\<^sub>E UNIV" using g bB by (auto simp add: \<gamma>'_def PiE_def extensional_def)
    have eq: "\<gamma>'(b := \<gamma> b) = \<gamma>" by (simp add: \<gamma>'_def)
    have "\<gamma> \<in> ?f \<gamma>'" by (rule image_eqI[where x = "\<gamma> b"]) (use q in \<open>simp_all add: eq\<close>)
    with g' show "\<gamma> \<in> (\<Union>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. ?f \<gamma>')" by blast
  qed
  have "card {\<gamma> \<in> insert b B \<rightarrow>\<^sub>E UNIV. Q \<gamma>} \<le> card (\<Union>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. ?f \<gamma>')"
    by (rule card_mono[OF _ sub]) (use fin in auto)
  also have "\<dots> \<le> (\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. card (?f \<gamma>'))" by (rule card_UN_le[OF fin])
  also have "\<dots> \<le> (\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. card {z. Q (\<gamma>'(b := z))})"
    by (rule sum_mono) (rule card_image_le, simp)
  finally show ?thesis .
qed

theorem rows_gap:
  fixes w :: "'b \<Rightarrow> 'i \<Rightarrow> 'a"
  assumes "finite B"
    and "(card B * tau1 + e) * CARD('a) ^ card B < card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)} * CARD('a)"
  shows "\<exists>T. T \<subseteq> H \<and> card T \<le> e \<and> (\<exists>p. agree (H - T) w0 p) \<and> (\<forall>b\<in>B. \<exists>p. agree (H - T) (w b) p)"
  using assms
proof (induction B arbitrary: w0 rule: finite_induct)
  case empty
  let ?S = "{\<gamma> \<in> ({} :: 'b set) \<rightarrow>\<^sub>E (UNIV :: 'a set). near (lcomb {} w0 w \<gamma>)}"
  have "card ?S \<noteq> 0"
  proof
    assume c0: "card ?S = 0"
    have "(card ({} :: 'b set) * tau1 + e) * CARD('a) ^ card ({} :: 'b set) < card ?S * CARD('a)"
      by (rule empty.prems)
    then show False unfolding c0 by simp
  qed
  then have "0 < card ?S" by (simp only: neq0_conv)
  then have "?S \<noteq> {}" by (metis card_gt_0_iff)
  then obtain \<gamma> where "near (lcomb {} w0 w \<gamma>)" by blast
  then have "near w0" by (simp add: lcomb_def)
  then show ?case unfolding near_def by blast
next
  case (insert b B)
  let ?q = "CARD('a)"
  let ?C = "card {\<gamma> \<in> insert b B \<rightarrow>\<^sub>E UNIV. near (lcomb (insert b B) w0 w \<gamma>)}"
  have fin: "finite (B \<rightarrow>\<^sub>E (UNIV :: 'a set))" by (rule finite_Gam[OF insert.hyps(1)])
  have cG: "card (B \<rightarrow>\<^sub>E (UNIV :: 'a set)) = ?q ^ card B" by (rule card_Gam[OF insert.hyps(1)])
  define lineof where "lineof = (\<lambda>\<gamma>' z i. lcomb B w0 w \<gamma>' i + z * w b i)"
  have comb_ins: "lcomb (insert b B) w0 w (\<gamma>'(b := z)) = lineof \<gamma>' z" for \<gamma>' z
  proof -
    have "(\<Sum>b'\<in>B. (\<gamma>'(b := z)) b' * w b' i) = (\<Sum>b'\<in>B. \<gamma>' b' * w b' i)" for i
      by (rule sum.cong) (use insert.hyps in auto)
    then show ?thesis using insert.hyps by (simp add: lcomb_def lineof_def fun_eq_iff algebra_simps)
  qed
  define n where "n = (\<lambda>\<gamma>'. card {z. near (lineof \<gamma>' z)})"
  define G where "G = {\<gamma>' \<in> B \<rightarrow>\<^sub>E UNIV. tau1 < n \<gamma>'}"
  have nle: "n \<gamma>' \<le> ?q" for \<gamma>' unfolding n_def by (rule card_mono) auto
  have cnt: "?C \<le> (\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. n \<gamma>')"
    using count_insert_le[OF insert.hyps(1,2), of "\<lambda>\<gamma>. near (lcomb (insert b B) w0 w \<gamma>)"]
    by (simp add: comb_ins n_def)
  have Gsum: "(\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. if \<gamma>' \<in> G then ?q else 0) = card G * ?q"
  proof -
    have "(B \<rightarrow>\<^sub>E UNIV) \<inter> G = G" by (auto simp add: G_def)
    then show ?thesis using sum.inter_restrict[OF fin, of "\<lambda>_. ?q" G] by simp
  qed
  have "(\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. n \<gamma>') \<le> (\<Sum>\<gamma>'\<in>B \<rightarrow>\<^sub>E UNIV. (if \<gamma>' \<in> G then ?q else 0) + tau1)"
  proof (rule sum_mono)
    fix \<gamma>' assume "\<gamma>' \<in> B \<rightarrow>\<^sub>E (UNIV :: 'a set)"
    then show "n \<gamma>' \<le> (if \<gamma>' \<in> G then ?q else 0) + tau1"
      using nle[of \<gamma>'] by (auto simp add: G_def)
  qed
  also have "\<dots> = card G * ?q + ?q ^ card B * tau1" by (simp add: sum.distrib Gsum cG)
  finally have cnt': "?C \<le> card G * ?q + ?q ^ card B * tau1" using cnt by simp
  have eq: "(card (insert b B) * tau1 + e) * ?q ^ card (insert b B)
      = ((card B * tau1 + e) * ?q ^ card B + tau1 * ?q ^ card B) * ?q"
    using insert.hyps by (simp add: algebra_simps)
  have 1: "((card B * tau1 + e) * ?q ^ card B + tau1 * ?q ^ card B) * ?q < ?C * ?q"
    using insert.prems unfolding eq .
  have 2: "?C * ?q \<le> (card G * ?q + ?q ^ card B * tau1) * ?q" by (rule mult_le_mono1[OF cnt'])
  have "(card B * tau1 + e) * ?q ^ card B + tau1 * ?q ^ card B < card G * ?q + ?q ^ card B * tau1"
    using less_le_trans[OF 1 2] by simp
  then have big: "(card B * tau1 + e) * ?q ^ card B < card G * ?q" by (simp add: mult.commute)
  have LG: "\<exists>T Q0 Q1. T \<subseteq> H \<and> card T \<le> e \<and> agree (H - T) (lcomb B w0 w \<gamma>') Q0 \<and> agree (H - T) (w b) Q1"
    if "\<gamma>' \<in> G" for \<gamma>'
  proof (rule line_gap[where Z = "{z. near (lineof \<gamma>' z)}"])
    show "finite {z. near (lineof \<gamma>' z)}" by simp
    show "(2 * e + k + 1) * e + 2 \<le> card {z. near (lineof \<gamma>' z)}"
      using that by (simp add: G_def n_def tau1_def)
    show "near (\<lambda>i. lcomb B w0 w \<gamma>' i + z * w b i)" if "z \<in> {z. near (lineof \<gamma>' z)}" for z
      using that by (simp add: lineof_def)
  qed
  have Gsub: "G \<subseteq> {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)}"
  proof
    fix \<gamma>' assume g: "\<gamma>' \<in> G"
    from LG[OF g] obtain T Q0 where "T \<subseteq> H" "card T \<le> e" "agree (H - T) (lcomb B w0 w \<gamma>') Q0" by blast
    then have "near (lcomb B w0 w \<gamma>')" unfolding near_def by blast
    with g show "\<gamma>' \<in> {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)}" by (simp add: G_def)
  qed
  have "card G \<le> card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)}"
    by (rule card_mono[OF _ Gsub]) (use fin in simp)
  then have "card G * ?q \<le> card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)} * ?q" by (rule mult_le_mono1)
  with big have "(card B * tau1 + e) * ?q ^ card B < card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)} * ?q"
    by (rule less_le_trans)
  from insert.IH[OF this] obtain T' where T': "T' \<subseteq> H" "card T' \<le> e"
    "\<exists>p. agree (H - T') w0 p" "\<forall>b'\<in>B. \<exists>p. agree (H - T') (w b') p" by blast
  obtain p0 where p0: "agree (H - T') w0 p0" using T'(3) by blast
  from bchoice[OF T'(4)] obtain pb where pb: "\<forall>b'\<in>B. agree (H - T') (w b') (pb b')" by blast
  have dp0: "degree p0 \<le> k" using p0 by (simp add: agree_def)
  have dpb: "\<forall>b'\<in>B. degree (pb b') \<le> k" using pb by (simp add: agree_def)
  define er0 where "er0 = (\<lambda>j. w0 j - poly p0 (pt j))"
  define er where "er = (\<lambda>b' j. w b' j - poly (pb b') (pt j))"
  define T2 where "T2 = {j \<in> H. er0 j \<noteq> 0 \<or> (\<exists>b'\<in>B. er b' j \<noteq> 0)}"
  have T2H: "T2 \<subseteq> H" by (auto simp add: T2_def)
  have T2sub: "T2 \<subseteq> T'" using p0 pb by (auto simp add: T2_def er0_def er_def agree_def)
  have fT': "finite T'" using T'(1) finH by (rule finite_subset)
  have fT2: "finite T2" using T2sub fT' by (rule finite_subset)
  have cT2: "card T2 \<le> e" using card_mono[OF fT' T2sub] T'(2) by simp
  have split: "lcomb B w0 w \<gamma>' j = poly (pcomb B p0 pb \<gamma>') (pt j) + (er0 j + (\<Sum>b'\<in>B. \<gamma>' b' * er b' j))" for \<gamma>' j
    unfolding er0_def er_def by (rule lcomb_decomp)
  have off: "er0 j + (\<Sum>b'\<in>B. \<gamma>' b' * er b' j) = 0" if "j \<in> H" "j \<notin> T2" for \<gamma>' :: "'b \<Rightarrow> 'a" and j
  proof -
    have "er0 j = 0" and "\<forall>b'\<in>B. er b' j = 0" using that by (auto simp add: T2_def)
    then show ?thesis by (simp add: sum.neutral)
  qed
  let ?Zj = "\<lambda>j. {\<gamma>' \<in> B \<rightarrow>\<^sub>E UNIV. er0 j + (\<Sum>b'\<in>B. \<gamma>' b' * er b' j) = 0}"
  define Bad where "Bad = (\<Union>j\<in>T2. ?Zj j)"
  have fBad: "finite Bad" unfolding Bad_def using fT2 fin by auto
  have cBad: "card Bad * ?q \<le> e * ?q ^ card B"
  proof -
    have "card Bad \<le> (\<Sum>j\<in>T2. card (?Zj j))" unfolding Bad_def by (rule card_UN_le[OF fT2])
    then have "card Bad * ?q \<le> (\<Sum>j\<in>T2. card (?Zj j)) * ?q" by (rule mult_le_mono1)
    also have "\<dots> = (\<Sum>j\<in>T2. card (?Zj j) * ?q)" by (rule sum_distrib_right)
    also have "\<dots> \<le> (\<Sum>j\<in>T2. ?q ^ card B)"
    proof (rule sum_mono)
      fix j assume "j \<in> T2"
      then have "(\<exists>b'\<in>B. er b' j \<noteq> 0) \<or> er0 j \<noteq> 0" by (auto simp add: T2_def)
      from affine_zero_count[OF insert.hyps(1) this] show "card (?Zj j) * ?q \<le> ?q ^ card B" .
    qed
    also have "\<dots> = card T2 * ?q ^ card B" by simp
    also have "\<dots> \<le> e * ?q ^ card B" using cT2 by (rule mult_le_mono1)
    finally show ?thesis .
  qed
  have "card Bad < card G"
  proof -
    have "card Bad * ?q \<le> e * ?q ^ card B" by (rule cBad)
    also have "\<dots> \<le> (card B * tau1 + e) * ?q ^ card B" by (rule mult_le_mono1) simp
    also have "\<dots> < card G * ?q" by (rule big)
    finally show ?thesis by simp
  qed
  have "\<not> G \<subseteq> Bad" using card_mono[OF fBad, of G] \<open>card Bad < card G\<close> by auto
  then obtain \<gamma>' where g': "\<gamma>' \<in> G" "\<gamma>' \<notin> Bad" by blast
  have gB: "\<gamma>' \<in> B \<rightarrow>\<^sub>E UNIV" using g'(1) by (simp add: G_def)
  from LG[OF g'(1)] obtain Tg Q0 Q1 where Tg: "Tg \<subseteq> H" "card Tg \<le> e"
    "agree (H - Tg) (lcomb B w0 w \<gamma>') Q0" "agree (H - Tg) (w b) Q1" by blast
  have cwc: "agree (H - T2) (lcomb B w0 w \<gamma>') (pcomb B p0 pb \<gamma>')"
    using degree_pcomb[OF insert.hyps(1) dp0 dpb, of \<gamma>'] off by (simp add: agree_def split)
  have Q0: "Q0 = pcomb B p0 pb \<gamma>'" by (rule agree_unique[OF Tg(1,2,3) T2H cT2 cwc])
  have T2Tg: "T2 \<subseteq> Tg"
  proof
    fix j assume j: "j \<in> T2"
    then have jH: "j \<in> H" by (simp add: T2_def)
    have ne: "er0 j + (\<Sum>b'\<in>B. \<gamma>' b' * er b' j) \<noteq> 0" using g'(2) gB j by (auto simp add: Bad_def)
    show "j \<in> Tg"
    proof (rule ccontr)
      assume "j \<notin> Tg"
      then have "lcomb B w0 w \<gamma>' j = poly Q0 (pt j)" using Tg(3) jH by (simp add: agree_def)
      then show False using ne by (simp add: split Q0)
    qed
  qed
  have a0: "agree (H - Tg) w0 p0" using dp0 T2Tg by (auto simp add: agree_def T2_def er0_def)
  have ab: "\<forall>b'\<in>B. agree (H - Tg) (w b') (pb b')" using dpb T2Tg by (auto simp add: agree_def T2_def er_def)
  show ?case using Tg(1,2,4) a0 ab by (intro exI[of _ Tg]) auto
qed

section \<open>The combination passes outside a set chosen with the coefficients in view\<close>

theorem check_gap:
  fixes w :: "'b \<Rightarrow> 'i \<Rightarrow> 'a"
  assumes fB: "finite B"
  shows "card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. \<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<exists>p. agree (H - S) (lcomb B w0 w \<gamma>) p)
             \<and> (\<exists>b\<in>B. \<nexists>p. agree (H - S) (w b) p)} * CARD('a)
         \<le> (card B * tau1 + e) * CARD('a) ^ card B"
proof -
  let ?q = "CARD('a)"
  let ?bad = "{\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. \<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<exists>p. agree (H - S) (lcomb B w0 w \<gamma>) p)
             \<and> (\<exists>b\<in>B. \<nexists>p. agree (H - S) (w b) p)}"
  have fin: "finite (B \<rightarrow>\<^sub>E (UNIV :: 'a set))" by (rule finite_Gam[OF fB])
  show ?thesis
  proof (cases "\<exists>T. T \<subseteq> H \<and> card T \<le> e \<and> (\<exists>p. agree (H - T) w0 p) \<and> (\<forall>b\<in>B. \<exists>p. agree (H - T) (w b) p)")
    case False
    have "\<not> (card B * tau1 + e) * ?q ^ card B < card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)} * ?q"
      using rows_gap[OF fB, of w0 w] False by blast
    then have le: "card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)} * ?q \<le> (card B * tau1 + e) * ?q ^ card B"
      by simp
    have "?bad \<subseteq> {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)}" unfolding near_def by blast
    then have "card ?bad \<le> card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)}"
      by (rule card_mono[rotated]) (use fin in simp)
    then have "card ?bad * ?q \<le> card {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. near (lcomb B w0 w \<gamma>)} * ?q" by (rule mult_le_mono1)
    with le show ?thesis by (rule le_trans[rotated])
  next
    case True
    then obtain T where T: "T \<subseteq> H" "card T \<le> e" "\<exists>p. agree (H - T) w0 p" "\<forall>b\<in>B. \<exists>p. agree (H - T) (w b) p"
      by blast
    obtain p0 where p0: "agree (H - T) w0 p0" using T(3) by blast
    from bchoice[OF T(4)] obtain pb where pb: "\<forall>b\<in>B. agree (H - T) (w b) (pb b)" by blast
    have dp0: "degree p0 \<le> k" using p0 by (simp add: agree_def)
    have dpb: "\<forall>b\<in>B. degree (pb b) \<le> k" using pb by (simp add: agree_def)
    define er0 where "er0 = (\<lambda>j. w0 j - poly p0 (pt j))"
    define er where "er = (\<lambda>b j. w b j - poly (pb b) (pt j))"
    have split: "lcomb B w0 w \<gamma> j = poly (pcomb B p0 pb \<gamma>) (pt j) + (er0 j + (\<Sum>b\<in>B. \<gamma> b * er b j))" for \<gamma> j
      unfolding er0_def er_def by (rule lcomb_decomp)
    have off: "er0 j + (\<Sum>b\<in>B. \<gamma> b * er b j) = 0" if "j \<in> H - T" for \<gamma> :: "'b \<Rightarrow> 'a" and j
    proof -
      have "er0 j = 0" using p0 that by (simp add: er0_def agree_def)
      moreover have "\<forall>b\<in>B. er b j = 0" using pb that by (simp add: er_def agree_def)
      ultimately show ?thesis by (simp add: sum.neutral)
    qed
    have cwc: "agree (H - T) (lcomb B w0 w \<gamma>) (pcomb B p0 pb \<gamma>)" for \<gamma>
      using degree_pcomb[OF fB dp0 dpb, of \<gamma>] off by (simp add: agree_def split)
    define Tr where "Tr = {j \<in> T. \<exists>b\<in>B. er b j \<noteq> 0}"
    have fT: "finite T" using T(1) finH by (rule finite_subset)
    have TrT: "Tr \<subseteq> T" by (auto simp add: Tr_def)
    have fTr: "finite Tr" using TrT fT by (rule finite_subset)
    have cTr: "card Tr \<le> e" using card_mono[OF fT TrT] T(2) by simp
    let ?Zj = "\<lambda>j. {\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV. er0 j + (\<Sum>b\<in>B. \<gamma> b * er b j) = 0}"
    have sub: "?bad \<subseteq> (\<Union>j\<in>Tr. ?Zj j)"
    proof
      fix \<gamma> assume "\<gamma> \<in> ?bad"
      then obtain S p b0 where g: "\<gamma> \<in> B \<rightarrow>\<^sub>E UNIV" and S: "S \<subseteq> H" "card S \<le> e"
        and p: "agree (H - S) (lcomb B w0 w \<gamma>) p" and b0: "b0 \<in> B" "\<nexists>p. agree (H - S) (w b0) p" by blast
      have pe: "p = pcomb B p0 pb \<gamma>" by (rule agree_unique[OF S p T(1,2) cwc])
      have "\<not> agree (H - S) (w b0) (pb b0)" using b0(2) by blast
      then obtain j where j: "j \<in> H - S" "w b0 j \<noteq> poly (pb b0) (pt j)"
        using dpb b0(1) by (auto simp add: agree_def)
      have jT: "j \<in> T"
      proof (rule ccontr)
        assume "j \<notin> T"
        then have "w b0 j = poly (pb b0) (pt j)" using pb b0(1) j(1) by (simp add: agree_def)
        with j(2) show False ..
      qed
      have jTr: "j \<in> Tr" using jT b0(1) j(2) by (auto simp add: Tr_def er_def)
      have "lcomb B w0 w \<gamma> j = poly p (pt j)" using p j(1) by (simp add: agree_def)
      then have "er0 j + (\<Sum>b\<in>B. \<gamma> b * er b j) = 0" by (simp add: split pe)
      then have "\<gamma> \<in> ?Zj j" using g by simp
      with jTr show "\<gamma> \<in> (\<Union>j\<in>Tr. ?Zj j)" by blast
    qed
    have "card ?bad \<le> card (\<Union>j\<in>Tr. ?Zj j)" by (rule card_mono[OF _ sub]) (use fTr fin in auto)
    also have "\<dots> \<le> (\<Sum>j\<in>Tr. card (?Zj j))" by (rule card_UN_le[OF fTr])
    finally have "card ?bad * ?q \<le> (\<Sum>j\<in>Tr. card (?Zj j)) * ?q" by (rule mult_le_mono1)
    also have "\<dots> = (\<Sum>j\<in>Tr. card (?Zj j) * ?q)" by (rule sum_distrib_right)
    also have "\<dots> \<le> (\<Sum>j\<in>Tr. ?q ^ card B)"
    proof (rule sum_mono)
      fix j assume "j \<in> Tr"
      then have "(\<exists>b\<in>B. er b j \<noteq> 0) \<or> er0 j \<noteq> 0" by (auto simp add: Tr_def)
      from affine_zero_count[OF fB this] show "card (?Zj j) * ?q \<le> ?q ^ card B" .
    qed
    also have "\<dots> = card Tr * ?q ^ card B" by simp
    also have "\<dots> \<le> e * ?q ^ card B" using cTr by (rule mult_le_mono1)
    also have "\<dots> \<le> (card B * tau1 + e) * ?q ^ card B" by (rule mult_le_mono1) simp
    finally show ?thesis .
  qed
qed

end

end
