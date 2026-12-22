theory Proximity_Ext
  imports Proximity_Gap
begin

text \<open>
  From one coefficient in a field \<open>'K\<close> to K coordinates in a subfield \<open>'f\<close>.

  The check of the protocol combines its rows with K independent challenge vectors over \<open>'f\<close>
  (in the code \<open>'f\<close> = GF(3329), K = 13: the coordinates of one coefficient of GF(3329^13)).
  \<open>check_gap\<close> bounds the bad event for one challenge vector over a field. Here the K
  conditions over \<open>'f\<close> are shown to be one condition over a field \<open>'K\<close> with a basis of K
  elements over \<open>'f\<close>, and the bound of \<open>check_gap\<close> over \<open>'K\<close> is carried back:
  \<open>late_check_count\<close>. The locale \<open>ext_basis\<close> says what is used of \<open>'K\<close>: an injective ring map
  \<open>\<iota>\<close> from \<open>'f\<close>, and K elements such that every element of \<open>'K\<close> is one combination of them
  with coefficients from \<open>\<iota>\<close>.
\<close>

definition rs_on :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'a::field) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> bool" where
  "rs_on k D pt v \<longleftrightarrow> (\<exists>p. degree p \<le> k \<and> (\<forall>i\<in>D. v i = poly p (pt i)))"

lemma (in rs_gap) rs_on_agree: "rs_on k D pt v \<longleftrightarrow> (\<exists>p. agree D v p)"
  by (simp add: rs_on_def agree_def)

lemma poly_upto_sum:
  fixes p :: "'a::comm_semiring_1 poly"
  assumes "degree p \<le> m"
  shows "poly p x = (\<Sum>l<Suc m. coeff p l * x ^ l)"
proof -
  have "poly p x = (\<Sum>l\<le>degree p. coeff p l * x ^ l)" by (rule poly_altdef)
  also have "\<dots> = (\<Sum>l<Suc m. coeff p l * x ^ l)"
    by (rule sum.mono_neutral_left) (use assms in \<open>auto simp add: coeff_eq_0\<close>)
  finally show ?thesis .
qed

lemma monom_sum_poly:
  fixes a :: "nat \<Rightarrow> 'a::comm_semiring_1"
  shows "degree (\<Sum>l<Suc m. monom (a l) l) \<le> m"
    and "poly (\<Sum>l<Suc m. monom (a l) l) x = (\<Sum>l<Suc m. a l * x ^ l)"
proof -
  show "degree (\<Sum>l<Suc m. monom (a l) l) \<le> m"
    by (rule degree_sum_le) (auto intro: order_trans[OF degree_monom_le])
  show "poly (\<Sum>l<Suc m. monom (a l) l) x = (\<Sum>l<Suc m. a l * x ^ l)"
    by (simp add: poly_sum poly_monom)
qed

locale ext_basis =
  fixes iota :: "'f::{field,finite} \<Rightarrow> 'K::{field,finite}" and bas :: "'k::finite \<Rightarrow> 'K"
  assumes iota_add: "\<And>x y. iota (x + y) = iota x + iota y"
    and iota_mult: "\<And>x y. iota (x * y) = iota x * iota y"
    and iota_one: "iota 1 = 1"
    and basis_bij: "bij (\<lambda>a. \<Sum>c\<in>UNIV. iota (a c) * bas c)"
begin

definition emb :: "('k \<Rightarrow> 'f) \<Rightarrow> 'K" where "emb a = (\<Sum>c\<in>UNIV. iota (a c) * bas c)"

definition crd :: "'K \<Rightarrow> 'k \<Rightarrow> 'f" where "crd = inv emb"

lemma emb_bij: "bij emb"
  using basis_bij by (simp add: emb_def[abs_def])

lemma emb_inj: "emb a = emb a' \<Longrightarrow> a = a'"
  using bij_is_inj[OF emb_bij] by (rule injD)

lemma emb_crd: "emb (crd x) = x"
  unfolding crd_def by (rule surj_f_inv_f[OF bij_is_surj[OF emb_bij]])

lemma iota_zero: "iota 0 = 0"
proof -
  have "iota 0 + iota 0 = iota 0 + 0" by (simp flip: iota_add)
  then show ?thesis by (rule add_left_imp_eq)
qed

lemma iota_sum: "iota (\<Sum>x\<in>A. f x) = (\<Sum>x\<in>A. iota (f x))"
  by (induction A rule: infinite_finite_induct) (simp_all add: iota_zero iota_add)

lemma iota_power: "iota (x ^ m) = iota x ^ m"
  by (induction m) (simp_all add: iota_one iota_mult)

lemma iota_inj: "inj iota"
proof (rule injI)
  fix x y :: 'f
  assume xy: "iota x = iota y"
  have "iota (x - y) + iota y = iota y + 0" using xy by (simp flip: iota_add)
  then have z: "iota (x - y) = 0" by simp
  show "x = y"
  proof (rule ccontr)
    assume "x \<noteq> y"
    have "iota (x - y) * iota (inverse (x - y)) = iota ((x - y) * inverse (x - y))" by (simp only: iota_mult)
    also have "\<dots> = iota 1" using \<open>x \<noteq> y\<close> by simp
    finally have "iota (x - y) * iota (inverse (x - y)) = 1" by (simp only: iota_one)
    with z show False by simp
  qed
qed

lemma emb_add: "emb (\<lambda>c. a c + a' c) = emb a + emb a'"
  by (simp add: emb_def iota_add distrib_right sum.distrib)

lemma emb_scale: "emb (\<lambda>c. x * a c) = iota x * emb a"
  unfolding emb_def iota_mult sum_distrib_left by (simp add: mult_ac)

lemma emb_scale': "emb (\<lambda>c. a c * x) = emb a * iota x"
  unfolding emb_def iota_mult sum_distrib_right by (simp add: mult_ac)

lemma emb_sum: "emb (\<lambda>c. \<Sum>b\<in>A. f b c) = (\<Sum>b\<in>A. emb (f b))"
  unfolding emb_def iota_sum sum_distrib_right by (rule sum.swap)

lemma card_K: "CARD('K) = CARD('f) ^ CARD('k)"
proof -
  have "CARD('K) = CARD('k \<Rightarrow> 'f)" using bij_betw_same_card[OF emb_bij] by simp
  also have "\<dots> = CARD('f) ^ CARD('k)"
    using finite_UNIV_card_ge_0[where 'a = 'k] finite_UNIV_card_ge_0[where 'a = 'f] by (simp add: card_fun)
  finally show ?thesis .
qed

subsection \<open>Polynomials\<close>

lemma iota_nz: "x \<noteq> 0 \<Longrightarrow> iota x \<noteq> 0"
  using injD[OF iota_inj, of x 0] by (auto simp add: iota_zero)

lemma degree_map_iota_le: "degree (map_poly iota p) \<le> degree p"
  by (simp add: degree_map_poly iota_nz)

lemma poly_map_iota:
  "poly (map_poly iota p) (iota x) = iota (poly p x)"
proof -
  have d: "degree (map_poly iota p) \<le> degree p" by (rule degree_map_iota_le)
  have "poly (map_poly iota p) (iota x) = (\<Sum>l<Suc (degree p). coeff (map_poly iota p) l * iota x ^ l)"
    by (rule poly_upto_sum[OF d])
  also have "\<dots> = (\<Sum>l<Suc (degree p). iota (coeff p l * x ^ l))"
    by (simp add: coeff_map_poly iota_zero iota_mult iota_power)
  also have "\<dots> = iota (poly p x)"
    by (simp add: iota_sum iota_add poly_upto_sum[of p "degree p"])
  finally show ?thesis .
qed

definition cmp :: "'K poly \<Rightarrow> nat \<Rightarrow> 'k \<Rightarrow> 'f poly" where
  "cmp P m c = (\<Sum>l<Suc m. monom (crd (coeff P l) c) l)"

lemma degree_cmp: "degree (cmp P m c) \<le> m"
  unfolding cmp_def by (rule monom_sum_poly(1))

lemma poly_cmp:
  assumes "degree P \<le> m"
  shows "poly P (iota x) = emb (\<lambda>c. poly (cmp P m c) x)"
proof -
  have "poly P (iota x) = (\<Sum>l<Suc m. coeff P l * iota x ^ l)" by (rule poly_upto_sum[OF assms])
  also have "\<dots> = (\<Sum>l<Suc m. emb (\<lambda>c. x ^ l * crd (coeff P l) c))"
    by (simp add: emb_scale emb_crd iota_power mult.commute)
  also have "\<dots> = emb (\<lambda>c. \<Sum>l<Suc m. x ^ l * crd (coeff P l) c)" by (simp only: emb_sum)
  also have "\<dots> = emb (\<lambda>c. poly (cmp P m c) x)"
    by (simp add: cmp_def poly_sum poly_monom mult.commute)
  finally show ?thesis .
qed

subsection \<open>Words\<close>

lemma rs_on_coords:
  fixes v :: "'k \<Rightarrow> 'i \<Rightarrow> 'f"
  shows "(\<forall>c. rs_on k D pt (v c)) \<longleftrightarrow> rs_on k D (\<lambda>i. iota (pt i)) (\<lambda>i. emb (\<lambda>c. v c i))"
proof
  assume "\<forall>c. rs_on k D pt (v c)"
  then have "\<forall>c. \<exists>p. degree p \<le> k \<and> (\<forall>i\<in>D. v c i = poly p (pt i))" by (simp add: rs_on_def)
  from choice[OF this] obtain p where p0: "\<forall>c. degree (p c) \<le> k \<and> (\<forall>i\<in>D. v c i = poly (p c) (pt i))"
    by blast
  have p: "\<And>c. degree (p c) \<le> k" "\<And>c i. i \<in> D \<Longrightarrow> v c i = poly (p c) (pt i)" using p0 by blast+
  define P where "P = (\<Sum>c\<in>UNIV. smult (bas c) (map_poly iota (p c)))"
  have dP: "degree P \<le> k" unfolding P_def
  proof (rule degree_sum_le)
    fix c :: 'k
    have "degree (map_poly iota (p c)) \<le> k" by (rule order_trans[OF degree_map_iota_le p(1)])
    then show "degree (smult (bas c) (map_poly iota (p c))) \<le> k" by (rule order_trans[OF degree_smult_le])
  qed simp
  have "emb (\<lambda>c. v c i) = poly P (iota (pt i))" if "i \<in> D" for i
  proof -
    have "poly P (iota (pt i)) = (\<Sum>c\<in>UNIV. bas c * iota (poly (p c) (pt i)))"
      by (simp add: P_def poly_sum poly_map_iota)
    also have "\<dots> = emb (\<lambda>c. v c i)" by (simp add: emb_def p(2)[OF that] mult.commute)
    finally show ?thesis by simp
  qed
  with dP show "rs_on k D (\<lambda>i. iota (pt i)) (\<lambda>i. emb (\<lambda>c. v c i))" by (auto simp add: rs_on_def)
next
  assume "rs_on k D (\<lambda>i. iota (pt i)) (\<lambda>i. emb (\<lambda>c. v c i))"
  then obtain P where dP: "degree P \<le> k" and P: "\<And>i. i \<in> D \<Longrightarrow> emb (\<lambda>c. v c i) = poly P (iota (pt i))"
    by (auto simp add: rs_on_def)
  have "v c i = poly (cmp P k c) (pt i)" if "i \<in> D" for c i
  proof -
    have "emb (\<lambda>c. v c i) = emb (\<lambda>c. poly (cmp P k c) (pt i))" using P[OF that] poly_cmp[OF dP] by simp
    then have "(\<lambda>c. v c i) = (\<lambda>c. poly (cmp P k c) (pt i))" by (rule emb_inj)
    then show ?thesis by (simp add: fun_eq_iff)
  qed
  then show "\<forall>c. rs_on k D pt (v c)" unfolding rs_on_def using degree_cmp by blast
qed

lemma rs_on_iota:
  fixes w :: "'i \<Rightarrow> 'f"
  shows "rs_on k D pt w \<longleftrightarrow> rs_on k D (\<lambda>i. iota (pt i)) (\<lambda>i. iota (w i))"
proof
  assume "rs_on k D pt w"
  then obtain p where p: "degree p \<le> k" "\<And>i. i \<in> D \<Longrightarrow> w i = poly p (pt i)" by (auto simp add: rs_on_def)
  have "degree (map_poly iota p) \<le> k" by (rule order_trans[OF degree_map_iota_le p(1)])
  moreover have "iota (w i) = poly (map_poly iota p) (iota (pt i))" if "i \<in> D" for i
    using that by (simp add: poly_map_iota p(2))
  ultimately show "rs_on k D (\<lambda>i. iota (pt i)) (\<lambda>i. iota (w i))" by (auto simp add: rs_on_def)
next
  assume "rs_on k D (\<lambda>i. iota (pt i)) (\<lambda>i. iota (w i))"
  then obtain P where dP: "degree P \<le> k" and P: "\<And>i. i \<in> D \<Longrightarrow> iota (w i) = poly P (iota (pt i))"
    by (auto simp add: rs_on_def)
  define o1 where "o1 = crd 1"
  have eo: "emb o1 = 1" by (simp add: o1_def emb_crd)
  have "o1 \<noteq> (\<lambda>_. 0)"
  proof
    assume "o1 = (\<lambda>_. 0)"
    then have "emb o1 = 0" by (simp add: emb_def iota_zero)
    with eo show False by simp
  qed
  then obtain c0 where c0: "o1 c0 \<noteq> 0" by auto
  have each: "w i * o1 c = poly (cmp P k c) (pt i)" if "i \<in> D" for i c
  proof -
    have "emb (\<lambda>c. w i * o1 c) = iota (w i) * emb o1" by (rule emb_scale)
    also have "\<dots> = poly P (iota (pt i))" using P[OF that] eo by simp
    also have "\<dots> = emb (\<lambda>c. poly (cmp P k c) (pt i))" by (rule poly_cmp[OF dP])
    finally have "(\<lambda>c. w i * o1 c) = (\<lambda>c. poly (cmp P k c) (pt i))" by (rule emb_inj)
    then show ?thesis by (simp add: fun_eq_iff)
  qed
  define p where "p = smult (inverse (o1 c0)) (cmp P k c0)"
  have "degree p \<le> k" unfolding p_def by (rule order_trans[OF degree_smult_le degree_cmp])
  moreover have "w i = poly p (pt i)" if "i \<in> D" for i
  proof -
    have "w i = inverse (o1 c0) * (w i * o1 c0)" using c0 by simp
    also have "\<dots> = poly p (pt i)" by (simp add: p_def each[OF that])
    finally show ?thesis .
  qed
  ultimately show "rs_on k D pt w" by (auto simp add: rs_on_def)
qed

subsection \<open>The bound\<close>

definition G :: "('k \<Rightarrow> 'b \<Rightarrow> 'f) \<Rightarrow> 'b \<Rightarrow> 'K" where "G \<gamma> b = emb (\<lambda>c. \<gamma> c b)"

lemma G_bij: "bij G"
proof -
  have "bij (\<lambda>\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<lambda>b c. \<gamma> c b)"
    by (rule o_bij[where g = "\<lambda>\<delta> c b. \<delta> b c"]) (simp_all add: fun_eq_iff o_def)
  moreover have "bij (\<lambda>\<delta> :: 'b \<Rightarrow> 'k \<Rightarrow> 'f. \<lambda>b. emb (\<delta> b))"
  proof (rule o_bij[where g = "\<lambda>\<Gamma> b. crd (\<Gamma> b)"])
    show "(\<lambda>\<Gamma> b. crd (\<Gamma> b)) \<circ> (\<lambda>\<delta> b. emb (\<delta> b)) = id"
      by (simp add: fun_eq_iff o_def crd_def inv_f_f[OF bij_is_inj[OF emb_bij]])
    show "(\<lambda>\<delta> b. emb (\<delta> b)) \<circ> (\<lambda>\<Gamma> b. crd (\<Gamma> b)) = id"
      by (simp add: fun_eq_iff o_def emb_crd)
  qed
  ultimately have "bij ((\<lambda>\<delta> :: 'b \<Rightarrow> 'k \<Rightarrow> 'f. \<lambda>b. emb (\<delta> b)) \<circ> (\<lambda>\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<lambda>b c. \<gamma> c b))"
    by (rule bij_comp)
  then show ?thesis by (simp add: G_def[abs_def] o_def)
qed

lemma comb_G:
  fixes w0 :: "'k \<Rightarrow> 'i \<Rightarrow> 'f" and w :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f"
  shows "emb (\<lambda>c. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i))
       = emb (\<lambda>c. w0 c i) + (\<Sum>b\<in>UNIV. G \<gamma> b * iota (w b i))"
proof -
  have "emb (\<lambda>c. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i)) = emb (\<lambda>c. w0 c i) + emb (\<lambda>c. \<Sum>b\<in>UNIV. \<gamma> c b * w b i)"
    by (rule emb_add)
  also have "emb (\<lambda>c. \<Sum>b\<in>UNIV. \<gamma> c b * w b i) = (\<Sum>b\<in>UNIV. emb (\<lambda>c. \<gamma> c b * w b i))"
    by (rule emb_sum)
  also have "\<dots> = (\<Sum>b\<in>UNIV. G \<gamma> b * iota (w b i))"
    by (simp add: emb_scale' G_def)
  finally show ?thesis .
qed

theorem late_check_count:
  fixes pt :: "'i \<Rightarrow> 'f" and w :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f" and w0 :: "'k \<Rightarrow> 'i \<Rightarrow> 'f"
  assumes finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
  shows "card {\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<exists>b0. \<not> rs_on k (H - S) pt (w b0))
            \<and> (\<forall>c. rs_on k (H - S) pt (\<lambda>i. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i)))} * CARD('f) ^ CARD('k)
       \<le> (CARD('b) * ((2 * e + k + 1) * e + 1) + e) * (CARD('f) ^ CARD('k)) ^ CARD('b)"
proof -
  let ?pt = "\<lambda>i. iota (pt i)"
  have inj': "inj_on ?pt H"
    using comp_inj_on[OF inj inj_on_subset[OF iota_inj subset_UNIV]] by (simp add: o_def)
  interpret K: rs_gap_fin ?pt H k e by unfold_locales (use finH inj' room in simp_all)
  define W0 where "W0 = (\<lambda>i. emb (\<lambda>c. w0 c i))"
  define W where "W = (\<lambda>b i. iota (w b i))"
  define badf where "badf = (\<lambda>\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<exists>b0. \<not> rs_on k (H - S) pt (w b0))
            \<and> (\<forall>c. rs_on k (H - S) pt (\<lambda>i. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i))))"
  define badK where "badK = (\<lambda>\<Gamma> :: 'b \<Rightarrow> 'K. \<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<exists>p. K.agree (H - S) (K.lcomb UNIV W0 W \<Gamma>) p)
             \<and> (\<exists>b\<in>UNIV. \<nexists>p. K.agree (H - S) (W b) p))"
  have iff: "badf \<gamma> \<longleftrightarrow> badK (G \<gamma>)" for \<gamma>
  proof -
    have l: "K.lcomb UNIV W0 W (G \<gamma>) = (\<lambda>i. emb (\<lambda>c. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i)))"
      by (simp add: K.lcomb_def W0_def W_def comb_G fun_eq_iff)
    have c: "(\<forall>c. rs_on k D pt (\<lambda>i. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i))) \<longleftrightarrow> (\<exists>p. K.agree D (K.lcomb UNIV W0 W (G \<gamma>)) p)"
      for D
      unfolding l K.rs_on_agree[symmetric]
      by (rule rs_on_coords[where v = "\<lambda>c i. w0 c i + (\<Sum>b\<in>UNIV. \<gamma> c b * w b i)" and D = D])
    have r: "rs_on k D pt (w b) \<longleftrightarrow> (\<exists>p. K.agree D (W b) p)" for D b
      unfolding W_def K.rs_on_agree[symmetric] by (rule rs_on_iota[where w = "w b" and D = D])
    show ?thesis unfolding badf_def badK_def c r by blast
  qed
  have PiU: "(UNIV :: 'b set) \<rightarrow>\<^sub>E (UNIV :: 'K set) = UNIV" by (auto simp add: PiE_def extensional_def Pi_def)
  have "card {\<gamma>. badf \<gamma>} = card (G ` {\<gamma>. badf \<gamma>})"
    by (rule card_image[symmetric]) (rule inj_on_subset[OF bij_is_inj[OF G_bij] subset_UNIV])
  also have "G ` {\<gamma>. badf \<gamma>} = {\<Gamma>. badK \<Gamma>}"
  proof
    show "G ` {\<gamma>. badf \<gamma>} \<subseteq> {\<Gamma>. badK \<Gamma>}" using iff by auto
    show "{\<Gamma>. badK \<Gamma>} \<subseteq> G ` {\<gamma>. badf \<gamma>}"
    proof
      fix \<Gamma> assume "\<Gamma> \<in> {\<Gamma>. badK \<Gamma>}"
      obtain \<gamma> where "\<Gamma> = G \<gamma>" using bij_is_surj[OF G_bij] by (metis surj_def)
      with \<open>\<Gamma> \<in> {\<Gamma>. badK \<Gamma>}\<close> iff show "\<Gamma> \<in> G ` {\<gamma>. badf \<gamma>}" by auto
    qed
  qed
  finally have cf: "card {\<gamma>. badf \<gamma>} = card {\<Gamma>. badK \<Gamma>}" .
  have "card {\<Gamma> \<in> UNIV \<rightarrow>\<^sub>E UNIV. badK \<Gamma>} * CARD('K) \<le> (card (UNIV :: 'b set) * K.tau1 + e) * CARD('K) ^ card (UNIV :: 'b set)"
    unfolding badK_def by (rule K.check_gap) simp
  then have "card {\<Gamma>. badK \<Gamma>} * CARD('K) \<le> (CARD('b) * K.tau1 + e) * CARD('K) ^ CARD('b)"
    by (simp add: PiU)
  then have "card {\<gamma>. badf \<gamma>} * CARD('K) \<le> (CARD('b) * K.tau1 + e) * CARD('K) ^ CARD('b)"
    by (simp only: cf)
  then show ?thesis by (simp add: badf_def card_K K.tau1_def)
qed

end

subsection \<open>Instance: the field over itself\<close>

global_interpretation self_basis: ext_basis "\<lambda>x :: 'f::{field,finite}. x" "\<lambda>_ :: unit. 1 :: 'f"
proof unfold_locales
  show "bij (\<lambda>a :: unit \<Rightarrow> 'f. \<Sum>c\<in>UNIV. a c * 1)"
  proof (rule o_bij[where g = "\<lambda>x _. x"])
    show "(\<lambda>x _. x) \<circ> (\<lambda>a :: unit \<Rightarrow> 'f. \<Sum>c\<in>UNIV. a c * 1) = id" by (simp add: fun_eq_iff UNIV_unit)
    show "(\<lambda>a :: unit \<Rightarrow> 'f. \<Sum>c\<in>UNIV. a c * 1) \<circ> (\<lambda>x _. x) = id" by (simp add: fun_eq_iff UNIV_unit)
  qed
qed simp_all

end
