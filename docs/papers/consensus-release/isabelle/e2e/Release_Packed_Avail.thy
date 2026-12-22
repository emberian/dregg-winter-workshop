theory Release_Packed_Avail
  imports Release_Decoder MPC_Active.Check_Sound
begin

text \<open>
  Availability of the packed release (\<open>release_packed\<close> of \<open>Release_Decoder\<close>, which is
  \<open>Params::release_attributed\<close> for \<open>ell_s > 1\<close> with \<open>list_decode_columns\<close> and
  \<open>decode_agreeing\<close>), for the acceptance rule "valid key and at least 2f + 1 agreeing
  columns" of commit 13cf42d of crates/pqtr-mpc.

  \<^item> \<open>release_packed_available\<close>: with at least 2f + 1 votes present that are true shares and at
    most f that are not, the function releases the key and r, names exactly the validators
    whose votes are not their shares, and counts the others. Hypotheses beyond that: a correct
    row decoder (locale \<open>row_decoder\<close>: Berlekamp-Massey, assumed), the list decoder
    (\<open>list_decoder\<close>: Guruswami-Sudan, assumed), a stage of the loop that the right votes reach
    (a fact about \<open>gs_params\<close>, proved for the default widths in \<open>release_available_100\<close> and
    \<open>release_available_2000\<close>), and \<open>hid_ok\<close> for every draw: the wrong columns that agree
    with the true polynomial in the drawn combination are within the radius of
    \<open>decode_agreeing\<close>.
  \<^item> \<open>not_hid_prob\<close>: for uniform weights one draw violates \<open>hid_ok\<close> with probability at most
    \<open>e / (t * |F|)\<close>, e the number of wrong columns and t the number of them that must hide at
    once. \<open>parallel_errors_hide_together\<close>: wrong columns whose errors are multiples of one
    vector hide together, so the probability is \<open>1 / |F|\<close> for such votes and no product over
    the columns holds.
  \<^item> \<open>ldc_loop_fail_prob\<close>, \<open>list_decode_fails_rarely\<close>, \<open>release_packed_fails_rarely\<close>,
    \<open>release_packed_fails_at_most_eight_draws\<close>: with independent uniform weights for every
    draw, as \<open>list_decode_columns\<close> draws them, the release differs from the outcome above with
    probability at most \<open>\<epsilon> ^ (8 * k)\<close>, \<open>\<epsilon>\<close> the bound for one draw and k the number of stages
    of the loop that the right votes reach. This is for the loop of commit 6f4ec59: eight draws
    at each multiplicity, and a new draw whenever a pass returns nothing and passed over a
    candidate that did not decode or that decoded to rows some column of its agreeing set is
    off. At a reached stage the true candidate is in every list, and if it decodes with all its
    columns on the decoded rows, those rows are the true ones and it is taken; so a pass there
    that returns nothing is always repeated.
\<close>

section \<open>A block is fixed by f + 1 columns and its slots\<close>

lemma block_fixed_on:
  fixes P T :: "'f::field poly"
  assumes xs: "distinct xs" and sl: "distinct slots" "set slots \<inter> set xs = {}"
    and dP: "degree P < f + length slots" and dT: "degree T < f + length slots"
    and slot: "\<And>b. b \<in> set slots \<Longrightarrow> poly P b = poly T b"
    and G: "G \<subseteq> {..<length xs}" "f + 1 \<le> card G" "\<And>i. i \<in> G \<Longrightarrow> poly P (xs ! i) = poly T (xs ! i)"
  shows "P = T"
proof -
  have fG: "finite G" using G(1) finite_subset[OF _ finite_lessThan] by blast
  have inj: "inj_on ((!) xs) G" by (rule inj_on_nth[OF xs]) (use G(1) in auto)
  let ?S = "(!) xs ` G \<union> set slots"
  have d: "(!) xs ` G \<inter> set slots = {}" using sl(2) G(1) by (auto simp add: subset_eq)
  have "card ?S = card ((!) xs ` G) + card (set slots)" by (rule card_Un_disjoint) (use fG d in auto)
  also have "\<dots> = card G + length slots" using inj sl(1) by (simp add: card_image distinct_card)
  finally have cS: "f + length slots < card ?S" using G(2) by linarith
  show ?thesis
  proof (rule Release_Decoder.poly_eq_on[where S="?S" and d="f + length slots - 1"])
    show "finite ?S" using fG by simp
    show "f + length slots - 1 < card ?S" using cS by linarith
    show "degree P \<le> f + length slots - 1" using dP by linarith
    show "degree T \<le> f + length slots - 1" using dT by linarith
    show "poly P x = poly T x" if xS: "x \<in> ?S" for x
      using xS slot G(3) by auto
  qed
qed

section \<open>The condition on one draw\<close>

text \<open>\<open>hid_ok xs cols T d w\<close>: with the weights w, the columns that agree with the combination of
  the true polynomials decode to them within the unique radius.\<close>

definition hid_ok :: "'f::field list \<Rightarrow> ('q::finite \<Rightarrow> 'f) list \<Rightarrow> ('q \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> ('q \<Rightarrow> 'f) \<Rightarrow> bool" where
  "hid_ok xs cols T d w \<longleftrightarrow>
     Suc d + 2 * card (set (agreement (map (poly (combp w T)) xs) (map (comb w) cols)) \<inter> col_bad xs cols T)
       \<le> length (agreement (map (poly (combp w T)) xs) (map (comb w) cols))"

definition hides :: "'f::field list \<Rightarrow> ('q::finite \<Rightarrow> 'f) list \<Rightarrow> ('q \<Rightarrow> 'f poly) \<Rightarrow> ('q \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> bool" where
  "hides xs cols T w i \<longleftrightarrow> poly (combp w T) (xs ! i) = comb w (cols ! i)"

lemma hides_comb: "hides xs cols T w i \<longleftrightarrow> comb w (\<lambda>q. (cols ! i) q - poly (T q) (xs ! i)) = 0"
  by (auto simp add: hides_def poly_combp comb_def right_diff_distrib sum_subtractf)

lemma agreement_true:
  assumes lc: "length cols = length xs"
  shows "set (agreement (map (poly (combp w T)) xs) (map (comb w) cols))
       = ({..<length xs} - col_bad xs cols T) \<union> {i \<in> col_bad xs cols T. hides xs cols T w i}"
proof -
  have r: "hides xs cols T w i" if "i < length xs" "i \<notin> col_bad xs cols T" for i
  proof -
    have "cols ! i = (\<lambda>q. poly (T q) (xs ! i))" using that by (auto simp add: col_bad_def fun_eq_iff)
    then show ?thesis by (simp add: hides_def poly_combp)
  qed
  have cb: "i < length xs" if "i \<in> col_bad xs cols T" for i using that by (simp add: col_bad_def)
  show ?thesis
    using lc r cb by (auto simp add: agreement hides_def)
qed

lemma hid_ok_count:
  assumes lc: "length cols = length xs"
  shows "hid_ok xs cols T d w
     \<longleftrightarrow> Suc d + card {i \<in> col_bad xs cols T. hides xs cols T w i} + card (col_bad xs cols T) \<le> length xs"
proof -
  let ?A = "agreement (map (poly (combp w T)) xs) (map (comb w) cols)"
  let ?B = "col_bad xs cols T" and ?H = "{i \<in> col_bad xs cols T. hides xs cols T w i}"
  have cbs: "?B \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
  have sA: "set ?A = ({..<length xs} - ?B) \<union> ?H" by (rule agreement_true[OF lc])
  have i: "set ?A \<inter> ?B = ?H" unfolding sA by auto
  have "length ?A = card (set ?A)" by (simp add: distinct_card agreement(1))
  also have "\<dots> = card ({..<length xs} - ?B) + card ?H"
    unfolding sA by (rule card_Un_disjoint) auto
  also have "card ({..<length xs} - ?B) = length xs - card ?B"
    using card_Diff_subset[OF finite_col_bad cbs] by simp
  finally have l: "length ?A = length xs - card ?B + card ?H" .
  have "card ?B \<le> length xs" using card_mono[OF finite_lessThan cbs] by simp
  then show ?thesis unfolding hid_ok_def i l by (intro iffI) linarith+
qed

section \<open>One draw: uniform weights\<close>

lemma pmf_bdd_integrable:
  fixes g :: "'a \<Rightarrow> real"
  assumes "\<And>x. \<bar>g x\<bar> \<le> B"
  shows "integrable (measure_pmf p) g"
  by (rule measure_pmf.integrable_const_bound[where B=B]) (use assms in auto)

lemma measure_bind_pmf_integral:
  fixes M :: "'x pmf" and f :: "'x \<Rightarrow> 'y pmf" and A :: "'y set"
  shows "measure (measure_pmf (bind_pmf M f)) A = (\<integral>x. measure (measure_pmf (f x)) A \<partial>measure_pmf M)"
proof -
  have m: "measure (measure_pmf p) A = pmf (map_pmf (\<lambda>y. y \<in> A) p) True" for p :: "'y pmf"
    by (simp add: pmf_map vimage_def)
  show ?thesis unfolding m map_bind_pmf by (simp add: pmf_bind)
qed

lemma hide_card:
  fixes \<delta> :: "'q::finite \<Rightarrow> 'f::{field,finite}"
  assumes nz: "\<delta> q0 \<noteq> 0"
  shows "card {w. comb w \<delta> = 0} * CARD('f) \<le> CARD('q \<Rightarrow> 'f)"
proof -
  let ?S = "{w :: 'q \<Rightarrow> 'f. comb w \<delta> = 0}"
  let ?g = "\<lambda>x :: ('q \<Rightarrow> 'f) \<times> 'f. (fst x)(q0 := fst x q0 + snd x)"
  have inj: "inj_on ?g (?S \<times> (UNIV :: 'f set))"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ?S \<times> UNIV" and y: "y \<in> ?S \<times> UNIV" and eq: "?g x = ?g y"
    have off: "fst x b = fst y b" if "b \<noteq> q0" for b using fun_cong[OF eq, of b] that by simp
    have "(\<Sum>b\<in>UNIV. fst x b * \<delta> b) - (\<Sum>b\<in>UNIV. fst y b * \<delta> b) = (fst x q0 - fst y q0) * \<delta> q0"
      by (rule sum_single_diff) (rule off)
    moreover have "comb (fst x) \<delta> = 0" "comb (fst y) \<delta> = 0" using x y by auto
    ultimately have "(fst x q0 - fst y q0) * \<delta> q0 = 0" by (simp add: comb_def)
    then have at: "fst x q0 = fst y q0" using nz by simp
    have ww: "fst x = fst y"
    proof (rule ext)
      fix b show "fst x b = fst y b" using off[of b] at by (cases "b = q0") simp_all
    qed
    have "snd x = snd y" using fun_cong[OF eq, of q0] at by simp
    with ww show "x = y" by (simp add: prod_eq_iff)
  qed
  have "card (?S \<times> (UNIV :: 'f set)) \<le> card (UNIV :: ('q \<Rightarrow> 'f) set)"
    by (rule card_inj_on_le[OF inj]) simp_all
  then show ?thesis by (simp add: card_cartesian_product)
qed

lemma hide_prob:
  fixes \<delta> :: "'q::finite \<Rightarrow> 'f::{field,finite}"
  assumes nz: "\<delta> q0 \<noteq> 0"
  shows "measure (measure_pmf (pmf_of_set (UNIV :: ('q \<Rightarrow> 'f) set))) {w. comb w \<delta> = 0} \<le> 1 / real CARD('f)"
proof -
  have "measure (measure_pmf (pmf_of_set (UNIV :: ('q \<Rightarrow> 'f) set))) {w. comb w \<delta> = 0}
      = real (card {w. comb w \<delta> = 0}) / real CARD('q \<Rightarrow> 'f)"
    by (simp add: measure_pmf_of_set)
  also have "\<dots> \<le> 1 / real CARD('f)"
    by (rule nat_frac_le[OF hide_card[where \<delta>=\<delta> and ?q0.0=q0, OF nz]]) simp_all
  finally show ?thesis .
qed

text \<open>The expected number of wrong columns that hide is their number over the size of the
  field; by Markov's inequality, t of them hide at once with probability at most
  \<open>e / (t |F|)\<close>.\<close>

lemma not_hid_prob:
  fixes xs :: "'f::{field,finite} list" and cols :: "('q::finite \<Rightarrow> 'f) list"
  assumes lc: "length cols = length xs" and t: "Suc d + card (col_bad xs cols T) \<le> length xs"
  shows "measure (measure_pmf (pmf_of_set (UNIV :: ('q \<Rightarrow> 'f) set))) {w. \<not> hid_ok xs cols T d w}
       \<le> real (card (col_bad xs cols T)) / (real (length xs - card (col_bad xs cols T) - d) * real CARD('f))"
proof -
  let ?P = "pmf_of_set (UNIV :: ('q \<Rightarrow> 'f) set)"
  let ?B = "col_bad xs cols T"
  define h where "h w = card {i \<in> ?B. hides xs cols T w i}" for w
  define tt where "tt = length xs - card ?B - d"
  have t0: "0 < tt" using t by (simp add: tt_def)
  have hB: "h w \<le> card ?B" for w unfolding h_def by (rule card_mono) auto
  have sub: "{w. \<not> hid_ok xs cols T d w} \<subseteq> {w. tt \<le> h w}"
    using t by (auto simp add: hid_ok_count[OF lc] h_def tt_def)
  have one: "measure (measure_pmf ?P) {w. hides xs cols T w i} \<le> 1 / real CARD('f)" if i: "i \<in> ?B" for i
  proof -
    from i obtain q0 where "(cols ! i) q0 \<noteq> poly (T q0) (xs ! i)" by (auto simp add: col_bad_def)
    then have nz: "(\<lambda>q. (cols ! i) q - poly (T q) (xs ! i)) q0 \<noteq> 0" by simp
    show ?thesis unfolding hides_comb
      by (rule hide_prob[where \<delta>="\<lambda>q. (cols ! i) q - poly (T q) (xs ! i)" and ?q0.0=q0, OF nz])
  qed
  have hs: "real (h w) = (\<Sum>i\<in>?B. indicat_real {w. hides xs cols T w i} w)" for w
  proof -
    have "(\<Sum>i\<in>?B. indicat_real {w. hides xs cols T w i} w) = (\<Sum>i\<in>?B. if hides xs cols T w i then 1 else 0)"
      by (rule sum.cong) (simp_all add: indicator_def)
    also have "\<dots> = real (card (?B \<inter> {i. hides xs cols T w i}))"
      by (simp add: sum.If_cases)
    also have "?B \<inter> {i. hides xs cols T w i} = {i \<in> ?B. hides xs cols T w i}" by auto
    finally show ?thesis by (simp add: h_def)
  qed
  have ih: "integrable (measure_pmf ?P) (\<lambda>w. real (h w))"
    by (rule pmf_bdd_integrable[where B="real (card ?B)"]) (use hB in simp)
  have Eh: "(\<integral>w. real (h w) \<partial>measure_pmf ?P) \<le> real (card ?B) / real CARD('f)"
  proof -
    have "(\<integral>w. real (h w) \<partial>measure_pmf ?P) = (\<integral>w. (\<Sum>i\<in>?B. indicat_real {w. hides xs cols T w i} w) \<partial>measure_pmf ?P)"
      by (simp add: hs)
    also have "\<dots> = (\<Sum>i\<in>?B. \<integral>w. indicat_real {w. hides xs cols T w i} w \<partial>measure_pmf ?P)"
      by (rule Bochner_Integration.integral_sum) (rule pmf_bdd_integrable[where B=1], simp add: indicator_def)
    also have "\<dots> = (\<Sum>i\<in>?B. measure (measure_pmf ?P) {w. hides xs cols T w i})" by simp
    also have "\<dots> \<le> (\<Sum>i\<in>?B. 1 / real CARD('f))" by (rule sum_mono) (rule one)
    also have "\<dots> = real (card ?B) / real CARD('f)" by simp
    finally show ?thesis .
  qed
  have "measure (measure_pmf ?P) {w. \<not> hid_ok xs cols T d w} \<le> measure (measure_pmf ?P) {w. tt \<le> h w}"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> = (\<integral>w. indicat_real {w. tt \<le> h w} w \<partial>measure_pmf ?P)" by simp
  also have "\<dots> \<le> (\<integral>w. real (h w) / real tt \<partial>measure_pmf ?P)"
  proof (rule integral_mono)
    show "integrable (measure_pmf ?P) (indicat_real {w. tt \<le> h w})"
      by (rule pmf_bdd_integrable[where B=1]) (simp add: indicator_def)
    show "integrable (measure_pmf ?P) (\<lambda>w. real (h w) / real tt)"
      by (rule pmf_bdd_integrable[where B="real (card ?B) / real tt"]) (use hB t0 in \<open>simp add: divide_right_mono\<close>)
    fix w show "indicat_real {w. tt \<le> h w} w \<le> real (h w) / real tt"
      using t0 by (simp add: indicator_def field_simps)
  qed
  also have "\<dots> = (\<integral>w. real (h w) \<partial>measure_pmf ?P) / real tt" by simp
  also have "\<dots> \<le> (real (card ?B) / real CARD('f)) / real tt"
    by (rule divide_right_mono[OF Eh]) simp
  also have "\<dots> = real (card ?B) / (real tt * real CARD('f))" by (simp add: mult.commute)
  finally show ?thesis unfolding tt_def .
qed

text \<open>No product over the wrong columns holds: if their errors are multiples of one vector, the
  weights that hide one of them hide all of them.\<close>

lemma parallel_errors_hide_together:
  fixes xs :: "'f::{field,finite} list" and cols :: "('q::finite \<Rightarrow> 'f) list"
  assumes par: "\<And>i. i \<in> col_bad xs cols T \<Longrightarrow> \<exists>c. \<forall>q. (cols ! i) q - poly (T q) (xs ! i) = c * \<delta> q"
    and w: "comb w \<delta> = 0"
  shows "{i \<in> col_bad xs cols T. hides xs cols T w i} = col_bad xs cols T"
proof -
  have "hides xs cols T w i" if i: "i \<in> col_bad xs cols T" for i
  proof -
    from par[OF i] obtain c where c: "\<And>q. (cols ! i) q - poly (T q) (xs ! i) = c * \<delta> q" by blast
    have "comb w (\<lambda>q. (cols ! i) q - poly (T q) (xs ! i)) = c * comb w \<delta>"
      by (simp add: c comb_def sum_distrib_left mult_ac)
    then show ?thesis by (simp add: hides_comb w)
  qed
  then show ?thesis by auto
qed

corollary parallel_errors_defeat_one_draw:
  fixes xs :: "'f::{field,finite} list" and cols :: "('q::finite \<Rightarrow> 'f) list"
  assumes lc: "length cols = length xs"
    and par: "\<And>i. i \<in> col_bad xs cols T \<Longrightarrow> \<exists>c. \<forall>q. (cols ! i) q - poly (T q) (xs ! i) = c * \<delta> q"
    and w: "comb w \<delta> = 0" and many: "length xs < Suc d + 2 * card (col_bad xs cols T)"
  shows "\<not> hid_ok xs cols T d w"
proof -
  have "{i \<in> col_bad xs cols T. hides xs cols T w i} = col_bad xs cols T"
    using par w by (rule parallel_errors_hide_together)
  then have e: "card {i \<in> col_bad xs cols T. hides xs cols T w i} = card (col_bad xs cols T)" by (rule arg_cong)
  have n: "\<not> (Suc d + card {i \<in> col_bad xs cols T. hides xs cols T w i} + card (col_bad xs cols T) \<le> length xs)"
    using many e by linarith
  have iff: "hid_ok xs cols T d w
     \<longleftrightarrow> Suc d + card {i \<in> col_bad xs cols T. hides xs cols T w i} + card (col_bad xs cols T) \<le> length xs"
    by (rule hid_ok_count[OF lc])
  from n iff show ?thesis by blast
qed

section \<open>The loop over stages and draws, with fresh weights for every pass\<close>

lemma ldc_loop_cong:
  assumes "\<And>s a k. dn \<le> k \<Longrightarrow> F s a k = F' s a k" and "\<And>s a k. dn \<le> k \<Longrightarrow> U s a k = U' s a k"
  shows "ldc_loop F U sts j dn = ldc_loop F' U' sts j dn"
  using assms
proof (induction F U sts j dn rule: ldc_loop.induct)
  case (1 F U j dn)
  show ?case by simp
next
  case (2 F U s a sts j dn)
  have f: "F s a dn = F' s a dn" and u: "U s a dn = U' s a dn" using "2.prems" by simp_all
  have L: "ldc_loop F U ((s, a) # sts) j dn = (case F s a dn of Some r \<Rightarrow> Some r
     | None \<Rightarrow> if U s a dn \<and> j + 1 < 8 then ldc_loop F U ((s, a) # sts) (j + 1) (dn + 1) else ldc_loop F U sts 0 (dn + 1))"
    by (rule ldc_loop.simps(2))
  have L': "ldc_loop F' U' ((s, a) # sts) j dn = (case F' s a dn of Some r \<Rightarrow> Some r
     | None \<Rightarrow> if U' s a dn \<and> j + 1 < 8 then ldc_loop F' U' ((s, a) # sts) (j + 1) (dn + 1) else ldc_loop F' U' sts 0 (dn + 1))"
    by (rule ldc_loop.simps(2))
  show ?case
  proof (cases "F s a dn")
    case (Some r)
    show ?thesis unfolding L L' f[symmetric] Some option.case by (rule refl)
  next
    case None
    show ?thesis
    proof (cases "U s a dn \<and> j + 1 < 8")
      case True
      have e: "ldc_loop F U ((s, a) # sts) (j + 1) (dn + 1) = ldc_loop F' U' ((s, a) # sts) (j + 1) (dn + 1)"
        by (rule "2.IH"(1)[OF None True]) (use "2.prems" in auto)
      show ?thesis unfolding L L' f[symmetric] u[symmetric] None option.case if_P[OF True] by (rule e)
    next
      case False
      have e: "ldc_loop F U sts 0 (dn + 1) = ldc_loop F' U' sts 0 (dn + 1)"
        by (rule "2.IH"(2)[OF None False]) (use "2.prems" in auto)
      show ?thesis unfolding L L' f[symmetric] u[symmetric] None option.case if_not_P[OF False] by (rule e)
    qed
  qed
qed

text \<open>
  A pass at a stage with weights w gives \<open>F0 w s a\<close>. Whatever a pass returns is \<open>good\<close>
  (\<open>only\<close>); a pass at a stage of \<open>reached\<close> with weights that are \<open>ok\<close> returns something
  (\<open>succ\<close>), and one that returns nothing had a candidate, so that it is repeated (\<open>redraw\<close>). The
  weights of the draws are independent with law D, and one draw is not \<open>ok\<close> with probability at
  most \<open>\<epsilon>\<close>. Then the loop ends with something else than \<open>good\<close> with probability at most \<open>\<epsilon>\<close>
  to eight times the number of stages of \<open>reached\<close>: each of them has eight draws of its own.
\<close>

lemma ldc_loop_fail_prob:
  fixes F0 :: "'w \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'r option" and U0 :: "'w \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" and D :: "'w pmf"
  assumes only: "\<And>w s a r. (s, a) \<in> S \<Longrightarrow> F0 w s a = Some r \<Longrightarrow> r = good"
    and succ: "\<And>w s a. (s, a) \<in> S \<Longrightarrow> reached (s, a) \<Longrightarrow> ok w \<Longrightarrow> F0 w s a \<noteq> None"
    and redraw: "\<And>w s a. (s, a) \<in> S \<Longrightarrow> reached (s, a) \<Longrightarrow> F0 w s a = None \<Longrightarrow> U0 w s a"
    and eps: "measure (measure_pmf D) {w. \<not> ok w} \<le> \<epsilon>" and e0: "0 \<le> \<epsilon>" and e1: "\<epsilon> \<le> 1"
  shows "set sts \<subseteq> S \<Longrightarrow> dn + 8 * length sts \<le> DN \<Longrightarrow>
     measure (measure_pmf (Pi_pmf {dn..<DN} dflt (\<lambda>_. D)))
       {wts. ldc_loop (\<lambda>s a k. F0 (wts k) s a) (\<lambda>s a k. U0 (wts k) s a) sts 0 dn \<noteq> Some good}
     \<le> \<epsilon> ^ (8 * length (filter reached sts))"
proof (induction sts arbitrary: dn)
  case Nil
  show ?case by simp
next
  case (Cons st sts)
  obtain s a where st: "st = (s, a)" by (cases st)
  have inS: "(s, a) \<in> S" and subS: "set sts \<subseteq> S" using Cons.prems(1) by (simp_all add: st)
  let ?lp = "\<lambda>wts l j k. ldc_loop (\<lambda>s a k. F0 (wts k) s a) (\<lambda>s a k. U0 (wts k) s a) l j k"
  define c where "c = length (filter reached sts)"
  define B where "B = \<epsilon> ^ (8 * c)"
  have B0: "0 \<le> B" unfolding B_def using e0 by simp
  have inner: "measure (measure_pmf (Pi_pmf {m..<DN} dflt (\<lambda>_. D))) {wts. ?lp wts ((s, a) # sts) j m \<noteq> Some good}
      \<le> (if reached (s, a) then \<epsilon> ^ (8 - j) else 1) * B"
    if "j < 8" "m + (8 - j) + 8 * length sts \<le> DN" for j m
    using that
  proof (induction "8 - j" arbitrary: j m rule: less_induct)
    case less
    have j8: "j < 8" by (rule less.prems(1))
    have mDN: "m < DN" using less.prems by linarith
    let ?Pi' = "Pi_pmf {m + 1..<DN} dflt (\<lambda>_. D)"
    have ins: "{m..<DN} = insert m {m + 1..<DN}" using mDN by auto
    have spl: "Pi_pmf {m..<DN} dflt (\<lambda>_. D) = bind_pmf D (\<lambda>w. map_pmf (\<lambda>\<rho>. \<rho>(m := w)) ?Pi')"
      unfolding ins by (subst Pi_pmf_insert') (simp_all add: map_pmf_def)
    define Bad where "Bad = {wts. ?lp wts ((s, a) # sts) j m \<noteq> Some good}"
    let ?phi = "\<lambda>w. measure (measure_pmf ?Pi') {\<rho>. \<rho>(m := w) \<in> Bad}"
    have r2: "(m + 1) + 8 * length sts \<le> DN" using less.prems by linarith
    have m2: "measure (measure_pmf ?Pi') {\<rho>. ?lp \<rho> sts 0 (m + 1) \<noteq> Some good} \<le> B"
      unfolding B_def c_def by (rule Cons.IH[OF subS r2])
    have m1: "measure (measure_pmf ?Pi') {\<rho>. ?lp \<rho> ((s, a) # sts) (j + 1) (m + 1) \<noteq> Some good}
        \<le> (if reached (s, a) then \<epsilon> ^ (7 - j) else 1) * B"
      if j7: "j + 1 < 8"
    proof -
      have h1: "8 - (j + 1) < 8 - j" using j7 by simp
      have h3: "(m + 1) + (8 - (j + 1)) + 8 * length sts \<le> DN" using less.prems j7 by linarith
      have e: "8 - (j + 1) = 7 - j" by simp
      show ?thesis using less.hyps[OF h1 j7 h3] unfolding e .
    qed
    have shift: "?lp (\<rho>(m := w)) l i (m + 1) = ?lp \<rho> l i (m + 1)" for \<rho> w l i
      by (rule ldc_loop_cong) auto
    have unf: "?lp (\<rho>(m := w)) ((s, a) # sts) j m = (case F0 w s a of Some r \<Rightarrow> Some r
        | None \<Rightarrow> if U0 w s a \<and> j + 1 < 8 then ?lp \<rho> ((s, a) # sts) (j + 1) (m + 1) else ?lp \<rho> sts 0 (m + 1))" for \<rho> w
    proof -
      have E: "?lp (\<rho>(m := w)) ((s, a) # sts) j m = (case F0 ((\<rho>(m := w)) m) s a of Some r \<Rightarrow> Some r
        | None \<Rightarrow> if U0 ((\<rho>(m := w)) m) s a \<and> j + 1 < 8 then ?lp (\<rho>(m := w)) ((s, a) # sts) (j + 1) (m + 1)
                  else ?lp (\<rho>(m := w)) sts 0 (m + 1))"
        by (rule ldc_loop.simps(2))
      have up: "(\<rho>(m := w)) m = w" by simp
      show ?thesis unfolding E shift up by (rule refl)
    qed
    have badu: "\<rho>(m := w) \<in> Bad \<longleftrightarrow> (case F0 w s a of Some r \<Rightarrow> Some r
        | None \<Rightarrow> if U0 w s a \<and> j + 1 < 8 then ?lp \<rho> ((s, a) # sts) (j + 1) (m + 1) else ?lp \<rho> sts 0 (m + 1)) \<noteq> Some good" for \<rho> w
      unfolding Bad_def mem_Collect_eq unf by (rule refl)
    define K' where "K' = (if reached (s, a) then \<epsilon> ^ (7 - j) else 1)"
    have K'0: "0 \<le> K'" unfolding K'_def using e0 by simp
    have KB0: "0 \<le> K' * B" using K'0 B0 by simp
    have phi_le: "?phi w \<le> K' * B" for w
    proof (cases "F0 w s a")
      case (Some r)
      then have "r = good" using only[OF inS] by simp
      then have "{\<rho>. \<rho>(m := w) \<in> Bad} = {}" unfolding badu Some option.case by simp
      then show ?thesis using KB0 by simp
    next
      case None
      show ?thesis
      proof (cases "U0 w s a \<and> j + 1 < 8")
        case True
        then have j7: "j + 1 < 8" by simp
        have eq: "{\<rho>. \<rho>(m := w) \<in> Bad} = {\<rho>. ?lp \<rho> ((s, a) # sts) (j + 1) (m + 1) \<noteq> Some good}"
          unfolding badu None option.case if_P[OF True] by (rule refl)
        show ?thesis unfolding eq K'_def by (rule m1[OF j7])
      next
        case False
        have eq: "{\<rho>. \<rho>(m := w) \<in> Bad} = {\<rho>. ?lp \<rho> sts 0 (m + 1) \<noteq> Some good}"
          unfolding badu None option.case if_not_P[OF False] by (rule refl)
        have K1: "K' = 1"
        proof (cases "reached (s, a)")
          case True
          have "U0 w s a" by (rule redraw[OF inS True None])
          with False have "j = 7" using j8 by simp
          then show ?thesis using True by (simp add: K'_def)
        next
          case False
          then show ?thesis by (simp add: K'_def)
        qed
        have "measure (measure_pmf ?Pi') {\<rho>. ?lp \<rho> sts 0 (m + 1) \<noteq> Some good} \<le> K' * B"
          unfolding K1 using m2 by simp
        then show ?thesis unfolding eq .
      qed
    qed
    have phi_ok: "?phi w = 0" if "reached (s, a)" "ok w" for w
    proof -
      from succ[OF inS that] obtain r where r: "F0 w s a = Some r" by auto
      then have "r = good" using only[OF inS] by simp
      then have "{\<rho>. \<rho>(m := w) \<in> Bad} = {}" unfolding badu r option.case by simp
      then show ?thesis by simp
    qed
    have iphi: "integrable (measure_pmf D) ?phi"
      by (rule pmf_bdd_integrable[where B=1]) simp
    have tot: "measure (measure_pmf (Pi_pmf {m..<DN} dflt (\<lambda>_. D))) Bad = (\<integral>w. ?phi w \<partial>measure_pmf D)"
      unfolding spl
      by (subst measure_bind_pmf_integral) (simp add: vimage_def)
    have final: "(\<integral>w. ?phi w \<partial>measure_pmf D) \<le> (if reached (s, a) then \<epsilon> ^ (8 - j) else 1) * B"
    proof (cases "reached (s, a)")
      case False
      have K1: "K' = 1" using False by (simp add: K'_def)
      have pb: "?phi w \<le> B" for w using phi_le[of w] unfolding K1 by simp
      have "(\<integral>w. ?phi w \<partial>measure_pmf D) \<le> B"
        by (rule measure_pmf.integral_le_const[OF iphi], rule AE_I2, rule pb)
      then show ?thesis using False by simp
    next
      case True
      have K: "K' = \<epsilon> ^ (7 - j)" using True by (simp add: K'_def)
      have "(\<integral>w. ?phi w \<partial>measure_pmf D) \<le> (\<integral>w. indicat_real {w. \<not> ok w} w * (K' * B) \<partial>measure_pmf D)"
      proof (rule integral_mono[OF iphi])
        show "integrable (measure_pmf D) (\<lambda>w. indicat_real {w. \<not> ok w} w * (K' * B))"
          by (rule pmf_bdd_integrable[where B="K' * B"]) (use KB0 in \<open>simp add: indicator_def\<close>)
        fix w show "?phi w \<le> indicat_real {w. \<not> ok w} w * (K' * B)"
        proof (cases "ok w")
          case True
          with phi_ok[OF \<open>reached (s, a)\<close> True] show ?thesis by simp
        next
          case False
          with phi_le[of w] show ?thesis by simp
        qed
      qed
      also have "\<dots> = measure (measure_pmf D) {w. \<not> ok w} * (K' * B)" by simp
      also have "\<dots> \<le> \<epsilon> * (K' * B)" by (rule mult_right_mono[OF eps KB0])
      also have "\<dots> = \<epsilon> ^ (8 - j) * B"
      proof -
        have "8 - j = Suc (7 - j)" using j8 by simp
        then show ?thesis by (simp add: K mult_ac)
      qed
      finally show ?thesis using True by simp
    qed
    have goal_eq: "{wts. ?lp wts ((s, a) # sts) j m \<noteq> Some good} = Bad" by (simp only: Bad_def)
    show ?case unfolding goal_eq tot by (rule final)
  qed
  have pre: "dn + (8 - 0) + 8 * length sts \<le> DN" using Cons.prems(2) by simp
  have "measure (measure_pmf (Pi_pmf {dn..<DN} dflt (\<lambda>_. D))) {wts. ?lp wts ((s, a) # sts) 0 dn \<noteq> Some good}
      \<le> (if reached (s, a) then \<epsilon> ^ (8 - 0) else 1) * B"
    by (rule inner[OF _ pre]) simp
  also have "\<dots> = \<epsilon> ^ (8 * length (filter reached ((s, a) # sts)))"
    by (simp add: B_def c_def power_add)
  finally show ?case unfolding st .
qed

section \<open>The packed release\<close>

context row_decoder
begin

text \<open>The setting of \<open>Release_Decoder\<close> for the columns of the blocks, with at least 2f + 1
  columns on the true polynomials.\<close>

context
  fixes xs :: "'a list" and cols :: "('q::finite \<Rightarrow> 'a) list" and T :: "'q \<Rightarrow> 'a poly" and d f :: nat
    and slots :: "'a list" and acc :: "('q \<Rightarrow> 'a poly) \<Rightarrow> bool"
  assumes xs: "distinct xs" and lc: "length cols = length xs"
    and dT: "\<And>q. degree (T q) \<le> d" and dd: "Suc d = f + length slots" and wf: "d < 2 * f + 1"
    and sl: "distinct slots" "set slots \<inter> set xs = {}"
    and few: "card (col_bad xs cols T) \<le> f"
    and accT: "acc T" and acc1: "\<And>P q b. acc P \<Longrightarrow> b \<in> set slots \<Longrightarrow> poly (P q) b = poly (T q) b"
    and quo: "2 * f + 1 + card (col_bad xs cols T) \<le> length xs"
    and ne: "slots \<noteq> []"
begin

text \<open>The unique-decoding branch: a result whose key is valid is the true one. A polynomial
  other than T with the right slot values agrees with at most f - 1 of the columns on T, so it
  is not within the unique radius.\<close>

lemma unique_valid_is_true:
  assumes dc: "decode_columns rd L xs (Suc d) cols = Some (P, bad)" and ac: "acc P"
  shows "P = T" and "bad = col_bad xs cols T"
proof -
  have k0: "0 < Suc d" by simp
  note ck = decode_columns_checked[OF xs lc k0 dc]
  have cbs: "col_bad xs cols T \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
  have l1: "1 \<le> length slots" using ne by (cases slots) simp_all
  have PT: "P q = T q" for q
  proof -
    let ?E = "lerr xs (map (\<lambda>c. c q) cols) (P q)"
    define G where "G = {..<length xs} - col_bad xs cols T - ?E"
    have r: "Suc d + 2 * card ?E \<le> length xs" by (rule ck(4))
    have c1: "card ({..<length xs} - col_bad xs cols T) = length xs - card (col_bad xs cols T)"
      using card_Diff_subset[OF finite_col_bad cbs] by simp
    have c2: "card ({..<length xs} - col_bad xs cols T) - card ?E \<le> card G"
      unfolding G_def by (rule diff_card_le_card_Diff) simp
    have cG: "f + 1 \<le> card G" using c1 c2 r quo few dd l1 by linarith
    show "P q = T q"
    proof (rule block_fixed_on[OF xs sl, where f=f and G=G])
      show "degree (P q) < f + length slots" using ck(1)[of q] dd by simp
      show "degree (T q) < f + length slots" using dT[of q] dd by simp
      show "poly (P q) b = poly (T q) b" if "b \<in> set slots" for b by (rule acc1[OF ac that])
      show "G \<subseteq> {..<length xs}" by (auto simp add: G_def)
      show "f + 1 \<le> card G" by (rule cG)
      show "poly (P q) (xs ! i) = poly (T q) (xs ! i)" if "i \<in> G" for i
      proof -
        from that have il: "i < length xs" and nb: "i \<notin> col_bad xs cols T" and nE: "i \<notin> ?E" by (auto simp add: G_def)
        from nb il have "(cols ! i) q = poly (T q) (xs ! i)" by (auto simp add: col_bad_def)
        moreover from nE il lc have "(cols ! i) q = poly (P q) (xs ! i)" by (simp add: lerr_def)
        ultimately show ?thesis by simp
      qed
    qed
  qed
  then show PT': "P = T" by (simp add: fun_eq_iff)
  have "bad = col_bad xs cols P" by (rule decode_columns_exact[OF xs lc k0 dc])
  then show "bad = col_bad xs cols T" using PT' by simp
qed

text \<open>One pass of the list decoding: whatever it accepts is the true outcome, and at a stage
  that the right columns reach, with weights that are \<open>hid_ok\<close>, it accepts.\<close>

lemma pass_only:
  assumes ld: "list_decoder ld" and st: "(s, a) \<in> set (release_stages (length xs) d fl)" and qr: "2 * f + 1 \<le> qr"
    and fa: "first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> qr \<le> card good)
               (iter_cands ld w xs d a s cols) = Some r"
  shows "r = (T, {..<length xs} - col_bad xs cols T)"
proof -
  obtain P good where r: "r = (P, good)" by (cases r)
  from first_accepted_Some[OF fa] obtain A where A: "A \<in> set (iter_cands ld w xs d a s cols)"
    and da: "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" and ac: "acc P" and qg: "qr \<le> card good"
    by (auto simp add: r)
  from A obtain cand where c: "cand \<in> set (ld xs d a (map (comb w) cols) s)"
    and Ae: "A = agreement cand (map (comb w) cols)" by (auto simp add: iter_cands)
  have ly: "length (map (comb w) cols) = length xs" by (simp add: lc)
  from list_decoder.candidates_are_codewords[OF ld xs ly st c] obtain p where p: "degree p \<le> d" "cand = map (poly p) xs" by auto
  have q: "2 * f + 1 \<le> card good" using qr qg by linarith
  have PT: "P = T"
  proof (rule accepted_is_true(1)[where acc=acc and f=f and slots=slots and d=d and xs=xs and cols=cols and T=T and p=p and A=A and L="Lf A" and P=P and good=good and w=w])
    show "distinct xs" by (rule xs)
    show "length cols = length xs" by (rule lc)
    show "degree (T q) \<le> d" for q by (rule dT)
    show "Suc d = f + length slots" by (rule dd)
    show "d < 2 * f + 1" by (rule wf)
    show "distinct slots" by (rule sl(1))
    show "set slots \<inter> set xs = {}" by (rule sl(2))
    show "card (col_bad xs cols T) \<le> f" by (rule few)
    show "acc T" by (rule accT)
    show "poly (P' q) b = poly (T q) b" if "acc P'" "b \<in> set slots" for P' q b by (rule acc1[OF that])
    show "degree p \<le> d" by (rule p(1))
    show "A = agreement (map (poly p) xs) (map (comb w) cols)" by (rule Ae[unfolded p(2)])
    show "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" by (rule da)
    show "acc P" by (rule ac)
    show "2 * f + 1 \<le> card good" by (rule q)
  qed
  have GT: "good = {..<length xs} - col_bad xs cols T"
  proof (rule accepted_is_true(2)[where acc=acc and f=f and slots=slots and d=d and xs=xs and cols=cols and T=T and p=p and A=A and L="Lf A" and P=P and good=good and w=w])
    show "distinct xs" by (rule xs)
    show "length cols = length xs" by (rule lc)
    show "degree (T q) \<le> d" for q by (rule dT)
    show "Suc d = f + length slots" by (rule dd)
    show "d < 2 * f + 1" by (rule wf)
    show "distinct slots" by (rule sl(1))
    show "set slots \<inter> set xs = {}" by (rule sl(2))
    show "card (col_bad xs cols T) \<le> f" by (rule few)
    show "acc T" by (rule accT)
    show "poly (P' q) b = poly (T q) b" if "acc P'" "b \<in> set slots" for P' q b by (rule acc1[OF that])
    show "degree p \<le> d" by (rule p(1))
    show "A = agreement (map (poly p) xs) (map (comb w) cols)" by (rule Ae[unfolded p(2)])
    show "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" by (rule da)
    show "acc P" by (rule ac)
    show "2 * f + 1 \<le> card good" by (rule q)
  qed
  show ?thesis unfolding r PT GT by (rule refl)
qed

lemma true_cand_in:
  assumes ld: "list_decoder ld" and st: "(s, a) \<in> set (release_stages (length xs) d fl)"
    and reach: "a + card (col_bad xs cols T) \<le> length xs"
  shows "agreement (map (poly (combp w T)) xs) (map (comb w) cols) \<in> set (iter_cands ld w xs d a s cols)"
proof -
  define A where "A = agreement (map (poly (combp w T)) xs) (map (comb w) cols)"
  let ?ag = "{i. i < length xs \<and> poly (combp w T) (xs ! i) = map (comb w) cols ! i}"
  have sA: "set A = ({..<length xs} - col_bad xs cols T) \<union> {i \<in> col_bad xs cols T. hides xs cols T w i}"
    unfolding A_def by (rule agreement_true[OF lc])
  have br: "{..<length xs} - col_bad xs cols T \<subseteq> ?ag"
  proof
    fix i assume "i \<in> {..<length xs} - col_bad xs cols T"
    then have "i \<in> set A" using sA by blast
    then have c: "i < length (map (comb w) cols) \<and> map (poly (combp w T)) xs ! i = map (comb w) cols ! i"
      unfolding A_def by (rule agreement(2)[THEN iffD1])
    then have il: "i < length xs" using lc by simp
    from c have e1: "map (poly (combp w T)) xs ! i = map (comb w) cols ! i" by (rule conjunct2)
    have e0: "map (poly (combp w T)) xs ! i = poly (combp w T) (xs ! i)" using il by (rule nth_map)
    have e2: "poly (combp w T) (xs ! i) = map (comb w) cols ! i" using e1 unfolding e0 .
    from il e2 show "i \<in> ?ag" unfolding mem_Collect_eq by (rule conjI)
  qed
  have cbs: "col_bad xs cols T \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
  have cr: "card ({..<length xs} - col_bad xs cols T) = length xs - card (col_bad xs cols T)"
    using card_Diff_subset[OF finite_col_bad cbs] by simp
  moreover have "card ({..<length xs} - col_bad xs cols T) \<le> card ?ag" by (rule card_mono[OF _ br]) simp
  ultimately have ag: "a \<le> card ?ag" using reach by linarith
  have ly: "length (map (comb w) cols) = length xs" by (simp add: lc)
  have dC: "degree (combp w T) \<le> d" using degree_combp[of T d w] dT by simp
  have "map (poly (combp w T)) xs \<in> set (ld xs d a (map (comb w) cols) s)"
    by (rule list_decoder.true_codeword_is_a_candidate[OF ld xs ly st dC ag])
  then show ?thesis by (auto simp add: iter_cands)
qed

lemma pass_succ:
  assumes ld: "list_decoder ld" and st: "(s, a) \<in> set (release_stages (length xs) d fl)"
    and reach: "a + card (col_bad xs cols T) \<le> length xs" and qr: "qr + card (col_bad xs cols T) \<le> length xs"
    and hid: "hid_ok xs cols T d w"
  shows "first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> qr \<le> card good)
               (iter_cands ld w xs d a s cols) \<noteq> None"
proof
  assume fa: "first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> qr \<le> card good)
               (iter_cands ld w xs d a s cols) = None"
  define A where "A = agreement (map (poly (combp w T)) xs) (map (comb w) cols)"
  have Ain: "A \<in> set (iter_cands ld w xs d a s cols)" unfolding A_def by (rule true_cand_in[OF ld st reach])
  have cbs: "col_bad xs cols T \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
  have cr: "card ({..<length xs} - col_bad xs cols T) = length xs - card (col_bad xs cols T)"
    using card_Diff_subset[OF finite_col_bad cbs] by simp
  have h: "Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A" using hid by (simp add: hid_ok_def A_def)
  have "decode_agreeing rd (Lf A) xs d cols A = Some (T, {..<length xs} - col_bad xs cols T)"
  proof (rule true_decodes[where acc=acc and f=f and slots=slots and d=d and xs=xs and cols=cols and T=T and A=A and w=w and L="Lf A"])
    show "distinct xs" by (rule xs)
    show "length cols = length xs" by (rule lc)
    show "degree (T q) \<le> d" for q by (rule dT)
    show "Suc d = f + length slots" by (rule dd)
    show "d < 2 * f + 1" by (rule wf)
    show "distinct slots" by (rule sl(1))
    show "set slots \<inter> set xs = {}" by (rule sl(2))
    show "card (col_bad xs cols T) \<le> f" by (rule few)
    show "acc T" by (rule accT)
    show "poly (P' q) b = poly (T q) b" if "acc P'" "b \<in> set slots" for P' q b by (rule acc1[OF that])
    show "A = agreement (map (poly (combp w T)) xs) (map (comb w) cols)" by (rule A_def)
    show "Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A" by (rule h)
  qed
  from first_accepted_None[OF fa Ain this] accT cr qr show False by simp
qed

text \<open>The blocks, from the outcome of the list decoding.\<close>

lemma packed_blocks_from_list:
  assumes lst: "list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc
        = Some (T, {..<length xs} - col_bad xs cols T)"
  shows "packed_blocks rd L Lf ld wts xs d cols f acc = Some (T, col_bad xs cols T)"
proof -
  have cbs: "col_bad xs cols T \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
  have dbl: "{..<length xs} - ({..<length xs} - col_bad xs cols T) = col_bad xs cols T" using cbs by auto
  have lst': "map_option (\<lambda>(P, good). (P, {..<length xs} - good))
        (list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc)
      = Some (T, col_bad xs cols T)"
    unfolding lst option.map prod.case dbl by (rule refl)
  show ?thesis
  proof (cases "decode_columns rd L xs (Suc d) cols")
    case None
    show ?thesis unfolding packed_blocks_def None option.case lst' by (rule refl)
  next
    case (Some r)
    obtain P bad where r: "r = (P, bad)" by (cases r)
    show ?thesis
    proof (cases "2 * f + 1 \<le> length xs - card bad \<and> acc P")
      case True
      then have ac: "acc P" by simp
      note uv = unique_valid_is_true[OF Some[unfolded r] ac]
      show ?thesis unfolding packed_blocks_def Some r option.case prod.case if_P[OF True] unfolding uv by (rule refl)
    next
      case False
      show ?thesis unfolding packed_blocks_def Some r option.case prod.case if_not_P[OF False] lst' by (rule refl)
    qed
  qed
qed

lemma packed_blocks_available:
  assumes ld: "list_decoder ld"
    and st: "(s0, a0) \<in> set (release_stages (length xs) d (release_floor (length xs) f d))"
    and reach: "a0 + card (col_bad xs cols T) \<le> length xs"
    and hid: "\<And>dn. hid_ok xs cols T d (wts dn)"
  shows "packed_blocks rd L Lf ld wts xs d cols f acc = Some (T, col_bad xs cols T)"
proof (rule packed_blocks_from_list)
  have h: "Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A"
    if "A = agreement (map (poly (combp (wts dn) T)) xs) (map (comb (wts dn)) cols)" for dn A
    using hid[of dn] by (simp add: hid_ok_def that)
  show "list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc
        = Some (T, {..<length xs} - col_bad xs cols T)"
  proof (rule list_decode_columns_available[where acc=acc and f=f and slots=slots and d=d and xs=xs and cols=cols and T=T
        and ld=ld and wts=wts and ?s0.0=s0 and ?a0.0=a0 and fl="release_floor (length xs) f d" and qr="2 * f + 1" and Lf=Lf])
    show "distinct xs" by (rule xs)
    show "length cols = length xs" by (rule lc)
    show "degree (T q) \<le> d" for q by (rule dT)
    show "Suc d = f + length slots" by (rule dd)
    show "d < 2 * f + 1" by (rule wf)
    show "distinct slots" by (rule sl(1))
    show "set slots \<inter> set xs = {}" by (rule sl(2))
    show "card (col_bad xs cols T) \<le> f" by (rule few)
    show "acc T" by (rule accT)
    show "poly (P' q) b = poly (T q) b" if "acc P'" "b \<in> set slots" for P' q b by (rule acc1[OF that])
    show "list_decoder ld" by (rule ld)
    show "(s0, a0) \<in> set (release_stages (length xs) d (release_floor (length xs) f d))" by (rule st)
    show "a0 + card (col_bad xs cols T) \<le> length xs" by (rule reach)
    show "Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A"
      if "A = agreement (map (poly (combp (wts dn) T)) xs) (map (comb (wts dn)) cols)" for dn A
      by (rule h[OF that])
    show "2 * f + 1 \<le> 2 * f + 1" by (rule order_refl)
    show "2 * f + 1 + card (col_bad xs cols T) \<le> length xs" by (rule quo)
  qed
qed

text \<open>With independent uniform weights for the draws the list decoding returns the true
  outcome except with probability at most the bound for one draw to the number of stages that
  the right columns reach.\<close>

lemma list_decode_fails_rarely:
  assumes ld: "list_decoder ld" and DN: "8 * length (release_stages (length xs) d (release_floor (length xs) f d)) \<le> DN"
  shows "measure (measure_pmf (Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))))
           {wts. list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc
                 \<noteq> Some (T, {..<length xs} - col_bad xs cols T)}
       \<le> min 1 (real (card (col_bad xs cols T)) / (real (length xs - card (col_bad xs cols T) - d) * real CARD('a)))
           ^ (8 * length (filter (\<lambda>(s, a). a + card (col_bad xs cols T) \<le> length xs)
                      (release_stages (length xs) d (release_floor (length xs) f d))))"
proof -
  let ?sts = "release_stages (length xs) d (release_floor (length xs) f d)"
  let ?good = "(T, {..<length xs} - col_bad xs cols T)"
  let ?F0 = "\<lambda>w s a. first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> 2 * f + 1 \<le> card good)
               (iter_cands ld w xs d a s cols)"
  let ?U0 = "\<lambda>w s a. \<exists>A\<in>set (iter_cands ld w xs d a s cols).
        (case decode_agreeing rd (Lf A) xs d cols A of None \<Rightarrow> True | Some (P, good) \<Rightarrow> card good \<noteq> length A)"
  let ?eps = "min 1 (real (card (col_bad xs cols T)) / (real (length xs - card (col_bad xs cols T) - d) * real CARD('a)))"
  have t: "Suc d + card (col_bad xs cols T) \<le> length xs" using quo wf by linarith
  have e: "measure (measure_pmf (pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))) {w. \<not> hid_ok xs cols T d w} \<le> ?eps"
    using not_hid_prob[OF lc t] by simp
  have "measure (measure_pmf (Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))))
       {wts. ldc_loop (\<lambda>s a k. ?F0 (wts k) s a) (\<lambda>s a k. ?U0 (wts k) s a) ?sts 0 0 \<noteq> Some ?good}
     \<le> ?eps ^ (8 * length (filter (\<lambda>(s, a). a + card (col_bad xs cols T) \<le> length xs) ?sts))"
  proof (rule ldc_loop_fail_prob[where ?F0.0="?F0" and ?U0.0="?U0" and S="set ?sts" and ok="hid_ok xs cols T d" and good="?good"
        and reached="\<lambda>(s, a). a + card (col_bad xs cols T) \<le> length xs" and sts="?sts" and dn=0 and DN=DN
        and D="pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set)" and \<epsilon>="?eps"])
    show "r = ?good" if "(s, a) \<in> set ?sts" "?F0 w s a = Some r" for w s a r
      by (rule pass_only[OF ld that(1) order_refl that(2)])
    show "?F0 w s a \<noteq> None"
      if "(s, a) \<in> set ?sts" "case (s, a) of (s, a) \<Rightarrow> a + card (col_bad xs cols T) \<le> length xs" "hid_ok xs cols T d w" for w s a
      by (rule pass_succ[OF ld that(1) _ quo that(3)]) (use that(2) in simp)
    show "?U0 w s a"
      if st1: "(s, a) \<in> set ?sts" and re: "case (s, a) of (s, a) \<Rightarrow> a + card (col_bad xs cols T) \<le> length xs"
        and fn: "?F0 w s a = None" for w s a
    proof -
      have reach: "a + card (col_bad xs cols T) \<le> length xs" using re by simp
      define A where "A = agreement (map (poly (combp w T)) xs) (map (comb w) cols)"
      have Ain: "A \<in> set (iter_cands ld w xs d a s cols)" unfolding A_def by (rule true_cand_in[OF ld st1 reach])
      have dA: "distinct A" and sA: "set A \<subseteq> {..<length xs}" using lc by (auto simp add: A_def agreement)
      have sAeq: "set A = ({..<length xs} - col_bad xs cols T) \<union> {i \<in> col_bad xs cols T. hides xs cols T w i}"
        unfolding A_def by (rule agreement_true[OF lc])
      define G where "G = {..<length xs} - col_bad xs cols T"
      have Gsub: "G \<subseteq> {..<length xs}" by (auto simp add: G_def)
      have cbs: "col_bad xs cols T \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
      have cG: "card G = length xs - card (col_bad xs cols T)"
        unfolding G_def using card_Diff_subset[OF finite_col_bad cbs] by simp
      have kG: "Suc d \<le> card G" using cG quo wf by linarith
      show ?thesis
      proof (rule bexI[OF _ Ain])
        show "case decode_agreeing rd (Lf A) xs d cols A of None \<Rightarrow> True | Some (P, good) \<Rightarrow> card good \<noteq> length A"
        proof (cases "decode_agreeing rd (Lf A) xs d cols A")
          case None
          show ?thesis unfolding None option.case by (rule TrueI)
        next
          case (Some r)
          obtain P good where r: "r = (P, good)" by (cases r)
          have da: "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" using Some r by simp
          note ck = decode_agreeing_checked[OF xs dA sA da]
          have ne: "card good \<noteq> length A"
          proof
            assume eqc: "card good = length A"
            have gA: "good = set A"
            proof (rule card_subset_eq)
              show "finite (set A)" by simp
              show "good \<subseteq> set A" using ck(2) by blast
              show "card good = card (set A)" using eqc dA by (simp add: distinct_card)
            qed
            have Gg: "G \<subseteq> good" using sAeq gA by (auto simp add: G_def)
            have PT: "P q = T q" for q
            proof (rule agree_unique[OF xs Gsub kG])
              show "degree (P q) < Suc d" using ck(1)[of q] by simp
              show "degree (T q) < Suc d" using dT[of q] by simp
              show "poly (P q) (xs ! i) = poly (T q) (xs ! i)" if iG: "i \<in> G" for i
              proof -
                from iG have il: "i < length xs" and nb: "i \<notin> col_bad xs cols T" by (auto simp add: G_def)
                have "i \<in> good" using iG Gg by blast
                then have "i \<notin> col_bad xs cols P" using ck(2) by blast
                with il have "(cols ! i) q = poly (P q) (xs ! i)" by (auto simp add: col_bad_def)
                moreover from nb il have "(cols ! i) q = poly (T q) (xs ! i)" by (auto simp add: col_bad_def)
                ultimately show ?thesis by simp
              qed
            qed
            then have PT': "P = T" by (simp add: fun_eq_iff)
            have fg: "finite good" unfolding gA by simp
            have "card G \<le> card good" by (rule card_mono[OF fg Gg])
            then have big: "2 * f + 1 \<le> card good" using cG quo by linarith
            from first_accepted_None[OF fn Ain da] have "\<not> (acc P \<and> 2 * f + 1 \<le> card good)" by simp
            with accT PT' big show False by simp
          qed
          show ?thesis unfolding Some r option.case prod.case by (rule ne)
        qed
      qed
    qed
    show "measure (measure_pmf (pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))) {w. \<not> hid_ok xs cols T d w} \<le> ?eps" by (rule e)
    show "0 \<le> ?eps" by simp
    show "?eps \<le> 1" by simp
    show "set ?sts \<subseteq> set ?sts" by simp
    show "0 + 8 * length ?sts \<le> DN" using DN by simp
  qed
  then show ?thesis unfolding list_decode_columns_def .
qed

end

text \<open>
  The whole release. \<open>T\<close> are the block polynomials and \<open>Tr\<close> the polynomials of r that the
  validators hold shares of; a vote is right if both of its parts are the validator's shares.
\<close>

context
  fixes pts :: "'a list" and nv f :: nat and slots :: "'a list" and kv :: "('q::finite \<Rightarrow> 'a list) \<Rightarrow> bool"
    and votes :: "(nat \<times> ('q \<Rightarrow> 'a) \<times> ('r::finite \<Rightarrow> 'a)) list"
    and T :: "'q \<Rightarrow> 'a poly" and Tr :: "'r \<Rightarrow> 'a poly"
  assumes pts: "distinct pts" "length pts = nv"
    and sl: "distinct slots" "set slots \<inter> set pts = {}" "slots \<noteq> []" "length slots \<le> f + 1"
    and dT: "\<And>q. degree (T q) < f + length slots" and dTr: "\<And>j. degree (Tr j) < Suc f"
    and kvT: "kv (slotv slots T)" and kv1: "\<And>v. kv v \<Longrightarrow> v = slotv slots T"
    and votes: "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < nv"
    and few: "card {i. i < length votes \<and> \<not> (fst (snd (votes ! i)) = (\<lambda>q. poly (T q) (pts ! fst (votes ! i)))
                                             \<and> snd (snd (votes ! i)) = (\<lambda>j. poly (Tr j) (pts ! fst (votes ! i))))} \<le> f"
    and quorum: "2 * f + 1 \<le> card {i. i < length votes \<and> fst (snd (votes ! i)) = (\<lambda>q. poly (T q) (pts ! fst (votes ! i)))
                                             \<and> snd (snd (votes ! i)) = (\<lambda>j. poly (Tr j) (pts ! fst (votes ! i)))}"
begin

abbreviation (input) "vxs \<equiv> map (\<lambda>v. pts ! fst v) votes"
abbreviation (input) "vcols \<equiv> map (\<lambda>v. fst (snd v)) votes"
abbreviation (input) "vrcols \<equiv> map (\<lambda>v. snd (snd v)) votes"
abbreviation (input) "vd \<equiv> f + length slots - 1"
abbreviation (input) "vright v \<equiv> fst (snd v) = (\<lambda>q. poly (T q) (pts ! fst v)) \<and> snd (snd v) = (\<lambda>j. poly (Tr j) (pts ! fst v))"

lemma vfacts:
  shows vc: "vote_check nv {} votes = None"
    and dx: "distinct vxs" and sx: "set slots \<inter> set vxs = {}"
    and cbB: "col_bad vxs vcols T = {i. i < length votes \<and> fst (snd (votes ! i)) \<noteq> (\<lambda>q. poly (T q) (pts ! fst (votes ! i)))}"
    and cbR: "col_bad vxs vrcols Tr = {i. i < length votes \<and> snd (snd (votes ! i)) \<noteq> (\<lambda>j. poly (Tr j) (pts ! fst (votes ! i)))}"
    and cbU: "col_bad vxs vcols T \<union> col_bad vxs vrcols Tr = {i. i < length votes \<and> \<not> vright (votes ! i)}"
    and cs: "card {i. i < length votes \<and> vright (votes ! i)} + card {i. i < length votes \<and> \<not> vright (votes ! i)} = length votes"
proof -
  show vc: "vote_check nv {} votes = None" using votes by (simp add: vote_check_None)
  show "distinct vxs" by (rule vote_points_distinct[OF pts(1) votes(1)]) (use votes(2) pts(2) in auto)
  have "set vxs \<subseteq> set pts" using votes(2) pts(2) by auto
  then show "set slots \<inter> set vxs = {}" using sl(2) by auto
  show cbB: "col_bad vxs vcols T = {i. i < length votes \<and> fst (snd (votes ! i)) \<noteq> (\<lambda>q. poly (T q) (pts ! fst (votes ! i)))}"
    by (auto simp add: col_bad_def fun_eq_iff)
  show cbR: "col_bad vxs vrcols Tr = {i. i < length votes \<and> snd (snd (votes ! i)) \<noteq> (\<lambda>j. poly (Tr j) (pts ! fst (votes ! i)))}"
    by (auto simp add: col_bad_def fun_eq_iff)
  show "col_bad vxs vcols T \<union> col_bad vxs vrcols Tr = {i. i < length votes \<and> \<not> vright (votes ! i)}"
    unfolding cbB cbR by auto
  let ?R = "{i. i < length votes \<and> vright (votes ! i)}" and ?W = "{i. i < length votes \<and> \<not> vright (votes ! i)}"
  have un: "?R \<union> ?W = {..<length votes}" "?R \<inter> ?W = {}" by auto
  have cu: "card (?R \<union> ?W) = card ?R + card ?W" by (rule card_Un_disjoint) (use un(2) in simp_all)
  have cl: "card (?R \<union> ?W) = length votes" unfolding un(1) by (rule card_lessThan)
  from cu cl show "card ?R + card ?W = length votes" by (rule trans[OF sym])
qed

lemma vblocks:
  shows cBf: "card (col_bad vxs vcols T) \<le> f" and cRf: "card (col_bad vxs vrcols Tr) \<le> f"
    and cBW: "card (col_bad vxs vcols T) \<le> card {i. i < length votes \<and> \<not> vright (votes ! i)}"
    and cRW: "card (col_bad vxs vrcols Tr) \<le> card {i. i < length votes \<and> \<not> vright (votes ! i)}"
    and vquo: "2 * f + 1 + card (col_bad vxs vcols T) \<le> length vxs"
    and vdd: "Suc vd = f + length slots" and vwf: "vd < 2 * f + 1" and vdT: "\<And>q. degree (T q) \<le> vd"
    and vacc1: "\<And>P q b. kv (slotv slots P) \<Longrightarrow> b \<in> set slots \<Longrightarrow> poly (P q) b = poly (T q) b"
proof -
  let ?W = "{i. i < length votes \<and> \<not> vright (votes ! i)}"
  have "col_bad vxs vcols T \<subseteq> ?W" "col_bad vxs vrcols Tr \<subseteq> ?W" using cbU by blast+
  then have a: "card (col_bad vxs vcols T) \<le> card ?W" "card (col_bad vxs vrcols Tr) \<le> card ?W"
    by (auto intro: card_mono)
  show "card (col_bad vxs vcols T) \<le> f" "card (col_bad vxs vrcols Tr) \<le> f" using a few by linarith+
  show "card (col_bad vxs vcols T) \<le> card ?W" "card (col_bad vxs vrcols Tr) \<le> card ?W" by (rule a)+
  have "2 * f + 1 + card (col_bad vxs vcols T) \<le> length votes" using a(1) cs quorum by linarith
  then show "2 * f + 1 + card (col_bad vxs vcols T) \<le> length vxs" by simp
  have l1: "1 \<le> length slots" using sl(3) by (cases slots) simp_all
  show "Suc vd = f + length slots" using l1 by simp
  show "vd < 2 * f + 1" using sl(4) l1 by simp
  show "degree (T q) \<le> vd" for q using dT[of q] by linarith
  show "poly (P q) b = poly (T q) b" if "kv (slotv slots P)" "b \<in> set slots" for P q b
  proof -
    have "slotv slots P q = slotv slots T q" using kv1[OF that(1)] by simp
    then show ?thesis using that(2) by (simp add: slotv_def)
  qed
qed

text \<open>The release, from the blocks.\<close>

lemma release_from_blocks:
  assumes pb: "packed_blocks rd L Lf ld wts vxs vd vcols f (\<lambda>P. kv (slotv slots P)) = Some (T, col_bad vxs vcols T)"
  shows "release_packed rd L L' Lf ld wts pts nv f slots kv votes
       = Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
              card {i. i < length votes \<and> vright (votes ! i)})"
proof -
  define W where "W = {i. i < length votes \<and> \<not> vright (votes ! i)}"
  define R where "R = {i. i < length votes \<and> vright (votes ! i)}"
  have cbU': "col_bad vxs vcols T \<union> col_bad vxs vrcols Tr = W" unfolding W_def by (rule cbU)
  have cs': "card R + card W = length votes" unfolding R_def W_def by (rule cs)
  have q': "2 * f + 1 \<le> card R" unfolding R_def by (rule quorum)
  have cRW': "card (col_bad vxs vrcols Tr) \<le> card W" unfolding W_def by (rule cRW)
  have "Suc f + 2 * card (col_bad vxs vrcols Tr) \<le> length votes" using cRf cRW' cs' q' by linarith
  then have close: "Suc f + 2 * card (col_bad vxs vrcols Tr) \<le> length vxs" by simp
  have dr: "decode_columns rd L' vxs (Suc f) vrcols = Some (Tr, col_bad vxs vrcols Tr)"
    by (rule decode_columns_complete[OF dx _ _ dTr close]) simp_all
  have lv: "\<not> length votes < 2 * f + 1" using cs' q' by linarith
  have ag: "length votes - card W = card R" using cs' by linarith
  have im: "(\<lambda>i. fst (votes ! i)) ` W = fst ` {v \<in> set votes. \<not> vright v}"
    unfolding W_def by (rule idx_image[of votes "\<lambda>v. \<not> vright v"])
  have nq: "\<not> card R < 2 * f + 1" using q' by linarith
  have nk: "\<not> \<not> kv (slotv slots T)" using kvT by simp
  have g: "release_packed rd L L' Lf ld wts pts nv f slots kv votes
       = Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), (\<lambda>i. fst (votes ! i)) ` W, card R)"
    unfolding release_packed_def vc pb dr option.case prod.case cbU' ag if_not_P[OF lv] if_not_P[OF nk] if_not_P[OF nq]
    by (rule refl)
  from g show ?thesis unfolding im R_def .
qed

theorem release_packed_available:
  assumes ld: "list_decoder ld"
    and st: "(s0, a0) \<in> set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    and reach: "a0 \<le> card {i. i < length votes \<and> vright (votes ! i)}"
    and hid: "\<And>dn. hid_ok vxs vcols T vd (wts dn)"
  shows "release_packed rd L L' Lf ld wts pts nv f slots kv votes
       = Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
              card {i. i < length votes \<and> vright (votes ! i)})"
proof (rule release_from_blocks)
  have st': "(s0, a0) \<in> set (release_stages (length vxs) vd (release_floor (length vxs) f vd))" using st by simp
  have "a0 + card (col_bad vxs vcols T) \<le> length votes" using reach cs cBW by linarith
  then have reach': "a0 + card (col_bad vxs vcols T) \<le> length vxs" by simp
  have lcv: "length vcols = length vxs" by simp
  show "packed_blocks rd L Lf ld wts vxs vd vcols f (\<lambda>P. kv (slotv slots P)) = Some (T, col_bad vxs vcols T)"
    by (rule packed_blocks_available[where acc="\<lambda>P. kv (slotv slots P)", OF dx lcv vdT vdd vwf sl(1) sx cBf kvT _ vquo sl(3) ld st' reach' hid])
      (rule vacc1)
qed

text \<open>With the weights of the draws independent and uniform: the release is the one above
  except with probability at most the bound for one draw to the number of reached stages.\<close>

theorem release_packed_fails_rarely:
  assumes ld: "list_decoder ld" and DN: "8 * length (release_stages (length votes) vd (release_floor (length votes) f vd)) \<le> DN"
  shows "measure (measure_pmf (Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))))
           {wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes
                 \<noteq> Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
                        card {i. i < length votes \<and> vright (votes ! i)})}
       \<le> min 1 (real (card (col_bad vxs vcols T)) / (real (length votes - card (col_bad vxs vcols T) - vd) * real CARD('a)))
           ^ (8 * length (filter (\<lambda>(s, a). a + card (col_bad vxs vcols T) \<le> length votes)
                      (release_stages (length votes) vd (release_floor (length votes) f vd))))"
proof -
  let ?P = "Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))"
  let ?out = "Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
                        card {i. i < length votes \<and> vright (votes ! i)})"
  have DN': "8 * length (release_stages (length vxs) vd (release_floor (length vxs) f vd)) \<le> DN" using DN by simp
  have lcv: "length vcols = length vxs" by simp
  have imp: "release_packed rd L L' Lf ld wts pts nv f slots kv votes = ?out"
    if "list_decode_columns rd Lf ld wts vxs vd vcols (release_floor (length vxs) f vd) (2 * f + 1) (\<lambda>P. kv (slotv slots P))
        = Some (T, {..<length vxs} - col_bad vxs vcols T)" for wts
    by (rule release_from_blocks, rule packed_blocks_from_list[where acc="\<lambda>P. kv (slotv slots P)", OF dx lcv vdT vdd vwf sl(1) sx cBf kvT _ vquo sl(3) that],
        rule vacc1)
  have sub: "{wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes \<noteq> ?out}
      \<subseteq> {wts. list_decode_columns rd Lf ld wts vxs vd vcols (release_floor (length vxs) f vd) (2 * f + 1) (\<lambda>P. kv (slotv slots P))
                 \<noteq> Some (T, {..<length vxs} - col_bad vxs vcols T)}"
    using imp by auto
  have "measure (measure_pmf ?P) {wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes \<noteq> ?out}
      \<le> measure (measure_pmf ?P) {wts. list_decode_columns rd Lf ld wts vxs vd vcols (release_floor (length vxs) f vd) (2 * f + 1) (\<lambda>P. kv (slotv slots P))
                 \<noteq> Some (T, {..<length vxs} - col_bad vxs vcols T)}"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> min 1 (real (card (col_bad vxs vcols T)) / (real (length vxs - card (col_bad vxs vcols T) - vd) * real CARD('a)))
           ^ (8 * length (filter (\<lambda>(s, a). a + card (col_bad vxs vcols T) \<le> length vxs)
                      (release_stages (length vxs) vd (release_floor (length vxs) f vd))))"
    by (rule list_decode_fails_rarely[where acc="\<lambda>P. kv (slotv slots P)", OF dx lcv vdT vdd vwf sl(1) sx cBf kvT _ vquo sl(3) ld DN'])
      (rule vacc1)
  finally show ?thesis by simp
qed

text \<open>With a stage that the right votes reach, the bound is at most that of eight draws.\<close>

corollary release_packed_fails_at_most_eight_draws:
  assumes ld: "list_decoder ld" and DN: "8 * length (release_stages (length votes) vd (release_floor (length votes) f vd)) \<le> DN"
    and st: "(s0, a0) \<in> set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    and reach: "a0 \<le> card {i. i < length votes \<and> vright (votes ! i)}"
  shows "measure (measure_pmf (Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))))
           {wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes
                 \<noteq> Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
                        card {i. i < length votes \<and> vright (votes ! i)})}
       \<le> min 1 (real (card (col_bad vxs vcols T)) / (real (length votes - card (col_bad vxs vcols T) - vd) * real CARD('a))) ^ 8"
proof -
  let ?eps = "min 1 (real (card (col_bad vxs vcols T)) / (real (length votes - card (col_bad vxs vcols T) - vd) * real CARD('a)))"
  let ?sts = "release_stages (length votes) vd (release_floor (length votes) f vd)"
  let ?k = "length (filter (\<lambda>(s, a). a + card (col_bad vxs vcols T) \<le> length votes) ?sts)"
  have "a0 + card (col_bad vxs vcols T) \<le> length votes" using reach cs cBW by linarith
  then have "(s0, a0) \<in> set (filter (\<lambda>(s, a). a + card (col_bad vxs vcols T) \<le> length votes) ?sts)" using st by simp
  then have "0 < ?k" by (rule length_pos_if_in_set)
  then have k: "8 \<le> 8 * ?k" by linarith
  have e0: "0 \<le> ?eps" by simp
  have e1: "?eps \<le> 1" by simp
  have le1: "?eps ^ (8 * ?k) \<le> ?eps ^ 8" by (rule power_decreasing[OF k e0 e1])
  note fr = release_packed_fails_rarely[where dflt=dflt and L=L and L'=L' and Lf=Lf, OF ld DN]
  from order_trans[OF fr le1] show ?thesis .
qed

text \<open>The default widths. For n = 100 (f = 33, blocks of 8 coefficients, degree 40) and n = 2000
  (f = 666, blocks of 128, degree 793) the right votes reach a stage whenever they are 2f + 1
  (\<open>release_reach_100\<close>, \<open>release_reach_2000\<close>), so the hypothesis on the stages is gone.\<close>

lemma votes_le_nv: "length votes \<le> nv"
proof -
  have "card (fst ` set votes) = length votes"
    using votes(1) by (metis distinct_card length_map set_map)
  moreover have "fst ` set votes \<subseteq> {..<nv}" using votes(2) by auto
  ultimately show ?thesis using card_mono[of "{..<nv}" "fst ` set votes"] by simp
qed

corollary release_available_100:
  assumes ld: "list_decoder ld" and w: "f = 33" "length slots = 8" "nv \<le> 100"
    and hid: "\<And>dn. hid_ok vxs vcols T vd (wts dn)"
  shows "release_packed rd L L' Lf ld wts pts nv f slots kv votes
       = Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
              card {i. i < length votes \<and> vright (votes ! i)})"
proof -
  let ?a = "card {i. i < length votes \<and> vright (votes ! i)}"
  have "\<exists>(s, a') \<in> set (release_stages (length votes) 40 (release_floor (length votes) 33 40)). a' \<le> ?a"
    by (rule release_reach_100) (use quorum cs few w votes_le_nv in simp_all)
  then obtain s0 a0 where st: "(s0, a0) \<in> set (release_stages (length votes) 40 (release_floor (length votes) 33 40))"
    and le: "a0 \<le> ?a" by auto
  have st': "(s0, a0) \<in> set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    using st by (simp add: w)
  show ?thesis by (rule release_packed_available[OF ld st' le hid])
qed

corollary release_available_2000:
  assumes ld: "list_decoder ld" and w: "f = 666" "length slots = 128" "nv \<le> 2000"
    and hid: "\<And>dn. hid_ok vxs vcols T vd (wts dn)"
  shows "release_packed rd L L' Lf ld wts pts nv f slots kv votes
       = Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
              card {i. i < length votes \<and> vright (votes ! i)})"
proof -
  let ?a = "card {i. i < length votes \<and> vright (votes ! i)}"
  have "\<exists>(s, a') \<in> set (release_stages (length votes) 793 (release_floor (length votes) 666 793)). a' \<le> ?a"
    by (rule release_reach_2000) (use quorum cs few w votes_le_nv in simp_all)
  then obtain s0 a0 where st: "(s0, a0) \<in> set (release_stages (length votes) 793 (release_floor (length votes) 666 793))"
    and le: "a0 \<le> ?a" by auto
  have st': "(s0, a0) \<in> set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    using st by (simp add: w)
  show ?thesis by (rule release_packed_available[OF ld st' le hid])
qed

text \<open>The same with the draws: at these widths the release fails with probability at most the
  eighth power of the bound for one draw, with no hypothesis on the stages, and that bound is at
  most 33 / (27 |F|): at most 33 wrong block columns, and at least 67 right votes of which 40 fix
  the polynomial.\<close>

corollary release_fails_rarely_100:
  assumes ld: "list_decoder ld" and w: "f = 33" "length slots = 8" "nv \<le> 100"
    and DN: "8 * length (release_stages (length votes) vd (release_floor (length votes) f vd)) \<le> DN"
  shows "measure (measure_pmf (Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))))
           {wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes
                 \<noteq> Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
                        card {i. i < length votes \<and> vright (votes ! i)})}
       \<le> (33 / (27 * real CARD('a))) ^ 8"
proof -
  let ?a = "card {i. i < length votes \<and> vright (votes ! i)}"
  let ?e = "card (col_bad vxs vcols T)"
  let ?eps = "min 1 (real ?e / (real (length votes - ?e - vd) * real CARD('a)))"
  have "\<exists>(s, a') \<in> set (release_stages (length votes) 40 (release_floor (length votes) 33 40)). a' \<le> ?a"
    by (rule release_reach_100) (use quorum cs few w votes_le_nv in simp_all)
  then obtain s0 a0 where st: "(s0, a0) \<in> set (release_stages (length votes) 40 (release_floor (length votes) 33 40))"
    and le: "a0 \<le> ?a" by auto
  have st': "(s0, a0) \<in> set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    using st by (simp add: w)
  note b = release_packed_fails_at_most_eight_draws[where dflt=dflt and L=L and L'=L' and Lf=Lf, OF ld DN st' le]
  have e: "?e \<le> 33" using cBf w by simp
  have R: "67 \<le> ?a" using quorum w by simp
  have "?a + ?e \<le> length votes" using cs cBW by linarith
  then have "67 + ?e \<le> length votes" using R by linarith
  moreover have "vd = 40" using w by simp
  ultimately have dd: "27 \<le> length votes - ?e - vd" by linarith
  have "real ?e / (real (length votes - ?e - vd) * real CARD('a)) \<le> 33 / (27 * real CARD('a))"
  proof (rule frac_le)
    show "(0 :: real) \<le> 33" by simp
    show "real ?e \<le> 33" using e by simp
    show "0 < 27 * real CARD('a)" by simp
    have "(27 :: real) \<le> real (length votes - ?e - vd)" using dd by simp
    then show "27 * real CARD('a) \<le> real (length votes - ?e - vd) * real CARD('a)" by (rule mult_right_mono) simp
  qed
  then have "?eps \<le> 33 / (27 * real CARD('a))" by (rule min.coboundedI2)
  moreover have "0 \<le> ?eps" by simp
  ultimately have "?eps ^ 8 \<le> (33 / (27 * real CARD('a))) ^ 8" by (rule power_mono)
  from order_trans[OF b this] show ?thesis .
qed

text \<open>The same with the draws: at these widths the release fails with probability at most the
  eighth power of the bound for one draw, with no hypothesis on the stages, and that bound is at
  most 666 / (540 |F|): at most 666 wrong block columns, and at least 1333 right votes of which 793 fix
  the polynomial.\<close>

corollary release_fails_rarely_2000:
  assumes ld: "list_decoder ld" and w: "f = 666" "length slots = 128" "nv \<le> 2000"
    and DN: "8 * length (release_stages (length votes) vd (release_floor (length votes) f vd)) \<le> DN"
  shows "measure (measure_pmf (Pi_pmf {0..<DN} dflt (\<lambda>_. pmf_of_set (UNIV :: ('q \<Rightarrow> 'a) set))))
           {wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes
                 \<noteq> Inr ((slotv slots T, \<lambda>j. poly (Tr j) 0), fst ` {v \<in> set votes. \<not> vright v},
                        card {i. i < length votes \<and> vright (votes ! i)})}
       \<le> (666 / (540 * real CARD('a))) ^ 8"
proof -
  let ?a = "card {i. i < length votes \<and> vright (votes ! i)}"
  let ?e = "card (col_bad vxs vcols T)"
  let ?eps = "min 1 (real ?e / (real (length votes - ?e - vd) * real CARD('a)))"
  have "\<exists>(s, a') \<in> set (release_stages (length votes) 793 (release_floor (length votes) 666 793)). a' \<le> ?a"
    by (rule release_reach_2000) (use quorum cs few w votes_le_nv in simp_all)
  then obtain s0 a0 where st: "(s0, a0) \<in> set (release_stages (length votes) 793 (release_floor (length votes) 666 793))"
    and le: "a0 \<le> ?a" by auto
  have st': "(s0, a0) \<in> set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    using st by (simp add: w)
  note b = release_packed_fails_at_most_eight_draws[where dflt=dflt and L=L and L'=L' and Lf=Lf, OF ld DN st' le]
  have e: "?e \<le> 666" using cBf w by simp
  have R: "1333 \<le> ?a" using quorum w by simp
  have "?a + ?e \<le> length votes" using cs cBW by linarith
  then have "1333 + ?e \<le> length votes" using R by linarith
  moreover have "vd = 793" using w by simp
  ultimately have dd: "540 \<le> length votes - ?e - vd" by linarith
  have "real ?e / (real (length votes - ?e - vd) * real CARD('a)) \<le> 666 / (540 * real CARD('a))"
  proof (rule frac_le)
    show "(0 :: real) \<le> 666" by simp
    show "real ?e \<le> 666" using e by simp
    show "0 < 540 * real CARD('a)" by simp
    have "(540 :: real) \<le> real (length votes - ?e - vd)" using dd by simp
    then show "540 * real CARD('a) \<le> real (length votes - ?e - vd) * real CARD('a)" by (rule mult_right_mono) simp
  qed
  then have "?eps \<le> 666 / (540 * real CARD('a))" by (rule min.coboundedI2)
  moreover have "0 \<le> ?eps" by simp
  ultimately have "?eps ^ 8 \<le> (666 / (540 * real CARD('a))) ^ 8" by (rule power_mono)
  from order_trans[OF b this] show ?thesis .
qed

end

end

text \<open>In the field of the code, 3329 elements, both bounds are below \<open>2 ^ -91\<close>.\<close>

lemma eight_draws_100: "(33 / (27 * (3329 :: real))) ^ 8 < 1 / 2 ^ 91"
  by (simp add: power_divide field_simps)

lemma eight_draws_2000: "(666 / (540 * (3329 :: real))) ^ 8 < 1 / 2 ^ 91"
  by (simp add: power_divide field_simps)

text \<open>Instances: the locales \<open>row_decoder\<close> and \<open>list_decoder\<close> have the instances \<open>rd_spec\<close>,
  \<open>found\<close> (the row decoder as coded with a locator that finds the errors) and \<open>ld_spec\<close> of
  \<open>Release_Decoder\<close>; every statement of the context above holds for them (prefixes
  \<open>rd_spec\<close>, \<open>found\<close>).\<close>

end
