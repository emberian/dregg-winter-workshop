theory Function_Release_Check
  imports Function_Release_Malicious
begin

text \<open>
  The check of the recorded products in the preprocessing (prep.rs: \<open>check_products\<close>, \<open>fold\<close>;
  PROOF.md, Lemmas P5 and P6). Parties hold rows x, y, z of the products, with z = x y + error.
  A weight per position turns each chunk into one claim about an inner product. A level takes c
  chunks with claims to one inner product with a claim, at a random point outside the base
  field; the adversary may add any errors to the products of the check itself. In the end a
  triple is opened and accepted if a b = c.

  \<open>product_check_sound\<close>: if some recorded product is wrong, the check accepts with probability at
  most 1 / |E| plus the sum over the levels of (degree bound) / |R|, where R is the set the points
  come from. With degree bound 2 (c - 1) and R = E minus the base field this is the error term of
  PROOF.md, and it holds whatever the adversary does, seeing all earlier challenges.
\<close>

section \<open>A word of too few honest posts\<close>

text \<open>An accepted word W agrees with the honest posts, the values of W0, on the honest active
  parties. If these are at least 2f + 1 it is W0, so the product has no error.\<close>

lemma (in robust) word_exact:
  assumes "Ha \<subseteq> {..<n}" "2 * f + 1 \<le> card Ha" "degree W \<le> 2 * f" "degree W0 \<le> 2 * f"
    and "\<And>j. j \<in> Ha \<Longrightarrow> poly W (pt j) = poly W0 (pt j)"
  shows "W = W0"
  by (rule agree_eq[OF inj_on_subset[OF pt_inj assms(1)] _ _ assms(3,4,5)]) (use assms(1,2) finite_subset in auto)

section \<open>Challenges one after another\<close>

text \<open>A state is wrong or not. In each level a wrong state has a nonzero polynomial D of bounded
  degree, fixed before the point; if D does not vanish at the point the next state is wrong. The
  adversary's choices are in D and in the next state, which may depend on everything before.\<close>

fun points :: "'e set \<Rightarrow> ('s \<Rightarrow> 'e \<Rightarrow> 's) list \<Rightarrow> 's \<Rightarrow> 's spmf" where
  "points R [] s = return_spmf s"
| "points R (nx # ls) s = bind_spmf (spmf_of_set R) (\<lambda>r. points R ls (nx s r))"

lemma measure_as_spmf: "measure (measure_spmf p) Q = spmf (map_spmf (\<lambda>x. x \<in> Q) p) True"
  by (simp add: spmf_map vimage_def)

lemma measure_bind_le:
  fixes p :: "'a spmf"
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<notin> Z \<Longrightarrow> measure (measure_spmf (g x)) Q \<le> b" "0 \<le> b"
  shows "measure (measure_spmf (bind_spmf p g)) Q \<le> measure (measure_spmf p) Z + b"
proof -
  have "measure (measure_spmf (bind_spmf p g)) Q = (\<integral>x. measure (measure_spmf (g x)) Q \<partial>measure_spmf p)"
    unfolding measure_as_spmf map_spmf_bind_spmf spmf_bind o_def ..
  also have "\<dots> \<le> (\<integral>x. indicator Z x + b \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) (\<lambda>x. measure (measure_spmf (g x)) Q)"
      by (rule measure_spmf.integrable_const_bound[where B = 1]) (auto simp add: measure_spmf.subprob_measure_le_1)
    show "integrable (measure_spmf p) (\<lambda>x. indicator Z x + b)"
      by (rule measure_spmf.integrable_const_bound[where B = "1 + b"]) (use assms(2) in \<open>auto simp add: indicator_def\<close>)
    show "AE x in measure_spmf p. measure (measure_spmf (g x)) Q \<le> indicator Z x + b"
      using assms by (auto simp add: indicator_def measure_spmf.subprob_measure_le_1 add_increasing2)
  qed
  also have "\<dots> = measure (measure_spmf p) Z + b * measure (measure_spmf p) UNIV"
    by (subst Bochner_Integration.integral_add) (auto simp add: measure_spmf.integrable_const_bound[where B = 1] indicator_def space_measure_spmf)
  also have "\<dots> \<le> measure (measure_spmf p) Z + b"
    using mult_left_mono[OF measure_spmf.subprob_measure_le_1[of p UNIV] assms(2)] by simp
  finally show ?thesis .
qed

lemma root_prob:
  fixes D :: "'e::{field,finite} poly"
  assumes "D \<noteq> 0" "degree D \<le> d" "R \<noteq> {}"
  shows "measure (measure_spmf (spmf_of_set R)) {r. poly D r = 0} \<le> real d / real (card R)"
proof -
  have "card (R \<inter> {r. poly D r = 0}) \<le> card {r. poly D r = 0}" by (rule card_mono) simp_all
  also have "\<dots> \<le> degree D" by (rule poly_roots_degree[OF assms(1)])
  finally have "card (R \<inter> {r. poly D r = 0}) \<le> d" using assms(2) by linarith
  then show ?thesis by (simp add: measure_spmf_of_set divide_right_mono)
qed

theorem points_sound:
  fixes R :: "'e::{field,finite} set" and wrong :: "'s \<Rightarrow> bool"
  assumes R: "R \<noteq> {}"
  shows "list_all2 (\<lambda>nx d. \<forall>s. wrong s \<longrightarrow> (\<exists>D. D \<noteq> 0 \<and> degree D \<le> d \<and> (\<forall>r. poly D r \<noteq> 0 \<longrightarrow> wrong (nx s r)))) ls ds \<Longrightarrow>
    wrong s \<Longrightarrow> measure (measure_spmf (points R ls s)) {s. \<not> wrong s} \<le> (\<Sum>d\<leftarrow>ds. real d / real (card R))"
proof (induction ls ds arbitrary: s rule: list_all2_induct)
  case Nil
  then show ?case by (simp add: measure_as_spmf)
next
  case (Cons nx ls d ds)
  then obtain D where D: "D \<noteq> 0" "degree D \<le> d" "\<And>r. poly D r \<noteq> 0 \<Longrightarrow> wrong (nx s r)" by blast
  have "measure (measure_spmf (points R (nx # ls) s)) {s. \<not> wrong s}
      \<le> measure (measure_spmf (spmf_of_set R)) {r. poly D r = 0} + (\<Sum>d\<leftarrow>ds. real d / real (card R))"
    unfolding points.simps by (rule measure_bind_le) (use Cons.IH D(3) in \<open>auto intro!: sum_list_nonneg\<close>)
  also have "\<dots> \<le> real d / real (card R) + (\<Sum>d\<leftarrow>ds. real d / real (card R))"
    using root_prob[OF D(1,2) R] by simp
  finally show ?case by simp
qed

section \<open>One level\<close>

text \<open>The state of the check: factors and a claim about their inner product, and the challenges so
  far, which the adversary has seen. The next state at the point r is given by polynomials F, G
  through the chunks' entries and by h through the claims and the values that the parties add.\<close>

type_synonym 'e cst = "(('e \<times> 'e) list \<times> 'e) \<times> 'e list"

definition off :: "'e::field cst \<Rightarrow> bool" where "off s \<longleftrightarrow> snd (fst s) \<noteq> (\<Sum>xy\<leftarrow>fst (fst s). fst xy * snd xy)"

definition fold1 :: "('e::field cst \<Rightarrow> ('e poly \<times> 'e poly) list \<times> 'e poly) \<Rightarrow> 'e cst \<Rightarrow> 'e \<Rightarrow> 'e cst" where
  "fold1 st s r = ((map (\<lambda>FG. (poly (fst FG) r, poly (snd FG) r)) (fst (st s)), poly (snd (st s)) r), snd s @ [r])"

text \<open>c chunks: F and G have degree below c and h at most 2 (c - 1). \<open>nd\<close> are the nodes of the
  chunks that make up s (in the last level all but the random one): the inner products of these
  chunks add up to that of s, and their claims, the values of h there, to the claim of s. For the
  rest h is the adversary's.\<close>

definition level :: "nat \<Rightarrow> 'e::field set \<Rightarrow> ('e cst \<Rightarrow> ('e poly \<times> 'e poly) list \<times> 'e poly) \<Rightarrow> bool" where
  "level c nd st \<longleftrightarrow> 0 < c \<and> finite nd \<and> (\<forall>s. (\<forall>FG\<in>set (fst (st s)). degree (fst FG) < c \<and> degree (snd FG) < c) \<and> degree (snd (st s)) \<le> 2 * (c - 1)
     \<and> (\<Sum>u\<in>nd. \<Sum>FG\<leftarrow>fst (st s). poly (fst FG) u * poly (snd FG) u) = (\<Sum>xy\<leftarrow>fst (fst s). fst xy * snd xy)
     \<and> (\<Sum>u\<in>nd. poly (snd (st s)) u) = snd (fst s))"

lemma poly_ips: "poly (\<Sum>FG\<leftarrow>ps. fst FG * snd FG) r = (\<Sum>FG\<leftarrow>ps. poly (fst FG) r * poly (snd FG) r)"
  by (induction ps) simp_all

lemma deg_ips: "\<forall>FG\<in>set ps. degree (fst FG) < c \<and> degree (snd FG) < c \<Longrightarrow> degree (\<Sum>FG\<leftarrow>ps. fst FG * snd FG) \<le> 2 * (c - 1)"
proof (induction ps)
  case (Cons FG ps)
  have "degree (fst FG) \<le> c - 1" "degree (snd FG) \<le> c - 1" using Cons.prems by auto
  then have "degree (fst FG * snd FG) \<le> 2 * (c - 1)" using degree_mult_le[of "fst FG" "snd FG"] by linarith
  then show ?case using Cons by (simp add: degree_add_le)
qed simp

lemma level_step:
  assumes l: "level c nd st" and s: "off s"
  shows "\<exists>D. D \<noteq> 0 \<and> degree D \<le> 2 * (c - 1) \<and> (\<forall>r. poly D r \<noteq> 0 \<longrightarrow> off (fold1 st s r))"
proof -
  let ?S = "\<Sum>FG\<leftarrow>fst (st s). fst FG * snd FG" and ?h = "snd (st s)"
  have L: "\<forall>FG\<in>set (fst (st s)). degree (fst FG) < c \<and> degree (snd FG) < c" "degree ?h \<le> 2 * (c - 1)"
    "(\<Sum>u\<in>nd. poly ?S u) = (\<Sum>xy\<leftarrow>fst (fst s). fst xy * snd xy)" "(\<Sum>u\<in>nd. poly ?h u) = snd (fst s)"
    using l unfolding level_def poly_ips by blast+
  have "(\<Sum>u\<in>nd. poly (?h - ?S) u) = snd (fst s) - (\<Sum>xy\<leftarrow>fst (fst s). fst xy * snd xy)" by (simp add: sum_subtractf L(3,4))
  then have "(\<Sum>u\<in>nd. poly (?h - ?S) u) \<noteq> 0" using s by (simp add: off_def)
  then have nz: "?h - ?S \<noteq> 0" by (metis poly_0 sum.neutral)
  have dg: "degree (?h - ?S) \<le> 2 * (c - 1)" by (rule degree_diff_le[OF L(2) deg_ips[OF L(1)]])
  have "off (fold1 st s r)" if "poly (?h - ?S) r \<noteq> 0" for r
    using that by (simp add: off_def fold1_def poly_ips o_def)
  then show ?thesis using nz dg by blast
qed

section \<open>The whole check\<close>

text \<open>\<open>ps\<close> are the recorded products (x, y, z). Under the weights vs they are one inner product
  with the claim that the weighted z add up to it. If some product is wrong the claim is wrong
  but with probability 1 / |E|.\<close>

definition st0 :: "('e::field \<times> 'e \<times> 'e) list \<Rightarrow> 'e list \<Rightarrow> 'e cst" where
  "st0 ps vs = ((map2 (\<lambda>v p. (v * fst p, fst (snd p))) vs ps, \<Sum>vp\<leftarrow>zip vs ps. fst vp * snd (snd (snd vp))), vs)"

lemma st0_off: "off (st0 ps vs) \<longleftrightarrow> (\<Sum>vp\<leftarrow>zip vs ps. fst vp * (snd (snd (snd vp)) - fst (snd vp) * fst (snd (snd vp)))) \<noteq> 0"
proof -
  have "(\<Sum>vp\<leftarrow>zs. fst vp * (snd (snd (snd vp)) - fst (snd vp) * fst (snd (snd vp))))
      = (\<Sum>vp\<leftarrow>zs. fst vp * snd (snd (snd vp))) - (\<Sum>vp\<leftarrow>zs. fst vp * fst (snd vp) * fst (snd (snd vp)))" for zs :: "('a \<times> 'a \<times> 'a \<times> 'a) list"
    by (induction zs) (simp_all add: algebra_simps)
  then show ?thesis by (simp add: off_def st0_def o_def split_def)
qed

lemma weights_sound:
  fixes ps :: "('e::{field,finite} \<times> 'e \<times> 'e) list"
  assumes "\<exists>p\<in>set ps. snd (snd p) \<noteq> fst p * fst (snd p)"
  shows "measure (measure_spmf (iid (length ps) (spmf_of_set UNIV))) {vs. \<not> off (st0 ps vs)} \<le> 1 / real CARD('e)"
proof -
  let ?s = "\<lambda>vs ps. \<Sum>vp\<leftarrow>zip vs ps. fst vp * (snd (snd (snd vp)) - fst (snd vp) * fst (snd (snd vp))) :: 'e"
  have g: "measure (measure_spmf (iid (length ps) (spmf_of_set UNIV))) {vs. ?s vs ps = a} \<le> 1 / real CARD('e)"
    if "\<exists>p\<in>set ps. snd (snd p) \<noteq> fst p * fst (snd p)" for ps :: "('e \<times> 'e \<times> 'e) list" and a
    using that
  proof (induction ps arbitrary: a)
    case (Cons p ps)
    let ?e = "snd (snd p) - fst p * fst (snd p)"
    have b: "iid (length (p # ps)) (spmf_of_set UNIV) = bind_spmf (spmf_of_set UNIV) (\<lambda>v. map_spmf ((#) v) (iid (length ps) (spmf_of_set (UNIV :: 'e set))))"
      by (simp add: map_spmf_conv_bind_spmf)
    have m: "measure (measure_spmf (map_spmf ((#) v) (iid (length ps) (spmf_of_set UNIV)))) {vs. ?s vs (p # ps) = a}
        = measure (measure_spmf (iid (length ps) (spmf_of_set UNIV))) {vs. ?s vs ps = a - v * ?e}" for v
    proof -
      have "(#) v -` {vs. ?s vs (p # ps) = a} = {vs. ?s vs ps = a - v * ?e}" by (auto simp add: eq_diff_eq add.commute)
      then show ?thesis by (simp only: measure_map_spmf)
    qed
    show ?case
    proof (cases "\<exists>p\<in>set ps. snd (snd p) \<noteq> fst p * fst (snd p)")
      case True
      have "measure (measure_spmf (iid (length (p # ps)) (spmf_of_set UNIV))) {vs. ?s vs (p # ps) = a} \<le> measure (measure_spmf (spmf_of_set (UNIV :: 'e set))) {} + 1 / real CARD('e)"
        unfolding b by (rule measure_bind_le) (unfold m, rule Cons.IH[OF True], simp)
      then show ?thesis by simp
    next
      case False
      then have e: "?e \<noteq> 0" using Cons.prems by simp
      have z: "\<not> (\<exists>p\<in>set qs. snd (snd p) \<noteq> fst p * fst (snd p)) \<Longrightarrow> ?s vs qs = 0" for vs qs
      proof (induction qs arbitrary: vs)
        case (Cons q qs)
        then show ?case by (cases vs) simp_all
      qed simp
      note z = z[OF False]
      have "measure (measure_spmf (iid (length (p # ps)) (spmf_of_set UNIV))) {vs. ?s vs (p # ps) = a} \<le> measure (measure_spmf (spmf_of_set (UNIV :: 'e set))) {a / ?e} + 0"
        unfolding b
      proof (rule measure_bind_le, unfold m z)
        fix v assume "v \<notin> {a / ?e}"
        then have "0 \<noteq> a - v * ?e" using e by (auto simp add: field_simps)
        then show "measure (measure_spmf (iid (length ps) (spmf_of_set UNIV))) {vs :: 'e list. 0 = a - v * ?e} \<le> 0" by simp
      qed simp
      then show ?thesis by (simp add: measure_spmf_of_set)
    qed
  qed simp
  have "{vs. \<not> off (st0 ps vs)} = {vs. ?s vs ps = 0}" by (simp add: st0_off)
  then show ?thesis using g[OF assms, of 0] by simp
qed

text \<open>\<open>lv vs\<close>: the levels, each with its number of chunks, its nodes and what the parties and the
  adversary make of the state; \<open>cs\<close> are the numbers of chunks.\<close>

theorem product_check_sound:
  fixes R :: "'e::{field,finite} set" and ps :: "('e \<times> 'e \<times> 'e) list"
    and lv :: "'e list \<Rightarrow> (nat \<times> 'e set \<times> ('e cst \<Rightarrow> ('e poly \<times> 'e poly) list \<times> 'e poly)) list"
  assumes R: "R \<noteq> {}" and err: "\<exists>p\<in>set ps. snd (snd p) \<noteq> fst p * fst (snd p)"
    and lv: "\<And>vs. map fst (lv vs) = cs" "\<And>vs l. l \<in> set (lv vs) \<Longrightarrow> level (fst l) (fst (snd l)) (snd (snd l))"
  shows "measure (measure_spmf (bind_spmf (iid (length ps) (spmf_of_set UNIV)) (\<lambda>vs. points R (map (\<lambda>l. fold1 (snd (snd l))) (lv vs)) (st0 ps vs)))) {s. \<not> off s}
     \<le> 1 / real CARD('e) + (\<Sum>c\<leftarrow>cs. real (2 * (c - 1)) / real (card R))"
proof -
  let ?S = "\<Sum>c\<leftarrow>cs. real (2 * (c - 1)) / real (card R)"
  have S0: "0 \<le> ?S" by (rule sum_list_nonneg) auto
  have pts: "measure (measure_spmf (points R (map (\<lambda>l. fold1 (snd (snd l))) (lv vs)) s)) {s. \<not> off s} \<le> ?S" if "off s" for vs s
  proof -
    have "list_all2 (\<lambda>nx d. \<forall>s. off s \<longrightarrow> (\<exists>D. D \<noteq> 0 \<and> degree D \<le> d \<and> (\<forall>r. poly D r \<noteq> 0 \<longrightarrow> off (nx s r))))
        (map (\<lambda>l. fold1 (snd (snd l))) (lv vs)) (map (\<lambda>l. 2 * (fst l - 1)) (lv vs))"
      unfolding list_all2_map1 list_all2_map2 by (rule list.rel_refl_strong) (use level_step lv(2) in blast)
    from points_sound[OF R this that] show ?thesis unfolding lv(1)[of vs, symmetric] by (simp add: o_def)
  qed
  have "measure (measure_spmf (bind_spmf (iid (length ps) (spmf_of_set UNIV)) (\<lambda>vs. points R (map (\<lambda>l. fold1 (snd (snd l))) (lv vs)) (st0 ps vs)))) {s. \<not> off s}
     \<le> measure (measure_spmf (iid (length ps) (spmf_of_set UNIV))) {vs. \<not> off (st0 ps vs)} + ?S"
    by (rule measure_bind_le) (use pts S0 in auto)
  then show ?thesis using weights_sound[OF err] by linarith
qed

text \<open>The opened triple is accepted if its claim is right.\<close>

lemma accepted: "fst (fst s) = [(a, b)] \<Longrightarrow> \<not> off s \<longleftrightarrow> a * b = snd (fst s)" by (auto simp add: off_def)

end
