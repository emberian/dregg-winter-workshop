theory C1_Quorum
  imports "HOL-Computational_Algebra.Polynomial" "Polynomial_Interpolation.Lagrange_Interpolation"
begin

text \<open>
  The agreement rule of C1 v2 (spec sections 4 step 5, 7 and 9; theorem.md Lemma A): among the
  received values, a polynomial of degree at most f that agrees with at least 2f+1 of them is
  the honest one, when at most f senders are corrupt. This is the rule for the master public
  key (vk), the syndrome (\<omega>) and the key (\<zeta>). At degree 2f it fails (Attack 1 on v1).

  Validators are indices; validator i has the evaluation point \<alpha> i. S is the set of validators
  whose value y i has been received, C the corrupt set.
\<close>

lemma poly_eq_of_agree:
  fixes P Q :: "'a::field poly"
  assumes dP: "degree P \<le> d" and dQ: "degree Q \<le> d"
    and fin: "finite A" and inj: "inj_on \<alpha> A" and card: "d < card A"
    and agree: "\<And>i. i \<in> A \<Longrightarrow> poly P (\<alpha> i) = poly Q (\<alpha> i)"
  shows "P = Q"
proof (rule ccontr)
  assume "P \<noteq> Q"
  then have nz: "P - Q \<noteq> 0" by simp
  have sub: "\<alpha> ` A \<subseteq> {x. poly (P - Q) x = 0}" using agree by auto
  have "card (\<alpha> ` A) \<le> card {x. poly (P - Q) x = 0}"
    by (rule card_mono[OF poly_roots_finite[OF nz] sub])
  moreover have "card (\<alpha> ` A) = card A" using inj by (rule card_image)
  moreover have "card {x. poly (P - Q) x = 0} \<le> degree (P - Q)" using nz by (rule poly_roots_degree)
  moreover have "degree (P - Q) \<le> d" using dP dQ by (rule degree_diff_le)
  ultimately show False using card by linarith
qed

definition agreeing :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a::field poly \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat set \<Rightarrow> nat set" where
  "agreeing \<alpha> P y S = {i \<in> S. poly P (\<alpha> i) = y i}"

lemma quorum_intersection:
  assumes A: "A \<subseteq> {..<n}" and B: "B \<subseteq> {..<n}" and n: "n \<le> 3 * f + 1"
    and cA: "2 * f + 1 \<le> card A" and cB: "2 * f + 1 \<le> card B"
  shows "f + 1 \<le> card (A \<inter> B)"
proof -
  have fA: "finite A" and fB: "finite B" using A B by (auto intro: finite_subset)
  have "card (A \<union> B) \<le> card {..<n}" by (rule card_mono) (use A B in auto)
  then have "card (A \<union> B) \<le> n" by simp
  moreover have "card A + card B = card (A \<union> B) + card (A \<inter> B)" using fA fB by (rule card_Un_Int)
  ultimately show ?thesis using n cA cB by linarith
qed

section \<open>Degree f: 2f+1 agreements certify the honest polynomial\<close>

text \<open>Any polynomial of degree at most f with 2f+1 agreements is the honest one.\<close>

theorem certified_is_honest:
  fixes P Ph :: "'a::field poly"
  assumes S: "finite S" "inj_on \<alpha> S"
    and C: "card (S \<inter> C) \<le> f"
    and honest: "\<And>i. i \<in> S \<Longrightarrow> i \<notin> C \<Longrightarrow> y i = poly Ph (\<alpha> i)"
    and dh: "degree Ph \<le> f" and dP: "degree P \<le> f"
    and cert: "2 * f + 1 \<le> card (agreeing \<alpha> P y S)"
  shows "P = Ph"
proof -
  let ?G = "agreeing \<alpha> P y S - C"
  have fin: "finite (agreeing \<alpha> P y S)" using S(1) by (simp add: agreeing_def)
  have sub: "agreeing \<alpha> P y S \<subseteq> ?G \<union> (S \<inter> C)" by (auto simp add: agreeing_def)
  have "card (agreeing \<alpha> P y S) \<le> card (?G \<union> (S \<inter> C))"
    by (rule card_mono) (use S(1) fin sub in auto)
  also have "\<dots> \<le> card ?G + card (S \<inter> C)" by (rule card_Un_le)
  finally have cardG: "f < card ?G" using cert C by linarith
  have finG: "finite ?G" using fin by simp
  have injG: "inj_on \<alpha> ?G" using S(2) by (rule inj_on_subset) (auto simp add: agreeing_def)
  have agreeG: "\<And>i. i \<in> ?G \<Longrightarrow> poly P (\<alpha> i) = poly Ph (\<alpha> i)"
    using honest by (auto simp add: agreeing_def)
  show ?thesis by (rule poly_eq_of_agree[OF dP dh finG injG cardG agreeG])
qed

text \<open>Once every validator of a set H of 2f+1 honest ones has been heard, the honest polynomial
  has 2f+1 agreements, whatever the corrupt validators sent.\<close>

theorem honest_is_certified:
  fixes Ph :: "'a::field poly"
  assumes S: "finite S" and H: "H \<subseteq> S" "H \<inter> C = {}" "2 * f + 1 \<le> card H"
    and honest: "\<And>i. i \<in> S \<Longrightarrow> i \<notin> C \<Longrightarrow> y i = poly Ph (\<alpha> i)"
  shows "2 * f + 1 \<le> card (agreeing \<alpha> Ph y S)"
proof -
  have "H \<subseteq> agreeing \<alpha> Ph y S" using H honest by (auto simp add: agreeing_def)
  moreover have "finite (agreeing \<alpha> Ph y S)" using S by (simp add: agreeing_def)
  ultimately have "card H \<le> card (agreeing \<alpha> Ph y S)" by (intro card_mono)
  then show ?thesis using H(3) by linarith
qed

text \<open>With n \<ge> 3f+1 validators of which at most f are corrupt, such a set H exists.\<close>

lemma honest_count:
  assumes "3 * f + 1 \<le> n" and "card (C \<inter> {..<n}) \<le> f"
  shows "2 * f + 1 \<le> card ({..<n} - C)"
proof -
  have "card ({..<n} - C) = card {..<n} - card ({..<n} \<inter> C)"
    by (rule card_Diff_subset_Int) simp
  moreover have "{..<n} \<inter> C = C \<inter> {..<n}" by auto
  ultimately show ?thesis using assms by simp
qed

text \<open>Among at most 3f+1 points, at most one polynomial of degree at most f has 2f+1 agreements.
  No assumption on who is honest: two certificates on the same received values coincide.\<close>

theorem certificate_unique:
  fixes P Q :: "'a::field poly"
  assumes S: "S \<subseteq> {..<n}" "n \<le> 3 * f + 1" "inj_on \<alpha> S"
    and dP: "degree P \<le> f" and dQ: "degree Q \<le> f"
    and cP: "2 * f + 1 \<le> card (agreeing \<alpha> P y S)"
    and cQ: "2 * f + 1 \<le> card (agreeing \<alpha> Q y S)"
  shows "P = Q"
proof -
  let ?A = "agreeing \<alpha> P y S" and ?B = "agreeing \<alpha> Q y S"
  have sA: "?A \<subseteq> {..<n}" and sB: "?B \<subseteq> {..<n}" using S(1) by (auto simp add: agreeing_def)
  have c: "f < card (?A \<inter> ?B)" using quorum_intersection[OF sA sB S(2) cP cQ] by simp
  have fin: "finite (?A \<inter> ?B)" using sA by (auto intro: finite_subset)
  have inj: "inj_on \<alpha> (?A \<inter> ?B)" using S(3) by (rule inj_on_subset) (auto simp add: agreeing_def)
  have ag: "\<And>i. i \<in> ?A \<inter> ?B \<Longrightarrow> poly P (\<alpha> i) = poly Q (\<alpha> i)" by (auto simp add: agreeing_def)
  show ?thesis by (rule poly_eq_of_agree[OF dP dQ fin inj c ag])
qed

text \<open>Attribution: a received value off the certified polynomial comes from a corrupt validator.\<close>

corollary off_polynomial_is_corrupt:
  fixes P Ph :: "'a::field poly"
  assumes "finite S" "inj_on \<alpha> S" "card (S \<inter> C) \<le> f"
    and honest: "\<And>i. i \<in> S \<Longrightarrow> i \<notin> C \<Longrightarrow> y i = poly Ph (\<alpha> i)"
    and "degree Ph \<le> f" "degree P \<le> f" "2 * f + 1 \<le> card (agreeing \<alpha> P y S)"
    and off: "i \<in> S" "y i \<noteq> poly P (\<alpha> i)"
  shows "i \<in> C"
proof -
  have "P = Ph" by (rule certified_is_honest[OF assms(1-7)])
  then show ?thesis using honest[OF off(1)] off(2) by auto
qed

section \<open>Degree 2f: 2f+1 agreements certify nothing (Attack 1)\<close>

text \<open>At degree 2f, for any f+1 honest validators and any target w', there is a polynomial of
  degree at most 2f through their honest values with constant term w'.\<close>

lemma steering_polynomial:
  fixes Ph :: "'a::field poly"
  assumes f: "1 \<le> f" and gs: "distinct gs" "length gs = f + 1" "inj_on \<alpha> (set gs)" "0 \<notin> \<alpha> ` set gs"
  shows "\<exists>P'. degree P' \<le> 2 * f \<and> poly P' 0 = w' \<and> (\<forall>i \<in> set gs. poly P' (\<alpha> i) = poly Ph (\<alpha> i))"
proof -
  define pts where "pts = (0, w') # map (\<lambda>i. (\<alpha> i, poly Ph (\<alpha> i))) gs"
  define P' where "P' = lagrange_interpolation_poly pts"
  have fsts: "map fst pts = 0 # map \<alpha> gs" by (simp add: pts_def o_def)
  have dist: "distinct (map fst pts)" unfolding fsts using gs by (auto simp add: distinct_map)
  have deg: "degree P' \<le> length pts - 1" unfolding P'_def by (rule degree_lagrange_interpolation_poly)
  have val: "poly P' x = y" if "(x, y) \<in> set pts" for x y
    using lagrange_interpolation_poly[OF dist P'_def that] .
  have "degree P' \<le> 2 * f" using deg gs(2) f by (simp add: pts_def)
  moreover have "poly P' 0 = w'" by (rule val) (simp add: pts_def)
  moreover have "poly P' (\<alpha> i) = poly Ph (\<alpha> i)" if "i \<in> set gs" for i
    by (rule val) (use that in \<open>auto simp add: pts_def\<close>)
  ultimately show ?thesis by blast
qed

text \<open>So f corrupt validators who announce the values of that polynomial obtain a second
  polynomial with 2f+1 agreements and any constant term they like, while the honest values are
  unchanged. This is v1's steering of w with 34 honest and 33 corrupt points at degree 66.\<close>

theorem degree_2f_second_certificate:
  fixes Ph :: "'a::field poly"
  assumes f: "1 \<le> f" and gs: "distinct gs" "length gs = f + 1" "inj_on \<alpha> (set gs)" "0 \<notin> \<alpha> ` set gs"
    and cs: "distinct cs" "length cs = f" "set cs \<inter> set gs = {}"
    and w': "w' \<noteq> poly Ph 0"
  shows "\<exists>P' y. degree P' \<le> 2 * f \<and> P' \<noteq> Ph \<and> poly P' 0 = w'
            \<and> (\<forall>i. i \<notin> set cs \<longrightarrow> y i = poly Ph (\<alpha> i))
            \<and> 2 * f + 1 \<le> card (agreeing \<alpha> P' y (set gs \<union> set cs))"
proof -
  from steering_polynomial[OF f gs, of w' Ph] obtain P' where P':
    "degree P' \<le> 2 * f" "poly P' 0 = w'" "\<forall>i \<in> set gs. poly P' (\<alpha> i) = poly Ph (\<alpha> i)" by blast
  define y where "y = (\<lambda>i. if i \<in> set cs then poly P' (\<alpha> i) else poly Ph (\<alpha> i))"
  have ne: "P' \<noteq> Ph" using P'(2) w' by auto
  have all: "agreeing \<alpha> P' y (set gs \<union> set cs) = set gs \<union> set cs"
    using P'(3) by (auto simp add: agreeing_def y_def)
  have "card (set gs \<union> set cs) = card (set gs) + card (set cs)"
    by (rule card_Un_disjoint) (use cs(3) in auto)
  then have "card (set gs \<union> set cs) = 2 * f + 1"
    using gs(1,2) cs(1,2) by (simp add: distinct_card)
  then have "2 * f + 1 \<le> card (agreeing \<alpha> P' y (set gs \<union> set cs))" using all by simp
  moreover have "\<forall>i. i \<notin> set cs \<longrightarrow> y i = poly Ph (\<alpha> i)" by (simp add: y_def)
  ultimately show ?thesis using P'(1,2) ne by blast
qed

end
