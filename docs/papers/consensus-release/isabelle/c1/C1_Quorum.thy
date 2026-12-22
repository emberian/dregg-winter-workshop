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

text \<open>Two sets of validators among n whose sizes add up to at least n + k share at least k
  members. No relation between n and f is assumed.\<close>

lemma quorum_intersection_gen:
  assumes A: "A \<subseteq> {..<n}" and B: "B \<subseteq> {..<n}"
    and cA: "qa \<le> card A" and cB: "qb \<le> card B" and q: "n + k \<le> qa + qb"
  shows "k \<le> card (A \<inter> B)"
proof -
  have fA: "finite A" and fB: "finite B" using A B by (auto intro: finite_subset)
  have "card (A \<union> B) \<le> card {..<n}" by (rule card_mono) (use A B in auto)
  then have "card (A \<union> B) \<le> n" by simp
  moreover have "card A + card B = card (A \<union> B) + card (A \<inter> B)" using fA fB by (rule card_Un_Int)
  ultimately show ?thesis using q cA cB by linarith
qed

text \<open>The case n = 3f + 1 with sets of 2f + 1.\<close>

lemma quorum_intersection:
  assumes A: "A \<subseteq> {..<n}" and B: "B \<subseteq> {..<n}" and n: "n \<le> 3 * f + 1"
    and cA: "2 * f + 1 \<le> card A" and cB: "2 * f + 1 \<le> card B"
  shows "f + 1 \<le> card (A \<inter> B)"
  by (rule quorum_intersection_gen[OF A B cA cB]) (use n in simp)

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
  have "H \<subseteq> agreeing \<alpha> Ph y S"
  proof
    fix i assume i: "i \<in> H"
    then have "i \<in> S" "i \<notin> C" using H(1,2) by auto
    then show "i \<in> agreeing \<alpha> Ph y S" using honest[of i] by (simp add: agreeing_def)
  qed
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

text \<open>
  Among the values received from n validators, one value per validator, at most one polynomial
  of degree at most f has q agreements, for any q with 2q \<ge> n + f + 1: two sets of q agreeing
  validators share f + 1, and the two polynomials agree at their points. No assumption on who
  is honest, and none that relates n to f.

  What this does not say. It is about one table of received values. Two certificates shown to
  two validators are two tables: a corrupt validator signs one value in each. That case is
  \<open>certified_is_honest\<close> (the honest values lie on one polynomial) or, without that premise,
  \<open>inconsistent_shares_two_certificates\<close> below.
\<close>

theorem certificate_unique:
  fixes P Q :: "'a::field poly"
  assumes S: "S \<subseteq> {..<n}" "inj_on \<alpha> S" and q: "n + f + 1 \<le> 2 * q"
    and dP: "degree P \<le> f" and dQ: "degree Q \<le> f"
    and cP: "q \<le> card (agreeing \<alpha> P y S)"
    and cQ: "q \<le> card (agreeing \<alpha> Q y S)"
  shows "P = Q"
proof -
  let ?A = "agreeing \<alpha> P y S" and ?B = "agreeing \<alpha> Q y S"
  have sA: "?A \<subseteq> {..<n}" and sB: "?B \<subseteq> {..<n}" using S(1) by (auto simp add: agreeing_def)
  have "f + 1 \<le> card (?A \<inter> ?B)" by (rule quorum_intersection_gen[OF sA sB cP cQ]) (use q in simp)
  then have c: "f < card (?A \<inter> ?B)" by simp
  have fin: "finite (?A \<inter> ?B)" using sA by (auto intro: finite_subset)
  have inj: "inj_on \<alpha> (?A \<inter> ?B)" using S(2) by (rule inj_on_subset) (auto simp add: agreeing_def)
  have ag: "\<And>i. i \<in> ?A \<inter> ?B \<Longrightarrow> poly P (\<alpha> i) = poly Q (\<alpha> i)" by (auto simp add: agreeing_def)
  show ?thesis by (rule poly_eq_of_agree[OF dP dQ fin inj c ag])
qed

text \<open>With 2f + 1 agreements the condition reads n \<le> 3f + 1. The code asks for 2f + 1 agreements
  at every n (\<open>Setup::agree_min\<close>), so for n > 3f + 1 the uniqueness of its certificates rests
  on \<open>certified_is_honest\<close> alone.\<close>

corollary certificate_unique_tight:
  fixes P Q :: "'a::field poly"
  assumes "S \<subseteq> {..<n}" "n \<le> 3 * f + 1" "inj_on \<alpha> S"
    and "degree P \<le> f" "degree Q \<le> f"
    and "2 * f + 1 \<le> card (agreeing \<alpha> P y S)" "2 * f + 1 \<le> card (agreeing \<alpha> Q y S)"
  shows "P = Q"
  by (rule certificate_unique[OF assms(1,3) _ assms(4-7)]) (use assms(2) in simp)

text \<open>
  Without the premise that the honest values lie on one polynomial there are two certificates.
  Let the values of f + 1 honest validators G1 lie on P1 and those of f + 1 honest validators G2
  on P2 (the two sets may overlap), and let f corrupt validators sign the values of P1 in one
  table and those of P2 in the other. Each table has 2f + 1 agreements with its polynomial, and
  no honest value differs between the tables. This is the situation of the referee's report on
  the secrecy proof, section 0: certificates do not make the certified value unique.
\<close>

theorem inconsistent_shares_two_certificates:
  fixes P1 P2 :: "'a::field poly"
  assumes G1: "finite G1" "card G1 = f + 1" "\<And>i. i \<in> G1 \<Longrightarrow> y i = poly P1 (\<alpha> i)"
    and G2: "finite G2" "card G2 = f + 1" "\<And>i. i \<in> G2 \<Longrightarrow> y i = poly P2 (\<alpha> i)"
    and cs: "finite Cs" "card Cs = f" "Cs \<inter> (G1 \<union> G2) = {}"
  shows "\<exists>y1 y2. (\<forall>i. i \<notin> Cs \<longrightarrow> y1 i = y i \<and> y2 i = y i)
            \<and> 2 * f + 1 \<le> card (agreeing \<alpha> P1 y1 (G1 \<union> Cs))
            \<and> 2 * f + 1 \<le> card (agreeing \<alpha> P2 y2 (G2 \<union> Cs))"
proof -
  define y1 where "y1 = (\<lambda>i. if i \<in> Cs then poly P1 (\<alpha> i) else y i)"
  define y2 where "y2 = (\<lambda>i. if i \<in> Cs then poly P2 (\<alpha> i) else y i)"
  have a1: "agreeing \<alpha> P1 y1 (G1 \<union> Cs) = G1 \<union> Cs" using G1(3) by (auto simp add: agreeing_def y1_def)
  have a2: "agreeing \<alpha> P2 y2 (G2 \<union> Cs) = G2 \<union> Cs" using G2(3) by (auto simp add: agreeing_def y2_def)
  have "card (G1 \<union> Cs) = card G1 + card Cs" by (rule card_Un_disjoint) (use G1(1) cs in auto)
  moreover have "card (G2 \<union> Cs) = card G2 + card Cs" by (rule card_Un_disjoint) (use G2(1) cs in auto)
  ultimately have "2 * f + 1 \<le> card (agreeing \<alpha> P1 y1 (G1 \<union> Cs))" "2 * f + 1 \<le> card (agreeing \<alpha> P2 y2 (G2 \<union> Cs))"
    using a1 a2 G1(2) G2(2) cs(2) by simp_all
  moreover have "\<forall>i. i \<notin> Cs \<longrightarrow> y1 i = y i \<and> y2 i = y i" by (simp add: y1_def y2_def)
  ultimately show ?thesis by blast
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
