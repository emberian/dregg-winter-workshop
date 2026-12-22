theory Check_Complete
  imports Degree_Check
begin

text \<open>
  Completeness of the public checks of pqtr-mpc on the values of an honest run, at the level of
  polynomials: if the rows the members hold are shares of polynomials of the degrees the honest
  rules produce, and the public data are what the honest collectors and kings compute, then the
  posted check values pass \<open>check_values\<close> for every challenge. After protocol.rs
  (\<open>Party::check\<close>, \<open>check_values\<close>, \<open>ext_degree_and_value\<close>) and packed.rs (\<open>step\<close> at
  \<open>Round::Check\<close>, \<open>check_values\<close>, \<open>opened\<close>) of pqtr-mpc at commit 13cf42d (unchanged for these
  functions since cc352b8).

  A posted value is an element of GF(3329^13) and a challenge multiplies a base-field share
  coordinate by coordinate; as in \<open>Degree_Check\<close> a statement is for one coordinate, with
  challenges \<open>\<gamma>\<close> in the base field. The storage step multiplies two challenges, so it is stated
  over one field that holds shares and challenges (a base-field polynomial is one over the
  extension, with the same degree and the same values).

  What this theory does not contain: the programs as functions. That the rows of an honest
  run are shares of such polynomials (dealing, Vandermonde extraction, the collector's sum of
  masked squares, the king's interpolation) is the hypothesis of every statement here, and the
  hypothesis \<open>complete\<close> of the locale \<open>dispute\<close> is not discharged by them.
\<close>

lemma poly_deg_on: "degree p \<le> k \<Longrightarrow> (\<lambda>i. poly p (pt i)) \<in> deg_on k H pt"
  unfolding deg_on_def by blast

lemma poly_deg0_on: "degree p \<le> k \<Longrightarrow> poly p 0 = 0 \<Longrightarrow> (\<lambda>i. poly p (pt i)) \<in> deg0_on k H pt"
  unfolding deg0_on_def by blast

text \<open>On all members, \<open>deg_on\<close> is the test of \<open>check_values\<close>.\<close>

lemma deg_on_UNIV: "deg_on k UNIV pt = deg_evals k pt"
  unfolding deg_on_def deg_evals_def by (auto simp add: fun_eq_iff)

lemma deg0_on_UNIV: "deg0_on k UNIV pt = deg_evals0 k pt"
  unfolding deg0_on_def deg_evals0_def by (auto simp add: fun_eq_iff)

section \<open>Unpacked key generation: the three values of \<open>Party::check\<close>\<close>

text \<open>
  \<open>X b\<close>: the extracted rows of the first family after the blind (bit candidates, then the rows
  of r), of degree k = f. \<open>B\<close>: the blind row of this coordinate. \<open>Z z\<close>, \<open>Bz\<close>, \<open>Q\<close>: rows of the
  second family (degree 2f, value 0 at 0): the rows under the second value, its blind, and the
  blind of the square value. \<open>y b\<close>: the announced square of row b, which in an honest run is
  the square of the row's secret (the collector's sum of the masked square shares).
  The three values pass: degree f; degree 2f and 0 at 0; degree 2f and 0 at 0.
\<close>

theorem unpacked_checks_complete:
  fixes X :: "'b::finite \<Rightarrow> 'f::field poly" and Z :: "'z::finite \<Rightarrow> 'f poly"
  assumes dX: "\<And>b. degree (X b) \<le> k" and dB: "degree B \<le> k"
    and dZ: "\<And>z. degree (Z z) \<le> 2 * k" "\<And>z. poly (Z z) 0 = 0"
    and dBz: "degree Bz \<le> 2 * k" "poly Bz 0 = 0" and dQ: "degree Q \<le> 2 * k" "poly Q 0 = 0"
    and y: "\<And>b. y b = poly (X b) 0 * poly (X b) 0"
  shows "(\<lambda>i. poly B (pt i) + (\<Sum>b\<in>UNIV. \<gamma> b * poly (X b) (pt i))) \<in> deg_on k H pt"
    and "(\<lambda>i. poly Bz (pt i) + (\<Sum>z\<in>UNIV. \<gamma>z z * poly (Z z) (pt i))) \<in> deg0_on (2 * k) H pt"
    and "(\<lambda>i. poly Q (pt i) + (\<Sum>b\<in>UNIV. \<gamma>q b * (poly (X b) (pt i) * poly (X b) (pt i) - y b))) \<in> deg0_on (2 * k) H pt"
proof -
  show "(\<lambda>i. poly B (pt i) + (\<Sum>b\<in>UNIV. \<gamma> b * poly (X b) (pt i))) \<in> deg_on k H pt"
    by (rule deg_on_add[OF poly_deg_on[OF dB] deg_on_lincomb]) (rule poly_deg_on[OF dX])
  show "(\<lambda>i. poly Bz (pt i) + (\<Sum>z\<in>UNIV. \<gamma>z z * poly (Z z) (pt i))) \<in> deg0_on (2 * k) H pt"
    by (rule deg0_on_add[OF poly_deg0_on[OF dBz] deg0_on_lincomb]) (rule poly_deg0_on[OF dZ])
  have sq: "(\<lambda>i. poly (X b) (pt i) * poly (X b) (pt i) - y b) \<in> deg0_on (2 * k) H pt" for b
    unfolding y by (rule square_term_deg0[OF dX])
  show "(\<lambda>i. poly Q (pt i) + (\<Sum>b\<in>UNIV. \<gamma>q b * (poly (X b) (pt i) * poly (X b) (pt i) - y b))) \<in> deg0_on (2 * k) H pt"
    by (rule deg0_on_add[OF poly_deg0_on[OF dQ] deg0_on_lincomb]) (rule sq)
qed

text \<open>An instance, over any field: k = 1, one row X = 3 + x with blind 5x and announced
  square 9, and 2x as the blind of the square value.\<close>

lemma unpacked_checks_instance:
  fixes pt :: "'i \<Rightarrow> 'f::field"
  shows "(\<lambda>i. poly [:0, 5:] (pt i) + (\<Sum>b\<in>(UNIV :: unit set). \<gamma> b * poly [:3, 1:] (pt i))) \<in> deg_on 1 H pt"
    and "(\<lambda>i. poly [:0, 2:] (pt i) + (\<Sum>b\<in>(UNIV :: unit set). \<gamma>q b * (poly [:3, 1:] (pt i) * poly [:3, 1:] (pt i) - 9)))
           \<in> deg0_on (2 * 1) H pt"
proof -
  note u = unpacked_checks_complete[where X = "\<lambda>_ :: unit. [:3, 1 :: 'f:]" and Z = "\<lambda>_ :: unit. [:0, 1 :: 'f:]"
      and B = "[:0, 5:]" and Bz = "[:0, 1:]" and Q = "[:0, 2:]" and y = "\<lambda>_. 9" and k = 1]
  show "(\<lambda>i. poly [:0, 5:] (pt i) + (\<Sum>b\<in>(UNIV :: unit set). \<gamma> b * poly [:3, 1:] (pt i))) \<in> deg_on 1 H pt"
    by (rule u(1)) simp_all
  show "(\<lambda>i. poly [:0, 2:] (pt i) + (\<Sum>b\<in>(UNIV :: unit set). \<gamma>q b * (poly [:3, 1:] (pt i) * poly [:3, 1:] (pt i) - 9)))
           \<in> deg0_on (2 * 1) H pt"
    by (rule u(3)) simp_all
qed

section \<open>Packed key generation: seven of the ten values\<close>

text \<open>
  \<open>packed::check_values\<close> reads ten values per member. The three of the square check (indices 6
  to 8) are the subject of the theory of the compression. The other seven:
  \<^item> 0: a combination of the evaluations of U and C of every main row; tested for degree \<open>ell - 1\<close>.
  \<^item> 1: a combination of \<open>U C - (1 - dead)\<close> and \<open>C dead\<close> per main row; degree \<open>2 ell - 2\<close>, zero on the slots.
  \<^item> 2, 3, 4: the storage step: the rows as sent, the rows as reduced, the stored columns.
  \<^item> 5: the fingerprint: a blinded combination of the shares of the rows of \<open>t\<close>; degree \<open>Dc\<close>.
  \<^item> 9: a blinded combination of the sharings of the randomness behind z; degree f.
\<close>

text \<open>Values 0, 5 and 9: a blind and a combination of rows of degree at most k, and a
  combination of two families of that degree.\<close>

lemma blinded_combination_complete:
  fixes X :: "'b::finite \<Rightarrow> 'f::field poly"
  assumes "\<And>b. degree (X b) \<le> k" and "degree B \<le> k"
  shows "(\<lambda>i. poly B (pt i) + (\<Sum>b\<in>UNIV. \<gamma> b * poly (X b) (pt i))) \<in> deg_on k H pt"
  by (rule deg_on_add[OF poly_deg_on[OF assms(2)] deg_on_lincomb]) (rule poly_deg_on[OF assms(1)])

lemma root_degree_complete:
  fixes U C :: "'b::finite \<Rightarrow> 'f::field poly"
  assumes "\<And>b. degree (U b) \<le> l" and "\<And>b. degree (C b) \<le> l"
  shows "(\<lambda>i. (\<Sum>b\<in>UNIV. g0 b * poly (U b) (pt i)) + (\<Sum>b\<in>UNIV. g1 b * poly (C b) (pt i))) \<in> deg_on l H pt"
  by (intro deg_on_add deg_on_lincomb poly_deg_on assms)

text \<open>Value 1. \<open>van_on k S H pt\<close>: the vectors that agree on H with a polynomial of degree at most
  k that vanishes on the slot points S (\<open>opened\<close> with all slot values zero).\<close>

definition van_on :: "nat \<Rightarrow> 'f set \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) set" where
  "van_on k S H pt = {v. \<exists>p. degree p \<le> k \<and> (\<forall>b\<in>S. poly p b = 0) \<and> (\<forall>i\<in>H. v i = poly p (pt i))}"

lemma poly_van_on: "degree p \<le> k \<Longrightarrow> (\<And>b. b \<in> S \<Longrightarrow> poly p b = 0) \<Longrightarrow> (\<lambda>i. poly p (pt i)) \<in> van_on k S H pt"
  unfolding van_on_def by blast

lemma van_on_add:
  assumes "u \<in> van_on k S H pt" "v \<in> van_on k S H pt"
  shows "(\<lambda>i. u i + v i) \<in> van_on k S H pt"
proof -
  from assms obtain p q where p: "degree p \<le> k" "\<forall>b\<in>S. poly p b = 0" "\<forall>i\<in>H. u i = poly p (pt i)"
    and q: "degree q \<le> k" "\<forall>b\<in>S. poly q b = 0" "\<forall>i\<in>H. v i = poly q (pt i)"
    unfolding van_on_def by blast
  have "degree (p + q) \<le> k" using p(1) q(1) by (rule degree_add_le)
  moreover have "\<forall>b\<in>S. poly (p + q) b = 0" using p(2) q(2) by simp
  moreover have "\<forall>i\<in>H. u i + v i = poly (p + q) (pt i)" using p(3) q(3) by simp
  ultimately show ?thesis unfolding van_on_def by blast
qed

lemma van_on_lincomb:
  fixes f :: "'b::finite \<Rightarrow> 'i \<Rightarrow> 'f::field"
  assumes "\<And>b. f b \<in> van_on k S H pt"
  shows "(\<lambda>i. \<Sum>b\<in>UNIV. g b * f b i) \<in> van_on k S H pt"
proof -
  have "\<exists>P. \<forall>b. degree (P b) \<le> k \<and> (\<forall>x\<in>S. poly (P b) x = 0) \<and> (\<forall>i\<in>H. f b i = poly (P b) (pt i))"
    using assms unfolding van_on_def by (intro choice) auto
  then obtain P where P: "\<And>b. degree (P b) \<le> k" "\<And>b x. x \<in> S \<Longrightarrow> poly (P b) x = 0"
      "\<And>b i. i \<in> H \<Longrightarrow> f b i = poly (P b) (pt i)" by blast
  let ?p = "\<Sum>b\<in>UNIV. smult (g b) (P b)"
  have "degree ?p \<le> k"
    by (rule degree_sum_le) (use P(1) degree_smult_le in \<open>auto intro: order_trans\<close>)
  moreover have "\<forall>x\<in>S. poly ?p x = 0" by (simp add: poly_sum P(2))
  moreover have "\<forall>i\<in>H. (\<Sum>b\<in>UNIV. g b * f b i) = poly ?p (pt i)" by (simp add: poly_sum P(3))
  ultimately show ?thesis unfolding van_on_def by blast
qed

text \<open>
  Per main row b: \<open>U b\<close> and \<open>C b\<close> are the interpolants the collector sends evaluations of, and
  \<open>Dd b\<close> the interpolant of the row's dead slots (1 on a dead slot, 0 on a live one; every
  member computes its evaluation from the collector's post). All have degree at most
  \<open>l = ell - 1\<close>. The honest collector's values on a slot: on a live slot U is the inverse of the
  canonical root and C the root, so their product is 1; on a dead slot both are 0. That is the
  hypothesis \<open>uc\<close> and \<open>cd\<close>; it is the collector's rule as specified, not derived from a model
  of \<open>Round::Roots\<close>.
\<close>

theorem root_product_complete:
  fixes U C Dd :: "'b::finite \<Rightarrow> 'f::field poly"
  assumes dU: "\<And>b. degree (U b) \<le> l" and dC: "\<And>b. degree (C b) \<le> l" and dD: "\<And>b. degree (Dd b) \<le> l"
    and uc: "\<And>b x. x \<in> S \<Longrightarrow> poly (U b) x * poly (C b) x = 1 - poly (Dd b) x"
    and cd: "\<And>b x. x \<in> S \<Longrightarrow> poly (C b) x * poly (Dd b) x = 0"
  shows "(\<lambda>i. (\<Sum>b\<in>UNIV. g2 b * (poly (U b) (pt i) * poly (C b) (pt i) - (1 - poly (Dd b) (pt i))))
            + (\<Sum>b\<in>UNIV. g3 b * (poly (C b) (pt i) * poly (Dd b) (pt i)))) \<in> van_on (2 * l) S H pt"
proof -
  have m: "degree (p * q) \<le> 2 * l" if "degree p \<le> l" "degree q \<le> l" for p q :: "'f poly"
    using degree_mult_le[of p q] that by simp
  have t1: "(\<lambda>i. poly (U b) (pt i) * poly (C b) (pt i) - (1 - poly (Dd b) (pt i))) \<in> van_on (2 * l) S H pt" for b
  proof -
    let ?p = "U b * C b - (1 - Dd b)"
    have d1: "degree (1 - Dd b) \<le> 2 * l" using degree_diff_le[of 1 "2 * l" "Dd b"] dD[of b] by simp
    have "degree ?p \<le> 2 * l" by (rule degree_diff_le[OF m[OF dU dC] d1])
    moreover have "poly ?p x = 0" if "x \<in> S" for x using uc[OF that] by simp
    ultimately have "(\<lambda>i. poly ?p (pt i)) \<in> van_on (2 * l) S H pt" by (rule poly_van_on)
    then show ?thesis by simp
  qed
  have t2: "(\<lambda>i. poly (C b) (pt i) * poly (Dd b) (pt i)) \<in> van_on (2 * l) S H pt" for b
  proof -
    have "(\<lambda>i. poly (C b * Dd b) (pt i)) \<in> van_on (2 * l) S H pt"
      by (rule poly_van_on[OF m[OF dC dD]]) (use cd in simp)
    then show ?thesis by simp
  qed
  show ?thesis by (intro van_on_add van_on_lincomb t1 t2)
qed

text \<open>
  Values 2, 3 and 4, the storage step, for one field \<open>'e\<close> of shares and challenges.
  \<open>S t r\<close>: row r of tile t as the members hold it before the step (degree \<open>Dc\<close>). \<open>S' t r\<close>: the
  same row as the king returned it, reduced (degree \<open>D\<close>, the same values on the \<open>ell\<close> slots
  \<open>\<beta>u\<close>). \<open>T t u\<close>: the stored column of key u (degree \<open>Ds\<close>), whose value on the stored slot
  \<open>\<beta>r r\<close> is the value of row r on slot u. \<open>B\<close>, \<open>B'\<close>, \<open>Bt\<close>: the three components of the blinding
  tile, linked the same way (\<open>Comp::link\<close>). The three posted values are evaluations of \<open>Pin\<close>,
  \<open>Pred\<close>, \<open>Pout\<close>; \<open>check_values\<close> asks that \<open>Pin\<close> and \<open>Pred\<close> have the same slot values and that
  the \<open>\<psi>\<close>-combination of those equals the \<open>\<theta>\<close>-combination of the slot values of \<open>Pout\<close>. That the
  king's reply has these slot values (it interpolates what it opened, and each member
  subtracts its share of the dealt component) is the hypothesis, as specified.
\<close>

lemma sum3_swap:
  "(\<Sum>u\<in>A. \<Sum>t\<in>B. \<Sum>r\<in>C. f u t r) = (\<Sum>r\<in>C. \<Sum>t\<in>B. \<Sum>u\<in>A. (f u t r :: 'a::comm_monoid_add))"
proof -
  have "(\<Sum>u\<in>A. \<Sum>t\<in>B. \<Sum>r\<in>C. f u t r) = (\<Sum>t\<in>B. \<Sum>u\<in>A. \<Sum>r\<in>C. f u t r)" by (rule sum.swap)
  also have "\<dots> = (\<Sum>t\<in>B. \<Sum>r\<in>C. \<Sum>u\<in>A. f u t r)" by (intro sum.cong refl sum.swap)
  also have "\<dots> = (\<Sum>r\<in>C. \<Sum>t\<in>B. \<Sum>u\<in>A. f u t r)" by (rule sum.swap)
  finally show ?thesis .
qed

theorem storage_check_complete:
  fixes S S' :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'e::field poly" and T :: "'t \<Rightarrow> 'u::finite \<Rightarrow> 'e poly"
    and B B' :: "'r \<Rightarrow> 'e poly" and Bt :: "'u \<Rightarrow> 'e poly"
  assumes red: "\<And>t r u. poly (S' t r) (\<beta>u u) = poly (S t r) (\<beta>u u)"
    and tr: "\<And>t r u. poly (T t u) (\<beta>r r) = poly (S t r) (\<beta>u u)"
    and bred: "\<And>r u. poly (B' r) (\<beta>u u) = poly (B r) (\<beta>u u)"
    and btr: "\<And>r u. poly (Bt u) (\<beta>r r) = poly (B r) (\<beta>u u)"
    and Pin_def: "Pin = (\<Sum>t\<in>UNIV. smult (\<tau> t) (\<Sum>r\<in>UNIV. smult (\<theta> r) (S t r))) + (\<Sum>r\<in>UNIV. smult (\<theta> r) (B r))"
    and Pred_def: "Pred = (\<Sum>t\<in>UNIV. smult (\<tau> t) (\<Sum>r\<in>UNIV. smult (\<theta> r) (S' t r))) + (\<Sum>r\<in>UNIV. smult (\<theta> r) (B' r))"
    and Pout_def: "Pout = (\<Sum>t\<in>UNIV. smult (\<tau> t) (\<Sum>u\<in>UNIV. smult (\<psi> u) (T t u))) + (\<Sum>u\<in>UNIV. smult (\<psi> u) (Bt u))"
  shows "poly Pred (\<beta>u u) = poly Pin (\<beta>u u)"
    and "(\<Sum>u\<in>UNIV. \<psi> u * poly Pin (\<beta>u u)) = (\<Sum>r\<in>UNIV. \<theta> r * poly Pout (\<beta>r r))"
proof -
  show "poly Pred (\<beta>u u) = poly Pin (\<beta>u u)" by (simp add: Pin_def Pred_def poly_sum red bred)
  have e1: "(\<Sum>u\<in>UNIV. \<psi> u * poly Pin (\<beta>u u))
      = (\<Sum>u\<in>UNIV. \<Sum>t\<in>UNIV. \<Sum>r\<in>UNIV. \<psi> u * (\<tau> t * (\<theta> r * poly (S t r) (\<beta>u u))))
        + (\<Sum>u\<in>UNIV. \<Sum>r\<in>UNIV. \<psi> u * (\<theta> r * poly (B r) (\<beta>u u)))"
    by (simp add: Pin_def poly_sum distrib_left sum.distrib sum_distrib_left)
  have e2: "(\<Sum>u\<in>UNIV. \<Sum>t\<in>UNIV. \<Sum>r\<in>UNIV. \<psi> u * (\<tau> t * (\<theta> r * poly (S t r) (\<beta>u u))))
      = (\<Sum>r\<in>UNIV. \<Sum>t\<in>UNIV. \<Sum>u\<in>UNIV. \<theta> r * (\<tau> t * (\<psi> u * poly (T t u) (\<beta>r r))))"
    unfolding tr by (subst sum3_swap) (simp add: ac_simps)
  have e3: "(\<Sum>u\<in>UNIV. \<Sum>r\<in>UNIV. \<psi> u * (\<theta> r * poly (B r) (\<beta>u u)))
      = (\<Sum>r\<in>UNIV. \<Sum>u\<in>UNIV. \<theta> r * (\<psi> u * poly (Bt u) (\<beta>r r)))"
    unfolding btr by (subst sum.swap) (simp add: ac_simps)
  have e4: "(\<Sum>r\<in>UNIV. \<theta> r * poly Pout (\<beta>r r))
      = (\<Sum>r\<in>UNIV. \<Sum>t\<in>UNIV. \<Sum>u\<in>UNIV. \<theta> r * (\<tau> t * (\<psi> u * poly (T t u) (\<beta>r r))))
        + (\<Sum>r\<in>UNIV. \<Sum>u\<in>UNIV. \<theta> r * (\<psi> u * poly (Bt u) (\<beta>r r)))"
    by (simp add: Pout_def poly_sum distrib_left sum.distrib sum_distrib_left)
  show "(\<Sum>u\<in>UNIV. \<psi> u * poly Pin (\<beta>u u)) = (\<Sum>r\<in>UNIV. \<theta> r * poly Pout (\<beta>r r))"
    by (simp only: e1 e2 e3 e4)
qed

text \<open>The degrees of the three polynomials are those the check opens them at.\<close>

lemma storage_degrees:
  fixes S :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'e::field poly" and B :: "'r \<Rightarrow> 'e poly"
  assumes "\<And>t r. degree (S t r) \<le> k" and "\<And>r. degree (B r) \<le> k"
  shows "degree ((\<Sum>t\<in>UNIV. smult (\<tau> t) (\<Sum>r\<in>UNIV. smult (\<theta> r) (S t r))) + (\<Sum>r\<in>UNIV. smult (\<theta> r) (B r))) \<le> k"
proof -
  have s: "degree (smult c p) \<le> k" if "degree p \<le> k" for c and p :: "'e poly"
    using degree_smult_le[of c p] that by simp
  have i: "degree (\<Sum>r\<in>UNIV. smult (\<theta> r) (S t r)) \<le> k" for t
    by (rule degree_sum_le) (auto intro: s assms)
  have "degree (\<Sum>t\<in>UNIV. smult (\<tau> t) (\<Sum>r\<in>UNIV. smult (\<theta> r) (S t r))) \<le> k"
    by (rule degree_sum_le) (auto intro: s i)
  moreover have "degree (\<Sum>r\<in>UNIV. smult (\<theta> r) (B r)) \<le> k"
    by (rule degree_sum_le) (auto intro: s assms)
  ultimately show ?thesis by (rule degree_add_le)
qed

end
