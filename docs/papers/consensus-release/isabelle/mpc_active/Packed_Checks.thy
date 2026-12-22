theory Packed_Checks
  imports Packed_Open
begin

text \<open>
  Two more of the ten values of a member's check post in a packed session (\<open>packed.rs\<close>,
  \<open>Round::Check\<close> and \<open>check_values\<close>).

  \<^item> The storage step (values 2, 3, 4: \<open>phi_in\<close>, \<open>phi_red\<close>, \<open>phi_out\<close>; failure \<open>Storage\<close>).
    Per tile t the members hold shares of \<open>l_s\<close> rows as sent to the king (slot values
    \<open>s t r u\<close>, row r of the tile, slot u), of the same rows as reduced (\<open>sr t r u\<close>), and of
    the stored columns (\<open>st t u v\<close>: the block of key u, its slot v). The posted values are
    combinations with weights \<open>tau\<close> per tile, \<open>theta\<close> per row and \<open>psi\<close> per column, each
    blinded by one more tile. The test opens the slot values of the three posted polynomials
    and asks: rows = reduced on every slot; and the rows combined by \<open>psi\<close> equal the columns
    combined by \<open>theta\<close>. \<open>storage_complete\<close>: reduced rows with the slot values of the rows
    and transposed blocks pass. \<open>storage_rows_caught\<close>, \<open>storage_transpose_caught\<close>: one wrong
    slot value of a reduced row passes with probability at most \<open>2 / |K|\<close>, one stored value
    that is not the transposed one with probability at most \<open>3 / |K|\<close>, whatever the blinds
    are. The statements are about the opened slot values, in the challenge field K (a finite
    field that contains the share field; the weights multiply in K, so K is one field here and
    not K coordinates). That the posted values are on polynomials of the tested degrees is
    \<open>opened\<close>'s test, which binds through the honest positions as in \<open>Degree_Check\<close>.
  \<^item> The randomness behind z (value 9: \<open>phi_z\<close>; failure \<open>Randomness\<close>): a blinded combination
    of the member's shares of the sharings of r, tested for degree f.
    \<open>randomness_complete\<close>, \<open>randomness_degree_caught\<close>.
\<close>

section \<open>Linear and multilinear tests over one field\<close>

lemma unit_fun_uniform:
  "map_spmf (\<lambda>\<gamma> :: unit \<Rightarrow> 'a::finite. \<gamma> ()) (spmf_of_set UNIV) = spmf_of_set UNIV"
proof -
  have i: "inj (\<lambda>\<gamma> :: unit \<Rightarrow> 'a. \<gamma> ())" by (rule injI) (simp add: fun_eq_iff)
  have s: "range (\<lambda>\<gamma> :: unit \<Rightarrow> 'a. \<gamma> ()) = UNIV" by (rule surjI[where f="\<lambda>a _. a"]) simp
  show ?thesis using i by (simp add: map_spmf_of_set_inj_on s)
qed

lemma linear_zero_bound:
  fixes e :: "'b::finite \<Rightarrow> 'f::{field,finite}"
  assumes "e b0 \<noteq> 0"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('b \<Rightarrow> 'f) set))) {g. c + (\<Sum>b\<in>UNIV. g b * e b) = 0}
         \<le> 1 / real CARD('f)"
proof -
  let ?A = "{g :: 'b \<Rightarrow> 'f. c + (\<Sum>b\<in>UNIV. g b * e b) = 0}"
  have "measure (measure_spmf (spmf_of_set (UNIV :: (unit \<Rightarrow> 'b \<Rightarrow> 'f) set)))
          {\<gamma>. \<forall>k. (\<lambda>_. c) k + (\<Sum>b\<in>UNIV. \<gamma> k b * e b) = 0} \<le> 1 / real (CARD('f) ^ CARD(unit))"
    by (rule linear_test_sound[where e = e and ?b0.0 = b0, OF assms])
  moreover have "measure (measure_spmf (spmf_of_set (UNIV :: ('b \<Rightarrow> 'f) set))) ?A
      = measure (measure_spmf (map_spmf (\<lambda>\<gamma> :: unit \<Rightarrow> 'b \<Rightarrow> 'f. \<gamma> ()) (spmf_of_set UNIV))) ?A"
    by (simp only: unit_fun_uniform)
  moreover have "\<dots> = measure (measure_spmf (spmf_of_set (UNIV :: (unit \<Rightarrow> 'b \<Rightarrow> 'f) set))) ((\<lambda>\<gamma>. \<gamma> ()) -` ?A)"
    by (simp add: measure_map_spmf)
  ultimately show ?thesis by (simp add: vimage_def)
qed

text \<open>A bad event of the first draw, and otherwise a bound for the second.\<close>

lemma pair_bad_first:
  assumes E: "measure (measure_spmf p) {x. E x} \<le> \<delta>"
    and bnd: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> E x \<Longrightarrow> measure (measure_spmf q) {y. bad x y} \<le> \<epsilon>"
    and eps: "0 \<le> \<epsilon>"
  shows "measure (measure_spmf (pair_spmf p q)) {z. bad (fst z) (snd z)} \<le> \<delta> + \<epsilon>"
proof -
  let ?M = "measure_spmf (pair_spmf p q)"
  have "{z. bad (fst z) (snd z)} \<subseteq> {z. E (fst z)} \<union> {z. \<not> E (fst z) \<and> bad (fst z) (snd z)}" by auto
  then have "measure ?M {z. bad (fst z) (snd z)} \<le> measure ?M ({z. E (fst z)} \<union> {z. \<not> E (fst z) \<and> bad (fst z) (snd z)})"
    by (rule measure_spmf.finite_measure_mono) simp
  also have "\<dots> \<le> measure ?M {z. E (fst z)} + measure ?M {z. \<not> E (fst z) \<and> bad (fst z) (snd z)}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> \<delta> + \<epsilon>"
  proof (rule add_mono)
    show "measure ?M {z. E (fst z)} \<le> \<delta>" by (rule order_trans[OF pair_fst_bound E])
    show "measure ?M {z. \<not> E (fst z) \<and> bad (fst z) (snd z)} \<le> \<epsilon>"
    proof (rule pair_dep_bound[where bad="\<lambda>x y. \<not> E x \<and> bad x y", OF _ eps])
      fix x assume x: "x \<in> set_spmf p"
      show "measure (measure_spmf q) {y. \<not> E x \<and> bad x y} \<le> \<epsilon>"
        using bnd[OF x] eps by (cases "E x") simp_all
    qed
  qed
  finally show ?thesis .
qed

text \<open>A bilinear form with a nonzero coefficient, plus anything linear in the first weights.\<close>

lemma bilinear_zero_bound:
  fixes A :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'f::{field,finite}" and c :: "'r \<Rightarrow> 'f"
  assumes nz: "A t0 r0 \<noteq> 0"
  shows "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set))))
           {z. (\<Sum>r\<in>UNIV. fst z r * c r) + (\<Sum>t\<in>UNIV. snd z t * (\<Sum>r\<in>UNIV. fst z r * A t r)) = 0}
         \<le> 2 / real CARD('f)"
proof -
  let ?E = "\<lambda>\<theta> :: 'r \<Rightarrow> 'f. 0 + (\<Sum>r\<in>UNIV. \<theta> r * A t0 r) = 0"
  have "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set))))
          {z. (\<Sum>r\<in>UNIV. fst z r * c r) + (\<Sum>t\<in>UNIV. snd z t * (\<Sum>r\<in>UNIV. fst z r * A t r)) = 0}
        \<le> 1 / real CARD('f) + 1 / real CARD('f)"
  proof (rule pair_bad_first[where E = ?E])
    show "measure (measure_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set))) {\<theta>. ?E \<theta>} \<le> 1 / real CARD('f)"
      by (rule linear_zero_bound[where e = "\<lambda>r. A t0 r" and ?b0.0 = r0, OF nz])
    fix \<theta> :: "'r \<Rightarrow> 'f" assume "\<not> ?E \<theta>"
    then have "(\<Sum>r\<in>UNIV. \<theta> r * A t0 r) \<noteq> 0" by simp
    then show "measure (measure_spmf (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set)))
        {\<tau>. (\<Sum>r\<in>UNIV. \<theta> r * c r) + (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * A t r)) = 0} \<le> 1 / real CARD('f)"
      by (rule linear_zero_bound[where e = "\<lambda>t. \<Sum>r\<in>UNIV. \<theta> r * A t r" and ?b0.0 = t0])
  qed simp
  then show ?thesis by simp
qed

lemma trilinear_zero_bound:
  fixes A :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'u::finite \<Rightarrow> 'f::{field,finite}" and c :: "'r \<Rightarrow> 'u \<Rightarrow> 'f"
  assumes nz: "A t0 r0 u0 \<noteq> 0"
  shows "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set))
            (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set)))))
           {z. (\<Sum>r\<in>UNIV. fst (snd z) r * (\<Sum>u\<in>UNIV. fst z u * c r u))
               + (\<Sum>t\<in>UNIV. snd (snd z) t * (\<Sum>r\<in>UNIV. fst (snd z) r * (\<Sum>u\<in>UNIV. fst z u * A t r u))) = 0}
         \<le> 3 / real CARD('f)"
proof -
  let ?E = "\<lambda>\<psi> :: 'u \<Rightarrow> 'f. 0 + (\<Sum>u\<in>UNIV. \<psi> u * A t0 r0 u) = 0"
  let ?bad = "\<lambda>(\<psi> :: 'u \<Rightarrow> 'f) (y :: ('r \<Rightarrow> 'f) \<times> ('t \<Rightarrow> 'f)). (\<Sum>r\<in>UNIV. fst y r * (\<Sum>u\<in>UNIV. \<psi> u * c r u))
               + (\<Sum>t\<in>UNIV. snd y t * (\<Sum>r\<in>UNIV. fst y r * (\<Sum>u\<in>UNIV. \<psi> u * A t r u))) = 0"
  have "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set))
            (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set)))))
          {z. ?bad (fst z) (snd z)} \<le> 1 / real CARD('f) + 2 / real CARD('f)"
  proof (rule pair_bad_first[where E = ?E])
    show "measure (measure_spmf (spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set))) {\<psi>. ?E \<psi>} \<le> 1 / real CARD('f)"
      by (rule linear_zero_bound[where e = "\<lambda>u. A t0 r0 u" and ?b0.0 = u0, OF nz])
    fix \<psi> :: "'u \<Rightarrow> 'f" assume "\<not> ?E \<psi>"
    then have "(\<Sum>u\<in>UNIV. \<psi> u * A t0 r0 u) \<noteq> 0" by simp
    then show "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set))))
        {y. ?bad \<psi> y} \<le> 2 / real CARD('f)"
      using bilinear_zero_bound[where A = "\<lambda>t r. \<Sum>u\<in>UNIV. \<psi> u * A t r u" and c = "\<lambda>r. \<Sum>u\<in>UNIV. \<psi> u * c r u"
          and ?t0.0 = t0 and ?r0.0 = r0] by simp
  qed simp
  then show ?thesis by simp
qed

section \<open>The storage step\<close>

text \<open>The slot values of the three posted polynomials. \<open>bl\<close>, \<open>blr\<close>, \<open>blo\<close> are the slot values
  of the blind tile's rows as sent, rows as reduced and columns.\<close>

definition rowsv :: "('t::finite \<Rightarrow> 'f::field) \<Rightarrow> ('r::finite \<Rightarrow> 'f) \<Rightarrow> ('t \<Rightarrow> 'r \<Rightarrow> 'u \<Rightarrow> 'f) \<Rightarrow> ('r \<Rightarrow> 'u \<Rightarrow> 'f) \<Rightarrow> 'u \<Rightarrow> 'f" where
  "rowsv \<tau> \<theta> s bl u = (\<Sum>r\<in>UNIV. \<theta> r * bl r u) + (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * s t r u))"

definition colsv :: "('t::finite \<Rightarrow> 'f::field) \<Rightarrow> ('u::finite \<Rightarrow> 'f) \<Rightarrow> ('t \<Rightarrow> 'u \<Rightarrow> 'r \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'r \<Rightarrow> 'f) \<Rightarrow> 'r \<Rightarrow> 'f" where
  "colsv \<tau> \<psi> st blo v = (\<Sum>u\<in>UNIV. \<psi> u * blo u v) + (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>u\<in>UNIV. \<psi> u * st t u v))"

text \<open>\<open>check_values\<close>: \<open>rows != reduced || by_columns != by_rows\<close> fails.\<close>

definition storage_ok :: "('t::finite \<Rightarrow> 'f::field) \<Rightarrow> ('r::finite \<Rightarrow> 'f) \<Rightarrow> ('u::finite \<Rightarrow> 'f)
    \<Rightarrow> ('t \<Rightarrow> 'r \<Rightarrow> 'u \<Rightarrow> 'f) \<Rightarrow> ('r \<Rightarrow> 'u \<Rightarrow> 'f) \<Rightarrow> ('t \<Rightarrow> 'r \<Rightarrow> 'u \<Rightarrow> 'f) \<Rightarrow> ('r \<Rightarrow> 'u \<Rightarrow> 'f)
    \<Rightarrow> ('t \<Rightarrow> 'u \<Rightarrow> 'r \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'r \<Rightarrow> 'f) \<Rightarrow> bool" where
  "storage_ok \<tau> \<theta> \<psi> s bl sr blr st blo \<longleftrightarrow> (\<forall>u. rowsv \<tau> \<theta> s bl u = rowsv \<tau> \<theta> sr blr u)
     \<and> (\<Sum>u\<in>UNIV. \<psi> u * rowsv \<tau> \<theta> s bl u) = (\<Sum>v\<in>UNIV. \<theta> v * colsv \<tau> \<psi> st blo v)"

lemma sum_swap_weights:
  fixes m :: "'r::finite \<Rightarrow> 'u::finite \<Rightarrow> 'f::field"
  shows "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>r\<in>UNIV. \<theta> r * m r u)) = (\<Sum>r\<in>UNIV. \<theta> r * (\<Sum>u\<in>UNIV. \<psi> u * m r u))"
proof -
  have "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>r\<in>UNIV. \<theta> r * m r u)) = (\<Sum>u\<in>UNIV. \<Sum>r\<in>UNIV. \<theta> r * (\<psi> u * m r u))"
    by (simp add: sum_distrib_left mult.left_commute)
  also have "\<dots> = (\<Sum>r\<in>UNIV. \<Sum>u\<in>UNIV. \<theta> r * (\<psi> u * m r u))" by (rule sum.swap)
  finally show ?thesis by (simp add: sum_distrib_left)
qed

theorem storage_complete:
  fixes s :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'u::finite \<Rightarrow> 'f::field"
  assumes red: "\<And>t r u. sr t r u = s t r u" and blr: "\<And>r u. blr r u = bl r u"
    and tr: "\<And>t u v. st t u v = s t v u" and blo: "\<And>u v. blo u v = bl v u"
  shows "storage_ok \<tau> \<theta> \<psi> s bl sr blr st blo"
proof -
  have a: "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>r\<in>UNIV. \<theta> r * bl r u)) = (\<Sum>v\<in>UNIV. \<theta> v * (\<Sum>u\<in>UNIV. \<psi> u * bl v u))"
    by (rule sum_swap_weights)
  have "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * s t r u)))
      = (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>r\<in>UNIV. \<theta> r * s t r u)))"
    by (rule sum_swap_weights)
  also have "\<dots> = (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>v\<in>UNIV. \<theta> v * (\<Sum>u\<in>UNIV. \<psi> u * s t v u)))"
  proof (rule sum.cong[OF refl])
    fix t
    show "\<tau> t * (\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>r\<in>UNIV. \<theta> r * s t r u)) = \<tau> t * (\<Sum>v\<in>UNIV. \<theta> v * (\<Sum>u\<in>UNIV. \<psi> u * s t v u))"
      by (simp only: sum_swap_weights[where \<psi> = \<psi> and \<theta> = \<theta> and m = "\<lambda>r u. s t r u"])
  qed
  also have "\<dots> = (\<Sum>v\<in>UNIV. \<theta> v * (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>u\<in>UNIV. \<psi> u * s t v u)))"
    by (rule sum_swap_weights[symmetric])
  finally have b: "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * s t r u)))
      = (\<Sum>v\<in>UNIV. \<theta> v * (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>u\<in>UNIV. \<psi> u * s t v u)))" .
  show ?thesis
    unfolding storage_ok_def rowsv_def colsv_def
    by (simp add: red blr tr blo distrib_left sum.distrib a b)
qed

text \<open>A reduced row with a wrong slot value. The weights are drawn in the order of the code's
  coin: all from coin 0, after the shares are fixed.\<close>

theorem storage_rows_caught:
  fixes s sr :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'u::finite \<Rightarrow> 'f::{field,finite}"
  assumes bad: "sr t0 r0 u0 \<noteq> s t0 r0 u0"
  shows "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set))))
           {z. rowsv (snd z) (fst z) s bl u0 = rowsv (snd z) (fst z) sr blr u0}
         \<le> 2 / real CARD('f)"
proof -
  let ?A = "\<lambda>t r. s t r u0 - sr t r u0"
  let ?c = "\<lambda>r. bl r u0 - blr r u0"
  have eq: "rowsv \<tau> \<theta> s bl u0 = rowsv \<tau> \<theta> sr blr u0
      \<longleftrightarrow> (\<Sum>r\<in>UNIV. \<theta> r * ?c r) + (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * ?A t r)) = 0"
    for \<tau> :: "'t \<Rightarrow> 'f" and \<theta> :: "'r \<Rightarrow> 'f"
    by (simp add: rowsv_def right_diff_distrib sum_subtractf algebra_simps)
  have "?A t0 r0 \<noteq> 0" using bad by simp
  then show ?thesis unfolding eq by (rule bilinear_zero_bound[where A = ?A and c = ?c and ?t0.0 = t0 and ?r0.0 = r0])
qed

text \<open>A stored value that is not the transposed slot value of its row.\<close>

theorem storage_transpose_caught:
  fixes s :: "'t::finite \<Rightarrow> 'r::finite \<Rightarrow> 'u::finite \<Rightarrow> 'f::{field,finite}"
  assumes bad: "st t0 u0 r0 \<noteq> s t0 r0 u0"
  shows "measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set))
            (pair_spmf (spmf_of_set (UNIV :: ('r \<Rightarrow> 'f) set)) (spmf_of_set (UNIV :: ('t \<Rightarrow> 'f) set)))))
           {z. (\<Sum>u\<in>UNIV. fst z u * rowsv (snd (snd z)) (fst (snd z)) s bl u)
               = (\<Sum>v\<in>UNIV. fst (snd z) v * colsv (snd (snd z)) (fst z) st blo v)}
         \<le> 3 / real CARD('f)"
proof -
  let ?A = "\<lambda>t r u. s t r u - st t u r"
  let ?c = "\<lambda>r u. bl r u - blo u r"
  have eq: "(\<Sum>u\<in>UNIV. \<psi> u * rowsv \<tau> \<theta> s bl u) = (\<Sum>v\<in>UNIV. \<theta> v * colsv \<tau> \<psi> st blo v)
      \<longleftrightarrow> (\<Sum>r\<in>UNIV. \<theta> r * (\<Sum>u\<in>UNIV. \<psi> u * ?c r u))
          + (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * (\<Sum>u\<in>UNIV. \<psi> u * ?A t r u))) = 0"
    for \<tau> :: "'t \<Rightarrow> 'f" and \<theta> :: "'r \<Rightarrow> 'f" and \<psi> :: "'u \<Rightarrow> 'f"
  proof -
    have a: "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>r\<in>UNIV. \<theta> r * m r u)) = (\<Sum>r\<in>UNIV. \<theta> r * (\<Sum>u\<in>UNIV. \<psi> u * m r u))"
      for m :: "'r \<Rightarrow> 'u \<Rightarrow> 'f" by (rule sum_swap_weights)
    have b: "(\<Sum>u\<in>UNIV. \<psi> u * (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * s t r u)))
        = (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * (\<Sum>u\<in>UNIV. \<psi> u * s t r u)))"
      by (simp only: sum_swap_weights[of \<psi> \<tau>] a)
    have c: "(\<Sum>v\<in>UNIV. \<theta> v * (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>u\<in>UNIV. \<psi> u * st t u v)))
        = (\<Sum>t\<in>UNIV. \<tau> t * (\<Sum>r\<in>UNIV. \<theta> r * (\<Sum>u\<in>UNIV. \<psi> u * st t u r)))"
      by (rule sum_swap_weights)
    show ?thesis
      unfolding rowsv_def colsv_def
      by (simp add: distrib_left sum.distrib a b c right_diff_distrib sum_subtractf algebra_simps)
  qed
  have "?A t0 r0 u0 \<noteq> 0" using bad by simp
  then show ?thesis unfolding eq by (rule trilinear_zero_bound[where A = ?A and c = ?c and ?t0.0 = t0 and ?r0.0 = r0 and ?u0.0 = u0])
qed

section \<open>The randomness behind z\<close>

text \<open>Value 9: the member's share of the blind plus the combination of its shares \<open>Rz i w\<close> of
  the sharings of r with the weights \<open>zeta\<close>; tested for degree f on all members
  (\<open>open(9, pk.f, 0)\<close>). The sharings are plain Shamir sharings of degree f, stored as dealt.
  This is the packed session's counterpart of \<open>c1_error_caught_r_rows\<close>.\<close>

definition phiz :: "('k \<Rightarrow> 'w::finite \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'k \<Rightarrow> 'f) \<Rightarrow> ('i \<Rightarrow> 'w \<Rightarrow> 'f) \<Rightarrow> 'i \<Rightarrow> 'k \<Rightarrow> 'f" where
  "phiz \<zeta> Bz Rz i c = Bz i c + (\<Sum>w\<in>UNIV. \<zeta> c w * Rz i w)"

theorem randomness_complete:
  fixes Rh :: "'w::finite \<Rightarrow> 'f::field poly"
  assumes dR: "\<And>w. degree (Rh w) \<le> f" and dB: "\<And>c. degree (Bh c) \<le> f"
    and R: "\<And>i w. Rz i w = poly (Rh w) (pt i)" and B: "\<And>i c. Bz i c = poly (Bh c) (pt i)"
  shows "(\<lambda>i. phiz \<zeta> Bz Rz i c) \<in> deg_evals f pt"
proof -
  let ?p = "Bh c + (\<Sum>w\<in>UNIV. smult (\<zeta> c w) (Rh w))"
  have "degree (\<Sum>w\<in>UNIV. smult (\<zeta> c w) (Rh w)) \<le> f"
    by (rule degree_sum_le) (auto simp add: dR)
  then have "degree ?p \<le> f" by (rule degree_add_le[OF dB])
  moreover have "(\<lambda>i. phiz \<zeta> Bz Rz i c) = (\<lambda>i. poly ?p (pt i))"
    by (rule ext) (simp add: phiz_def R B poly_sum)
  ultimately show ?thesis unfolding deg_evals_def by blast
qed

theorem randomness_degree_caught:
  fixes Rz :: "'i \<Rightarrow> 'w::finite \<Rightarrow> 'f::{field,finite}" and Bz :: "'i \<Rightarrow> 'k::finite \<Rightarrow> 'f"
  assumes bad: "(\<lambda>i. Rz i w0) \<notin> deg_on f H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'w \<Rightarrow> 'f) set)))
           {\<zeta>. \<forall>c. (\<lambda>i. phiz \<zeta> Bz Rz i c) \<in> deg_on f H pt}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
  unfolding phiz_def
  by (rule degree_check_on_sound[where E = "\<lambda>w i. Rz i w" and Bl = Bz and ?b0.0 = w0, OF bad])

end
