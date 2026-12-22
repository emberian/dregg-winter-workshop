theory Conf_Decode
  imports
    "Release_E2E.Availability"
    "Conformance_Threshold.Conf_Shamir"
    "Polynomial_Interpolation.Lagrange_Interpolation"
    "HOL-Library.Sublist"
begin

text \<open>
  The decoder of @{theory Release_E2E.Availability} is a definite description: \<open>rs_decode xs d R\<close>
  is the polynomial within the unique-decoding radius of the board R. This theory gives a
  procedure that computes it and proves that the procedure returns exactly that polynomial
  whenever there is one, and nothing when there is none. The procedure is a search: a
  polynomial within the radius agrees with the board at more than d positions, so it is the
  interpolation of some d + 1 of the shown values, and the search tries every such choice.
\<close>

section \<open>Boards given as lists\<close>

definition board :: "'a option list \<Rightarrow> nat \<rightharpoonup> 'a" where
  "board ys = (\<lambda>j. if j < length ys then ys ! j else None)"

definition shown :: "'a option list \<Rightarrow> nat list" where
  "shown ys = filter (\<lambda>j. ys ! j \<noteq> None) [0..<length ys]"

definition errs :: "'f::field list \<Rightarrow> 'f option list \<Rightarrow> 'f poly \<Rightarrow> nat list" where
  "errs xs ys p = filter (\<lambda>j. ys ! j \<noteq> Some (poly p (xs ! j))) (shown ys)"

lemma dom_board: "dom (board ys) = set (shown ys)"
  by (auto simp add: board_def shown_def dom_def)

lemma dom_board_le: "length ys \<le> length xs \<Longrightarrow> dom (board ys) \<subseteq> {..<length xs}"
  by (auto simp add: dom_board shown_def)

lemma rs_err_board: "rs_err xs (board ys) p = set (errs xs ys p)"
proof -
  have "board ys j = ys ! j" if "j \<in> set (shown ys)" for j
    using that by (simp add: board_def shown_def)
  then show ?thesis unfolding rs_err_def errs_def dom_board by auto
qed

text \<open>The radius condition of the model, on a board given as a list.\<close>

definition rs_ok_l :: "'f::field list \<Rightarrow> nat \<Rightarrow> 'f option list \<Rightarrow> 'f poly \<Rightarrow> bool" where
  "rs_ok_l xs d ys p \<longleftrightarrow> degree p \<le> d \<and> d + 2 * length (errs xs ys p) < length (shown ys)"

lemma rs_ok_l: "rs_ok_l xs d ys p \<longleftrightarrow> rs_ok xs d (board ys) p"
proof -
  have "card (set (errs xs ys p)) = length (errs xs ys p)"
    by (rule distinct_card) (simp add: errs_def shown_def)
  moreover have "card (set (shown ys)) = length (shown ys)"
    by (rule distinct_card) (simp add: shown_def)
  ultimately show ?thesis by (simp add: rs_ok_l_def rs_ok_def rs_err_board dom_board)
qed

section \<open>The search\<close>

definition cands :: "'f::field list \<Rightarrow> nat \<Rightarrow> 'f option list \<Rightarrow> 'f poly list" where
  "cands xs d ys = map (\<lambda>js. lagrange_interpolation_poly (map (\<lambda>j. (xs ! j, the (ys ! j))) js))
     (filter (\<lambda>js. length js = Suc d) (List.subseqs (shown ys)))"

definition rs_search :: "'f::field list \<Rightarrow> nat \<Rightarrow> 'f option list \<Rightarrow> 'f poly option" where
  "rs_search xs d ys = List.find (rs_ok_l xs d ys) (cands xs d ys)"

lemma find_SomeD: "List.find P zs = Some z \<Longrightarrow> P z"
  by (auto simp add: find_Some_iff)

theorem rs_search_sound:
  assumes "distinct xs" "length ys \<le> length xs" "rs_search xs d ys = Some p"
  shows "rs_ok xs d (board ys) p" and "rs_decode xs d (board ys) = p"
proof -
  show ok: "rs_ok xs d (board ys) p"
    using find_SomeD[OF assms(3)[unfolded rs_search_def]] by (simp add: rs_ok_l)
  show "rs_decode xs d (board ys) = p"
    by (rule rs_decode_eq[OF assms(1) dom_board_le[OF assms(2)] ok])
qed

theorem rs_search_complete:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and len: "length ys \<le> length xs" and ok: "rs_ok xs d (board ys) p"
  shows "rs_search xs d ys = Some p"
proof -
  define good where "good = filter (\<lambda>j. ys ! j = Some (poly p (xs ! j))) (shown ys)"
  have "length good + length (errs xs ys p) = length (shown ys)"
    unfolding good_def errs_def by (rule sum_length_filter_compl)
  moreover have "d + 2 * length (errs xs ys p) < length (shown ys)" and deg: "degree p \<le> d"
    using ok by (simp_all add: rs_ok_l[symmetric] rs_ok_l_def)
  ultimately have big: "Suc d \<le> length good" by linarith
  define js where "js = take (Suc d) good"
  have ljs: "length js = Suc d" using big by (simp add: js_def)
  have "Sublist.subseq js good" unfolding js_def by (rule prefix_imp_subseq[OF take_is_prefix])
  moreover have "Sublist.subseq good (shown ys)" unfolding good_def by simp
  ultimately have sub: "Sublist.subseq js (shown ys)" by (rule subseq_order.trans)
  have ingood: "j \<in> set good" if "j \<in> set js" for j
    using that by (auto simp add: js_def dest: in_set_takeD)
  have val: "ys ! j = Some (poly p (xs ! j))" if "j \<in> set js" for j
    using ingood[OF that] by (simp add: good_def)
  have bound: "j < length xs" if "j \<in> set js" for j
    using ingood[OF that] len by (simp add: good_def shown_def)
  have djs: "distinct js" unfolding js_def good_def shown_def by simp
  define pts where "pts = map (\<lambda>j. (xs ! j, the (ys ! j))) js"
  define q where "q = lagrange_interpolation_poly pts"
  have inj: "inj_on ((!) xs) (set js)"
    by (rule inj_onI) (use bound xs in \<open>simp add: nth_eq_iff_index_eq\<close>)
  have fst: "map fst pts = map ((!) xs) js" by (simp add: pts_def o_def)
  have dist: "distinct (map fst pts)" unfolding fst using djs inj by (simp add: distinct_map)
  have lpts: "length pts = Suc d" by (simp add: pts_def ljs)
  have degq: "degree q \<le> d"
    using degree_lagrange_interpolation_poly[of pts] by (simp add: q_def lpts)
  have qx: "poly q (xs ! j) = poly p (xs ! j)" if "j \<in> set js" for j
  proof -
    have "(xs ! j, the (ys ! j)) \<in> set pts" using that by (simp add: pts_def)
    then have "poly q (xs ! j) = the (ys ! j)" by (rule lagrange_interpolation_poly[OF dist q_def])
    then show ?thesis using val[OF that] by simp
  qed
  have "q = p"
  proof (rule ccontr)
    assume "q \<noteq> p"
    then have nz: "q - p \<noteq> 0" by simp
    have "(!) xs ` set js \<subseteq> {x. poly (q - p) x = 0}" using qx by auto
    then have "card ((!) xs ` set js) \<le> card {x. poly (q - p) x = 0}"
      by (rule card_mono[OF poly_roots_finite[OF nz]])
    moreover have "card ((!) xs ` set js) = Suc d"
      using inj djs ljs by (simp add: card_image distinct_card)
    moreover have "card {x. poly (q - p) x = 0} \<le> degree (q - p)" by (rule poly_roots_degree[OF nz])
    moreover have "degree (q - p) \<le> d" using degq deg by (rule degree_diff_le)
    ultimately show False by linarith
  qed
  moreover have "js \<in> set (filter (\<lambda>js. length js = Suc d) (List.subseqs (shown ys)))"
    using sub ljs by (simp add: set_subseqs_eq)
  then have "q \<in> set (cands xs d ys)"
    unfolding cands_def q_def pts_def set_map by (rule imageI)
  ultimately have mem: "p \<in> set (cands xs d ys)" by simp
  have okl: "rs_ok_l xs d ys p" using ok by (simp add: rs_ok_l)
  obtain r where r: "rs_search xs d ys = Some r"
    using mem okl by (cases "rs_search xs d ys") (auto simp add: rs_search_def find_None_iff)
  have "rs_ok xs d (board ys) r" by (rule rs_search_sound(1)[OF xs len r])
  then have "r = p" by (rule rs_unique[OF xs dom_board_le[OF len] _ ok])
  then show ?thesis using r by simp
qed

text \<open>So the search fails exactly when no polynomial is within the radius, which is when the
  model's decoder is not determined.\<close>

corollary rs_search_None:
  assumes "distinct xs" "length ys \<le> length xs"
  shows "rs_search xs d ys = None \<longleftrightarrow> (\<nexists>p. rs_ok xs d (board ys) p)"
proof
  assume n: "rs_search xs d ys = None"
  show "\<nexists>p. rs_ok xs d (board ys) p"
  proof
    assume "\<exists>p. rs_ok xs d (board ys) p"
    then obtain p where "rs_ok xs d (board ys) p" ..
    from rs_search_complete[OF assms this] n show False by simp
  qed
next
  assume n: "\<nexists>p. rs_ok xs d (board ys) p"
  show "rs_search xs d ys = None"
  proof (cases "rs_search xs d ys")
    case None
    then show ?thesis .
  next
    case (Some p)
    from rs_search_sound(1)[OF assms Some] n show ?thesis by blast
  qed
qed

text \<open>The vector decoder is the same search in every coordinate.\<close>

lemma board_coord: "(\<lambda>j. map_option (\<lambda>v. v m) (board cols j)) = board (map (map_option (\<lambda>v. v m)) cols)"
  by (auto simp add: board_def fun_eq_iff)

theorem vec_decode_search:
  assumes "distinct xs" "length cols \<le> length xs"
    and "rs_search xs d (map (map_option (\<lambda>v. v m)) cols) = Some p"
  shows "vec_decode xs d (board cols) m = poly p 0"
  using rs_search_sound(2)[OF assms(1) _ assms(3)] assms(2) by (simp add: vec_decode_def board_coord)

section \<open>Entry points over GF(3329)\<close>

definition dec_out :: "gf3329 list \<Rightarrow> gf3329 option list \<Rightarrow> integer list \<Rightarrow> gf3329 poly
    \<Rightarrow> integer list \<times> integer list" where
  "dec_out xs ys ts p = (map (\<lambda>t. gfo (poly p (gfi t))) ts, map integer_of_nat (errs xs ys p))"

text \<open>\<open>conf_rs_decode xs d ys ts\<close>: the board shows \<open>ys ! j\<close> at the point \<open>xs ! j\<close> (\<open>None\<close> is a
  missing value). The result is the decoded polynomial's values at \<open>ts\<close> and the positions the
  board has wrong, or \<open>None\<close> if no polynomial of degree at most d is within the radius.\<close>

definition conf_rs_decode :: "integer list \<Rightarrow> integer \<Rightarrow> integer option list \<Rightarrow> integer list
    \<Rightarrow> (integer list \<times> integer list) option" where
  "conf_rs_decode xs d ys ts = (let xs' = map gfi xs; ys' = map (map_option gfi) ys in
     map_option (dec_out xs' ys' ts) (rs_search xs' (nat_of_integer d) ys'))"

text \<open>\<open>conf_vec_decode xs d w cols ts\<close>: position j shows the vector \<open>cols ! j\<close> of width w. One
  result per coordinate, as for @{const conf_rs_decode}; by @{thm [source] vec_decode_search}
  the value at 0 of coordinate m is \<open>vec_decode xs d (board cols) m\<close>.\<close>

definition conf_vec_decode :: "integer list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list option list
    \<Rightarrow> integer list \<Rightarrow> (integer list \<times> integer list) option list" where
  "conf_vec_decode xs d w cols ts = (let xs' = map gfi xs; cols' = map (map_option vec) cols in
     map (\<lambda>m. let ys = map (map_option (\<lambda>v. v m)) cols' in
            map_option (dec_out xs' ys ts) (rs_search xs' (nat_of_integer d) ys))
       [0..<nat_of_integer w])"

text \<open>The value at t of the Lagrange interpolation through the given points.\<close>

definition conf_lagrange :: "(integer \<times> integer) list \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_lagrange pts t = gfo (poly (lagrange_interpolation_poly (map (\<lambda>(x, y). (gfi x, gfi y)) pts)) (gfi t))"

export_code conf_rs_decode conf_vec_decode conf_lagrange
  in SML module_name Conf_E2E file_prefix conf_e2e

end
