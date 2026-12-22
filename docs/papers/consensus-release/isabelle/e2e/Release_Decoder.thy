theory Release_Decoder
  imports Availability "Polynomial_Interpolation.Lagrange_Interpolation"
begin

text \<open>
  The release function as the code has it (crates/pqtr-mpc/src/release.rs, commit 2c69eea, and
  for the acceptance tests of the packed path commit 13cf42d and for the loop of the list
  decoding commit 6f4ec59;
  line numbers are those of f98527c, 27 lower than at 2c69eea from line 18 on):
  \<open>Params::release_attributed\<close> and \<open>decode_columns\<close> for unpacked shares, and for packed
  shares the rule by which \<open>list_decode_columns\<close> goes through the multiplicities
  (\<open>gs::gs_params\<close>, \<open>gs::smallest_agreement\<close>).

  What is modelled, and how:
  \<^item> A vote is a validator index and a vector over a finite index type (one coordinate per
    element of a release share). The code's length and range tests on the elements of a share
    hold by typing; its tests on the index and on duplicates are \<open>vote_check\<close>.
  \<^item> \<open>decode_columns\<close> first asks an error locator (\<open>rs_locate_errors_ext\<close> on a combination of the
    rows with hashed weights) for a set of positions. The code does not trust that set: its fast
    path interpolates through the first k positions outside it and accepts only if every column
    that disagrees with the interpolant is in the set and twice their number plus k is at most
    the number of columns. So the located set is a parameter \<open>L\<close> here, and every statement
    holds for every \<open>L\<close>. The combination, the weights and Berlekamp-Massey over the extension
    field are therefore not modelled, and nothing depends on them.
  \<^item> The interpolation (\<open>sharing::interpolate\<close>, Lagrange in barycentric form) is the Lagrange
    interpolation polynomial; a decoder returns the polynomial, and its values at the targets
    (the point 0, or the slot points of a packed block) are taken by the caller.
  \<^item> The slow path decodes row by row with \<open>rs_decode_row_f\<close>. The release function takes the row
    decoder as a parameter \<open>rd\<close> with the properties of the locales \<open>row_decoder_checked\<close>
    (what the code tests before it returns) and \<open>row_decoder\<close> (correctness of its locator).
    \<open>row_decode\<close> below is the row decoder as coded, with the Berlekamp-Massey locator as an
    arbitrary parameter and the syndrome test specified; it satisfies the first locale for every
    locator.
  \<^item> \<open>KeyValid\<close> is a predicate \<open>kv\<close> on the decoded vector.
\<close>

section \<open>Codewords near a row\<close>

text \<open>The positions at which a row \<open>ys\<close> differs from the polynomial p at the points \<open>xs\<close>.\<close>

definition lerr :: "'f::field list \<Rightarrow> 'f list \<Rightarrow> 'f poly \<Rightarrow> nat set" where
  "lerr xs ys p = {i. i < length xs \<and> ys ! i \<noteq> poly p (xs ! i)}"

definition lbrd :: "'a list \<Rightarrow> (nat \<rightharpoonup> 'a)" where
  "lbrd ys = (\<lambda>i. if i < length ys then Some (ys ! i) else None)"

lemma dom_lbrd: "dom (lbrd ys) = {..<length ys}"
  by (auto simp add: lbrd_def dom_def)

lemma rs_err_lbrd: "length ys = length xs \<Longrightarrow> rs_err xs (lbrd ys) p = lerr xs ys p"
  by (auto simp add: rs_err_def lerr_def lbrd_def dom_def split: if_split_asm)

lemma finite_lerr [simp]: "finite (lerr xs ys p)"
  by (simp add: lerr_def)

lemma lerr_sub: "lerr xs ys p \<subseteq> {..<length xs}"
  by (auto simp add: lerr_def)

text \<open>At most one polynomial of degree below k has k + 2e at most the number of points, e its
  number of errors: \<open>rs_unique\<close> for a row.\<close>

lemma close_unique:
  fixes xs :: "'f::field list"
  assumes "distinct xs" "length ys = length xs" "degree p < k" "degree q < k"
    "k + 2 * card (lerr xs ys p) \<le> length xs" "k + 2 * card (lerr xs ys q) \<le> length xs"
  shows "p = q"
proof (rule rs_unique[OF assms(1), where R="lbrd ys" and d="k - 1"])
  show "dom (lbrd ys) \<subseteq> {..<length xs}" using assms(2) by (simp add: dom_lbrd)
  show "rs_ok xs (k - 1) (lbrd ys) p" using assms by (auto simp add: rs_ok_def rs_err_lbrd dom_lbrd)
  show "rs_ok xs (k - 1) (lbrd ys) q" using assms by (auto simp add: rs_ok_def rs_err_lbrd dom_lbrd)
qed

text \<open>Two polynomials of degree below k that agree at k of the points are equal.\<close>

lemma agree_unique:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and A: "A \<subseteq> {..<length xs}" and kA: "k \<le> card A"
    and dp: "degree p < k" and dq: "degree q < k"
    and ag: "\<And>i. i \<in> A \<Longrightarrow> poly p (xs ! i) = poly q (xs ! i)"
  shows "p = q"
proof -
  define R where "R = (\<lambda>i. if i \<in> A then Some (poly p (xs ! i)) else None)"
  have d: "dom R = A" by (auto simp add: R_def dom_def)
  have ep: "rs_err xs R p = {}" by (auto simp add: rs_err_def R_def split: if_split_asm)
  have eq: "rs_err xs R q = {}" using ag by (auto simp add: rs_err_def R_def split: if_split_asm)
  show ?thesis
  proof (rule rs_unique[OF xs, where R=R and d="k - 1"])
    show "dom R \<subseteq> {..<length xs}" using A by (simp add: d)
    show "rs_ok xs (k - 1) R p" using kA dp by (auto simp add: rs_ok_def ep d)
    show "rs_ok xs (k - 1) R q" using kA dq by (auto simp add: rs_ok_def eq d)
  qed
qed

text \<open>The same for a set of points: two polynomials of degree at most d that agree on more than
  d points are equal.\<close>

lemma poly_eq_on:
  fixes p q :: "'f::field poly"
  assumes fin: "finite S" and c: "d < card S" and dp: "degree p \<le> d" and dq: "degree q \<le> d"
    and ag: "\<And>x. x \<in> S \<Longrightarrow> poly p x = poly q x"
  shows "p = q"
proof (rule ccontr)
  assume ne: "p \<noteq> q"
  then have nz: "p - q \<noteq> 0" by simp
  have "S \<subseteq> {x. poly (p - q) x = 0}" using ag by auto
  then have "card S \<le> card {x. poly (p - q) x = 0}" by (rule card_mono[OF poly_roots_finite[OF nz]])
  also have "\<dots> \<le> degree (p - q)" by (rule poly_roots_degree[OF nz])
  also have "\<dots> \<le> d" using dp dq by (auto intro: degree_diff_le)
  finally show False using c by simp
qed

section \<open>The row decoder\<close>

text \<open>
  \<open>rd xs k ys\<close> stands for \<open>rs_decode_row_f(xs, k, targets, row)\<close> (sharing.rs, lines 245-289); it
  returns a polynomial where the code returns that polynomial's values at the targets, and the
  set of positions the code lists as bad.

  \<open>rd_checked\<close> is what a returned result satisfies. For a row with a nonzero syndrome it is
  what the code tests before it returns: the positions it lists are at most
  \<open>(length xs - k) div 2\<close> (line 268), and every other position lies on the polynomial through
  the first k of them (lines 271-282). For a row whose syndromes are all zero the code returns
  the interpolant of the first k positions with no position listed and tests nothing more
  (lines 252-256); there \<open>rd_checked\<close> says that zero syndromes mean a codeword, which is the
  fact that \<open>rs_parity_checks\<close> is a parity-check matrix of the code.

  \<open>rd_exact\<close> and \<open>rd_complete\<close> are not tested by the code. They are the correctness of its
  locator: a position it lists does differ from the returned polynomial, and a row with a
  codeword inside the unique-decoding radius is decoded. Both are the Berlekamp-Massey theorem
  for \<open>berlekamp_massey_f\<close>, which is not formalized here.
\<close>

locale row_decoder_checked =
  fixes rd :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option"
  assumes rd_checked: "\<lbrakk> rd xs k ys = Some (p, b); distinct xs; length ys = length xs; 0 < k \<rbrakk> \<Longrightarrow>
     degree p < k \<and> b \<subseteq> {..<length xs} \<and> k + 2 * card b \<le> length xs \<and> lerr xs ys p \<subseteq> b"

locale row_decoder = row_decoder_checked +
  assumes rd_exact: "\<lbrakk> rd xs k ys = Some (p, b); distinct xs; length ys = length xs; 0 < k \<rbrakk> \<Longrightarrow> b \<subseteq> lerr xs ys p"
    and rd_complete: "\<lbrakk> distinct xs; length ys = length xs; degree p < k; k + 2 * card (lerr xs ys p) \<le> length xs \<rbrakk>
       \<Longrightarrow> rd xs k ys \<noteq> None"

text \<open>An instance: the decoder that returns some codeword inside the radius, with its errors.\<close>

definition rd_spec :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option" where
  "rd_spec xs k ys = (if \<exists>p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs
     then Some (SOME p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs,
                lerr xs ys (SOME p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs))
     else None)"

lemma rd_spec_Some:
  assumes "rd_spec xs k ys = Some (p, b)"
  shows "degree p < k" "k + 2 * card (lerr xs ys p) \<le> length xs" "b = lerr xs ys p"
proof -
  let ?P = "\<lambda>p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs"
  from assms have ex: "\<exists>p. ?P p" by (auto simp add: rd_spec_def split: if_split_asm)
  from assms ex have pb: "p = (SOME p. ?P p)" "b = lerr xs ys p" by (auto simp add: rd_spec_def)
  have "?P (SOME p. ?P p)" by (rule someI_ex[OF ex])
  then show "degree p < k" "k + 2 * card (lerr xs ys p) \<le> length xs" by (simp_all add: pb(1))
  show "b = lerr xs ys p" by (rule pb(2))
qed

interpretation rd_spec: row_decoder rd_spec
proof
  fix xs :: "'a::{field,finite} list" and k ys p b
  assume a: "rd_spec xs k ys = Some (p, b)"
  note s = rd_spec_Some[OF a]
  show "degree p < k \<and> b \<subseteq> {..<length xs} \<and> k + 2 * card b \<le> length xs \<and> lerr xs ys p \<subseteq> b"
    using s lerr_sub[of xs ys p] by simp
  show "b \<subseteq> lerr xs ys p" using s by simp
next
  fix xs :: "'a::{field,finite} list" and k ys p
  assume "degree p < k" "k + 2 * card (lerr xs ys p) \<le> length xs"
  then have "\<exists>p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs" by blast
  then show "rd_spec xs k ys \<noteq> None" by (simp add: rd_spec_def)
qed

section \<open>\<open>decode_columns\<close>\<close>

text \<open>The interpolants of the rows through the columns at the positions \<open>basis\<close>, and the columns
  that differ from a family of row polynomials in some row.\<close>

definition interp_rows :: "'f::field list \<Rightarrow> nat list \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> 'q \<Rightarrow> 'f poly" where
  "interp_rows xs basis cols = (\<lambda>q. lagrange_interpolation_poly (map (\<lambda>i. (xs ! i, (cols ! i) q)) basis))"

definition col_bad :: "'f::field list \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> ('q \<Rightarrow> 'f poly) \<Rightarrow> nat set" where
  "col_bad xs cols P = {j. j < length xs \<and> (\<exists>q. (cols ! j) q \<noteq> poly (P q) (xs ! j))}"

lemma finite_col_bad [simp]: "finite (col_bad xs cols P)"
  by (simp add: col_bad_def)

lemma lerr_col_bad: "length cols = length xs \<Longrightarrow> lerr xs (map (\<lambda>c. c q) cols) (P q) \<subseteq> col_bad xs cols P"
  by (auto simp add: lerr_def col_bad_def)

lemma Un_lerr_col_bad: "length cols = length xs \<Longrightarrow> (\<Union>q. lerr xs (map (\<lambda>c. c q) cols) (P q)) = col_bad xs cols P"
  by (auto simp add: lerr_def col_bad_def)

lemma interp_rows:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and b: "distinct basis" "set basis \<subseteq> {..<length xs}" and nz: "basis \<noteq> []"
  shows "degree (interp_rows xs basis cols q) < length basis"
    and "i \<in> set basis \<Longrightarrow> poly (interp_rows xs basis cols q) (xs ! i) = (cols ! i) q"
proof -
  let ?l = "map (\<lambda>i. (xs ! i, (cols ! i) q)) basis"
  have "degree (lagrange_interpolation_poly ?l) \<le> length ?l - 1" by (rule degree_lagrange_interpolation_poly)
  then show "degree (interp_rows xs basis cols q) < length basis"
    using nz by (cases basis) (simp_all add: interp_rows_def)
  have inj: "inj_on ((!) xs) (set basis)" by (rule inj_on_nth[OF xs]) (use b(2) in auto)
  have d: "distinct (map fst ?l)" using b(1) inj by (simp add: distinct_map o_def)
  show "poly (interp_rows xs basis cols q) (xs ! i) = (cols ! i) q" if "i \<in> set basis"
    unfolding interp_rows_def by (rule lagrange_interpolation_poly[OF d refl]) (use that in auto)
qed

lemma take_good:
  assumes "k \<le> length (filter (\<lambda>i. i \<notin> L) [0..<m])"
  shows "distinct (take k (filter (\<lambda>i. i \<notin> L) [0..<m]))"
    and "set (take k (filter (\<lambda>i. i \<notin> L) [0..<m])) \<subseteq> {..<m}"
    and "length (take k (filter (\<lambda>i. i \<notin> L) [0..<m])) = k"
  using assms by (auto dest: in_set_takeD)

text \<open>The slow path: every row on its own, the union of the listed positions.\<close>

definition slow_path :: "('f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option)
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> (('q \<Rightarrow> 'f poly) \<times> nat set) option" where
  "slow_path rd xs k cols =
     (if \<forall>q. rd xs k (map (\<lambda>c. c q) cols) \<noteq> None
      then Some (\<lambda>q. fst (the (rd xs k (map (\<lambda>c. c q) cols))), \<Union>q. snd (the (rd xs k (map (\<lambda>c. c q) cols))))
      else None)"

text \<open>
  \<open>decode_columns(xs, k, targets, cols, context)\<close> (release.rs, lines 202-255) for the located
  set \<open>L\<close>. \<open>cols ! i\<close> is the column at the point \<open>xs ! i\<close>; the rows are the coordinates q.
\<close>

definition decode_columns :: "('f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option) \<Rightarrow> nat set
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> (('q \<Rightarrow> 'f poly) \<times> nat set) option" where
  "decode_columns rd L xs k cols =
     (if length xs < k \<or> cols = [] then None
      else let good = filter (\<lambda>i. i \<notin> L) [0..<length xs];
               I = interp_rows xs (take k good) cols
           in if k \<le> length good \<and> col_bad xs cols I \<subseteq> L \<and> 2 * card (col_bad xs cols I) + k \<le> length xs
              then Some (I, col_bad xs cols I)
              else slow_path rd xs k cols)"

context row_decoder_checked
begin

lemma slow_path_checked:
  assumes xs: "distinct xs" and lc: "length cols = length xs" and k: "0 < k"
    and res: "slow_path rd xs k cols = Some (P, bad)"
  shows "degree (P q) < k" and "bad \<subseteq> {..<length xs}"
    and "lerr xs (map (\<lambda>c. c q) cols) (P q) \<subseteq> bad"
    and "k + 2 * card (lerr xs (map (\<lambda>c. c q) cols) (P q)) \<le> length xs"
proof -
  let ?r = "\<lambda>q. rd xs k (map (\<lambda>c. c q) cols)"
  from res have all: "\<And>q. ?r q \<noteq> None" and P: "P = (\<lambda>q. fst (the (?r q)))" and bad: "bad = (\<Union>q. snd (the (?r q)))"
    by (auto simp add: slow_path_def split: if_split_asm)
  have each: "degree (fst (the (?r q))) < k \<and> snd (the (?r q)) \<subseteq> {..<length xs}
      \<and> k + 2 * card (snd (the (?r q))) \<le> length xs
      \<and> lerr xs (map (\<lambda>c. c q) cols) (fst (the (?r q))) \<subseteq> snd (the (?r q))" for q
  proof -
    obtain p b where pb: "?r q = Some (p, b)" using all[of q] by (cases "?r q") auto
    show ?thesis using rd_checked[OF pb xs _ k] lc by (simp add: pb)
  qed
  show "degree (P q) < k" using each[of q] by (simp add: P)
  show "bad \<subseteq> {..<length xs}" using each by (fastforce simp add: bad)
  show "lerr xs (map (\<lambda>c. c q) cols) (P q) \<subseteq> bad" using each[of q] by (auto simp add: P bad)
  have fb: "finite (snd (the (?r q)))" using each[of q] finite_subset[OF _ finite_lessThan] by blast
  have "card (lerr xs (map (\<lambda>c. c q) cols) (P q)) \<le> card (snd (the (?r q)))"
    by (rule card_mono[OF fb]) (use each[of q] in \<open>simp add: P\<close>)
  then show "k + 2 * card (lerr xs (map (\<lambda>c. c q) cols) (P q)) \<le> length xs" using each[of q] by linarith
qed

text \<open>What a result of \<open>decode_columns\<close> satisfies, whatever the located set: every row polynomial
  has degree below k and is inside the unique-decoding radius of its row, and every column
  outside \<open>bad\<close> lies on all of them.\<close>

lemma decode_columns_checked:
  assumes xs: "distinct xs" and lc: "length cols = length xs" and k: "0 < k"
    and res: "decode_columns rd L xs k cols = Some (P, bad)"
  shows "degree (P q) < k" and "bad \<subseteq> {..<length xs}"
    and "lerr xs (map (\<lambda>c. c q) cols) (P q) \<subseteq> bad"
    and "k + 2 * card (lerr xs (map (\<lambda>c. c q) cols) (P q)) \<le> length xs"
proof -
  let ?good = "filter (\<lambda>i. i \<notin> L) [0..<length xs]"
  let ?I = "interp_rows xs (take k ?good) cols"
  let ?fast = "k \<le> length ?good \<and> col_bad xs cols ?I \<subseteq> L \<and> 2 * card (col_bad xs cols ?I) + k \<le> length xs"
  have A: "degree (P q) < k \<and> bad \<subseteq> {..<length xs} \<and> lerr xs (map (\<lambda>c. c q) cols) (P q) \<subseteq> bad
      \<and> k + 2 * card (lerr xs (map (\<lambda>c. c q) cols) (P q)) \<le> length xs"
  proof (cases ?fast)
    case True
    then have r: "P = ?I" "bad = col_bad xs cols ?I"
      using res by (auto simp add: decode_columns_def Let_def split: if_split_asm)
    note tg = take_good[OF conjunct1[OF True]]
    have nz: "take k ?good \<noteq> []" using tg(3) k by auto
    have d: "degree (?I q) < k" using interp_rows(1)[OF xs tg(1) tg(2) nz, of cols q] tg(3) by simp
    have sub: "lerr xs (map (\<lambda>c. c q) cols) (?I q) \<subseteq> col_bad xs cols ?I" by (rule lerr_col_bad[OF lc])
    have "card (lerr xs (map (\<lambda>c. c q) cols) (?I q)) \<le> card (col_bad xs cols ?I)"
      by (rule card_mono[OF finite_col_bad sub])
    moreover have "col_bad xs cols ?I \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
    ultimately show ?thesis using True d sub unfolding r by auto
  next
    case False
    then have "slow_path rd xs k cols = Some (P, bad)"
      using res by (auto simp add: decode_columns_def Let_def split: if_split_asm)
    from slow_path_checked(1,3,4)[OF xs lc k this, of q] slow_path_checked(2)[OF xs lc k this] show ?thesis by simp
  qed
  show "degree (P q) < k" "bad \<subseteq> {..<length xs}" "lerr xs (map (\<lambda>c. c q) cols) (P q) \<subseteq> bad"
    "k + 2 * card (lerr xs (map (\<lambda>c. c q) cols) (P q)) \<le> length xs"
    using A by simp_all
qed

end

context row_decoder
begin

text \<open>With a correct row decoder the columns listed are exactly those that differ from the
  returned polynomials.\<close>

lemma decode_columns_exact:
  assumes xs: "distinct xs" and lc: "length cols = length xs" and k: "0 < k"
    and res: "decode_columns rd L xs k cols = Some (P, bad)"
  shows "bad = col_bad xs cols P"
proof -
  let ?good = "filter (\<lambda>i. i \<notin> L) [0..<length xs]"
  let ?I = "interp_rows xs (take k ?good) cols"
  let ?fast = "k \<le> length ?good \<and> col_bad xs cols ?I \<subseteq> L \<and> 2 * card (col_bad xs cols ?I) + k \<le> length xs"
  show ?thesis
  proof (cases ?fast)
    case True
    then show ?thesis using res by (auto simp add: decode_columns_def Let_def split: if_split_asm)
  next
    case False
    then have sp: "slow_path rd xs k cols = Some (P, bad)"
      using res by (auto simp add: decode_columns_def Let_def split: if_split_asm)
    let ?r = "\<lambda>q. rd xs k (map (\<lambda>c. c q) cols)"
    from sp have all: "\<And>q. ?r q \<noteq> None" and P: "P = (\<lambda>q. fst (the (?r q)))" and bad: "bad = (\<Union>q. snd (the (?r q)))"
      by (auto simp add: slow_path_def split: if_split_asm)
    have "snd (the (?r q)) = lerr xs (map (\<lambda>c. c q) cols) (P q)" for q
    proof -
      obtain p b where pb: "?r q = Some (p, b)" using all[of q] by (cases "?r q") auto
      have "lerr xs (map (\<lambda>c. c q) cols) p \<subseteq> b" using rd_checked[OF pb xs _ k] lc by simp
      moreover have "b \<subseteq> lerr xs (map (\<lambda>c. c q) cols) p" using rd_exact[OF pb xs _ k] lc by simp
      ultimately show ?thesis by (simp add: P pb)
    qed
    then have "bad = (\<Union>q. lerr xs (map (\<lambda>c. c q) cols) (P q))" by (simp add: bad)
    then show ?thesis by (simp add: Un_lerr_col_bad[OF lc])
  qed
qed

text \<open>If a family of polynomials of degree below k differs from at most \<open>(length xs - k) div 2\<close>
  columns, \<open>decode_columns\<close> returns it and lists exactly those columns, whatever the located
  set is.\<close>

lemma decode_columns_complete:
  assumes xs: "distinct xs" and lc: "length cols = length xs" and k: "0 < k"
    and T: "\<And>q. degree (T q) < k" and close: "k + 2 * card (col_bad xs cols T) \<le> length xs"
  shows "decode_columns rd L xs k cols = Some (T, col_bad xs cols T)"
proof -
  have tclose: "k + 2 * card (lerr xs (map (\<lambda>c. c q) cols) (T q)) \<le> length xs" for q
  proof -
    have "card (lerr xs (map (\<lambda>c. c q) cols) (T q)) \<le> card (col_bad xs cols T)"
      by (rule card_mono[OF finite_col_bad lerr_col_bad[OF lc]])
    then show ?thesis using close by linarith
  qed
  have "rd xs k (map (\<lambda>c. c q) cols) \<noteq> None" for q
    by (rule rd_complete[OF xs _ T tclose]) (simp add: lc)
  then obtain z where sp: "slow_path rd xs k cols = Some z" by (simp add: slow_path_def)
  have kl: "k \<le> length xs" using close by linarith
  have ne: "cols \<noteq> []" using lc kl k by auto
  have "decode_columns rd L xs k cols \<noteq> None" using sp kl ne by (auto simp add: decode_columns_def Let_def)
  then obtain P bad where res: "decode_columns rd L xs k cols = Some (P, bad)" by fastforce
  note ck = decode_columns_checked[OF xs lc k res]
  have "P q = T q" for q
    by (rule close_unique[OF xs _ ck(1) T ck(4) tclose]) (simp add: lc)
  then have PT: "P = T" by (simp add: fun_eq_iff)
  have "bad = col_bad xs cols P" by (rule decode_columns_exact[OF xs lc k res])
  then show ?thesis using res PT by simp
qed

end

section \<open>The release of an unpacked key\<close>

datatype release_error = Insufficient | InvalidShare | Duplicate | Uncorrectable | InvalidKey

text \<open>The loop over the votes (release.rs, lines 145-154): an index out of range, then a repeated
  index.\<close>

fun vote_check :: "nat \<Rightarrow> nat set \<Rightarrow> (nat \<times> 'a) list \<Rightarrow> release_error option" where
  "vote_check nv seen [] = None"
| "vote_check nv seen (v # vs) = (if nv \<le> fst v then Some InvalidShare
     else if fst v \<in> seen then Some Duplicate else vote_check nv (insert (fst v) seen) vs)"

lemma vote_check_None:
  "vote_check nv seen vs = None \<longleftrightarrow> distinct (map fst vs) \<and> (\<forall>v\<in>set vs. fst v < nv \<and> fst v \<notin> seen)"
  by (induction vs arbitrary: seen) (auto simp add: image_iff)

text \<open>
  \<open>Params::release_attributed\<close> for \<open>ell_s = 1\<close> (release.rs, lines 137-194). \<open>pts ! j\<close> is the
  point of validator j (the code's \<open>F(index + 1)\<close>). The whole vector (\<open>\<hat>s\<close>, r) is decoded as one
  vector at degree f, so \<open>k = f + 1\<close>. The result is the decoded vector (from which the code
  writes \<open>\<hat>s\<close> and \<open>z_from_shared r\<close> into the key), the validators whose votes disagree, and the
  number of agreeing votes.
\<close>

definition release_unpacked :: "('f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option) \<Rightarrow> nat set
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (('q \<Rightarrow> 'f) \<Rightarrow> bool) \<Rightarrow> (nat \<times> ('q \<Rightarrow> 'f)) list
    \<Rightarrow> release_error + ('q \<Rightarrow> 'f) \<times> nat set \<times> nat" where
  "release_unpacked rd L pts nv f kv votes =
    (if length votes < 2 * f + 1 then Inl Insufficient
     else case vote_check nv {} votes of Some e \<Rightarrow> Inl e
     | None \<Rightarrow>
       (case decode_columns rd L (map (\<lambda>v. pts ! fst v) votes) (Suc f) (map snd votes) of
          None \<Rightarrow> Inl Uncorrectable
        | Some (P, bad) \<Rightarrow>
            if \<not> kv (\<lambda>q. poly (P q) 0) then Inl InvalidKey
            else if length votes - card bad < 2 * f + 1 then Inl Uncorrectable
            else Inr (\<lambda>q. poly (P q) 0, (\<lambda>i. fst (votes ! i)) ` bad, length votes - card bad)))"

lemma release_unpacked_below_quorum:
  "length votes < 2 * f + 1 \<Longrightarrow> release_unpacked rd L pts nv f kv votes = Inl Insufficient"
  by (simp add: release_unpacked_def)

lemma release_unpacked_Inr:
  assumes rel: "release_unpacked rd L pts nv f kv votes = Inr (out, B, a)"
  obtains P bad where "2 * f + 1 \<le> length votes" "vote_check nv {} votes = None"
    "decode_columns rd L (map (\<lambda>v. pts ! fst v) votes) (Suc f) (map snd votes) = Some (P, bad)"
    "out = (\<lambda>q. poly (P q) 0)" "a = length votes - card bad" "2 * f + 1 \<le> a"
    "B = (\<lambda>i. fst (votes ! i)) ` bad" "kv out"
proof -
  from rel have lv: "2 * f + 1 \<le> length votes" and vc: "vote_check nv {} votes = None"
    by (auto simp add: release_unpacked_def split: if_split_asm option.split_asm)
  let ?dc = "decode_columns rd L (map (\<lambda>v. pts ! fst v) votes) (Suc f) (map snd votes)"
  have rel': "(case ?dc of None \<Rightarrow> Inl Uncorrectable
        | Some (P, bad) \<Rightarrow>
            if \<not> kv (\<lambda>q. poly (P q) 0) then Inl InvalidKey
            else if length votes - card bad < 2 * f + 1 then Inl Uncorrectable
            else Inr (\<lambda>q. poly (P q) 0, (\<lambda>i. fst (votes ! i)) ` bad, length votes - card bad)) = Inr (out, B, a)"
    using rel lv vc by (simp add: release_unpacked_def)
  then obtain P bad where dc: "?dc = Some (P, bad)" by (cases ?dc) auto
  from rel' have "out = (\<lambda>q. poly (P q) 0)" "a = length votes - card bad" "2 * f + 1 \<le> a"
    "B = (\<lambda>i. fst (votes ! i)) ` bad" "kv out"
    by (auto simp add: dc split: if_split_asm)
  with lv vc dc show thesis by (rule that)
qed

text \<open>The true shares: a Shamir sharing of degree f, one polynomial per coordinate.\<close>

lemma vote_points_distinct:
  assumes "distinct pts" "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < length pts"
  shows "distinct (map (\<lambda>v. pts ! fst v) votes)"
proof -
  have inj: "inj_on ((!) pts) (set (map fst votes))" by (rule inj_on_nth[OF assms(1)]) (use assms(3) in auto)
  have "distinct (map ((!) pts) (map fst votes))" by (subst distinct_map) (use assms(2) inj in simp)
  then show ?thesis by (simp add: o_def)
qed

lemma vote_setup:
  fixes pts :: "'f::{field,finite} list" and s :: "'q::finite \<Rightarrow> 'f"
  assumes pts: "distinct pts" "length pts = nv" and sh: "sh \<in> set_spmf (shamir_share pts f s)"
    and vc: "vote_check nv {} votes = None"
  obtains T where "\<And>q. degree (T q) < Suc f" "\<And>q. poly (T q) 0 = s q"
    "distinct (map (\<lambda>v. pts ! fst v) votes)"
    "col_bad (map (\<lambda>v. pts ! fst v) votes) (map snd votes) T = {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
proof -
  obtain cs where cs: "length cs = f" and shd: "sh = map (shamir_eval s cs) pts"
    using sh by (auto simp add: shamir_share_def dest: iid_length)
  define T where "T = (\<lambda>q. Poly (s q # map (\<lambda>c. c q) cs))"
  have vcn: "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < nv" using vc by (auto simp add: vote_check_None)
  have deg: "degree (T q) < Suc f" for q
    using degree_Poly_less[of "s q # map (\<lambda>c. c q) cs"] cs by (simp add: T_def)
  have val: "(sh ! j) q = poly (T q) (pts ! j)" if "j < nv" for j q
    using that pts(2) by (simp add: shd shamir_eval_def T_def)
  have z: "poly (T q) 0 = s q" for q by (simp add: T_def)
  have dx: "distinct (map (\<lambda>v. pts ! fst v) votes)"
    by (rule vote_points_distinct[OF pts(1) vcn(1)]) (use vcn(2) pts(2) in auto)
  have cb: "col_bad (map (\<lambda>v. pts ! fst v) votes) (map snd votes) T
      = {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
  proof -
    have k1: "snd (votes ! i) q = poly (T q) (pts ! fst (votes ! i))"
      if "i < length votes" "snd (votes ! i) = sh ! fst (votes ! i)" for i q
    proof -
      have "fst (votes ! i) < nv" using vcn(2)[of "votes ! i"] that(1) by simp
      then show ?thesis using val[of "fst (votes ! i)" q] that(2) by simp
    qed
    have k2: "\<exists>q. snd (votes ! i) q \<noteq> poly (T q) (pts ! fst (votes ! i))"
      if "i < length votes" "snd (votes ! i) \<noteq> sh ! fst (votes ! i)" for i
    proof -
      have l: "fst (votes ! i) < nv" using vcn(2)[of "votes ! i"] that(1) by simp
      from that(2) obtain q where "snd (votes ! i) q \<noteq> (sh ! fst (votes ! i)) q" by (auto simp add: fun_eq_iff)
      then show ?thesis using val[OF l, of q] by auto
    qed
    show ?thesis
    proof (intro equalityI subsetI)
      fix i assume "i \<in> col_bad (map (\<lambda>v. pts ! fst v) votes) (map snd votes) T"
      then obtain q where "i < length votes" "snd (votes ! i) q \<noteq> poly (T q) (pts ! fst (votes ! i))"
        by (auto simp add: col_bad_def)
      then show "i \<in> {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}" using k1[of i q] by auto
    next
      fix i assume "i \<in> {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
      then show "i \<in> col_bad (map (\<lambda>v. pts ! fst v) votes) (map snd votes) T" using k2[of i] by (auto simp add: col_bad_def)
    qed
  qed
  show thesis by (rule that[OF deg z dx cb])
qed

lemma idx_image:
  "(\<lambda>i. fst (votes ! i)) ` {i. i < length votes \<and> Q (votes ! i)} = fst ` {v \<in> set votes. Q v}"
  by (auto simp add: in_set_conv_nth image_iff) force

lemma card_idx_filter:
  assumes "distinct (map fst votes)"
  shows "card {i. i < length votes \<and> Q (votes ! i)} = card (fst ` {v \<in> set votes. Q v})"
proof -
  from assms have dv: "distinct votes" and inj: "inj_on fst (set votes)" by (simp_all add: distinct_map)
  have "inj_on (\<lambda>i. fst (votes ! i)) {i. i < length votes \<and> Q (votes ! i)}"
  proof (rule inj_onI)
    fix i j assume a: "i \<in> {i. i < length votes \<and> Q (votes ! i)}" "j \<in> {i. i < length votes \<and> Q (votes ! i)}"
      "fst (votes ! i) = fst (votes ! j)"
    then have "votes ! i = votes ! j" using inj by (auto simp add: inj_on_def)
    then show "i = j" using a dv by (simp add: nth_eq_iff_index_eq)
  qed
  then have "card ((\<lambda>i. fst (votes ! i)) ` {i. i < length votes \<and> Q (votes ! i)}) = card {i. i < length votes \<and> Q (votes ! i)}"
    by (rule card_image)
  then show ?thesis by (simp add: idx_image)
qed

context row_decoder_checked
begin

text \<open>
  Soundness of the release rule, for every located set and every row decoder whose results
  pass the code's own tests. Let the validators hold a sharing of degree f of the vector s, and
  let at most f of the votes present differ from the true shares. Then whatever the function
  releases is s; a release stands on at least 2f + 1 votes, all of which are true shares; so
  with fewer than 2f + 1 true shares among the votes nothing is released.
\<close>

lemma release_unpacked_core:
  fixes pts :: "'f list" and s :: "'q::finite \<Rightarrow> 'f"
  assumes pts: "distinct pts" "length pts = nv"
    and sh: "sh \<in> set_spmf (shamir_share pts f s)"
    and few: "card {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)} \<le> f"
    and rel: "release_unpacked rd L pts nv f kv votes = Inr (out, B, a)"
  obtains P bad where
    "decode_columns rd L (map (\<lambda>v. pts ! fst v) votes) (Suc f) (map snd votes) = Some (P, bad)"
    "vote_check nv {} votes = None"
    "col_bad (map (\<lambda>v. pts ! fst v) votes) (map snd votes) P = {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
    "out = s" "a = length votes - card bad" "2 * f + 1 \<le> a" "B = (\<lambda>i. fst (votes ! i)) ` bad"
    "bad \<subseteq> {..<length votes}" "{..<length votes} - bad \<subseteq> {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
proof -
  let ?xs = "map (\<lambda>v. pts ! fst v) votes" and ?cols = "map snd votes"
  let ?W = "{i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
  from rel obtain P bad where lv: "2 * f + 1 \<le> length votes" and vc: "vote_check nv {} votes = None"
    and dc: "decode_columns rd L ?xs (Suc f) ?cols = Some (P, bad)"
    and o: "out = (\<lambda>q. poly (P q) 0)" and a: "a = length votes - card bad" "2 * f + 1 \<le> a"
    and B: "B = (\<lambda>i. fst (votes ! i)) ` bad"
    by (rule release_unpacked_Inr)
  from vote_setup[OF pts sh vc] obtain T where T: "\<And>q. degree (T q) < Suc f" and z: "\<And>q. poly (T q) 0 = s q"
    and dx: "distinct ?xs" and cb: "col_bad ?xs ?cols T = ?W" by blast
  have lc: "length ?cols = length ?xs" by simp
  note ck = decode_columns_checked[OF dx lc _ dc, simplified]
  have bsub: "bad \<subseteq> {..<length votes}" using ck(2) by simp
  have fb: "finite bad" using bsub finite_subset[OF _ finite_lessThan] by blast
  define G where "G = {..<length votes} - bad"
  have cG: "card G = length votes - card bad" unfolding G_def using card_Diff_subset[OF fb bsub] by simp
  have fW: "finite ?W" by simp
  have "card G - card ?W \<le> card (G - ?W)" by (rule diff_card_le_card_Diff[OF fW])
  then have cA: "Suc f \<le> card (G - ?W)" using cG a few by linarith
  have onP: "snd (votes ! i) q = poly (P q) (?xs ! i)" if "i \<in> G" for i q
  proof -
    have i: "i < length votes" "i \<notin> bad" using that by (auto simp add: G_def)
    then have "i \<notin> lerr ?xs (map (\<lambda>c. c q) ?cols) (P q)" using ck(3)[of q] by auto
    then show ?thesis using i(1) by (simp add: lerr_def)
  qed
  have onT: "snd (votes ! i) q = poly (T q) (?xs ! i)" if "i < length votes" "i \<notin> ?W" for i q
  proof -
    have "i \<notin> col_bad ?xs ?cols T" using that cb by simp
    then show ?thesis using that(1) by (simp add: col_bad_def)
  qed
  have PT: "P q = T q" for q
  proof (rule agree_unique[OF dx _ cA ck(1) T])
    show "G - ?W \<subseteq> {..<length ?xs}" by (auto simp add: G_def)
    show "poly (P q) (?xs ! i) = poly (T q) (?xs ! i)" if "i \<in> G - ?W" for i
      using onP[of i q] onT[of i q] that by (auto simp add: G_def)
  qed
  then have PT': "P = T" by (simp add: fun_eq_iff)
  have os: "out = s" by (simp add: o PT' z fun_eq_iff)
  have GW: "G \<subseteq> {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
  proof
    fix i assume i: "i \<in> G"
    then have il: "i < length votes" by (simp add: G_def)
    have "i \<notin> col_bad ?xs ?cols T" using onP[OF i] il by (simp add: col_bad_def PT')
    then show "i \<in> {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}" using il cb by auto
  qed
  show thesis
    by (rule that[OF dc vc _ os a B bsub]) (use cb PT' GW in \<open>simp_all add: G_def\<close>)
qed

theorem release_unpacked_sound:
  fixes pts :: "'f list" and s :: "'q::finite \<Rightarrow> 'f"
  assumes pts: "distinct pts" "length pts = nv"
    and sh: "sh \<in> set_spmf (shamir_share pts f s)"
    and few: "card {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)} \<le> f"
    and rel: "release_unpacked rd L pts nv f kv votes = Inr (out, B, a)"
  shows "out = s" and "2 * f + 1 \<le> a"
    and "a \<le> card {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
proof -
  have "\<exists>bad. out = s \<and> a = length votes - card bad \<and> 2 * f + 1 \<le> a \<and> bad \<subseteq> {..<length votes}
      \<and> {..<length votes} - bad \<subseteq> {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
    by (rule release_unpacked_core[OF pts sh few rel]) blast
  then obtain bad where os: "out = s"
    and a: "a = length votes - card bad" "2 * f + 1 \<le> a" and bsub: "bad \<subseteq> {..<length votes}"
    and G: "{..<length votes} - bad \<subseteq> {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
    by blast
  show "out = s" "2 * f + 1 \<le> a" by (rule os, rule a(2))
  have fb: "finite bad" using bsub finite_subset[OF _ finite_lessThan] by blast
  have "card ({..<length votes} - bad) = length votes - card bad" using card_Diff_subset[OF fb bsub] by simp
  moreover have "card ({..<length votes} - bad) \<le> card {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
    by (rule card_mono[OF _ G]) simp
  ultimately show "a \<le> card {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}" using a(1) by simp
qed

corollary no_release_below_quorum:
  fixes pts :: "'f list" and s :: "'q::finite \<Rightarrow> 'f"
  assumes "distinct pts" "length pts = nv" "sh \<in> set_spmf (shamir_share pts f s)"
    and "card {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)} \<le> f"
    and "card {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)} < 2 * f + 1"
  shows "\<exists>e. release_unpacked rd L pts nv f kv votes = Inl e"
proof (cases "release_unpacked rd L pts nv f kv votes")
  case (Inr x)
  obtain out B a where x: "x = (out, B, a)" by (cases x) auto
  from release_unpacked_sound(2,3)[OF assms(1-4) Inr[unfolded x]] assms(5) show ?thesis by linarith
qed simp

text \<open>What the function releases is what the specified decoder of \<open>Availability\<close> returns on the
  board of the votes. (No hypothesis on the votes: this is about the two decoders.)\<close>

theorem release_unpacked_is_vec_decode:
  fixes pts :: "'f list"
  assumes pts: "distinct pts" "length pts = nv"
    and rel: "release_unpacked rd L pts nv f kv votes = Inr (out, B, a)"
  shows "out = vec_decode pts f (map_of votes)"
proof
  fix q
  let ?xs = "map (\<lambda>v. pts ! fst v) votes" and ?cols = "map snd votes"
  from rel obtain P bad where vc: "vote_check nv {} votes = None"
    and dc: "decode_columns rd L ?xs (Suc f) ?cols = Some (P, bad)" and o: "out = (\<lambda>q. poly (P q) 0)"
    by (rule release_unpacked_Inr)
  have vcn: "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < nv" using vc by (auto simp add: vote_check_None)
  have dx: "distinct ?xs" by (rule vote_points_distinct[OF pts(1) vcn(1)]) (use vcn(2) pts(2) in auto)
  note ck = decode_columns_checked[OF dx _ _ dc, simplified]
  define Rq where "Rq = (\<lambda>j. map_option (\<lambda>v. v q) (map_of votes j))"
  have dR: "dom Rq = fst ` set votes" by (auto simp add: Rq_def dom_def map_of_eq_None_iff image_iff)
  have cdR: "card (dom Rq) = length votes" using distinct_card[OF vcn(1)] by (simp add: dR)
  have sub: "rs_err pts Rq (P q) \<subseteq> (\<lambda>i. fst (votes ! i)) ` lerr ?xs (map (\<lambda>c. c q) ?cols) (P q)"
  proof
    fix j assume j: "j \<in> rs_err pts Rq (P q)"
    then obtain v where v: "map_of votes j = Some v" and ne: "v q \<noteq> poly (P q) (pts ! j)"
      by (auto simp add: rs_err_def Rq_def)
    from v have "(j, v) \<in> set votes" by (rule map_of_SomeD)
    then obtain i where i: "i < length votes" "votes ! i = (j, v)" by (auto simp add: in_set_conv_nth)
    then have "i \<in> lerr ?xs (map (\<lambda>c. c q) ?cols) (P q)" using ne by (simp add: lerr_def)
    then show "j \<in> (\<lambda>i. fst (votes ! i)) ` lerr ?xs (map (\<lambda>c. c q) ?cols) (P q)" using i(2) by force
  qed
  have "card (rs_err pts Rq (P q)) \<le> card ((\<lambda>i. fst (votes ! i)) ` lerr ?xs (map (\<lambda>c. c q) ?cols) (P q))"
    by (rule card_mono[OF _ sub]) simp
  also have "\<dots> \<le> card (lerr ?xs (map (\<lambda>c. c q) ?cols) (P q))" by (rule card_image_le) simp
  finally have "rs_ok pts f Rq (P q)" using ck(1)[of q] ck(4)[of q] by (simp add: rs_ok_def cdR)
  moreover have "dom Rq \<subseteq> {..<length pts}" using vcn(2) pts(2) by (auto simp add: dR)
  ultimately have "rs_decode pts f Rq = P q" by (intro rs_decode_eq[OF pts(1)])
  then show "out q = vec_decode pts f (map_of votes) q" by (simp add: vec_decode_def Rq_def o)
qed

end

context row_decoder
begin

text \<open>
  Availability, for every located set, with a correct row decoder. If at least 2f + 1 of the
  votes present are true shares and at most 3f + 1 votes are present, the function releases s,
  lists exactly the validators whose votes are not their true shares, and counts the others.
\<close>

theorem release_unpacked_available:
  fixes s :: "'q::finite \<Rightarrow> _"
  assumes pts: "distinct pts" "length pts = nv"
    and sh: "sh \<in> set_spmf (shamir_share pts f s)"
    and votes: "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < nv"
    and m: "length votes \<le> 3 * f + 1"
    and kv: "kv s"
    and q: "2 * f + 1 \<le> card {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
  shows "release_unpacked rd L pts nv f kv votes
       = Inr (s, fst ` {v \<in> set votes. snd v \<noteq> sh ! fst v},
              card {i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)})"
proof -
  let ?xs = "map (\<lambda>v. pts ! fst v) votes" and ?cols = "map snd votes"
  let ?W = "{i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
  let ?Tr = "{i. i < length votes \<and> snd (votes ! i) = sh ! fst (votes ! i)}"
  have vc: "vote_check nv {} votes = None" using votes by (simp add: vote_check_None)
  from vote_setup[OF pts sh vc] obtain T where T: "\<And>q. degree (T q) < Suc f" and z: "\<And>q. poly (T q) 0 = s q"
    and dx: "distinct ?xs" and cb: "col_bad ?xs ?cols T = ?W" by blast
  have un: "?Tr \<union> ?W = {..<length votes}" "?Tr \<inter> ?W = {}" by auto
  have "card (?Tr \<union> ?W) = card ?Tr + card ?W" by (rule card_Un_disjoint) (use un(2) in simp_all)
  then have cs: "card ?Tr + card ?W = length votes" by (simp add: un(1))
  have close: "Suc f + 2 * card (col_bad ?xs ?cols T) \<le> length ?xs" using cs q m by (simp add: cb)
  have dc: "decode_columns rd L ?xs (Suc f) ?cols = Some (T, ?W)"
    using decode_columns_complete[OF dx _ _ T close, of L] by (simp add: cb)
  have o: "(\<lambda>q. poly (T q) 0) = s" by (simp add: z fun_eq_iff)
  have lv: "\<not> length votes < 2 * f + 1" using cs q by linarith
  have ag: "length votes - card ?W = card ?Tr" using cs by linarith
  have im: "(\<lambda>i. fst (votes ! i)) ` ?W = fst ` {v \<in> set votes. snd v \<noteq> sh ! fst v}"
    using idx_image[of votes "\<lambda>v. snd v \<noteq> sh ! fst v"] by simp
  show ?thesis unfolding release_unpacked_def vc dc using lv q kv by (simp add: o ag im)
qed

text \<open>With a correct row decoder a release lists exactly the validators whose votes are not
  their true shares (under the hypotheses of soundness).\<close>

theorem release_unpacked_names_the_wrong:
  fixes s :: "'q::finite \<Rightarrow> _"
  assumes pts: "distinct pts" "length pts = nv"
    and sh: "sh \<in> set_spmf (shamir_share pts f s)"
    and few: "card {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)} \<le> f"
    and rel: "release_unpacked rd L pts nv f kv votes = Inr (out, B, a)"
  shows "B = fst ` {v \<in> set votes. snd v \<noteq> sh ! fst v}"
proof -
  let ?xs = "map (\<lambda>v. pts ! fst v) votes" and ?cols = "map snd votes"
  have "\<exists>P bad. decode_columns rd L ?xs (Suc f) ?cols = Some (P, bad) \<and> vote_check nv {} votes = None
      \<and> col_bad ?xs ?cols P = {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}
      \<and> B = (\<lambda>i. fst (votes ! i)) ` bad"
    by (rule release_unpacked_core[OF pts sh few rel]) blast
  then obtain P bad where
    dc: "decode_columns rd L ?xs (Suc f) ?cols = Some (P, bad)" and vc: "vote_check nv {} votes = None"
    and cb: "col_bad ?xs ?cols P = {i. i < length votes \<and> snd (votes ! i) \<noteq> sh ! fst (votes ! i)}"
    and B: "B = (\<lambda>i. fst (votes ! i)) ` bad"
    by blast
  have vcn: "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < nv" using vc by (auto simp add: vote_check_None)
  have dx: "distinct ?xs" by (rule vote_points_distinct[OF pts(1) vcn(1)]) (use vcn(2) pts(2) in auto)
  have "bad = col_bad ?xs ?cols P" by (rule decode_columns_exact[OF dx _ _ dc]) simp_all
  then show ?thesis using idx_image[of votes "\<lambda>v. snd v \<noteq> sh ! fst v"] by (simp add: B cb)
qed

end

section \<open>The release function in the consensus model\<close>

context release_after_decision_mlkem
begin

text \<open>
  The statements of \<open>Availability\<close> for the code's function. The votes are a list with one entry
  per validator that shows a value on the board R. If at least 2f + 1 parties that are honest in
  a reachable state have sent their true shares, the function releases the slot's vector on
  every consistent board, lists the validators that show a value other than their share, and
  counts those that show their share.
\<close>

theorem released_key_by_release:
  assumes rd: "row_decoder rd"
    and r: "reach st" and K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and df: "d = f" and q: "2 * f + 1 \<le> card (honest_shares st s)"
    and vs: "distinct (map fst votes)" "map_of votes = R"
    and kv: "kv (dk_of K s)"
  shows "release_unpacked rd L (gf_points (3 * f + 1)) (3 * f + 1) f kv votes
       = Inr (dk_of K s, {j \<in> dom R. R j \<noteq> Some (sh_of K s ! j)}, card {j \<in> dom R. R j = Some (sh_of K s ! j)})"
proof -
  let ?n = "3 * f + 1"
  let ?sh = "sh_of K s"
  interpret row_decoder rd by (rule rd)
  have nle: "?n \<le> 3328" by (rule n_le)
  have p1: "distinct (gf_points ?n)" "length (gf_points ?n) = ?n" using gf_points(1,3)[OF nle] by simp_all
  have shs: "?sh \<in> set_spmf (shamir_share (gf_points ?n) f (dk_of K s))"
    using f_keygen_sharing[OF K s] unfolding df .
  have dom: "dom R \<subseteq> {..<?n}" using b by (simp add: board_ok_def)
  have mem: "(j, v) \<in> set votes \<longleftrightarrow> R j = Some v" for j v
    using vs(1) by (simp add: vs(2)[symmetric])
  have dR: "dom R = fst ` set votes" by (auto simp add: vs(2)[symmetric] dom_def map_of_eq_None_iff image_iff)
  have v1: "fst v < ?n" if "v \<in> set votes" for v using that dom dR by auto
  have "length votes = card (dom R)" using distinct_card[OF vs(1)] by (simp add: dR)
  also have "\<dots> \<le> card {..<?n}" by (rule card_mono[OF _ dom]) simp
  finally have lm: "length votes \<le> ?n" by simp
  have e1: "fst ` {v \<in> set votes. snd v = ?sh ! fst v} = {j \<in> dom R. R j = Some (?sh ! j)}"
    using mem by (auto simp add: image_iff)
  have e2: "fst ` {v \<in> set votes. snd v \<noteq> ?sh ! fst v} = {j \<in> dom R. R j \<noteq> Some (?sh ! j)}"
    using mem by (auto simp add: image_iff)
  have ct: "card {i. i < length votes \<and> snd (votes ! i) = ?sh ! fst (votes ! i)} = card {j \<in> dom R. R j = Some (?sh ! j)}"
    using card_idx_filter[OF vs(1), of "\<lambda>v. snd v = ?sh ! fst v"] by (simp add: e1)
  have hs: "honest_shares st s \<subseteq> {j \<in> dom R. R j = Some (?sh ! j)}"
    using b by (auto simp add: honest_shares_def board_ok_def)
  have fd: "finite (dom R)" using dom by (rule finite_subset) simp
  have fin: "finite {j \<in> dom R. R j = Some (?sh ! j)}" using fd by simp
  have q': "2 * f + 1 \<le> card {i. i < length votes \<and> snd (votes ! i) = ?sh ! fst (votes ! i)}"
    using q card_mono[OF fin hs] by (simp add: ct)
  show ?thesis
    using release_unpacked_available[where kv=kv and s="dk_of K s" and sh="sh_of K s" and votes=votes and L=L,
        OF p1 shs vs(1) v1 lm kv q']
    by (simp add: e2 ct)
qed

corollary released_key_by_release_all_honest:
  assumes rd: "row_decoder rd"
    and r: "reach st" and K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and df: "d = f" and all: "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corrupted st \<Longrightarrow> (j, s) \<in> shared st"
    and vs: "distinct (map fst votes)" "map_of votes = R"
    and kv: "kv (dk_of K s)"
  shows "release_unpacked rd L (gf_points (3 * f + 1)) (3 * f + 1) f kv votes
       = Inr (dk_of K s, {j \<in> dom R. R j \<noteq> Some (sh_of K s ! j)}, card {j \<in> dom R. R j = Some (sh_of K s ! j)})"
proof -
  have H: "honest_shares st s = {..<3 * f + 1} - corrupted st" using all by (auto simp add: honest_shares_def)
  have fc: "finite (corrupted st)" by (rule finite_corrupted[OF r])
  have "3 * f + 1 - card (corrupted st) \<le> card ({..<3 * f + 1} - corrupted st)"
    using diff_card_le_card_Diff[OF fc, of "{..<3 * f + 1}"] by simp
  then have "2 * f + 1 \<le> card ({..<3 * f + 1} - corrupted st)" using corrupted_bound[OF r] by linarith
  then have "2 * f + 1 \<le> card (honest_shares st s)" unfolding H .
  from released_key_by_release[where kv=kv and K=K and s=s and st=st and R=R and votes=votes and rd=rd,
      OF rd r K s b df this vs kv]
  show ?thesis .
qed

text \<open>
  Where the code's rule and the specified decoder differ. On a board with more honest shares
  than d plus the corrupted values shown, the specified decoder returns the key
  (\<open>released_key_available\<close>). The code releases nothing while fewer than 2f + 1 votes are
  present, and by \<open>no_release_below_quorum\<close> nothing while fewer than 2f + 1 of the votes are
  true shares. The reason is in the code: nothing public binds r, so with f honest votes shown
  the f corrupted validators can put their votes on a polynomial through them with an r of
  their choice, and a decoder cannot tell that board from an honest one.
\<close>

theorem below_quorum_the_decoders_differ:
  assumes K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and enough: "d + card (dom R \<inter> corrupted st) < card (honest_shares st s)"
    and vs: "distinct (map fst votes)" "map_of votes = R"
    and few: "card (dom R) < 2 * f + 1"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
    and "release_unpacked rd L (gf_points (3 * f + 1)) (3 * f + 1) f kv votes = Inl Insufficient"
proof -
  show "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s" by (rule released_key_available[OF K s b enough])
  have dR: "dom R = fst ` set votes" by (auto simp add: vs(2)[symmetric] dom_def map_of_eq_None_iff image_iff)
  have "length votes = card (dom R)" using distinct_card[OF vs(1)] by (simp add: dR)
  then show "release_unpacked rd L (gf_points (3 * f + 1)) (3 * f + 1) f kv votes = Inl Insufficient"
    using few by (intro release_unpacked_below_quorum) simp
qed

end

context tendermint_shared_z
begin

text \<open>In the Tendermint model: if every party that is honest in a reachable state has decided v
  and the degree is f, the code's release function returns the vector (\<open>\<hat>s\<close>, r) of v on the votes
  of every consistent board.\<close>

theorem tendermint_key_released:
  assumes "row_decoder rd" "tm.reach st" "K \<in> set_spmf f_keygen" "v \<in> set slot_list" "tm.ram.board_ok st K v R" "d = f"
    and "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corr st \<Longrightarrow> \<exists>r. dec (ps st j) = Some (r, v)"
    and "distinct (map fst votes)" "map_of votes = R" "kv (dk_of K v)"
  shows "release_unpacked rd L (gf_points (3 * f + 1)) (3 * f + 1) f kv votes
       = Inr (dk_of K v, {j \<in> dom R. R j \<noteq> Some (sh_of K v ! j)}, card {j \<in> dom R. R j = Some (sh_of K v ! j)})"
  using assms by (intro tm.ram.released_key_by_release_all_honest) auto

end

section \<open>Packed shares: the rule by which the list decoder goes through the multiplicities\<close>

text \<open>
  \<open>gs::gs_params(n, d, min_agree, cap)\<close> (gs.rs, lines 16-29): the smallest multiplicity s up to
  \<open>cap\<close> at which the number of monomials of (1, d)-weighted degree at most
  \<open>min_agree * s - 1\<close> exceeds \<open>n * s * (s + 1) / 2\<close>. The code counts the monomials by the sum
  below; \<open>gs_params\<close> here returns the multiplicity (the code's other two results are
  \<open>min_agree * s - 1\<close> and its quotient by d).
\<close>

definition gs_monomials :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gs_monomials c d = (\<Sum>j\<le>c div d. c - j * d + 1)"

definition gs_fits :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "gs_fits m d a s \<longleftrightarrow> m * s * (s + 1) div 2 < gs_monomials (a * s - 1) d"

definition gs_params :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "gs_params m d a cap = (if d = 0 then None else find (gs_fits m d a) [1..<Suc cap])"

lemma gs_sum:
  fixes l d c :: nat
  shows "l * d \<le> c \<Longrightarrow> 2 * (\<Sum>j\<le>l. c - j * d + 1) + d * l * (l + 1) = 2 * (l + 1) * (c + 1)"
proof (induction l)
  case 0
  show ?case by simp
next
  case (Suc l)
  from Suc.prems obtain e where e: "c = Suc l * d + e" by (metis le_Suc_ex)
  have le: "l * d \<le> c" by (simp add: e)
  define S where "S = (\<Sum>j\<le>l. c - j * d + 1)"
  have step: "(\<Sum>j\<le>Suc l. c - j * d + 1) = S + (e + 1)" by (simp add: S_def e)
  have ih: "2 * S + d * l * (l + 1) = 2 * (l + 1) * (c + 1)" unfolding S_def by (rule Suc.IH[OF le])
  show ?case unfolding step using ih by (simp add: e algebra_simps)
qed

lemma gs_monomials_closed:
  "gs_monomials c d = (2 * (c div d + 1) * (c + 1) - d * (c div d) * (c div d + 1)) div 2"
proof -
  have le: "c div d * d \<le> c" by simp
  have e: "2 * gs_monomials c d + d * (c div d) * (c div d + 1) = 2 * (c div d + 1) * (c + 1)"
    unfolding gs_monomials_def by (rule gs_sum[OF le])
  show ?thesis unfolding e[symmetric] by simp
qed

lemma gs_monomials_mono:
  assumes le: "c \<le> c'"
  shows "gs_monomials c d \<le> gs_monomials c' d"
proof -
  have "(\<Sum>j\<le>c div d. c - j * d + 1) \<le> (\<Sum>j\<le>c div d. c' - j * d + 1)"
    by (rule sum_mono) (use le in simp)
  also have "\<dots> \<le> (\<Sum>j\<le>c' div d. c' - j * d + 1)"
    by (rule sum_mono2) (use div_le_mono[OF le, of d] in auto)
  finally show ?thesis by (simp add: gs_monomials_def)
qed

text \<open>What a multiplicity decodes grows with the agreement (the remark before
  \<open>smallest_agreement\<close> in gs.rs, which its binary search relies on).\<close>

lemma gs_fits_mono:
  assumes "gs_fits m d a s" "a \<le> a'"
  shows "gs_fits m d a' s"
proof -
  have "a * s - 1 \<le> a' * s - 1" using assms(2) by (simp add: diff_le_mono mult_le_mono1)
  from gs_monomials_mono[OF this, of d] assms(1) show ?thesis unfolding gs_fits_def by linarith
qed

lemma gs_params_None: "gs_params m d a cap = None \<longleftrightarrow> d = 0 \<or> (\<forall>s. 1 \<le> s \<and> s \<le> cap \<longrightarrow> \<not> gs_fits m d a s)"
  by (auto simp add: gs_params_def find_None_iff)

lemma gs_params_mono: "gs_params m d a cap \<noteq> None \<Longrightarrow> a \<le> a' \<Longrightarrow> gs_params m d a' cap \<noteq> None"
  unfolding gs_params_None using gs_fits_mono by blast

lemma gs_params_cap: "gs_params m d a cap \<noteq> None \<Longrightarrow> cap \<le> cap' \<Longrightarrow> gs_params m d a cap' \<noteq> None"
  unfolding gs_params_None by (meson order_trans)

text \<open>The binary search of \<open>gs::smallest_agreement\<close> (gs.rs, lines 34-45), as coded.\<close>

function bsearch :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "bsearch ok lo hi = (if lo < hi
     then (if ok ((lo + hi) div 2) then bsearch ok lo ((lo + hi) div 2) else bsearch ok ((lo + hi) div 2 + 1) hi)
     else lo)"
  by pat_completeness auto
termination by (relation "Wellfounded.measure (\<lambda>(ok, lo, hi). hi - lo)") auto

declare bsearch.simps [simp del]

lemma bsearch_least:
  "(\<forall>x y. ok x \<longrightarrow> x \<le> y \<longrightarrow> ok y) \<Longrightarrow> lo \<le> hi \<Longrightarrow> ok hi
   \<Longrightarrow> ok (bsearch ok lo hi) \<and> lo \<le> bsearch ok lo hi \<and> bsearch ok lo hi \<le> hi
       \<and> (\<forall>b. lo \<le> b \<and> ok b \<longrightarrow> bsearch ok lo hi \<le> b)"
proof (induction ok lo hi rule: bsearch.induct)
  case (1 ok lo hi)
  let ?mid = "(lo + hi) div 2"
  show ?case
  proof (cases "lo < hi")
    case False
    then have "bsearch ok lo hi = lo" by (subst bsearch.simps) simp
    then show ?thesis using False "1.prems" by auto
  next
    case lt: True
    show ?thesis
    proof (cases "ok ?mid")
      case True
      have e: "bsearch ok lo hi = bsearch ok lo ?mid" using lt True by (subst bsearch.simps) simp
      have "lo \<le> ?mid" using lt by linarith
      from "1.IH"(1)[OF lt True "1.prems"(1) this True] show ?thesis using lt unfolding e by auto
    next
      case False
      have e: "bsearch ok lo hi = bsearch ok (?mid + 1) hi" using lt False by (subst bsearch.simps) simp
      have "?mid + 1 \<le> hi" using lt by linarith
      from "1.IH"(2)[OF lt False "1.prems"(1) this "1.prems"(3)]
      have r: "ok (bsearch ok (?mid + 1) hi)" "?mid + 1 \<le> bsearch ok (?mid + 1) hi" "bsearch ok (?mid + 1) hi \<le> hi"
        "\<And>b. ?mid + 1 \<le> b \<Longrightarrow> ok b \<Longrightarrow> bsearch ok (?mid + 1) hi \<le> b" by auto
      have "bsearch ok (?mid + 1) hi \<le> b" if "lo \<le> b" "ok b" for b
      proof (rule r(4)[OF _ that(2)])
        show "?mid + 1 \<le> b"
        proof (rule ccontr)
          assume "\<not> ?mid + 1 \<le> b"
          then have "b \<le> ?mid" by simp
          then have "ok ?mid" using "1.prems"(1) that(2) by blast
          then show False using False by simp
        qed
      qed
      then show ?thesis using r(1,2,3) lt unfolding e by auto
    qed
  qed
qed

definition smallest_agreement :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "smallest_agreement m d fl s = (if m < fl \<or> gs_params m d m s = None then None
     else Some (bsearch (\<lambda>a. gs_params m d a s \<noteq> None) fl m))"

text \<open>The binary search returns the least agreement from the floor on that the multiplicities up
  to s decode.\<close>

lemma smallest_agreement_Some:
  assumes "smallest_agreement m d fl s = Some a"
  shows "fl \<le> a" "a \<le> m" "gs_params m d a s \<noteq> None"
    and "\<And>b. fl \<le> b \<Longrightarrow> gs_params m d b s \<noteq> None \<Longrightarrow> a \<le> b"
proof -
  from assms have pre: "fl \<le> m" "gs_params m d m s \<noteq> None" and a: "a = bsearch (\<lambda>a. gs_params m d a s \<noteq> None) fl m"
    by (auto simp add: smallest_agreement_def split: if_split_asm)
  have mono: "\<forall>x y. gs_params m d x s \<noteq> None \<longrightarrow> x \<le> y \<longrightarrow> gs_params m d y s \<noteq> None"
    using gs_params_mono by blast
  from bsearch_least[of "\<lambda>a. gs_params m d a s \<noteq> None" fl m, OF mono pre]
  show "fl \<le> a" "a \<le> m" "gs_params m d a s \<noteq> None" "\<And>b. fl \<le> b \<Longrightarrow> gs_params m d b s \<noteq> None \<Longrightarrow> a \<le> b"
    unfolding a by auto
qed

lemma smallest_agreement_floor:
  assumes "fl \<le> m" "gs_params m d fl s \<noteq> None"
  shows "smallest_agreement m d fl s = Some fl"
proof -
  have "gs_params m d m s \<noteq> None" by (rule gs_params_mono[OF assms(2,1)])
  then obtain a where a: "smallest_agreement m d fl s = Some a" using assms(1) by (simp add: smallest_agreement_def)
  from smallest_agreement_Some(1)[OF a] smallest_agreement_Some(4)[OF a order_refl assms(2)] have "a = fl" by simp
  then show ?thesis using a by simp
qed

text \<open>
  The loop of \<open>list_decode_columns\<close> over the multiplicities (release.rs, lines 283-286): at
  multiplicity s it asks for \<open>smallest_agreement(m, d, max floor (d + 1), s)\<close>, and only if that
  is below what an earlier multiplicity asked for. \<open>stages\<close> lists the multiplicities at which
  the decoder is run, each with its agreement.
\<close>

fun stages :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list" where
  "stages m d fl reached [] = []"
| "stages m d fl reached (s # ss) = (case smallest_agreement m d (max fl (d + 1)) s of
       Some a \<Rightarrow> if a < reached then (s, a) # stages m d fl a ss else stages m d fl reached ss
     | None \<Rightarrow> stages m d fl reached ss)"

definition release_stages :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "release_stages m d fl = stages m d fl (m + 1) [1..<25]"

lemma stages_sound:
  "(s, a) \<in> set (stages m d fl reached ss) \<Longrightarrow> s \<in> set ss \<and> smallest_agreement m d (max fl (d + 1)) s = Some a"
proof (induction ss arbitrary: reached)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases "smallest_agreement m d (max fl (d + 1)) t")
    case None
    then show ?thesis using Cons.prems Cons.IH[of reached] by simp
  next
    case (Some a0)
    show ?thesis
    proof (cases "a0 < reached")
      case True
      then have "(s, a) = (t, a0) \<or> (s, a) \<in> set (stages m d fl a0 ts)" using Cons.prems Some by simp
      then show ?thesis using Some Cons.IH[of a0] by auto
    next
      case False
      then show ?thesis using Cons.prems Some Cons.IH[of reached] by simp
    qed
  qed
qed

text \<open>If some multiplicity of the list asks for an agreement that the right votes have, the loop
  runs the decoder at an agreement that the right votes have.\<close>

lemma stages_reach:
  "s \<in> set ss \<Longrightarrow> smallest_agreement m d (max fl (d + 1)) s = Some a \<Longrightarrow> a \<le> A \<Longrightarrow> A < reached
   \<Longrightarrow> \<exists>(s', a') \<in> set (stages m d fl reached ss). a' \<le> A"
proof (induction ss arbitrary: reached)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases "smallest_agreement m d (max fl (d + 1)) t")
    case None
    then have "s \<in> set ts" using Cons.prems by auto
    from Cons.IH[OF this Cons.prems(2,3,4)] show ?thesis using None by simp
  next
    case (Some a0)
    show ?thesis
    proof (cases "a0 \<le> A")
      case True
      then show ?thesis using Some Cons.prems(4) by simp
    next
      case False
      then have "s \<noteq> t" using Some Cons.prems(2,3) by auto
      then have st: "s \<in> set ts" using Cons.prems(1) by simp
      show ?thesis
      proof (cases "a0 < reached")
        case True
        have "A < a0" using False by simp
        from Cons.IH[OF st Cons.prems(2,3) this] show ?thesis using Some True by simp
      next
        case nr: False
        from Cons.IH[OF st Cons.prems(2,3,4)] show ?thesis using Some nr by simp
      qed
    qed
  qed
qed

lemma stages_floor: "(s, a) \<in> set (release_stages m d fl) \<Longrightarrow> fl \<le> a"
proof -
  assume "(s, a) \<in> set (release_stages m d fl)"
  note ss = stages_sound[OF this[unfolded release_stages_def]]
  from smallest_agreement_Some(1)[OF ss[THEN conjunct2]] show ?thesis by simp
qed

text \<open>Fewer votes present never make an agreement harder to decode.\<close>

lemma gs_fits_fewer:
  assumes "gs_fits m' d a s" "m \<le> m'"
  shows "gs_fits m d a s"
proof -
  have "m * (s * (s + 1)) \<le> m' * (s * (s + 1))" using assms(2) by (rule mult_le_mono1)
  then have "m * s * (s + 1) \<le> m' * s * (s + 1)" by (simp only: mult.assoc)
  then have "m * s * (s + 1) div 2 \<le> m' * s * (s + 1) div 2" by (rule div_le_mono)
  then show ?thesis using assms(1) unfolding gs_fits_def by linarith
qed

lemma gs_params_fewer: "gs_params m' d a cap \<noteq> None \<Longrightarrow> m \<le> m' \<Longrightarrow> gs_params m d a cap \<noteq> None"
  unfolding gs_params_None using gs_fits_fewer by blast

text \<open>
  Let a of the m votes present be right, with a at or above the floor of the loop. The loop runs
  the decoder at an agreement that the right votes have exactly if \<open>gs_params m d a 24\<close> exists.
\<close>

theorem right_votes_reached:
  assumes "max fl (d + 1) \<le> a" "a \<le> m"
  shows "(\<exists>(s, a') \<in> set (release_stages m d fl). a' \<le> a) \<longleftrightarrow> gs_params m d a 24 \<noteq> None"
proof
  assume "\<exists>(s, a') \<in> set (release_stages m d fl). a' \<le> a"
  then obtain s a' where sa: "(s, a') \<in> set (release_stages m d fl)" and le: "a' \<le> a" by auto
  note ss = stages_sound[OF sa[unfolded release_stages_def]]
  have s: "s \<in> set [1..<25]" by (rule ss[THEN conjunct1])
  have e: "smallest_agreement m d (max fl (d + 1)) s = Some a'" by (rule ss[THEN conjunct2])
  have "gs_params m d a' s \<noteq> None" by (rule smallest_agreement_Some(3)[OF e])
  then have "gs_params m d a s \<noteq> None" using le by (rule gs_params_mono)
  moreover have "s \<le> 24" using s by simp
  ultimately show "gs_params m d a 24 \<noteq> None" by (rule gs_params_cap)
next
  assume "gs_params m d a 24 \<noteq> None"
  then obtain s where s: "1 \<le> s" "s \<le> 24" "gs_fits m d a s" and d: "d \<noteq> 0" by (auto simp add: gs_params_None)
  then have ga: "gs_params m d a s \<noteq> None" unfolding gs_params_None by blast
  have gm: "gs_params m d m s \<noteq> None" by (rule gs_params_mono[OF ga assms(2)])
  have "max fl (d + 1) \<le> m" by (rule order_trans[OF assms(1) assms(2)])
  then have fm: "\<not> m < max fl (d + 1)" by (rule leD)
  have "smallest_agreement m d (max fl (d + 1)) s \<noteq> None" unfolding smallest_agreement_def using fm gm by simp
  then obtain a' where e: "smallest_agreement m d (max fl (d + 1)) s = Some a'" by blast
  have le: "a' \<le> a" by (rule smallest_agreement_Some(4)[OF e assms(1) ga])
  have sin: "s \<in> set [1..<25]" using s by simp
  have lt: "a < m + 1" using assms(2) by simp
  show "\<exists>(s, a') \<in> set (release_stages m d fl). a' \<le> a"
    unfolding release_stages_def by (rule stages_reach[OF sin e le lt])
qed

text \<open>
  The floor that \<open>release_attributed\<close> passes at 2c69eea (release.rs, line 199 there):
  \<open>votes.len().saturating_sub(f).max(k).max(release_quorum())\<close>, with k = d + 1.
\<close>

definition release_floor :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "release_floor m f d = max (max (m - f) (d + 1)) (2 * f + 1)"

text \<open>Fewer than 2f + 1 right votes are never reached: no candidate on fewer is looked for.\<close>

theorem below_quorum_not_reached:
  assumes "a < 2 * f + 1"
  shows "\<not> (\<exists>(s, a') \<in> set (release_stages m d (release_floor m f d)). a' \<le> a)"
proof
  assume "\<exists>(s, a') \<in> set (release_stages m d (release_floor m f d)). a' \<le> a"
  then obtain s a' where sa: "(s, a') \<in> set (release_stages m d (release_floor m f d))" and le: "a' \<le> a" by auto
  from stages_floor[OF sa] have "2 * f + 1 \<le> a'" by (simp add: release_floor_def)
  then show False using le assms by simp
qed

text \<open>
  The condition of the module documentation ("the list decoder reaches the right votes whenever
  every honest validator has voted"), from the parameter rule. If agreement q is decodable among
  nn votes at a multiplicity up to 24 (for q = nn - f this is the test by which
  \<open>Params::with_widths\<close> admits a stored width), then among any m of the nn votes with at most f
  wrong, at least q right and at least 2f + 1 right, the loop runs the decoder at an agreement
  that the right votes have.
\<close>

theorem admitted_width_is_reached:
  assumes adm: "gs_params nn d q 24 \<noteq> None"
    and a: "q \<le> a" "2 * f + 1 \<le> a" "d + 1 \<le> a" "a \<le> m" and m: "m \<le> nn" "m - a \<le> f"
  shows "\<exists>(s, a') \<in> set (release_stages m d (release_floor m f d)). a' \<le> a"
proof -
  have "gs_params nn d a 24 \<noteq> None" by (rule gs_params_mono[OF adm a(1)])
  then have g: "gs_params m d a 24 \<noteq> None" using m(1) by (rule gs_params_fewer)
  have fl: "max (release_floor m f d) (d + 1) \<le> a" using a m(2) by (simp add: release_floor_def)
  show ?thesis using right_votes_reached[OF fl a(4)] g by simp
qed

subsection \<open>The stated limits\<close>

text \<open>
  n = 100: f = 33, stored width 8, degree d = 40. n = 2000: f = 666, stored width 128, degree
  d = 793 (\<open>Params::packed\<close>). pqtr-mpc-pk.md section 9.1 states that with f wrong votes among
  the votes present release needs 96 of 100 and 1,904 of 2,000 votes. \<open>limit_100\<close> and
  \<open>limit_2000\<close> are those numbers as facts about \<open>gs_params\<close> alone, as the test
  \<open>stated_release_limits_and_admitted_widths_are_the_decoders\<close> (tests_audit.rs) has them: the
  agreement m - f among m votes is decodable at a multiplicity up to 24 from m = 96 and from
  m = 1,904 on, and not at m = 95 and m = 1,903.

  They are not conditions of the release as coded since f98527c. A release stands on 2f + 1
  right votes, so with f wrong votes it needs 3f + 1 votes: 100 of 100 and 1,999 of 2,000.
  \<open>stated_limits_are_below_the_quorum\<close> says so for the loop, and \<open>release_reach_100\<close>,
  \<open>release_reach_2000\<close> give the condition that does hold at these parameters: whenever at
  least 2f + 1 of the votes present are right and at most f are wrong, the loop reaches them.
\<close>

lemma all_upto_24:
  assumes "list_all P [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24 :: nat]" and "1 \<le> s" "s \<le> 24"
  shows "P s"
proof -
  have "s \<in> set [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24 :: nat]" using assms(2,3) by simp arith
  then show ?thesis using assms(1) unfolding list_all_iff by blast
qed

lemma gs_fits_Some: "d \<noteq> 0 \<Longrightarrow> 1 \<le> s \<Longrightarrow> s \<le> 24 \<Longrightarrow> gs_fits m d a s \<Longrightarrow> gs_params m d a 24 \<noteq> None"
  unfolding gs_params_None by blast

lemma limit_100:
  "gs_params 96 40 (96 - 33) 24 \<noteq> None" "gs_params 97 40 (97 - 33) 24 \<noteq> None" "gs_params 98 40 (98 - 33) 24 \<noteq> None"
  "gs_params 99 40 (99 - 33) 24 \<noteq> None" "gs_params 100 40 (100 - 33) 24 \<noteq> None"
  "gs_params 95 40 (95 - 33) 24 = None"
proof -
  show "gs_params 96 40 (96 - 33) 24 \<noteq> None" by (rule gs_fits_Some[where s=11]) (simp_all add: gs_fits_def gs_monomials_closed)
  show "gs_params 97 40 (97 - 33) 24 \<noteq> None" by (rule gs_fits_Some[where s=6]) (simp_all add: gs_fits_def gs_monomials_closed)
  show "gs_params 98 40 (98 - 33) 24 \<noteq> None" by (rule gs_fits_Some[where s=5]) (simp_all add: gs_fits_def gs_monomials_closed)
  show "gs_params 99 40 (99 - 33) 24 \<noteq> None" by (rule gs_fits_Some[where s=4]) (simp_all add: gs_fits_def gs_monomials_closed)
  show "gs_params 100 40 (100 - 33) 24 \<noteq> None" by (rule gs_fits_Some[where s=3]) (simp_all add: gs_fits_def gs_monomials_closed)
  have "list_all (\<lambda>s. \<not> gs_fits 95 40 62 s) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24 :: nat]"
    by (simp add: gs_fits_def gs_monomials_closed)
  then have "\<not> gs_fits 95 40 62 s" if "1 \<le> s" "s \<le> 24" for s using that by (rule all_upto_24)
  then show "gs_params 95 40 (95 - 33) 24 = None" by (simp add: gs_params_None)
qed

lemma limit_2000:
  "list_all (\<lambda>m. gs_params m 793 (m - 666) 24 \<noteq> None) [1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995, 1996, 1997, 1998, 1999, 2000 :: nat]"
  "gs_params 1903 793 (1903 - 666) 24 = None"
proof -
  have w: "list_all (\<lambda>(m, s). 1 \<le> s \<and> s \<le> 24 \<and> gs_fits m 793 (m - 666) s) [(1904, 24), (1905, 22), (1906, 20), (1907, 19), (1908, 18), (1909, 17), (1910, 16), (1911, 15), (1912, 15), (1913, 14), (1914, 14), (1915, 13), (1916, 13), (1917, 12), (1918, 12), (1919, 11), (1920, 11), (1921, 11), (1922, 10), (1923, 10), (1924, 10), (1925, 9), (1926, 9), (1927, 9), (1928, 9), (1929, 8), (1930, 8), (1931, 8), (1932, 8), (1933, 8), (1934, 7), (1935, 7), (1936, 7), (1937, 7), (1938, 7), (1939, 7), (1940, 6), (1941, 6), (1942, 6), (1943, 6), (1944, 6), (1945, 6), (1946, 6), (1947, 6), (1948, 6), (1949, 6), (1950, 6), (1951, 5), (1952, 5), (1953, 5), (1954, 5), (1955, 5), (1956, 5), (1957, 5), (1958, 5), (1959, 5), (1960, 5), (1961, 5), (1962, 4), (1963, 4), (1964, 4), (1965, 4), (1966, 4), (1967, 4), (1968, 4), (1969, 4), (1970, 4), (1971, 4), (1972, 4), (1973, 4), (1974, 4), (1975, 4), (1976, 4), (1977, 4), (1978, 4), (1979, 4), (1980, 4), (1981, 4), (1982, 4), (1983, 4), (1984, 4), (1985, 4), (1986, 4), (1987, 4), (1988, 4), (1989, 4), (1990, 4), (1991, 3), (1992, 3), (1993, 3), (1994, 3), (1995, 3), (1996, 3), (1997, 3), (1998, 3), (1999, 3), (2000, 3) :: nat \<times> nat]"
    by (simp add: gs_fits_def gs_monomials_closed)
  have wit: "(case z of (m, s) \<Rightarrow> gs_params m 793 (m - 666) 24 \<noteq> None)"
    if h: "(case z of (m, s) \<Rightarrow> 1 \<le> s \<and> s \<le> 24 \<and> gs_fits m 793 (m - 666) s)" for z :: "nat \<times> nat"
  proof (cases z)
    case (Pair m s)
    from h have a: "1 \<le> s" "s \<le> 24" "gs_fits m 793 (m - 666) s" by (simp_all add: Pair)
    have "gs_params m 793 (m - 666) 24 \<noteq> None" by (rule gs_fits_Some[OF _ a]) simp
    then show ?thesis by (simp add: Pair)
  qed
  have "list_all (\<lambda>(m, s). gs_params m 793 (m - 666) 24 \<noteq> None) [(1904, 24), (1905, 22), (1906, 20), (1907, 19), (1908, 18), (1909, 17), (1910, 16), (1911, 15), (1912, 15), (1913, 14), (1914, 14), (1915, 13), (1916, 13), (1917, 12), (1918, 12), (1919, 11), (1920, 11), (1921, 11), (1922, 10), (1923, 10), (1924, 10), (1925, 9), (1926, 9), (1927, 9), (1928, 9), (1929, 8), (1930, 8), (1931, 8), (1932, 8), (1933, 8), (1934, 7), (1935, 7), (1936, 7), (1937, 7), (1938, 7), (1939, 7), (1940, 6), (1941, 6), (1942, 6), (1943, 6), (1944, 6), (1945, 6), (1946, 6), (1947, 6), (1948, 6), (1949, 6), (1950, 6), (1951, 5), (1952, 5), (1953, 5), (1954, 5), (1955, 5), (1956, 5), (1957, 5), (1958, 5), (1959, 5), (1960, 5), (1961, 5), (1962, 4), (1963, 4), (1964, 4), (1965, 4), (1966, 4), (1967, 4), (1968, 4), (1969, 4), (1970, 4), (1971, 4), (1972, 4), (1973, 4), (1974, 4), (1975, 4), (1976, 4), (1977, 4), (1978, 4), (1979, 4), (1980, 4), (1981, 4), (1982, 4), (1983, 4), (1984, 4), (1985, 4), (1986, 4), (1987, 4), (1988, 4), (1989, 4), (1990, 4), (1991, 3), (1992, 3), (1993, 3), (1994, 3), (1995, 3), (1996, 3), (1997, 3), (1998, 3), (1999, 3), (2000, 3) :: nat \<times> nat]"
    by (rule list.pred_mono_strong[OF w]) (rule wit)
  then show "list_all (\<lambda>m. gs_params m 793 (m - 666) 24 \<noteq> None) [1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995, 1996, 1997, 1998, 1999, 2000 :: nat]"
    by (simp add: list_all_iff)
  have "list_all (\<lambda>s. \<not> gs_fits 1903 793 1237 s) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24 :: nat]"
    by (simp add: gs_fits_def gs_monomials_closed)
  then have "\<not> gs_fits 1903 793 1237 s" if "1 \<le> s" "s \<le> 24" for s using that by (rule all_upto_24)
  then show "gs_params 1903 793 (1903 - 666) 24 = None" by (simp add: gs_params_None)
qed

theorem stated_limits_are_below_the_quorum:
  "\<not> (\<exists>(s, a') \<in> set (release_stages 96 40 (release_floor 96 33 40)). a' \<le> 96 - 33)"
  "\<not> (\<exists>(s, a') \<in> set (release_stages 1904 793 (release_floor 1904 666 793)). a' \<le> 1904 - 666)"
  by (rule below_quorum_not_reached, simp)+

theorem release_reach_100:
  assumes "67 \<le> a" "a \<le> m" "m \<le> 100" "m - a \<le> 33"
  shows "\<exists>(s, a') \<in> set (release_stages m 40 (release_floor m 33 40)). a' \<le> a"
proof -
  have adm: "gs_params 100 40 67 24 \<noteq> None" using limit_100(5) by simp
  show ?thesis by (rule admitted_width_is_reached[OF adm]) (use assms in simp_all)
qed

theorem release_reach_2000:
  assumes "1333 \<le> a" "a \<le> m" "m \<le> 2000" "m - a \<le> 666"
  shows "\<exists>(s, a') \<in> set (release_stages m 793 (release_floor m 666 793)). a' \<le> a"
proof -
  have adm: "gs_params 2000 793 1333 24 \<noteq> None"
    by (rule gs_fits_Some[where s=3]) (simp_all add: gs_fits_def gs_monomials_closed)
  show ?thesis by (rule admitted_width_is_reached[OF adm]) (use assms in simp_all)
qed

section \<open>The list decoder and the true codeword\<close>

text \<open>
  \<open>gs::list_decode(xs, d, min_agree, ys, cap)\<close> (gs.rs, lines 52-135) is not modelled. \<open>ld_exact\<close>
  states what the release uses: when \<open>gs_params\<close> exists for the agreement asked, the list is
  the set of codewords of degree at most d that agree with the row in at least that many
  positions, as their evaluations. That every such codeword is in the list is the theorem of
  Guruswami and Sudan for the interpolation and root finding of gs.rs; that nothing else is in
  it is tested by the code itself before a candidate is added (line 127: degree at most d by
  construction of the root finder, agreement counted).
\<close>

locale list_decoder =
  fixes ld :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list list"
  assumes ld_exact: "\<lbrakk> distinct xs; length ys = length xs; d < a; a \<le> length xs; gs_params (length xs) d a cap \<noteq> None \<rbrakk>
     \<Longrightarrow> set (ld xs d a ys cap)
         = {map (poly p) xs | p. degree p \<le> d \<and> a \<le> card {i. i < length xs \<and> poly p (xs ! i) = ys ! i}}"

text \<open>An instance: a list of exactly those codewords, by exhaustive specification.\<close>

definition ld_spec :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list list" where
  "ld_spec xs d a ys cap = (SOME l. set l
      = {map (poly p) xs | p. degree p \<le> d \<and> a \<le> card {i. i < length xs \<and> poly p (xs ! i) = ys ! i}})"

interpretation ld_spec: list_decoder ld_spec
proof
  fix xs ys :: "'a::{field,finite} list" and d a cap
  let ?S = "{map (poly p) xs | p. degree p \<le> d \<and> a \<le> card {i. i < length xs \<and> poly p (xs ! i) = ys ! i}}"
  have "?S \<subseteq> {zs. set zs \<subseteq> UNIV \<and> length zs = length xs}" by auto
  then have "finite ?S" by (rule finite_subset) (rule finite_lists_length_eq, simp)
  then have "\<exists>l. set l = ?S" by (rule finite_list)
  then show "set (ld_spec xs d a ys cap) = ?S" unfolding ld_spec_def by (rule someI_ex)
qed

context list_decoder
begin

text \<open>
  At a stage of the loop whose agreement the right votes have, the true codeword of the row
  that is list decoded is among the candidates. (The row is the combination of the block rows
  with the weights the decoder draws; \<open>C\<close> is the same combination of the true block
  polynomials, which every right vote lies on.)
\<close>

theorem true_codeword_is_a_candidate:
  assumes xs: "distinct xs" and ly: "length ys = length xs"
    and st: "(s, a) \<in> set (release_stages (length xs) d fl)"
    and C: "degree C \<le> d" and ag: "a \<le> card {i. i < length xs \<and> poly C (xs ! i) = ys ! i}"
  shows "map (poly C) xs \<in> set (ld xs d a ys s)"
proof -
  from stages_sound[OF st[unfolded release_stages_def]]
  have e: "smallest_agreement (length xs) d (max fl (d + 1)) s = Some a" by simp
  note sa = smallest_agreement_Some(1,2,3)[OF e]
  have "d < a" using sa(1) by simp
  from ld_exact[OF xs ly this sa(2,3)] C ag show ?thesis by auto
qed

end

section \<open>The acceptance rule of the packed release\<close>

text \<open>
  Whatever candidate the packed path settles on, \<open>release_attributed\<close> releases only if
  \<open>KeyValid\<close> holds of the decoded slot values and at least 2f + 1 votes lie on every decoded
  polynomial, of the blocks and of the rows of r (release.rs, lines 180-185). The two lemmas say
  that this rule alone fixes the polynomials, however the candidate was found: a block has
  degree at most \<open>f + w - 1\<close> and w slot values that \<open>KeyValid\<close> binds, a row of r has degree at
  most f and nothing binds it. They are about families of polynomials and sets of votes; the
  loop of \<open>list_decode_columns\<close> with its draws, \<open>decode_agreeing\<close> and the order of the
  candidates are not modelled.
\<close>

lemma packed_block_fixed:
  fixes P T :: "'f::field poly"
  assumes xs: "distinct xs" and sl: "distinct slots" "set slots \<inter> set xs = {}"
    and dP: "degree P < f + length slots" and dT: "degree T < f + length slots"
    and slot: "\<And>b. b \<in> set slots \<Longrightarrow> poly P b = poly T b"
    and G: "G \<subseteq> {..<length xs}" "2 * f + 1 \<le> card G" "\<And>i. i \<in> G \<Longrightarrow> ys ! i = poly P (xs ! i)"
    and few: "card {i. i < length xs \<and> ys ! i \<noteq> poly T (xs ! i)} \<le> f"
  shows "P = T"
proof -
  let ?W = "{i. i < length xs \<and> ys ! i \<noteq> poly T (xs ! i)}"
  have fW: "finite ?W" by simp
  have "card G - card ?W \<le> card (G - ?W)" by (rule diff_card_le_card_Diff[OF fW])
  then have cA: "f + 1 \<le> card (G - ?W)" using G(2) few by linarith
  have fG: "finite (G - ?W)" using G(1) finite_subset[OF _ finite_lessThan] by blast
  have inj: "inj_on ((!) xs) (G - ?W)" by (rule inj_on_nth[OF xs]) (use G(1) in auto)
  let ?S = "(!) xs ` (G - ?W) \<union> set slots"
  have d: "(!) xs ` (G - ?W) \<inter> set slots = {}" using sl(2) G(1) by (auto simp add: subset_eq)
  have "card ?S = card ((!) xs ` (G - ?W)) + card (set slots)" by (rule card_Un_disjoint) (use fG d in auto)
  also have "\<dots> = card (G - ?W) + length slots" using inj sl(1) by (simp add: card_image distinct_card)
  finally have cS: "f + length slots < card ?S" using cA by linarith
  show ?thesis
  proof (rule poly_eq_on[where S="?S" and d="f + length slots - 1"])
    show "finite ?S" using fG by simp
    show "f + length slots - 1 < card ?S" using cS by linarith
    show "degree P \<le> f + length slots - 1" using dP by linarith
    show "degree T \<le> f + length slots - 1" using dT by linarith
    show "poly P x = poly T x" if xS: "x \<in> ?S" for x
    proof (cases "x \<in> set slots")
      case True then show ?thesis by (rule slot)
    next
      case False
      then obtain i where i: "i \<in> G" "i < length xs" "\<not> ys ! i \<noteq> poly T (xs ! i)" "x = xs ! i" using xS G(1) by auto
      then show ?thesis using G(3)[of i] by simp
    qed
  qed
qed

lemma packed_row_fixed:
  fixes P T :: "'f::field poly"
  assumes xs: "distinct xs" and dP: "degree P < Suc f" and dT: "degree T < Suc f"
    and G: "G \<subseteq> {..<length xs}" "2 * f + 1 \<le> card G" "\<And>i. i \<in> G \<Longrightarrow> ys ! i = poly P (xs ! i)"
    and few: "card {i. i < length xs \<and> ys ! i \<noteq> poly T (xs ! i)} \<le> f"
  shows "P = T"
proof -
  let ?W = "{i. i < length xs \<and> ys ! i \<noteq> poly T (xs ! i)}"
  have fW: "finite ?W" by simp
  have "card G - card ?W \<le> card (G - ?W)" by (rule diff_card_le_card_Diff[OF fW])
  then have cA: "Suc f \<le> card (G - ?W)" using G(2) few by linarith
  show ?thesis
  proof (rule agree_unique[OF xs _ cA dP dT])
    show "G - ?W \<subseteq> {..<length xs}" using G(1) by auto
    show "poly P (xs ! i) = poly T (xs ! i)" if "i \<in> G - ?W" for i
      using that G(1) G(3)[of i] by auto
  qed
qed

section \<open>The row decoder as coded, for an arbitrary locator\<close>

text \<open>
  \<open>rs_decode_row_f(xs, k, targets, row)\<close> (sharing.rs, lines 245-289) with the two things it
  does not check itself taken as follows.
  \<^item> The test "all syndromes are zero" (line 252) is modelled as "the row is a codeword of
    degree below k". That the syndromes of \<open>rs_parity_checks\<close> vanish exactly on the codewords
    is the parity-check property of the dual code and is not proved here.
  \<^item> The positions at which the Berlekamp-Massey locator vanishes (lines 258-267) are a
    parameter \<open>loc\<close>, which returns any set of positions or nothing (nothing stands for the
    code's two tests on the locator's length). Everything after that is as coded: the listed
    positions are at most \<open>(length xs - k) div 2\<close>, at least k positions remain, and every
    remaining position lies on the interpolant of the first k of them.
  So \<open>row_decoder_checked\<close> holds of this function for every locator, and \<open>row_decoder\<close> holds
  of it for a locator that finds the errors of a codeword inside the radius (locale
  \<open>locator\<close>: the Berlekamp-Massey theorem, assumed).
\<close>

definition interp1 :: "'f::field list \<Rightarrow> nat list \<Rightarrow> 'f list \<Rightarrow> 'f poly" where
  "interp1 xs basis ys = lagrange_interpolation_poly (map (\<lambda>i. (xs ! i, ys ! i)) basis)"

lemma interp1:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and b: "distinct basis" "set basis \<subseteq> {..<length xs}" and nz: "basis \<noteq> []"
  shows "degree (interp1 xs basis ys) < length basis"
    and "i \<in> set basis \<Longrightarrow> poly (interp1 xs basis ys) (xs ! i) = ys ! i"
proof -
  let ?l = "map (\<lambda>i. (xs ! i, ys ! i)) basis"
  have "degree (lagrange_interpolation_poly ?l) \<le> length ?l - 1" by (rule degree_lagrange_interpolation_poly)
  then show "degree (interp1 xs basis ys) < length basis"
    using nz by (cases basis) (simp_all add: interp1_def)
  have inj: "inj_on ((!) xs) (set basis)" by (rule inj_on_nth[OF xs]) (use b(2) in auto)
  have d: "distinct (map fst ?l)" using b(1) inj by (simp add: distinct_map o_def)
  show "poly (interp1 xs basis ys) (xs ! i) = ys ! i" if "i \<in> set basis"
    unfolding interp1_def by (rule lagrange_interpolation_poly[OF d refl]) (use that in auto)
qed

definition row_tail :: "nat set \<Rightarrow> 'f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option" where
  "row_tail b0 xs k ys =
     (if (length xs - k) div 2 < card {i. i < length xs \<and> i \<in> b0} \<or> length (filter (\<lambda>i. i \<notin> b0) [0..<length xs]) < k then None
      else if \<forall>i\<in>set (filter (\<lambda>i. i \<notin> b0) [0..<length xs]).
                ys ! i = poly (interp1 xs (take k (filter (\<lambda>i. i \<notin> b0) [0..<length xs])) ys) (xs ! i)
        then Some (interp1 xs (take k (filter (\<lambda>i. i \<notin> b0) [0..<length xs])) ys, {i. i < length xs \<and> i \<in> b0})
        else None)"

definition row_decode :: "('f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat set option)
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option" where
  "row_decode loc xs k ys =
     (if length xs < k \<or> length ys \<noteq> length xs then None
      else if \<exists>p. degree p < k \<and> lerr xs ys p = {} then Some (interp1 xs [0..<k] ys, {})
      else case loc xs k ys of None \<Rightarrow> None | Some b0 \<Rightarrow> row_tail b0 xs k ys)"

lemma row_tail_Some:
  assumes "row_tail b0 xs k ys = Some (p, b)"
  shows "card b \<le> (length xs - k) div 2" "k \<le> length (filter (\<lambda>i. i \<notin> b0) [0..<length xs])"
    "\<And>i. i < length xs \<Longrightarrow> i \<notin> b0 \<Longrightarrow> ys ! i = poly p (xs ! i)"
    "p = interp1 xs (take k (filter (\<lambda>i. i \<notin> b0) [0..<length xs])) ys" "b = {i. i < length xs \<and> i \<in> b0}"
  using assms by (auto simp add: row_tail_def split: if_split_asm)

lemma codeword_interp:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and kn: "k \<le> length xs" and k: "0 < k"
    and p0: "degree p0 < k" "lerr xs ys p0 = {}"
  shows "interp1 xs [0..<k] ys = p0"
proof (rule agree_unique[OF xs, of "{..<k}" k])
  show "{..<k} \<subseteq> {..<length xs}" using kn by auto
  show "k \<le> card {..<k}" by simp
  have sk: "set [0..<k] \<subseteq> {..<length xs}" using kn by auto
  have nk: "[0..<k] \<noteq> []" using k by simp
  show "degree (interp1 xs [0..<k] ys) < k" using interp1(1)[OF xs _ sk nk, of ys] by simp
  show "degree p0 < k" by (rule p0(1))
  fix i assume "i \<in> {..<k}"
  then have i: "i < k" by simp
  have sk: "set [0..<k] \<subseteq> {..<length xs}" using kn by auto
  have nk: "[0..<k] \<noteq> []" using k by simp
  have "poly (interp1 xs [0..<k] ys) (xs ! i) = ys ! i" by (rule interp1(2)[OF xs _ sk nk]) (use i in auto)
  moreover have "ys ! i = poly p0 (xs ! i)" using p0(2) i kn by (auto simp add: lerr_def)
  ultimately show "poly (interp1 xs [0..<k] ys) (xs ! i) = poly p0 (xs ! i)" by simp
qed

lemma row_decode_checked: "row_decoder_checked (row_decode loc)"
proof
  fix xs :: "'a::{field,finite} list" and k ys p b
  assume res: "row_decode loc xs k ys = Some (p, b)" and xs: "distinct xs" and ly: "length ys = length xs" and k: "0 < k"
  have kn: "k \<le> length xs" using res by (rule_tac ccontr) (simp add: row_decode_def)
  show "degree p < k \<and> b \<subseteq> {..<length xs} \<and> k + 2 * card b \<le> length xs \<and> lerr xs ys p \<subseteq> b"
  proof (cases "\<exists>p. degree p < k \<and> lerr xs ys p = {}")
    case True
    then obtain p0 where p0: "degree p0 < k" "lerr xs ys p0 = {}" by blast
    have r: "p = interp1 xs [0..<k] ys" "b = {}" using res True kn ly by (simp_all add: row_decode_def)
    have "p = p0" unfolding r(1) by (rule codeword_interp[OF xs kn k p0])
    then show ?thesis using p0 kn by (simp add: r(2))
  next
    case False
    then obtain b0 where rt: "row_tail b0 xs k ys = Some (p, b)"
      using res kn ly by (auto simp add: row_decode_def split: option.split_asm if_split_asm)
    note t = row_tail_Some[OF rt]
    let ?good = "filter (\<lambda>i. i \<notin> b0) [0..<length xs]"
    have tk: "distinct (take k ?good)" "set (take k ?good) \<subseteq> {..<length xs}" "length (take k ?good) = k"
      using t(2) by (auto dest: in_set_takeD)
    have nz: "take k ?good \<noteq> []" using tk(3) k by auto
    have d: "degree p < k" using interp1(1)[OF xs tk(1,2) nz, of ys] tk(3) by (simp add: t(4))
    have "lerr xs ys p \<subseteq> b" using t(3) by (auto simp add: lerr_def t(5))
    moreover have "b \<subseteq> {..<length xs}" by (auto simp add: t(5))
    moreover have "k + 2 * card b \<le> length xs" using t(1) kn by linarith
    ultimately show ?thesis using d by simp
  qed
qed

locale locator =
  fixes loc :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat set option"
  assumes loc_exact: "\<lbrakk> distinct xs; length ys = length xs; degree p < k; k + 2 * card (lerr xs ys p) \<le> length xs;
       lerr xs ys p \<noteq> {} \<rbrakk> \<Longrightarrow> \<exists>b0. loc xs k ys = Some b0 \<and> {i. i < length xs \<and> i \<in> b0} = lerr xs ys p"

text \<open>An instance: the locator that returns the errors of a codeword inside the radius.\<close>

definition loc_spec :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat set option" where
  "loc_spec xs k ys = (if \<exists>p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs
     then Some (lerr xs ys (SOME p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs)) else None)"

interpretation loc_spec: locator loc_spec
proof
  fix xs ys :: "'a::{field,finite} list" and p k
  assume xs: "distinct xs" and ly: "length ys = length xs" and p: "degree p < k" "k + 2 * card (lerr xs ys p) \<le> length xs"
  let ?P = "\<lambda>p. degree p < k \<and> k + 2 * card (lerr xs ys p) \<le> length xs"
  have ex: "\<exists>p. ?P p" using p by blast
  have "?P (SOME p. ?P p)" by (rule someI_ex[OF ex])
  then have "(SOME p. ?P p) = p" using close_unique[OF xs ly _ p(1) _ p(2)] by blast
  then have "loc_spec xs k ys = Some (lerr xs ys p)" using ex by (simp add: loc_spec_def)
  moreover have "{i. i < length xs \<and> i \<in> lerr xs ys p} = lerr xs ys p" by (auto simp add: lerr_def)
  ultimately show "\<exists>b0. loc_spec xs k ys = Some b0 \<and> {i. i < length xs \<and> i \<in> b0} = lerr xs ys p" by simp
qed

context locator
begin

lemma row_decode_full: "row_decoder (row_decode loc)"
proof (intro row_decoder.intro row_decode_checked row_decoder_axioms.intro)
  fix xs :: "'f list" and k ys p b
  assume res: "row_decode loc xs k ys = Some (p, b)" and xs: "distinct xs" and ly: "length ys = length xs" and k: "0 < k"
  interpret c: row_decoder_checked "row_decode loc" by (rule row_decode_checked)
  note ck = c.rd_checked[OF res xs ly k]
  show "b \<subseteq> lerr xs ys p"
  proof (cases "\<exists>p. degree p < k \<and> lerr xs ys p = {}")
    case True
    then have "b = {}" using res by (simp add: row_decode_def split: if_split_asm)
    then show ?thesis by simp
  next
    case False
    then obtain b0 where l: "loc xs k ys = Some b0" and rt: "row_tail b0 xs k ys = Some (p, b)"
      using res by (auto simp add: row_decode_def split: option.split_asm if_split_asm)
    have fb: "finite b" using ck finite_subset[OF _ finite_lessThan] by blast
    have "card (lerr xs ys p) \<le> card b" by (rule card_mono[OF fb]) (use ck in simp)
    then have close: "k + 2 * card (lerr xs ys p) \<le> length xs" using ck by linarith
    have ne: "lerr xs ys p \<noteq> {}" using False ck by blast
    from loc_exact[OF xs ly _ close ne] ck l have "{i. i < length xs \<and> i \<in> b0} = lerr xs ys p" by auto
    then show ?thesis by (simp add: row_tail_Some(5)[OF rt])
  qed
next
  fix xs :: "'f list" and k ys p
  assume xs: "distinct xs" and ly: "length ys = length xs" and p: "degree p < k" "k + 2 * card (lerr xs ys p) \<le> length xs"
  have kn: "k \<le> length xs" using p(2) by linarith
  show "row_decode loc xs k ys \<noteq> None"
  proof (cases "\<exists>p. degree p < k \<and> lerr xs ys p = {}")
    case True
    then show ?thesis using kn ly by (simp add: row_decode_def)
  next
    case False
    then have ne: "lerr xs ys p \<noteq> {}" using p(1) by blast
    from loc_exact[OF xs ly p ne] obtain b0 where l: "loc xs k ys = Some b0" and b: "{i. i < length xs \<and> i \<in> b0} = lerr xs ys p" by blast
    let ?good = "filter (\<lambda>i. i \<notin> b0) [0..<length xs]"
    have lg: "length ?good = card {i. i < length xs \<and> i \<notin> b0}" by (simp add: length_filter_conv_card cong: conj_cong)
    have "{i. i < length xs \<and> i \<notin> b0} = {..<length xs} - lerr xs ys p" using b by auto
    then have "card {i. i < length xs \<and> i \<notin> b0} = length xs - card (lerr xs ys p)"
      using card_Diff_subset[OF finite_lerr lerr_sub, of xs ys p] by simp
    then have kg: "k \<le> length ?good" using p(2) lg by linarith
    have onp: "ys ! i = poly p (xs ! i)" if "i < length xs" "i \<notin> b0" for i
    proof -
      have "i \<notin> lerr xs ys p" using that b by auto
      then show ?thesis using that(1) by (simp add: lerr_def)
    qed
    have tk: "distinct (take k ?good)" "set (take k ?good) \<subseteq> {..<length xs}" "length (take k ?good) = k"
      using kg by (auto dest: in_set_takeD)
    have k0: "0 < k \<or> k = 0" by auto
    have I: "interp1 xs (take k ?good) ys = p" if "0 < k"
    proof (rule agree_unique[OF xs tk(2), of k])
      have nz: "take k ?good \<noteq> []" using tk(3) that by auto
      show "k \<le> card (set (take k ?good))" using distinct_card[OF tk(1)] tk(3) by simp
      show "degree (interp1 xs (take k ?good) ys) < k" using interp1(1)[OF xs tk(1,2) nz, of ys] tk(3) by simp
      show "degree p < k" by (rule p(1))
      fix i assume i: "i \<in> set (take k ?good)"
      then have "i < length xs" "i \<notin> b0" by (auto dest: in_set_takeD)
      then show "poly (interp1 xs (take k ?good) ys) (xs ! i) = poly p (xs ! i)"
        using interp1(2)[OF xs tk(1,2) nz i, of ys] onp by simp
    qed
    have kpos: "0 < k" using p(1) by simp
    have "row_tail b0 xs k ys = Some (p, lerr xs ys p)"
      using kg p(2) onp by (auto simp add: row_tail_def I[OF kpos] b)
    then show ?thesis using False kn ly l by (simp add: row_decode_def)
  qed
qed

end

section \<open>Packed shares: the release function\<close>

text \<open>
  The path of \<open>release_attributed\<close> for \<open>ell_s > 1\<close> (release.rs, lines 165-178; the floor of the
  list decoding is that of 2c69eea, \<open>release_floor\<close>) and
  \<open>list_decode_columns\<close>, \<open>decode_agreeing\<close> (lines 280-316). The acceptance tests are those of
  commit 13cf42d: a decoding of the blocks is taken only if at least
  \<open>release_quorum() = 2f + 1\<close> columns lie on it and its key is valid, in the unique-decoding
  branch (\<open>votes.len() - bad.len() >= quorum && key_valid(&s)\<close>) and for every candidate of the
  list decoding (\<open>good.len() >= quorum && accept(&out)\<close>, the count taken after
  \<open>decode_agreeing\<close>); a candidate that fails is passed over and the loop goes on. A vote is a validator index, a
  vector of block values (rows q) and a vector of shares of r. The blocks have degree at most
  \<open>d = f + length slots - 1\<close> and their values at the slot points are the coefficients of the
  key; the rows of r have degree f and their secrets at 0.

  The weights of the combination that is list decoded are drawn by the decoder; here \<open>wts dn\<close> are
  the weights of draw number dn, a parameter. The located sets are parameters too: \<open>L\<close>, \<open>L'\<close> for
  the two calls of \<open>decode_columns\<close> on all votes and \<open>Lf A\<close> for the call inside
  \<open>decode_agreeing\<close> on the agreeing columns A.
\<close>

definition comb :: "('q::finite \<Rightarrow> 'f::field) \<Rightarrow> ('q \<Rightarrow> 'f) \<Rightarrow> 'f" where
  "comb w c = (\<Sum>q\<in>UNIV. w q * c q)"

definition combp :: "('q::finite \<Rightarrow> 'f::field) \<Rightarrow> ('q \<Rightarrow> 'f poly) \<Rightarrow> 'f poly" where
  "combp w T = (\<Sum>q\<in>UNIV. smult (w q) (T q))"

lemma poly_combp: "poly (combp w T) x = comb w (\<lambda>q. poly (T q) x)"
  by (simp add: combp_def comb_def poly_sum)

lemma degree_combp: "(\<And>q. degree (T q) \<le> d) \<Longrightarrow> degree (combp w T) \<le> d"
  unfolding combp_def by (rule degree_sum_le) (auto intro: order_trans[OF degree_smult_le])

definition agreement :: "'f list \<Rightarrow> 'f list \<Rightarrow> nat list" where
  "agreement cand rw = filter (\<lambda>i. cand ! i = rw ! i) [0..<length rw]"

lemma agreement: "distinct (agreement cand rw)" "i \<in> set (agreement cand rw) \<longleftrightarrow> i < length rw \<and> cand ! i = rw ! i"
  by (auto simp add: agreement_def)

text \<open>\<open>decode_agreeing\<close>: the rows decoded from the columns of \<open>agree\<close> alone at degree d, and
  those of \<open>agree\<close> that are not listed by that decoding.\<close>

definition decode_agreeing :: "('f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option) \<Rightarrow> nat set
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> nat list \<Rightarrow> (('q \<Rightarrow> 'f poly) \<times> nat set) option" where
  "decode_agreeing rd L xs d cols agree =
     (case decode_columns rd L (map ((!) xs) agree) (Suc d) (map ((!) cols) agree) of None \<Rightarrow> None
      | Some (P, hidden) \<Rightarrow> Some (P, {agree ! pos | pos. pos < length agree \<and> pos \<notin> hidden}))"

lemma decode_agreeing_Some:
  assumes "decode_agreeing rd L xs d cols A = Some (P, good)"
  obtains hidden where "decode_columns rd L (map ((!) xs) A) (Suc d) (map ((!) cols) A) = Some (P, hidden)"
    "good = {A ! pos | pos. pos < length A \<and> pos \<notin> hidden}"
  using assms by (auto simp add: decode_agreeing_def split: option.split_asm)

lemma sub_col_bad:
  assumes "set A \<subseteq> {..<length xs}"
  shows "col_bad (map ((!) xs) A) (map ((!) cols) A) P = {pos. pos < length A \<and> A ! pos \<in> col_bad xs cols P}"
proof -
  have "A ! pos < length xs" if "pos < length A" for pos using assms nth_mem[OF that] by auto
  then show ?thesis by (auto simp add: col_bad_def)
qed

lemma sub_good: "{A ! pos | pos. pos < length A \<and> A ! pos \<notin> S} = set A - S"
  by (auto simp add: in_set_conv_nth)

lemma sub_card:
  assumes "distinct A"
  shows "card {pos. pos < length A \<and> A ! pos \<in> S} = card (set A \<inter> S)"
proof -
  have i: "(\<lambda>pos. A ! pos) ` {pos. pos < length A \<and> A ! pos \<in> S} = set A \<inter> S" by (auto simp add: in_set_conv_nth)
  have "inj_on ((!) A) {pos. pos < length A \<and> A ! pos \<in> S}" by (rule inj_on_nth[OF assms]) simp
  from card_image[OF this] show ?thesis by (simp add: i)
qed

lemma sub_distinct:
  assumes "distinct xs" "distinct A" "set A \<subseteq> {..<length xs}"
  shows "distinct (map ((!) xs) A)"
proof -
  have "inj_on ((!) xs) (set A)" by (rule inj_on_nth[OF assms(1)]) (use assms(3) in auto)
  then show ?thesis using assms(2) by (simp add: distinct_map)
qed

text \<open>The first candidate, in the order given, whose decoding exists and is accepted. The test
  is on the whole outcome of the decoding: the polynomials and the columns that lie on them.\<close>

definition first_accepted :: "(nat list \<Rightarrow> 'r option) \<Rightarrow> ('r \<Rightarrow> bool) \<Rightarrow> nat list list \<Rightarrow> 'r option" where
  "first_accepted da acc cands =
     (case find (\<lambda>A. case da A of Some r \<Rightarrow> acc r | None \<Rightarrow> False) cands of None \<Rightarrow> None | Some A \<Rightarrow> da A)"

lemma first_accepted_Some:
  assumes "first_accepted da acc cands = Some r"
  shows "\<exists>A\<in>set cands. da A = Some r \<and> acc r"
proof -
  from assms obtain A where f: "find (\<lambda>A. case da A of Some r \<Rightarrow> acc r | None \<Rightarrow> False) cands = Some A" and d: "da A = Some r"
    by (auto simp add: first_accepted_def split: option.split_asm)
  from f have "A \<in> set cands" "case da A of Some r \<Rightarrow> acc r | None \<Rightarrow> False"
    by (auto simp add: find_Some_iff)
  then show ?thesis using d by auto
qed

lemma first_accepted_None:
  assumes "first_accepted da acc cands = None" "A \<in> set cands" "da A = Some r"
  shows "\<not> acc r"
proof (cases "find (\<lambda>A. case da A of Some r \<Rightarrow> acc r | None \<Rightarrow> False) cands")
  case None
  then show ?thesis using assms(2,3) by (auto simp add: find_None_iff)
next
  case (Some A')
  then have "case da A' of Some r \<Rightarrow> acc r | None \<Rightarrow> False" by (auto simp add: find_Some_iff)
  then have "da A' \<noteq> None" by (auto split: option.split_asm)
  then show ?thesis using assms(1) Some by (simp add: first_accepted_def)
qed

text \<open>
  The loop of \<open>list_decode_columns\<close> over the stages (release.rs, \<open>list_decode_columns_drawing\<close>,
  commit 6f4ec59). \<open>F s a dn\<close> is the outcome of one pass at multiplicity s and agreement a with
  the weights of draw dn. \<open>U s a dn\<close> says that the pass passed a candidate over that may have
  wrong columns hidden in it: one that did not decode, or one that decoded to rows that some
  column of its agreeing set is off (a candidate that is refused with every column of its
  agreeing set on its rows costs no draw). A pass that returns nothing is then repeated with
  fresh weights while fewer than eight draws have been made at this multiplicity
  (\<open>DRAWS_PER_STAGE\<close>). j counts the draws at the current multiplicity, dn all draws.
\<close>

function ldc_loop :: "(nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'r option) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'r option" where
  "ldc_loop F U [] j dn = None"
| "ldc_loop F U ((s, a) # sts) j dn = (case F s a dn of Some r \<Rightarrow> Some r
     | None \<Rightarrow> if U s a dn \<and> j + 1 < 8 then ldc_loop F U ((s, a) # sts) (j + 1) (dn + 1) else ldc_loop F U sts 0 (dn + 1))"
  by pat_completeness auto
termination
  by (relation "inv_image (less_than <*lex*> less_than) (\<lambda>(F, U, sts, j, dn). (length sts, 8 - j))") auto

lemma ldc_loop_Some: "ldc_loop F U sts j dn = Some r \<Longrightarrow> \<exists>(s, a)\<in>set sts. \<exists>dn'. F s a dn' = Some r"
  by (induction F U sts j dn rule: ldc_loop.induct) (auto split: option.split_asm if_split_asm)

lemma ldc_loop_None: "ldc_loop F U sts j dn = None \<Longrightarrow> (s, a) \<in> set sts \<Longrightarrow> \<exists>dn'. F s a dn' = None"
  by (induction F U sts j dn rule: ldc_loop.induct) (auto split: option.split_asm if_split_asm)

text \<open>The candidates of one pass: the agreeing columns of every codeword in the list, most
  agreement first (a stable sort, as \<open>sort_by_key\<close> is).\<close>

definition iter_cands :: "('f::field list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list list) \<Rightarrow> ('q::finite \<Rightarrow> 'f)
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> nat list list" where
  "iter_cands ld w xs d a s cols =
     sort_key (\<lambda>A. length xs - length A) (map (\<lambda>cand. agreement cand (map (comb w) cols)) (ld xs d a (map (comb w) cols) s))"

lemma iter_cands: "A \<in> set (iter_cands ld w xs d a s cols)
    \<longleftrightarrow> (\<exists>cand\<in>set (ld xs d a (map (comb w) cols) s). A = agreement cand (map (comb w) cols))"
  by (auto simp add: iter_cands_def)

definition list_decode_columns :: "('f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option) \<Rightarrow> (nat list \<Rightarrow> nat set)
    \<Rightarrow> ('f list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'f list list) \<Rightarrow> (nat \<Rightarrow> 'q::finite \<Rightarrow> 'f)
    \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> ('q \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (('q \<Rightarrow> 'f poly) \<Rightarrow> bool) \<Rightarrow> (('q \<Rightarrow> 'f poly) \<times> nat set) option" where
  "list_decode_columns rd Lf ld wts xs d cols fl qr acc =
     ldc_loop (\<lambda>s a dn. first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> qr \<le> card good)
                 (iter_cands ld (wts dn) xs d a s cols))
              (\<lambda>s a dn. \<exists>A\<in>set (iter_cands ld (wts dn) xs d a s cols).
                    (case decode_agreeing rd (Lf A) xs d cols A of None \<Rightarrow> True | Some (P, good) \<Rightarrow> card good \<noteq> length A))
              (release_stages (length xs) d fl) 0 0"

lemma list_decode_columns_Some:
  assumes "list_decode_columns rd Lf ld wts xs d cols fl qr acc = Some (P, good)" and lc: "length cols = length xs"
  obtains s a dn A where "(s, a) \<in> set (release_stages (length xs) d fl)" "A \<in> set (iter_cands ld (wts dn) xs d a s cols)"
    "distinct A" "set A \<subseteq> {..<length xs}" "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" "acc P" "qr \<le> card good"
proof -
  from ldc_loop_Some[OF assms(1)[unfolded list_decode_columns_def]] obtain s a dn
    where st: "(s, a) \<in> set (release_stages (length xs) d fl)"
      and fa: "first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> qr \<le> card good)
                 (iter_cands ld (wts dn) xs d a s cols) = Some (P, good)"
    by auto
  from first_accepted_Some[OF fa] obtain A where A: "A \<in> set (iter_cands ld (wts dn) xs d a s cols)"
    and da: "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" and acc: "acc P" and q: "qr \<le> card good" by auto
  from A obtain cand where "A = agreement cand (map (comb (wts dn)) cols)" by (auto simp add: iter_cands)
  then have dA: "distinct A" and sA: "set A \<subseteq> {..<length xs}" using lc by (auto simp add: agreement)
  show thesis by (rule that[OF st A dA sA da acc q])
qed

definition slotv :: "'f::field list \<Rightarrow> ('q \<Rightarrow> 'f poly) \<Rightarrow> 'q \<Rightarrow> 'f list" where
  "slotv slots P = (\<lambda>q. map (poly (P q)) slots)"

text \<open>The blocks: the unique decoding if at least 2f + 1 columns lie on it and its key is valid,
  list decoding otherwise. The same two tests decide in the list decoding
  (\<open>list_decode_columns\<close> with the quorum 2f + 1).\<close>

definition packed_blocks where
  "packed_blocks rd L Lf ld wts xs d cols f acc =
     (case decode_columns rd L xs (Suc d) cols of
        Some (P, bad) \<Rightarrow> if 2 * f + 1 \<le> length xs - card bad \<and> acc P then Some (P, bad)
          else map_option (\<lambda>(P, good). (P, {..<length xs} - good)) (list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc)
      | None \<Rightarrow> map_option (\<lambda>(P, good). (P, {..<length xs} - good)) (list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc))"

definition release_packed where
  "release_packed rd L L' Lf ld wts pts nv f slots kv votes =
    (if length votes < 2 * f + 1 then Inl Insufficient
     else case vote_check nv {} votes of Some e \<Rightarrow> Inl e
     | None \<Rightarrow>
       (case packed_blocks rd L Lf ld wts (map (\<lambda>v. pts ! fst v) votes) (f + length slots - 1) (map (\<lambda>v. fst (snd v)) votes) f
               (\<lambda>P. kv (slotv slots P)) of
          None \<Rightarrow> Inl Uncorrectable
        | Some (P, bad) \<Rightarrow>
           (case decode_columns rd L' (map (\<lambda>v. pts ! fst v) votes) (Suc f) (map (\<lambda>v. snd (snd v)) votes) of
              None \<Rightarrow> Inl Uncorrectable
            | Some (Pr, badr) \<Rightarrow>
                if \<not> kv (slotv slots P) then Inl InvalidKey
                else if length votes - card (bad \<union> badr) < 2 * f + 1 then Inl Uncorrectable
                else Inr ((slotv slots P, \<lambda>j. poly (Pr j) 0), (\<lambda>i. fst (votes ! i)) ` (bad \<union> badr),
                          length votes - card (bad \<union> badr)))))"

lemma release_packed_Inr:
  assumes "release_packed rd L L' Lf ld wts pts nv f slots kv votes = Inr ((sv, rv), B, a)"
  obtains P bad Pr badr where "vote_check nv {} votes = None"
    "packed_blocks rd L Lf ld wts (map (\<lambda>v. pts ! fst v) votes) (f + length slots - 1) (map (\<lambda>v. fst (snd v)) votes) f
        (\<lambda>P. kv (slotv slots P)) = Some (P, bad)"
    "decode_columns rd L' (map (\<lambda>v. pts ! fst v) votes) (Suc f) (map (\<lambda>v. snd (snd v)) votes) = Some (Pr, badr)"
    "kv (slotv slots P)" "sv = slotv slots P" "rv = (\<lambda>j. poly (Pr j) 0)"
    "a = length votes - card (bad \<union> badr)" "2 * f + 1 \<le> a" "B = (\<lambda>i. fst (votes ! i)) ` (bad \<union> badr)"
  using assms by (auto simp add: release_packed_def split: if_split_asm option.split_asm)

context row_decoder_checked
begin

lemma decode_agreeing_checked:
  assumes xs: "distinct xs" and A: "distinct A" "set A \<subseteq> {..<length xs}"
    and res: "decode_agreeing rd L xs d cols A = Some (P, good)"
  shows "degree (P q) \<le> d" and "good \<subseteq> set A - col_bad xs cols P"
proof -
  from res obtain hidden where dc: "decode_columns rd L (map ((!) xs) A) (Suc d) (map ((!) cols) A) = Some (P, hidden)"
    and g: "good = {A ! pos | pos. pos < length A \<and> pos \<notin> hidden}" by (rule decode_agreeing_Some)
  note dx = sub_distinct[OF xs A]
  have lc': "length (map ((!) cols) A) = length (map ((!) xs) A)" by simp
  have k': "0 < Suc d" by simp
  note ck = decode_columns_checked[OF dx lc' k' dc]
  show "degree (P q) \<le> d" using ck(1)[of q] by simp
  have "(\<Union>q. lerr (map ((!) xs) A) (map (\<lambda>c. c q) (map ((!) cols) A)) (P q)) \<subseteq> hidden" using ck(3) by blast
  then have "col_bad (map ((!) xs) A) (map ((!) cols) A) P \<subseteq> hidden" by (simp only: Un_lerr_col_bad[OF lc'])
  then have h: "{pos. pos < length A \<and> A ! pos \<in> col_bad xs cols P} \<subseteq> hidden" by (simp add: sub_col_bad[OF A(2)])
  show "good \<subseteq> set A - col_bad xs cols P" using h by (auto simp add: g)
qed

lemma packed_blocks_checked:
  assumes xs: "distinct xs" and lc: "length cols = length xs"
    and res: "packed_blocks rd L Lf ld wts xs d cols f acc = Some (P, bad)"
  shows "degree (P q) \<le> d" and "bad \<subseteq> {..<length xs}" and "col_bad xs cols P \<subseteq> bad"
proof -
  let ?lst = "map_option (\<lambda>(P, good). (P, {..<length xs} - good)) (list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc)"
  have A: "degree (P q) \<le> d \<and> bad \<subseteq> {..<length xs} \<and> col_bad xs cols P \<subseteq> bad"
  proof (cases "\<exists>bad'. decode_columns rd L xs (Suc d) cols = Some (P, bad') \<and> 2 * f + 1 \<le> length xs - card bad' \<and> acc P \<and> bad = bad'")
    case True
    then have dc: "decode_columns rd L xs (Suc d) cols = Some (P, bad)" by blast
    note ck = decode_columns_checked[OF xs lc _ dc, simplified]
    have "(\<Union>q. lerr xs (map (\<lambda>c. c q) cols) (P q)) \<subseteq> bad" using ck(3) by blast
    then have "col_bad xs cols P \<subseteq> bad" by (simp only: Un_lerr_col_bad[OF lc])
    then show ?thesis using ck(1)[of q] ck(2) by simp
  next
    case False
    then have "?lst = Some (P, bad)" using res by (auto simp add: packed_blocks_def split: option.split_asm if_split_asm)
    then obtain good where ld: "list_decode_columns rd Lf ld wts xs d cols (release_floor (length xs) f d) (2 * f + 1) acc = Some (P, good)"
      and b: "bad = {..<length xs} - good" by auto
    from ld lc obtain A where A: "distinct A" "set A \<subseteq> {..<length xs}" and da: "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)"
      by (rule list_decode_columns_Some)
    note ck = decode_agreeing_checked[OF xs A da]
    have "col_bad xs cols P \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
    then show ?thesis using ck(1)[of q] ck(2) by (auto simp add: b)
  qed
  show "degree (P q) \<le> d" "bad \<subseteq> {..<length xs}" "col_bad xs cols P \<subseteq> bad" using A by simp_all
qed

text \<open>
  Soundness of the packed release, for every located set, every choice of weights, every list
  of candidates (nothing is assumed of \<open>ld\<close>) and every row decoder whose results pass the code's
  tests. Let the block polynomials T and the polynomials \<open>Tr\<close> of r be those the validators hold,
  let at most f of the votes present differ from the true shares, and let \<open>KeyValid\<close> admit one
  key. Then whatever is released is the key and r, and a release stands on 2f + 1 votes.
\<close>

theorem release_packed_sound:
  fixes pts :: "'f list" and T :: "'q::finite \<Rightarrow> 'f poly" and Tr :: "'r::finite \<Rightarrow> 'f poly"
  assumes pts: "distinct pts" "length pts = nv"
    and sl: "distinct slots" "set slots \<inter> set pts = {}" "slots \<noteq> []"
    and dT: "\<And>q. degree (T q) < f + length slots" and dTr: "\<And>j. degree (Tr j) < Suc f"
    and kv1: "\<And>v. kv v \<Longrightarrow> v = slotv slots T"
    and few: "card {i. i < length votes \<and> \<not> (fst (snd (votes ! i)) = (\<lambda>q. poly (T q) (pts ! fst (votes ! i)))
                                             \<and> snd (snd (votes ! i)) = (\<lambda>j. poly (Tr j) (pts ! fst (votes ! i))))} \<le> f"
    and rel: "release_packed rd L L' Lf ld wts pts nv f slots kv votes = Inr ((sv, rv), B, a)"
  shows "sv = slotv slots T" and "rv = (\<lambda>j. poly (Tr j) 0)" and "2 * f + 1 \<le> a"
proof -
  let ?xs = "map (\<lambda>v. pts ! fst v) votes" and ?cols = "map (\<lambda>v. fst (snd v)) votes" and ?rcols = "map (\<lambda>v. snd (snd v)) votes"
  let ?d = "f + length slots - 1"
  let ?W = "{i. i < length votes \<and> \<not> (fst (snd (votes ! i)) = (\<lambda>q. poly (T q) (pts ! fst (votes ! i)))
                                             \<and> snd (snd (votes ! i)) = (\<lambda>j. poly (Tr j) (pts ! fst (votes ! i))))}"
  from rel obtain P bad Pr badr where vc: "vote_check nv {} votes = None"
    and pb: "packed_blocks rd L Lf ld wts ?xs ?d ?cols f (\<lambda>P. kv (slotv slots P)) = Some (P, bad)"
    and dr: "decode_columns rd L' ?xs (Suc f) ?rcols = Some (Pr, badr)"
    and kvP: "kv (slotv slots P)" and sv: "sv = slotv slots P" and rv: "rv = (\<lambda>j. poly (Pr j) 0)"
    and a: "a = length votes - card (bad \<union> badr)" "2 * f + 1 \<le> a"
    by (rule release_packed_Inr)
  show "2 * f + 1 \<le> a" by (rule a(2))
  have vcn: "distinct (map fst votes)" "\<And>v. v \<in> set votes \<Longrightarrow> fst v < nv" using vc by (auto simp add: vote_check_None)
  have dx: "distinct ?xs" by (rule vote_points_distinct[OF pts(1) vcn(1)]) (use vcn(2) pts(2) in auto)
  have sx: "set slots \<inter> set ?xs = {}"
  proof -
    have "set ?xs \<subseteq> set pts" using vcn(2) pts(2) by auto
    then show ?thesis using sl(2) by auto
  qed
  note bk = packed_blocks_checked[OF dx _ pb, simplified]
  note rk = decode_columns_checked[OF dx _ _ dr, simplified]
  define G where "G = {..<length votes} - (bad \<union> badr)"
  have sub: "bad \<union> badr \<subseteq> {..<length votes}" using bk(2) rk(2) by simp
  have fb: "finite (bad \<union> badr)" using sub finite_subset[OF _ finite_lessThan] by blast
  have cG: "2 * f + 1 \<le> card G" unfolding G_def using card_Diff_subset[OF fb sub] a by simp
  have GP: "(?cols ! i) q = poly (P q) (?xs ! i)" if "i \<in> G" for i q
  proof -
    have "i \<notin> col_bad ?xs ?cols P" "i < length votes" using that bk(3) by (auto simp add: G_def)
    then show ?thesis by (auto simp add: col_bad_def)
  qed
  have GR: "(?rcols ! i) j = poly (Pr j) (?xs ! i)" if "i \<in> G" for i j
  proof -
    have "i \<notin> lerr ?xs (map (\<lambda>c. c j) ?rcols) (Pr j)" "i < length votes" using that rk(3)[of j] by (auto simp add: G_def)
    then show ?thesis by (simp add: lerr_def)
  qed
  have slotP: "poly (P q) b = poly (T q) b" if "b \<in> set slots" for q b
  proof -
    have "slotv slots P q = slotv slots T q" using kv1[OF kvP] by simp
    then show ?thesis using that by (simp add: slotv_def)
  qed
  have dP: "degree (P q) < f + length slots" for q using bk(1)[of q] sl(3) by (cases slots) simp_all
  have PT: "P q = T q" for q
  proof (rule packed_block_fixed[OF dx sl(1) sx dP dT slotP, where G=G and ys="map (\<lambda>c. c q) ?cols"])
    show "G \<subseteq> {..<length ?xs}" by (auto simp add: G_def)
    show "2 * f + 1 \<le> card G" by (rule cG)
    show "map (\<lambda>c. c q) ?cols ! i = poly (P q) (?xs ! i)" if "i \<in> G" for i
      using GP[OF that, of q] that by (simp add: G_def)
    have "{i. i < length ?xs \<and> map (\<lambda>c. c q) ?cols ! i \<noteq> poly (T q) (?xs ! i)} \<subseteq> ?W" by (auto simp add: fun_eq_iff)
    from card_mono[OF _ this] few show "card {i. i < length ?xs \<and> map (\<lambda>c. c q) ?cols ! i \<noteq> poly (T q) (?xs ! i)} \<le> f" by simp
  qed
  then show "sv = slotv slots T" by (simp add: sv slotv_def)
  have "Pr j = Tr j" for j
  proof (rule packed_row_fixed[OF dx _ dTr, where G=G and ys="map (\<lambda>c. c j) ?rcols"])
    show "degree (Pr j) < Suc f" using rk(1)[of j] by simp
    show "G \<subseteq> {..<length ?xs}" by (auto simp add: G_def)
    show "2 * f + 1 \<le> card G" by (rule cG)
    show "map (\<lambda>c. c j) ?rcols ! i = poly (Pr j) (?xs ! i)" if "i \<in> G" for i
      using GR[OF that, of j] that by (simp add: G_def)
    have "{i. i < length ?xs \<and> map (\<lambda>c. c j) ?rcols ! i \<noteq> poly (Tr j) (?xs ! i)} \<subseteq> ?W" by (auto simp add: fun_eq_iff)
    from card_mono[OF _ this] few show "card {i. i < length ?xs \<and> map (\<lambda>c. c j) ?rcols ! i \<noteq> poly (Tr j) (?xs ! i)} \<le> f" by simp
  qed
  then show "rv = (\<lambda>j. poly (Tr j) 0)" by (simp add: rv)
qed

end

section \<open>Packed shares: when the list decoding returns the true polynomials\<close>

lemma (in list_decoder) candidates_are_codewords:
  assumes xs: "distinct xs" and ly: "length ys = length xs"
    and st: "(s, a) \<in> set (release_stages (length xs) d fl)" and c: "cand \<in> set (ld xs d a ys s)"
  shows "\<exists>p. degree p \<le> d \<and> cand = map (poly p) xs"
proof -
  from stages_sound[OF st[unfolded release_stages_def]]
  have e: "smallest_agreement (length xs) d (max fl (d + 1)) s = Some a" by simp
  note sa = smallest_agreement_Some(1,2,3)[OF e]
  have "d < a" using sa(1) by simp
  from ld_exact[OF xs ly this sa(2,3)] c show ?thesis by auto
qed

context row_decoder
begin

lemma decode_agreeing_exact:
  assumes xs: "distinct xs" and A: "distinct A" "set A \<subseteq> {..<length xs}"
    and res: "decode_agreeing rd L xs d cols A = Some (P, good)"
  shows "good = set A - col_bad xs cols P"
proof -
  from res obtain hidden where dc: "decode_columns rd L (map ((!) xs) A) (Suc d) (map ((!) cols) A) = Some (P, hidden)"
    and g: "good = {A ! pos | pos. pos < length A \<and> pos \<notin> hidden}" by (rule decode_agreeing_Some)
  note dx = sub_distinct[OF xs A]
  have lc': "length (map ((!) cols) A) = length (map ((!) xs) A)" by simp
  have k': "0 < Suc d" by simp
  have "hidden = col_bad (map ((!) xs) A) (map ((!) cols) A) P" by (rule decode_columns_exact[OF dx lc' k' dc])
  then have h: "hidden = {pos. pos < length A \<and> A ! pos \<in> col_bad xs cols P}" by (simp only: sub_col_bad[OF A(2)])
  have "good = {A ! pos | pos. pos < length A \<and> A ! pos \<notin> col_bad xs cols P}" unfolding g h by auto
  then show ?thesis by (simp only: sub_good)
qed

lemma decode_agreeing_complete:
  assumes xs: "distinct xs" and A: "distinct A" "set A \<subseteq> {..<length xs}"
    and T: "\<And>q. degree (T q) \<le> d" and close: "Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A"
  shows "decode_agreeing rd L xs d cols A = Some (T, set A - col_bad xs cols T)"
proof -
  note dx = sub_distinct[OF xs A]
  have lc': "length (map ((!) cols) A) = length (map ((!) xs) A)" by simp
  have k': "0 < Suc d" by simp
  have T': "degree (T q) < Suc d" for q using T[of q] by simp
  have cb: "col_bad (map ((!) xs) A) (map ((!) cols) A) T = {pos. pos < length A \<and> A ! pos \<in> col_bad xs cols T}"
    by (rule sub_col_bad[OF A(2)])
  have "card (col_bad (map ((!) xs) A) (map ((!) cols) A) T) = card (set A \<inter> col_bad xs cols T)"
    unfolding cb by (rule sub_card[OF A(1)])
  then have cl: "Suc d + 2 * card (col_bad (map ((!) xs) A) (map ((!) cols) A) T) \<le> length (map ((!) xs) A)"
    using close by simp
  have dc: "decode_columns rd L (map ((!) xs) A) (Suc d) (map ((!) cols) A)
      = Some (T, col_bad (map ((!) xs) A) (map ((!) cols) A) T)"
    by (rule decode_columns_complete[OF dx lc' k' T' cl])
  have "{A ! pos | pos. pos < length A \<and> pos \<notin> {pos. pos < length A \<and> A ! pos \<in> col_bad xs cols T}}
      = {A ! pos | pos. pos < length A \<and> A ! pos \<notin> col_bad xs cols T}" by auto
  then have "{A ! pos | pos. pos < length A \<and> pos \<notin> {pos. pos < length A \<and> A ! pos \<in> col_bad xs cols T}}
      = set A - col_bad xs cols T" by (simp only: sub_good)
  then show ?thesis unfolding decode_agreeing_def dc cb by simp
qed

text \<open>
  The setting: columns at distinct points, block polynomials T of degree at most
  \<open>d = f + length slots - 1 < 2f + 1\<close>, at most f columns off them, and an acceptance test that
  T passes and that fixes the values at the slot points (\<open>KeyValid\<close> admits one key).
\<close>

context
  fixes xs :: "'a list" and cols :: "('q::finite \<Rightarrow> 'a) list" and T :: "'q \<Rightarrow> 'a poly" and d f :: nat
    and slots :: "'a list" and acc :: "('q \<Rightarrow> 'a poly) \<Rightarrow> bool"
  assumes xs: "distinct xs" and lc: "length cols = length xs"
    and dT: "\<And>q. degree (T q) \<le> d" and dd: "Suc d = f + length slots" and wf: "d < 2 * f + 1"
    and sl: "distinct slots" "set slots \<inter> set xs = {}"
    and few: "card (col_bad xs cols T) \<le> f"
    and accT: "acc T" and acc1: "\<And>P q b. acc P \<Longrightarrow> b \<in> set slots \<Longrightarrow> poly (P q) b = poly (T q) b"
begin

lemma br_comb:
  assumes i: "i < length xs" "i \<notin> col_bad xs cols T"
  shows "comb w (cols ! i) = poly (combp w T) (xs ! i)"
proof -
  have "cols ! i = (\<lambda>q. poly (T q) (xs ! i))" using i by (auto simp add: col_bad_def fun_eq_iff)
  then show ?thesis by (simp add: poly_combp)
qed

lemma br_in_agreement:
  assumes A: "A = agreement (map (poly (combp w T)) xs) (map (comb w) cols)"
  shows "{..<length xs} - col_bad xs cols T \<subseteq> set A"
proof
  fix i assume "i \<in> {..<length xs} - col_bad xs cols T"
  then have il: "i < length xs" and nb: "i \<notin> col_bad xs cols T" by auto
  show "i \<in> set A" using br_comb[OF il nb, of w] il lc by (simp add: A agreement)
qed

text \<open>A candidate that is accepted with at least 2f + 1 agreeing columns is the true one, and
  its agreeing columns are exactly the columns that lie on T.\<close>

lemma accepted_is_true:
  assumes p: "degree p \<le> d" and A: "A = agreement (map (poly p) xs) (map (comb w) cols)"
    and res: "decode_agreeing rd L xs d cols A = Some (P, good)" and acc: "acc P" and big: "2 * f + 1 \<le> card good"
  shows "P = T" and "good = {..<length xs} - col_bad xs cols T"
proof -
  have dA: "distinct A" and sA: "set A \<subseteq> {..<length xs}" using lc by (auto simp add: A agreement)
  note ck = decode_agreeing_checked[OF xs dA sA res]
  have gsub: "good \<subseteq> {..<length xs}" using ck(2) sA by auto
  have onP: "(cols ! i) q = poly (P q) (xs ! i)" if "i \<in> good" for i q
  proof -
    have "i < length xs" "i \<notin> col_bad xs cols P" using that ck(2) sA by auto
    then show ?thesis by (auto simp add: col_bad_def)
  qed
  have PT: "P q = T q" for q
  proof (rule packed_block_fixed[OF xs sl, where f=f and G=good and ys="map (\<lambda>c. c q) cols"])
    show "degree (P q) < f + length slots" using ck(1)[of q] dd by simp
    show "degree (T q) < f + length slots" using dT[of q] dd by simp
    show "poly (P q) b = poly (T q) b" if "b \<in> set slots" for b by (rule acc1[OF acc that])
    show "good \<subseteq> {..<length xs}" by (rule gsub)
    show "2 * f + 1 \<le> card good" by (rule big)
    show "map (\<lambda>c. c q) cols ! i = poly (P q) (xs ! i)" if "i \<in> good" for i
      using onP[OF that, of q] that gsub lc by auto
    have "{i. i < length xs \<and> map (\<lambda>c. c q) cols ! i \<noteq> poly (T q) (xs ! i)} \<subseteq> col_bad xs cols T"
      using lc by (auto simp add: col_bad_def)
    from card_mono[OF finite_col_bad this] few
    show "card {i. i < length xs \<and> map (\<lambda>c. c q) cols ! i \<noteq> poly (T q) (xs ! i)} \<le> f" by simp
  qed
  then show PT': "P = T" by (simp add: fun_eq_iff)
  have pC: "p = combp w T"
  proof (rule agree_unique[OF xs gsub, of "Suc d"])
    show "Suc d \<le> card good" using big wf by simp
    show "degree p < Suc d" using p by simp
    show "degree (combp w T) < Suc d" using degree_combp[of T d w] dT by simp
    fix i assume i: "i \<in> good"
    then have il: "i < length xs" and nb: "i \<notin> col_bad xs cols T" and iA: "i \<in> set A" using ck(2) sA PT' by auto
    have "poly p (xs ! i) = comb w (cols ! i)" using iA il lc by (simp add: A agreement)
    then show "poly p (xs ! i) = poly (combp w T) (xs ! i)" using br_comb[OF il nb, of w] by simp
  qed
  have "{..<length xs} - col_bad xs cols T \<subseteq> set A" by (rule br_in_agreement) (simp add: A pC)
  moreover have "good = set A - col_bad xs cols T" using decode_agreeing_exact[OF xs dA sA res] PT' by simp
  ultimately show "good = {..<length xs} - col_bad xs cols T" using sA by auto
qed

text \<open>The true candidate decodes when the wrong columns that agree with it in the combination
  (the hidden ones) are within the unique-decoding radius of its agreeing set.\<close>

lemma true_decodes:
  assumes A: "A = agreement (map (poly (combp w T)) xs) (map (comb w) cols)"
    and hid: "Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A"
  shows "decode_agreeing rd L xs d cols A = Some (T, {..<length xs} - col_bad xs cols T)"
proof -
  have dA: "distinct A" and sA: "set A \<subseteq> {..<length xs}" using lc by (auto simp add: A agreement)
  have "{..<length xs} - col_bad xs cols T \<subseteq> set A" by (rule br_in_agreement[OF A])
  then have "set A - col_bad xs cols T = {..<length xs} - col_bad xs cols T" using sA by auto
  then show ?thesis using decode_agreeing_complete[OF xs dA sA dT hid, of L] by simp
qed

text \<open>
  \<open>list_decode_columns\<close> returns the true polynomials and exactly the columns that lie on them,
  under two hypotheses beyond the setting:
  \<^item> \<open>st\<close>, \<open>reach\<close>: the loop has a stage whose agreement the columns on T reach
    (\<open>right_votes_reached\<close>, \<open>admitted_width_is_reached\<close>, \<open>release_reach_100\<close>,
    \<open>release_reach_2000\<close>);
  \<^item> \<open>hid\<close>: in every draw the hidden wrong columns of the true candidate are within the radius
    of \<open>decode_agreeing\<close> (theory \<open>Release_Packed_Avail\<close> bounds the probability of the
    contrary over the drawn weights, pass by pass).
  The quorum \<open>qr\<close> of the acceptance test is at least 2f + 1 and at most the number of columns
  that lie on T. That no candidate is accepted on fewer than 2f + 1 agreeing columns was a
  hypothesis of this theorem for the rule of 2c69eea, which the code did not meet: the loop
  returned the first candidate whose slot values passed \<open>KeyValid\<close>, and a polynomial other
  than T with the right slot values (it lies on at most 2f - 1 columns) could be returned in
  place of T. With the count in the acceptance test it holds by construction
  (\<open>list_decode_columns_Some\<close>), and an accepted candidate is T (\<open>accepted_is_true\<close>).
\<close>

theorem list_decode_columns_available:
  assumes ld: "list_decoder ld"
    and st: "(s0, a0) \<in> set (release_stages (length xs) d fl)" and reach: "a0 + card (col_bad xs cols T) \<le> length xs"
    and hid: "\<And>dn A. A = agreement (map (poly (combp (wts dn) T)) xs) (map (comb (wts dn)) cols)
        \<Longrightarrow> Suc d + 2 * card (set A \<inter> col_bad xs cols T) \<le> length A"
    and qr: "2 * f + 1 \<le> qr" "qr + card (col_bad xs cols T) \<le> length xs"
  shows "list_decode_columns rd Lf ld wts xs d cols fl qr acc = Some (T, {..<length xs} - col_bad xs cols T)"
proof (cases "list_decode_columns rd Lf ld wts xs d cols fl qr acc")
  case None
  from ldc_loop_None[OF None[unfolded list_decode_columns_def] st] obtain dn where
    fa: "first_accepted (\<lambda>A. decode_agreeing rd (Lf A) xs d cols A) (\<lambda>(P, good). acc P \<and> qr \<le> card good)
           (iter_cands ld (wts dn) xs d a0 s0 cols) = None"
    by auto
  define A where "A = agreement (map (poly (combp (wts dn) T)) xs) (map (comb (wts dn)) cols)"
  let ?ag = "{i. i < length xs \<and> poly (combp (wts dn) T) (xs ! i) = map (comb (wts dn)) cols ! i}"
  have br: "{..<length xs} - col_bad xs cols T \<subseteq> ?ag" using br_comb[of _ "wts dn"] lc by auto
  have cbs: "col_bad xs cols T \<subseteq> {..<length xs}" by (auto simp add: col_bad_def)
  have cr: "card ({..<length xs} - col_bad xs cols T) = length xs - card (col_bad xs cols T)"
    using card_Diff_subset[OF finite_col_bad cbs] by simp
  moreover have "card ({..<length xs} - col_bad xs cols T) \<le> card ?ag" by (rule card_mono[OF _ br]) simp
  ultimately have ag: "a0 \<le> card ?ag" using reach by linarith
  have ly: "length (map (comb (wts dn)) cols) = length xs" by (simp add: lc)
  have dC: "degree (combp (wts dn) T) \<le> d" using degree_combp[of T d "wts dn"] dT by simp
  have "map (poly (combp (wts dn) T)) xs \<in> set (ld xs d a0 (map (comb (wts dn)) cols) s0)"
    by (rule list_decoder.true_codeword_is_a_candidate[OF ld xs ly st dC ag])
  then have Ain: "A \<in> set (iter_cands ld (wts dn) xs d a0 s0 cols)" by (auto simp add: iter_cands A_def)
  have "decode_agreeing rd (Lf A) xs d cols A = Some (T, {..<length xs} - col_bad xs cols T)"
    by (rule true_decodes[OF A_def hid[OF A_def]])
  from first_accepted_None[OF fa Ain this] accT cr qr(2) show ?thesis by simp
next
  case (Some r)
  obtain P good where r: "r = (P, good)" by (cases r)
  from Some[unfolded r] lc obtain s a dn A where st': "(s, a) \<in> set (release_stages (length xs) d fl)"
    and A: "A \<in> set (iter_cands ld (wts dn) xs d a s cols)"
    and da: "decode_agreeing rd (Lf A) xs d cols A = Some (P, good)" and ac: "acc P" and qg: "qr \<le> card good"
    by (rule list_decode_columns_Some)
  from A obtain cand where c: "cand \<in> set (ld xs d a (map (comb (wts dn)) cols) s)"
    and Ae: "A = agreement cand (map (comb (wts dn)) cols)" by (auto simp add: iter_cands)
  have ly: "length (map (comb (wts dn)) cols) = length xs" by (simp add: lc)
  from list_decoder.candidates_are_codewords[OF ld xs ly st' c] obtain p where p: "degree p \<le> d" "cand = map (poly p) xs" by auto
  have q: "2 * f + 1 \<le> card good" using qr(1) qg by linarith
  from accepted_is_true[OF p(1) Ae[unfolded p(2)] da ac q] show ?thesis using Some r by simp
qed

end

end

section \<open>The statements for the row decoder as coded\<close>

text \<open>Every statement of \<open>row_decoder_checked\<close> holds for \<open>row_decode loc\<close> with an arbitrary
  locator (prefix \<open>coded\<close>: among them \<open>coded.release_unpacked_sound\<close>,
  \<open>coded.no_release_below_quorum\<close>, \<open>coded.release_packed_sound\<close>), and every statement of
  \<open>row_decoder\<close> for a locator of the locale \<open>locator\<close> (prefix \<open>found\<close>).\<close>

interpretation coded: row_decoder_checked "row_decode loc" for loc
  by (rule row_decode_checked)

sublocale locator \<subseteq> found: row_decoder "row_decode loc"
  by (rule row_decode_full)

end
