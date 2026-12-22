theory Conf_Release
  imports
    Conf_Decode
    "Release_E2E.Release_Decoder"
begin

text \<open>
  The release function of @{theory Release_E2E.Release_Decoder} (\<open>decode_columns\<close>,
  \<open>release_unpacked\<close>, \<open>vote_check\<close>, and the multiplicity rule \<open>gs_params\<close>,
  \<open>smallest_agreement\<close>), made executable. The model takes its row decoder as a parameter of
  the locale \<open>row_decoder\<close>; the instance used here is the search of theory \<open>Conf_Decode\<close>,
  which is proved to be in that locale. The located set \<open>L\<close> is an argument of the entry
  points, so a test can run the model's fast path and its slow path on one board.
\<close>

section \<open>A row decoder that computes\<close>

definition rd_search :: "'f::{field,finite} list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('f poly \<times> nat set) option" where
  "rd_search xs k ys = (if k = 0 then None
     else map_option (\<lambda>p. (p, set (errs xs (map Some ys) p))) (rs_search xs (k - 1) (map Some ys)))"

lemma shown_Some: "shown (map Some ys) = [0..<length ys]"
  by (simp add: shown_def filter_id_conv)

lemma errs_lerr: "length ys = length xs \<Longrightarrow> set (errs xs (map Some ys) p) = lerr xs ys p"
  by (auto simp add: errs_def shown_Some lerr_def)

lemma card_errs: "card (set (errs xs ys p)) = length (errs xs ys p)"
  by (rule distinct_card) (simp add: errs_def shown_def)

lemma rd_search_row_decoder: "row_decoder rd_search"
proof (unfold_locales, goal_cases)
  case (1 xs k ys p b)
  from 1(1,4) have s: "rs_search xs (k - 1) (map Some ys) = Some p"
    and b: "b = set (errs xs (map Some ys) p)"
    by (auto simp add: rd_search_def)
  have ok: "rs_ok_l xs (k - 1) (map Some ys) p" using find_SomeD[OF s[unfolded rs_search_def]] .
  then have dg: "degree p \<le> k - 1"
    and rad: "k - 1 + 2 * length (errs xs (map Some ys) p) < length ys"
    by (simp_all add: rs_ok_l_def shown_Some)
  have bl: "b = lerr xs ys p" using b 1(3) by (simp add: errs_lerr)
  have cb: "card b = length (errs xs (map Some ys) p)" unfolding b by (rule card_errs)
  have "degree p < k" using dg 1(4) by arith
  moreover have "b \<subseteq> {..<length xs}" unfolding bl by (rule lerr_sub)
  moreover have "k + 2 * card b \<le> length xs" using rad 1(3,4) cb by arith
  ultimately show ?case using bl by simp
next
  case (2 xs k ys p b)
  from 2(1,4) have "b = set (errs xs (map Some ys) p)" by (auto simp add: rd_search_def)
  then show ?case using 2(3) by (simp add: errs_lerr)
next
  case (3 xs ys p k)
  have "card (lerr xs ys p) = length (errs xs (map Some ys) p)"
    unfolding errs_lerr[OF 3(2), symmetric] by (rule card_errs)
  then have "degree p \<le> k - 1 \<and> k - 1 + 2 * length (errs xs (map Some ys) p) < length ys"
    using 3(2,3,4) by arith
  then have "rs_ok_l xs (k - 1) (map Some ys) p" by (simp add: rs_ok_l_def shown_Some)
  then have okb: "rs_ok xs (k - 1) (board (map Some ys)) p" by (simp add: rs_ok_l)
  have "length (map Some ys) \<le> length xs" using 3(2) by simp
  from rs_search_complete[OF 3(1) this okb] have "rs_search xs (k - 1) (map Some ys) = Some p" .
  then show ?case using 3(3) by (simp add: rd_search_def)
qed

section \<open>Code equations for the model's set comprehensions\<close>

lemma col_bad_code [code]:
  "col_bad xs cols (P :: 'q::enum \<Rightarrow> 'f::field poly)
   = set (filter (\<lambda>j. \<exists>q. (cols ! j) q \<noteq> poly (P q) (xs ! j)) [0..<length xs])"
  by (auto simp add: col_bad_def)

lemma slow_path_code [code]:
  "slow_path rd xs k (cols :: ('q::enum \<Rightarrow> 'f::field) list) =
     (if \<forall>q. rd xs k (map (\<lambda>c. c q) cols) \<noteq> None
      then Some (\<lambda>q. fst (the (rd xs k (map (\<lambda>c. c q) cols))),
                 \<Union>(set (map (\<lambda>q. snd (the (rd xs k (map (\<lambda>c. c q) cols)))) Enum.enum)))
      else None)"
  by (simp add: slow_path_def enum_UNIV)

section \<open>Entry points\<close>

text \<open>A vector over the index type, from the list of its coordinates in the order of the
  type's enumeration, and back.\<close>

definition qv :: "integer list \<Rightarrow> 'q::enum \<Rightarrow> gf3329" where
  "qv ys = (\<lambda>q. gfi (the (map_of (zip Enum.enum ys) q)))"

definition qout :: "('q::enum \<Rightarrow> gf3329) \<Rightarrow> integer list" where
  "qout v = map (\<lambda>q. gfo (v q)) Enum.enum"

text \<open>Index types with an executable enumeration: four coordinates for the tests of
  \<open>decode_columns\<close>, and the 768 + 34 = 802 elements of a release share.\<close>

type_synonym q4 = "bool \<times> bool"
type_synonym q25 = "unit + (bool \<times> bool \<times> bool) \<times> (unit + bool)"
type_synonym q802 = "bool \<times> (unit + (bool \<times> bool \<times> bool \<times> bool) \<times> q25)"

lemma card_q802: "CARD(q802) = 802" and card_q4: "CARD(q4) = 4"
  by (simp_all add: card_UNIV_sum)

definition setl :: "integer list \<Rightarrow> nat set" where "setl L = set (map nat_of_integer L)"
definition lset :: "nat set \<Rightarrow> integer list" where "lset S = map integer_of_nat (sorted_list_of_set S)"

text \<open>\<open>decode_columns\<close> for columns of four coordinates: the located set, the points, k, the
  columns, the targets. The result is the values at the targets, coordinate by coordinate,
  and the columns that disagree.\<close>

definition conf_decode_columns4 :: "integer list \<Rightarrow> integer list \<Rightarrow> integer \<Rightarrow> integer list list
    \<Rightarrow> integer list \<Rightarrow> (integer list list \<times> integer list) option" where
  "conf_decode_columns4 L xs k cols ts =
     map_option (\<lambda>(P, bad). (map (\<lambda>q. map (\<lambda>t. gfo (poly (P q) (gfi t))) ts) (Enum.enum :: q4 list), lset bad))
       (decode_columns rd_search (setl L) (map gfi xs) (nat_of_integer k) (map qv cols))"

text \<open>The points of the validators, as in @{thm [source] conf_gf_points_code}.\<close>

definition pts :: "nat \<Rightarrow> gf3329 list" where
  "pts k = (if k \<le> 3328 then gf_points k else [])"

lemma pts_code [code]:
  "pts k = (if k \<le> 3328 then map (\<lambda>i. gfi (integer_of_nat i + 1)) [0..<k] else [])"
  by (simp add: pts_def gf_points_def gfi_point)

fun err_code :: "release_error \<Rightarrow> integer" where
  "err_code Insufficient = 1"
| "err_code InvalidShare = 2"
| "err_code Duplicate = 3"
| "err_code Uncorrectable = 4"
| "err_code InvalidKey = 5"

text \<open>\<open>release_unpacked\<close> at the width of a release share, 768 + 34 = 802 elements. The
  model's \<open>KeyValid\<close> is a predicate on the decoded vector; here it is "the vector is \<open>key\<close>"
  for a vector the test supplies, or true of every vector if none is supplied. The first
  component of the result is 0 for a release and the error's code otherwise.\<close>

definition conf_release_unpacked :: "integer list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list option
    \<Rightarrow> (integer \<times> integer list) list \<Rightarrow> integer \<times> integer list \<times> integer list \<times> integer" where
  "conf_release_unpacked L nv fv key votes =
     (case release_unpacked rd_search (setl L) (pts (nat_of_integer nv)) (nat_of_integer nv) (nat_of_integer fv)
             (\<lambda>v. case key of None \<Rightarrow> True | Some k \<Rightarrow> qout v = k)
             (map (\<lambda>(i, ys). (nat_of_integer i, qv ys)) votes) of
        Inl e \<Rightarrow> (err_code e, [], [], 0)
      | Inr (v, bad, a) \<Rightarrow> (0, qout (v :: q802 \<Rightarrow> gf3329), lset bad, integer_of_nat a))"

definition conf_vote_check :: "integer \<Rightarrow> integer list \<Rightarrow> integer option" where
  "conf_vote_check nv idx = map_option err_code (vote_check (nat_of_integer nv) {} (map (\<lambda>i. (nat_of_integer i, ())) idx))"

definition conf_gs_params :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer option" where
  "conf_gs_params m d a cap = map_option integer_of_nat
     (gs_params (nat_of_integer m) (nat_of_integer d) (nat_of_integer a) (nat_of_integer cap))"

definition conf_smallest_agreement :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer option" where
  "conf_smallest_agreement m d fl s = map_option integer_of_nat
     (smallest_agreement (nat_of_integer m) (nat_of_integer d) (nat_of_integer fl) (nat_of_integer s))"

definition conf_release_stages :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> (integer \<times> integer) list" where
  "conf_release_stages m d fl = map (\<lambda>(s, a). (integer_of_nat s, integer_of_nat a))
     (release_stages (nat_of_integer m) (nat_of_integer d) (nat_of_integer fl))"

definition conf_release_floor :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_release_floor m fv d = integer_of_nat (release_floor (nat_of_integer m) (nat_of_integer fv) (nat_of_integer d))"

export_code conf_decode_columns4 conf_release_unpacked conf_vote_check conf_gs_params
    conf_smallest_agreement conf_release_stages conf_release_floor
  in SML module_name Conf_Release file_prefix conf_release

end
