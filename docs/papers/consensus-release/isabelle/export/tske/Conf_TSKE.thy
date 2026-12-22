theory Conf_TSKE
  imports
    Conf_Zq
    "TSKE_Release.TSKE_Signs"
    "TSKE_Release.TSKE_Dealers"
    "TSKE_Release.TSKE_Verify"
    "TSKE_Release.TSKE_Avail"
    "HOL-Library.Function_Algebras"
    "HOL-Library.Numeral_Type"
    "HOL-Library.Code_Cardinality"
begin

text \<open>
  Definitions of session TSKE_Release, run at the field @{typ zq} of the code: the dealer
  count, the choice of signs, the fingerprint of a share, and the key that 2f + 1 shares
  determine.
\<close>

section \<open>The dealer count\<close>

definition conf_privacy_threshold :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_privacy_threshold f D = integer_of_nat (privacy_threshold (nat_of_integer f) (nat_of_integer D))"

section \<open>The choice of signs\<close>

lemma ssum_code [code]: "ssum D eps x = fold (\<lambda>j a. a + sg (eps j) (x j)) [0..<D] 0"
  by (induction D) (simp_all add: ssum_Suc)

text \<open>The first candidate that passes is found by trying them in order.\<close>

lemma (in signed_generation) chosen_find:
  "chosen M D N eps x y = List.find (passes M D eps x y) [0..<N]"
proof (cases "List.find (passes M D eps x y) [0..<N]")
  case None
  then have "\<not> (\<exists>c<N. passes M D eps x y c)" by (auto simp add: find_None_iff)
  then show ?thesis using None by (simp add: chosen_def)
next
  case (Some c)
  then obtain i where i: "i < length [0..<N]" "passes M D eps x y ([0..<N] ! i)" "c = [0..<N] ! i"
    and before: "\<forall>j<i. \<not> passes M D eps x y ([0..<N] ! j)"
    unfolding find_Some_iff by blast
  have ci: "c = i" and cN: "c < N" using i by simp_all
  have pc: "passes M D eps x y c" using i by simp
  have first: "\<not> passes M D eps x y j" if "j < c" for j
  proof -
    have "j < i" using that ci by simp
    moreover have "[0..<N] ! j = j" using that cN by simp
    ultimately show ?thesis using before by fastforce
  qed
  have "(LEAST c. c < N \<and> passes M D eps x y c) = c"
  proof (rule Least_equality)
    show "c < N \<and> passes M D eps x y c" using cN pc by simp
  next
    fix y' assume "y' < N \<and> passes M D eps x y y'"
    then show "c \<le> y'" using first[of y'] by (cases "y' < c") auto
  qed
  moreover have "\<exists>c<N. passes M D eps x y c" using cN pc by blast
  ultimately show ?thesis using Some by (simp add: chosen_def)
qed

text \<open>
  The model leaves the projection and the test \<open>small\<close> as parameters. The code publishes each
  dealer's projection, a vector of \<open>rows\<close> integers, and accepts a candidate if the signed sum of
  those vectors, reduced modulo q to representatives in (-q/2, q/2], has squared norm at most
  \<open>bound\<close>. So the instance run against the code is: a contribution is its published vector,
  the projection is the vector itself, and \<open>small\<close> is that norm test.
\<close>

definition centre :: "int \<Rightarrow> int \<Rightarrow> int" where
  "centre q a = (let r = a mod q in if r > q div 2 then r - q else r)"

definition norm_small :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> bool" where
  "norm_small nr q bound v \<longleftrightarrow> sum_list (map (\<lambda>r. centre q (v r) * centre q (v r)) [0..<nr]) \<le> bound"

interpretation conf_signs: signed_generation "return_pmf ()"
  "\<lambda>_ (xy :: (nat \<Rightarrow> int) \<times> (nat \<Rightarrow> int)). norm_small nr q bound (fst xy + snd xy)"
  "\<lambda>xy. norm_small nr q bound (fst xy + snd xy)" 0
  "\<lambda>_ x y. x + y" "norm_small nr q bound"
  for nr q bound
  by unfold_locales (simp_all add: algebra_simps)

definition conf_passes :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> bool" where
  "conf_passes nr q bound D eps v c
     = signed_generation.passes (\<lambda>(_ :: unit) x y. x + y) (norm_small nr q bound) () D eps v (\<lambda>_. 0) c"

definition conf_chosen :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> nat option" where
  "conf_chosen nr q bound D N eps v
     = signed_generation.chosen (\<lambda>(_ :: unit) x y. x + y) (norm_small nr q bound) () D N eps v (\<lambda>_. 0)"

lemma conf_passes_code [code]:
  "conf_passes nr q bound D eps v c = norm_small nr q bound (ssum D (eps c) v)"
  by (simp add: conf_passes_def conf_signs.passes_def)

lemma conf_chosen_code [code]:
  "conf_chosen nr q bound D N eps v = List.find (conf_passes nr q bound D eps v) [0..<N]"
  by (simp add: conf_chosen_def conf_signs.chosen_find conf_passes_def[abs_def])

text \<open>Entry points. \<open>epss ! c ! j\<close>: dealer j enters with a plus under candidate c.
  \<open>vs ! j\<close>: the published projection of dealer j.\<close>

definition conf_ssum :: "bool list \<Rightarrow> integer list \<Rightarrow> integer" where
  "conf_ssum eps xs = integer_of_int (ssum (length xs) (\<lambda>j. eps ! j) (\<lambda>j. int_of_integer (xs ! j)))"

definition sign_args :: "bool list list \<Rightarrow> integer list list \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<times> (nat \<Rightarrow> nat \<Rightarrow> int)" where
  "sign_args epss vs = ((\<lambda>c j. epss ! c ! j), (\<lambda>j r. int_of_integer (vs ! j ! r)))"

definition conf_sign_passes :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool list list \<Rightarrow> integer list list \<Rightarrow> bool list" where
  "conf_sign_passes nr q bound epss vs = (case sign_args epss vs of (eps, v) \<Rightarrow>
     map (conf_passes (nat_of_integer nr) (int_of_integer q) (int_of_integer bound) (length vs) eps v) [0..<length epss])"

definition conf_sign_chosen :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool list list \<Rightarrow> integer list list \<Rightarrow> integer option" where
  "conf_sign_chosen nr q bound epss vs = (case sign_args epss vs of (eps, v) \<Rightarrow>
     map_option integer_of_nat
       (conf_chosen (nat_of_integer nr) (int_of_integer q) (int_of_integer bound) (length vs) (length epss) eps v))"

section \<open>The fingerprint of a share\<close>

lemma dot_code [code]: "dot w x = sum_list (map (\<lambda>c. w c * x c) (Enum.enum :: 'c::enum list))"
  by (simp add: dot_def sum_list_distinct_conv_sum_set enum_distinct enum_UNIV)

text \<open>A vector over a finite index type from the list of its entries in the order of the
  type's enumeration.\<close>

definition index_of :: "'a::finite bit0 \<Rightarrow> nat" where
  "index_of c = nat (Rep_bit0 c)"

definition vecl :: "integer list \<Rightarrow> 'a::finite bit0 \<Rightarrow> zq" where
  "vecl ys = (\<lambda>c. zqi (ys ! index_of c))"

definition unvecl :: "('c::enum \<Rightarrow> zq) \<Rightarrow> integer list" where
  "unvecl v = map (\<lambda>c. zqo (v c)) Enum.enum"

text \<open>The code's sizes: a share has 1024 coordinates and a fingerprint has 8 rows. The weights are
  given as 8 rows of 1024 weights.\<close>

type_synonym coord = 1024
type_synonym fprow = 8

definition rows_of :: "integer list list \<Rightarrow> fprow \<Rightarrow> coord \<Rightarrow> zq" where
  "rows_of ws = (\<lambda>a. vecl (ws ! index_of a))"

definition conf_dot :: "integer list \<Rightarrow> integer list \<Rightarrow> integer" where
  "conf_dot w x = zqo (dot (vecl w :: coord \<Rightarrow> zq) (vecl x))"

definition conf_fpr :: "integer list list \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list" where
  "conf_fpr ws xs ms = unvecl (fpr (rows_of ws) (vecl xs) (vecl ms))"

declare route_f.mask_of_def [code]

definition conf_mask_of :: "integer list list \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list" where
  "conf_mask_of ws fs xs = unvecl (route_f.mask_of (rows_of ws) (vecl fs) (vecl xs))"

text \<open>The coefficients of a published polynomial \<open><w, P(Y)>\<close> (TSKE_DKG): w is a functional on
  all the coordinates a dealer shares, 2320 of them for one slot and one projection pass.\<close>

type_synonym allcoord = 2320

definition conf_fp :: "integer list \<Rightarrow> integer list \<Rightarrow> integer list list \<Rightarrow> integer list" where
  "conf_fp w s cs = map zqo (fp (vecl w :: allcoord \<Rightarrow> zq) (vecl s) (map vecl cs))"

section \<open>The key that 2f + 1 shares determine\<close>

lemma shamir_eval_code [code]:
  "shamir_eval s cs x = (\<lambda>m. poly (poly_of_list (s m # map (\<lambda>c. c m) cs)) x)"
  by (simp add: shamir_eval_def poly_of_list_def)

text \<open>\<open>rebuild\<close> is a definite description. A value s together with coefficients that explain
  the shares is the model's value: \<open>rebuild_witness\<close>. The exported test checks the premises for
  one coordinate (the model's sharing is coordinate by coordinate, so a vector is rebuilt by
  rebuilding each coordinate).\<close>

lemma rebuild_witness:
  fixes s :: "'m \<Rightarrow> 'f::field"
  assumes "distinct ps" "length ps = Suc d" "length cs = d" "map (shamir_eval s cs) ps = v"
  shows "rebuild d ps v = s"
  using rebuild_shares[OF assms(1,2,3), of s] assms(4) by simp

definition scalar :: "integer \<Rightarrow> unit \<Rightarrow> zq" where "scalar y = (\<lambda>_. zqi y)"

definition conf_rebuild_ok :: "integer \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer \<Rightarrow> integer list \<Rightarrow> bool" where
  "conf_rebuild_ok d ps vs s cs \<longleftrightarrow>
     distinct (map zqi ps) \<and> length ps = Suc (nat_of_integer d) \<and> length cs = nat_of_integer d
     \<and> map (shamir_eval (scalar s) (map scalar cs)) (map zqi ps) = map scalar vs"

lemma conf_rebuild_ok_rebuild:
  "conf_rebuild_ok d ps vs s cs \<Longrightarrow> rebuild (nat_of_integer d) (map zqi ps) (map scalar vs) = scalar s"
  unfolding conf_rebuild_ok_def by (intro rebuild_witness[where cs="map scalar cs"]) simp_all

definition conf_zq_shamir_eval :: "integer \<Rightarrow> integer list \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_zq_shamir_eval s cs x = zqo (shamir_eval (scalar s) (map scalar cs) (zqi x) ())"

export_code conf_zq_add conf_zq_sub conf_zq_mul conf_zq_neg conf_zq_inv conf_zq_pow
    conf_privacy_threshold conf_ssum conf_sign_passes conf_sign_chosen
    conf_dot conf_fpr conf_mask_of conf_fp conf_rebuild_ok conf_zq_shamir_eval
  in SML module_name Conf_TSKE file_prefix conf_tske

end
