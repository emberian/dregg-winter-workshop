theory Conf_GF3329
  imports
    "Threshold_MLKEM_Release.GF3329"
    "HOL-Library.Code_Target_Numeral"
    "HOL-Library.Power_By_Squaring"
begin

text \<open>
  Code generation for the field type \<open>gf3329\<close> of @{theory Threshold_MLKEM_Release.GF3329}. The
  arithmetic is the lifted arithmetic of the type itself; the only definition that is not
  executable as written is the inverse (a definite description), for which the code equation
  below is proved: the inverse is the power 3327.
\<close>

instantiation gf3329 :: equal
begin
lift_definition equal_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

lemma rep_gf_power: "rep_gf (x ^ n) = rep_gf x ^ n mod 3329"
  by (induction n) (simp_all add: one_gf3329.rep_eq times_gf3329.rep_eq mod_simps)

lemma fermat_3329_list: "list_all (\<lambda>x. x ^ 3328 mod 3329 = (1 :: int)) [1..3328]"
  by eval

lemma fermat_3329: "x \<in> {1..<3329} \<Longrightarrow> x ^ 3328 mod 3329 = (1 :: int)"
  using fermat_3329_list by (simp add: list_all_iff)

lemma gf_power_3328:
  assumes "(x :: gf3329) \<noteq> 0"
  shows "x ^ 3328 = 1"
proof -
  have r: "rep_gf x \<in> {0..<3329}" by (rule rep_gf)
  have "rep_gf x \<noteq> 0" using assms by (metis rep_gf_inject zero_gf3329.rep_eq)
  then have "rep_gf x \<in> {1..<3329}" using r by auto
  then have "rep_gf (x ^ 3328) = rep_gf 1"
    by (simp add: rep_gf_power fermat_3329 one_gf3329.rep_eq)
  then show ?thesis by (simp only: rep_gf_inject)
qed

lemma gf_inverse_power: "inverse (x :: gf3329) = x ^ 3327"
proof (cases "x = 0")
  case True
  then show ?thesis by simp
next
  case False
  have "x * x ^ 3327 = x ^ 3328" by (simp add: power_Suc[symmetric] del: power_Suc)
  then have "x * x ^ 3327 = 1" using gf_power_3328[OF False] by simp
  then show ?thesis by (rule inverse_unique)
qed

text \<open>The same power by repeated squaring, so that an inverse costs about twenty products.\<close>

lemma gf_inverse_code [code]: "inverse (x :: gf3329) = efficient_funpow (*) 1 x 3327"
  by (simp add: gf_inverse_power power_by_squaring)

text \<open>The boundary with the test driver: residues as target-language integers.\<close>

lift_definition gfi :: "integer \<Rightarrow> gf3329" is "\<lambda>i. int_of_integer i mod 3329" by simp

definition gfo :: "gf3329 \<Rightarrow> integer" where "gfo x = integer_of_int (rep_gf x)"

lemma gfi_gfo [simp]: "gfi (gfo x) = x"
proof -
  have "rep_gf x \<in> {0..<3329}" by (rule rep_gf)
  then have "rep_gf (gfi (gfo x)) = rep_gf x" by (simp add: gfo_def gfi.rep_eq)
  then show ?thesis by (simp only: rep_gf_inject)
qed

definition conf_gf_add :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_gf_add a b = gfo (gfi a + gfi b)"
definition conf_gf_sub :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_gf_sub a b = gfo (gfi a - gfi b)"
definition conf_gf_mul :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_gf_mul a b = gfo (gfi a * gfi b)"
definition conf_gf_neg :: "integer \<Rightarrow> integer" where "conf_gf_neg a = gfo (- gfi a)"
definition conf_gf_inv :: "integer \<Rightarrow> integer" where "conf_gf_inv a = gfo (inverse (gfi a))"
definition conf_gf_pow :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_gf_pow a e = gfo (gfi a ^ nat_of_integer e)"

end
