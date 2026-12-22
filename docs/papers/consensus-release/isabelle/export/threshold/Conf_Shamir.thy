theory Conf_Shamir
  imports Conf_GF3329
begin

text \<open>
  Shamir sharing of @{theory Threshold_MLKEM_Release.Shamir} over GF(3329), with vectors given
  as lists. Each exported function is the model constant applied to arguments built from the
  lists; nothing is restated.
\<close>

text \<open>@{const Poly} is the abstraction function of the polynomial type in generated code; the
  executable list-to-polynomial function is @{const poly_of_list}, which is the same function.\<close>

lemma shamir_eval_code [code]:
  "shamir_eval s cs x = (\<lambda>m. poly (poly_of_list (s m # map (\<lambda>c. c m) cs)) x)"
  by (simp add: shamir_eval_def poly_of_list_def)

definition vec :: "integer list \<Rightarrow> nat \<Rightarrow> gf3329" where
  "vec ys = (\<lambda>m. gfi (ys ! m))"

definition unvec :: "nat \<Rightarrow> (nat \<Rightarrow> gf3329) \<Rightarrow> integer list" where
  "unvec w v = map (\<lambda>m. gfo (v m)) [0..<w]"

text \<open>\<open>conf_shamir_eval s cs x\<close>: the share at the point x of the secret vector s under the
  coefficient vectors cs (all of the width of s).\<close>

definition conf_shamir_eval :: "integer list \<Rightarrow> integer list list \<Rightarrow> integer \<Rightarrow> integer list" where
  "conf_shamir_eval s cs x = unvec (length s) (shamir_eval (vec s) (map vec cs) (gfi x))"

text \<open>The sharing is the evaluation map applied to uniform coefficient lists: the distribution
  @{const shamir_share} is the image of the uniform distribution on lists of d vectors under
  the function that the test runs.\<close>

lemma shamir_share_is_eval_of_uniform:
  fixes s :: "'m::finite \<Rightarrow> 'f::{field,finite}"
  shows "shamir_share xs d s
       = map_spmf (\<lambda>cs. map (shamir_eval s cs) xs) (spmf_of_set {cs. length cs = d})"
  by (simp add: shamir_share_def iid_uniform_lists)

text \<open>The evaluation points of n parties (the model uses them for n \<le> 3328). The model
  writes the points with the abstraction function of the type, which generated code may not
  call; within the range they are the residues of i + 1.\<close>

definition conf_gf_points :: "integer \<Rightarrow> integer list" where
  "conf_gf_points n = (let k = nat_of_integer n in if k \<le> 3328 then map gfo (gf_points k) else [])"

lemma gfi_point: "i < 3328 \<Longrightarrow> gfi (integer_of_nat i + 1) = abs_gf (int i + 1)"
  by (simp add: gfi.abs_eq)

lemma conf_gf_points_code [code]:
  "conf_gf_points n = (let k = nat_of_integer n in
     if k \<le> 3328 then map (\<lambda>i. gfo (gfi (integer_of_nat i + 1))) [0..<k] else [])"
  by (simp add: conf_gf_points_def Let_def gf_points_def gfi_point)

export_code conf_gf_points conf_gf_add conf_gf_sub conf_gf_mul conf_gf_neg conf_gf_inv conf_gf_pow conf_shamir_eval
  in SML module_name Conf_Threshold file_prefix conf_threshold

end
