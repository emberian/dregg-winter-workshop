theory Route_M_Code_Instance
  imports Route_M_Code Instances
begin

text \<open>An instance of \<open>route_m_code\<close>: three members over GF(3329), threshold two, member 2
  corrupted, one honest order, tag paths of two bits, trivial primitives. It shows that the
  locale's assumptions are consistent.\<close>

interpretation ex_route_m_code: route_m_code "\<lambda>i. abs_gf (int i + 1)" 3 2
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit \<times> (unit \<Rightarrow> gf3329)) \<times> unit list. ()" "\<lambda>(_ :: unit) (_ :: unit \<times> nat) (_ :: unit). (0 :: gf3329)"
  "{2}" 1
  "return_spmf ()" "\<lambda>_ :: unit. ((), ())" "return_spmf ()" "\<lambda>(_ :: nat) (_ :: unit). ((), ())"
  "\<lambda>_ :: unit. ()"
  "\<lambda>(_ :: unit) (_ :: (unit \<times> (unit \<Rightarrow> gf3329), unit, unit \<Rightarrow> gf3329) order list \<times> (unit \<Rightarrow> gf3329)). ()"
  "\<lambda>_ :: nat. [False, True]"
  "return_spmf ()" "\<lambda>_ :: unit. ((\<lambda>_ :: unit. (0 :: gf3329)), [\<lambda>_ :: unit. (0 :: gf3329)])"
  by unfold_locales (simp_all add: gf_pt_nz)

end
