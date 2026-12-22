theory Route_M_Late_Instance
  imports Route_M_Late Instances
begin

text \<open>An instance of \<open>route_m_late\<close>: three members over GF(3329), threshold two, no member
  corrupted from the start, one honest order. It shows that the locale's assumptions are
  consistent; and one member may be corrupted late, so the sum of \<open>late_secure\<close> has more than
  one term.\<close>

interpretation ex_route_m_late: route_m_late "\<lambda>i. abs_gf (int i + 1)" 3 2
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit \<times> (unit \<Rightarrow> gf3329)) \<times> unit list. ()" "\<lambda>(_ :: unit) (_ :: unit \<times> nat) (_ :: unit). (0 :: gf3329)"
  "{}" 1
  by unfold_locales auto

lemma ex_late_sets: "{0} \<in> ex_route_m_late.adm" "{1} \<in> ex_route_m_late.adm" "{} \<in> ex_route_m_late.adm"
  by (simp_all add: ex_route_m_late.adm_def)

end
