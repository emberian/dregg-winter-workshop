theory Route_M_Tags_Instance
  imports Route_M_Tags Instances
begin

text \<open>An instance of \<open>route_m_tags\<close>: three members over GF(3329), threshold two, member 2
  corrupted, one honest order per tag, two tags, an adversary that passes the orders through.
  It shows that the locale's assumptions are consistent.\<close>

interpretation ex_route_m_tags: route_m_tags "\<lambda>i. abs_gf (int i + 1)" 3 2
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit \<times> (unit \<Rightarrow> gf3329)) \<times> unit list. ()" "\<lambda>(_ :: unit) (_ :: unit \<times> nat) (_ :: unit). (0 :: gf3329)"
  "{2}" 1
  2 "\<lambda>_ :: nat \<Rightarrow> nat \<Rightarrow> unit. return_spmf ()"
  "\<lambda>(_ :: nat) (_ :: unit). return_spmf (((\<lambda>_. ()), (\<lambda>_ _. 0), (\<lambda>_ _. 0), (\<lambda>_. ())), ())"
  "\<lambda>(_ :: nat) (_ :: unit) (os :: (unit \<times> (unit \<Rightarrow> gf3329), unit, unit \<Rightarrow> gf3329) order list). return_spmf (os, ())"
  "\<lambda>(_ :: nat) (_ :: unit) (_ :: (unit \<Rightarrow> gf3329) list option). return_spmf ()"
  "\<lambda>_ :: unit. return_spmf True"
  by unfold_locales

end
