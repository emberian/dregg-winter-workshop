theory Route_M_Late_RO_Instance
  imports Route_M_Late_RO_Key Instances
begin

text \<open>
  An instance of \<open>route_m_ro\<close>: three members over GF(3329), threshold two, no member
  corrupted from the start, one honest order, trivial primitives on the unit type. It shows
  that the locale's assumptions are consistent. The premises of \<open>lro_secure\<close> are satisfiable
  too: the three stages below are lossless, each asks one pad query, stage 1 also corrupts
  member 0, stage 2 outputs at most two orders, and the theorem applies to them with
  \<open>\<delta>\<close> = 1 (the instance has a single KEM key).
\<close>

interpretation ex_route_m_ro: route_m_ro "\<lambda>i. abs_gf (int i + 1)" 3 2
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit \<times> (unit \<Rightarrow> gf3329)) \<times> unit list. ()"
  "{}" 1
  by unfold_locales auto

definition ro_A1 :: "(nat \<Rightarrow> unit)
    \<Rightarrow> (((nat \<Rightarrow> unit) \<times> (nat \<Rightarrow> unit \<Rightarrow> gf3329) \<times> (nat \<Rightarrow> unit \<Rightarrow> gf3329) \<times> (nat \<Rightarrow> unit)) \<times> unit,
        (unit, unit) sumq, (unit \<Rightarrow> gf3329, unit) sumr) gpv" where
  "ro_A1 pks = Pause (PadQ () () 0) (\<lambda>_. Pause (CorQ 0) (\<lambda>_. Done (((\<lambda>_. ()), (\<lambda>_ _. 0), (\<lambda>_ _. 0), (\<lambda>_. ())), ())))"

definition ro_A2 :: "unit \<Rightarrow> (unit \<times> (unit \<Rightarrow> gf3329), unit, unit \<Rightarrow> gf3329) order list
    \<Rightarrow> ((unit \<times> (unit \<Rightarrow> gf3329), unit, unit \<Rightarrow> gf3329) order list \<times> unit,
        (unit, unit) sumq, (unit \<Rightarrow> gf3329, unit) sumr) gpv" where
  "ro_A2 s os = Pause (PadQ () () 1) (\<lambda>_. Done (take 2 os, ()))"

definition ro_A3 :: "unit \<Rightarrow> (nat \<times> (unit \<Rightarrow> gf3329)) list option
    \<Rightarrow> (bool, (unit, unit) sumq, (unit \<Rightarrow> gf3329, unit) sumr) gpv" where
  "ro_A3 s r = Pause (PadQ () () 0) (\<lambda>_. Done True)"

lemma ro_premises:
  "lossless_gpv \<I>_full (ro_A1 pks)" "lossless_gpv \<I>_full (ro_A2 s os)" "lossless_gpv \<I>_full (ro_A3 s2 r)"
  "interaction_bounded_by' is_padq (ro_A1 pks) 1" "interaction_bounded_by' is_padq (ro_A2 s os) 1"
  "interaction_bounded_by' is_padq (ro_A3 s2 r) 1"
  "spmf (return_spmf ()) k \<le> 1"
  by (simp_all add: ro_A1_def ro_A2_def ro_A3_def one_enat_def zero_enat_def)

lemma ro_batch: "(bt, s2) \<in> results_gpv \<I>_full (ro_A2 s os) \<Longrightarrow> length bt \<le> 2"
  by (auto simp add: ro_A2_def)

schematic_goal ro_bound: "ex_route_m_ro.lro_adv ro_A1 ro_A2 ro_A3 \<le> ?B"
  by (rule ex_route_m_ro.lro_secure) (rule ro_premises ro_batch | assumption)+

end
