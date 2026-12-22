theory Round_Joint_Release_Instance
  imports Round_Joint_Release Round_Joint_Instance
begin

text \<open>
  The release theorem for the instance \<open>ex_joint\<close> of theory \<open>Round_Joint_Instance\<close> (four
  validators, two values, \<open>spent\<close>; here with three rounds that have a round key), for an adversary that asks one
  key-hash query, one pad-hash query and one tag-hash query before any layer exists, then
  corrupts a validator and asks for the challenge. It meets the premises with one query of
  each kind per layer.
\<close>

definition exA where
  "exA = Pause (JKey 0 0 (\<lambda>_ :: unit. 0 :: gf3329)) (\<lambda>_. Pause (JPad 0 1 True) (\<lambda>_.
     Pause (JTag 0 0 1 (\<lambda>_ :: unit. 0 :: gf3329)) (\<lambda>_. Pause (JP (PStep (Corrupt 3))) (\<lambda>_.
       Pause (JP (PChallenge True)) (\<lambda>_. Done True)))))"

text \<open>The same instance with three rounds that have a round key.\<close>

interpretation exr: round_joint "return_spmf ((), \<lambda>_ :: unit. 0 :: gf3329)"
  "\<lambda>_ :: unit. return_spmf ((), ())" "\<lambda>(_ :: unit) (_ :: unit \<Rightarrow> gf3329) (_ :: unit). Some ()" "return_spmf ()"
  1 1 "shamir_share (gf_points 4) 1" "[False, True]" "\<lambda>j. gf_points 4 ! j"
  3 True "hinit :: bool tstate \<times> (nat \<times> nat \<times> bool) set"
  "\<lambda>_ _ (_ :: unit list) _ (_ :: unit). 0" "\<lambda>j. gf_points 4 ! j"
  "\<lambda>(k :: bool) (m :: (unit \<Rightarrow> gf3329) option). (k, m)" True
  by (rule ex_round_joint)

schematic_goal ex_release_bound: "exr.rk_adv exA \<le> ?rhs"
  by (rule exr.round_key_release_bound[where qp = 1 and qt = 1 and qk = 1])
     (simp_all add: exA_def one_enat_def zero_enat_def)

end
