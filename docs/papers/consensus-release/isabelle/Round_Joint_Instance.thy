theory Round_Joint_Instance
  imports Round_Joint
begin

text \<open>
  An instance of locale \<open>round_joint\<close>: four validators (f = 1), slot keys shared by Shamir's
  scheme of degree 1 over GF(3329) with a trivial KEM, the two values of a bit as slots, the
  slot of \<open>True\<close> challenged, two rounds with a round key, the height started in the initial
  state (no seat corrupted when the pads were granted), dealers named by their points, a
  payload sealed by pairing it with the key.
\<close>

interpretation exj_keys: gf3329_release "return_spmf ((), \<lambda>_ :: unit. 0 :: gf3329)"
  "\<lambda>_ :: unit. return_spmf ((), ())" "\<lambda>(_ :: unit) (_ :: unit \<Rightarrow> gf3329) (_ :: unit). Some ()" "return_spmf ()"
  4 1 "[False, True]"
  by unfold_locales simp_all

lemma ex_round_joint:
  "round_joint (return_spmf ((), \<lambda>_ :: unit. 0 :: gf3329))
     1 1 (shamir_share (gf_points 4) 1) [False, True] (\<lambda>j. gf_points 4 ! j)
     (hinit :: bool tstate \<times> (nat \<times> nat \<times> bool) set) (\<lambda>j. gf_points 4 ! j)"
proof -
  have T: "threshold_release (return_spmf ((), \<lambda>_ :: unit. 0 :: gf3329))
      (3 * 1 + 1) 1 (shamir_share (gf_points 4) 1) [False, True]"
    using exj_keys.threshold_release_axioms by simp
  have R: "round_pad (\<lambda>j. gf_points 4 ! j) (3 * 1 + 1) (2 * 1 + 1)"
    using ex_round_pad.round_pad_axioms by simp
  have I: "inj_on (\<lambda>j. gf_points 4 ! j) {..<3 * 1 + 1}"
    using inj_on_nth[OF gf_points(1)[of 4], of "{..<4}"] gf_points(3)[of 4] by simp
  show ?thesis
    by (intro round_joint.intro T R round_joint_axioms.intro I) (simp_all add: execution.reach_init)
qed

interpretation ex_joint: round_joint "return_spmf ((), \<lambda>_ :: unit. 0 :: gf3329)"
  "\<lambda>_ :: unit. return_spmf ((), ())" "\<lambda>(_ :: unit) (_ :: unit \<Rightarrow> gf3329) (_ :: unit). Some ()" "return_spmf ()"
  1 1 "shamir_share (gf_points 4) 1" "[False, True]" "\<lambda>j. gf_points 4 ! j"
  2 True "hinit :: bool tstate \<times> (nat \<times> nat \<times> bool) set"
  "\<lambda>_ _ (_ :: unit list) _ (_ :: unit). 0" "\<lambda>j. gf_points 4 ! j"
  "\<lambda>(k :: bool) (m :: (unit \<Rightarrow> gf3329) option). (k, m)" True
  by (rule ex_round_joint)

text \<open>The theorem for the instance, for every adversary.\<close>

lemma "ex_joint.rk_adv A \<le> ex_joint.layer_hop True A + ex_joint.layer_hop False A
     + 2 * exj_keys.cca_adv (exj_keys.release_reduction (ex_joint.inn.couple True (ex_joint.sim True A)))"
  using ex_joint.round_key_release[of A] by simp

end
