theory Leaf_Instances
  imports Instances Leaf_Hiding_GGM Cascade_Layer
begin

text \<open>
  The locales of theories Leaf_Hiding, Leaf_Hiding_GGM, Recipient_CCA, Mixer_CCA and Cascade_Layer have instances. As in theory Instances
  the field is GF(3329) and the primitives are trivial functions. For \<open>secrecy_leaf\<close>: a
  two-of-two policy, the second member corrupted with a key of its own, z a bit.
\<close>

interpretation ex_leaf: secrecy_leaf "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_ :: unit. ()" "\<lambda>_ :: unit \<times> bool. ()"
  "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{True}" "{True}"
  "\<lambda>(_ :: unit) (_ :: bool). ((), ())"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>_ :: bool. ()"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2 pair_spmf_alt_def)

text \<open>The same with the member's seed from a tree of depth two, as in \<open>ex_ggm\<close>.\<close>

interpretation ex_leaf_ggm: secrecy_leaf_ggm "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_ :: unit. ()" "\<lambda>_ :: unit \<times> bool. ()"
  "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{True}" "{True}"
  "\<lambda>(_ :: unit) (_ :: bool). ((), ())"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>_ :: bool. ()"
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: bool) (_ :: unit). ((), False)"
  "[spine [True, False] (Tip False)]" "[True]"
  by (unfold_locales; auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2 pair_spmf_alt_def)

interpretation ex_recipient_cca: recipient_cca
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit). ()" "\<lambda>(_ :: unit) (_ :: unit) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>(_ :: unit) (_ :: unit) (b :: unit). b"
  by unfold_locales (simp_all add: UNIV_unit spmf_of_set_singleton)

interpretation ex_mixer: mixer
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit). ()" "\<lambda>(_ :: unit) (_ :: unit) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>(_ :: unit) (_ :: unit) (b :: unit). b" "\<lambda>_ :: unit. ()" "()" "\<lambda>m :: unit. m"
  by unfold_locales simp

interpretation ex_cascade: cascade_layer
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit). ()" "\<lambda>(_ :: unit) (_ :: unit) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>(_ :: unit) (_ :: unit) (b :: unit). b" "\<lambda>_ :: unit. ()" "()" "\<lambda>m :: unit. m"
  "return_spmf ()" "\<lambda>(_ :: unit) (_ :: unit). ((), (), ())" "return_spmf ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit) (_ :: unit). ()"
  by (unfold_locales; simp add: UNIV_unit spmf_of_set_singleton)

end
