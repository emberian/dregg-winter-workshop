theory Secrecy_Adaptive_Instance
  imports Secrecy_Adaptive_GGM "Threshold_MLKEM_Release.GF3329"
begin

text \<open>
  The assumptions of locales \<open>secrecy_adaptive_ind\<close> and \<open>secrecy_adaptive_ggm\<close> are
  consistent (each is an instance of \<open>secrecy_adaptive\<close>). The instance is a two-of-two
  policy over GF(3329) with nothing opened at the start, so the opening oracle grants one atom
  and refuses the other; the KEM, the body and the header are trivial functions on the unit
  type, as in theory \<open>Instances\<close>.

  The premises of the theorem are satisfiable too: the two stages below each ask one
  derivation point and one pad point, stage 1 also asks to open an atom, and the theorem
  applies to them with \<open>\<delta>\<close> = 1 (the instance has a single KEM key).
\<close>

text \<open>The sharing over these 3328 points is the interpretation \<open>tk_sharing\<close> of theory Tickets.\<close>

interpretation ex_late: secrecy_adaptive_ind "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: bool). ()"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2)


definition late_A0 :: "(bool \<Rightarrow> unit) \<Rightarrow> (bool \<Rightarrow> unit option)
    \<Rightarrow> (unit \<times> unit \<times> unit \<times> unit, (unit, unit, unit \<Rightarrow> gf3329, bool) aquery,
        (unit \<Rightarrow> gf3329, (nat list \<Rightarrow> (unit \<Rightarrow> gf3329) list) \<times> (nat list \<Rightarrow> unit) \<times> unit, unit) aresp) gpv" where
  "late_A0 P os = Pause (QDer (\<lambda>_. 0) ()) (\<lambda>_. Pause (QPad () () [0]) (\<lambda>_. Done ((), (), (), ())))"

definition late_A1 :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit
    \<Rightarrow> (bool, (unit, unit, unit \<Rightarrow> gf3329, bool) aquery,
        (unit \<Rightarrow> gf3329, (nat list \<Rightarrow> (unit \<Rightarrow> gf3329) list) \<times> (nat list \<Rightarrow> unit) \<times> unit, unit) aresp) gpv" where
  "late_A1 st ct = Pause (QOpen False) (\<lambda>_. Pause (QPad () () [0]) (\<lambda>_. Pause (QDer (\<lambda>_. 0) ()) (\<lambda>_. Done True)))"

lemma late_premises:
  "lossless_gpv \<I>_full (late_A1 st ct)"
  "interaction_bounded_by' is_der (late_A0 P os) 1" "interaction_bounded_by' is_der (late_A1 st ct) 1"
  "interaction_bounded_by' is_pad (late_A0 P os) 1" "interaction_bounded_by' is_pad (late_A1 st ct) 1"
  "spmf (return_spmf ()) k \<le> 1"
  by (simp_all add: late_A0_def late_A1_def one_enat_def zero_enat_def)

lemma late_bound:
  "ex_late.A.adaptive_adv late_A0 late_A1
     \<le> (\<Sum>i<length (leaf_paths (Gate 2 [Atom False, Atom True])). ex_late.ileaf (1 + 1) 1 i late_A0 late_A1)
       + 2 * (real (1 + 1) / real CARD(unit \<Rightarrow> gf3329))
       + ex_late.aead_adv (ex_late.A.aead_redA1 late_A0) (ex_late.A.aead_redA2 late_A1)"
  by (rule ex_late.adaptive_secrecy_ind) (rule late_premises)+


text \<open>The tree instance: the same policy, both atoms in one tree, at the two children of the
  root. An opening query is a seed or a node; the root covers both atoms, so asking for it is
  refused.\<close>

interpretation ex_late_ggm: secrecy_adaptive_ggm "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: bool). ()"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "return_spmf ()" "\<lambda>(_ :: unit). ((), ())" "\<lambda>(_ :: bool) (_ :: unit). ()"
  1 "\<lambda>(_ :: bool). Some 0" "\<lambda>a. [a]" "[]"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2)

lemma late_root_covers: "ex_late_ggm.gcov (QNode 0 []) = UNIV"
  by (auto simp add: ex_late_ggm.gcov_def)


text \<open>The same with labelled keys.\<close>

interpretation ex_late_lab: secrecy_adaptive_lab "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: unit). ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: bool). ((), ())"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "return_spmf ()" "\<lambda>(_ :: unit). ((), ())" "\<lambda>(_ :: bool) (_ :: unit). ()"
  1 "\<lambda>(_ :: bool). Some 0" "\<lambda>a. [a]" "[]" "return_spmf ()"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2)

end
