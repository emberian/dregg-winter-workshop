theory Instances
  imports Scheme Secrecy_GGM Linear_Release Route_M Framing_GGM Modes "Threshold_MLKEM_Release.GF3329"
begin

text \<open>
  The locale assumptions are consistent: each locale has an instance. The field is GF(3329)
  with the points 1, 2, ..., 3328; the KEM, mask, body and hash are trivial functions on the
  unit type, which is enough to show that no assumption is contradictory. (The code's field
  GF(2^16) is not constructed in Isabelle here.)
\<close>

lemma gf_pt_inj: "inj_on (\<lambda>i. abs_gf (int i + 1)) {..<3328}"
  using gf_points(1)[of 3328] by (simp add: gf_points_def distinct_map lessThan_atLeast0)

lemma gf_pt_nz: "i < 3328 \<Longrightarrow> abs_gf (int i + 1) \<noteq> 0"
  using gf_points(2)[of 3328] by (force simp add: gf_points_def)

interpretation gf_sharing: formula_sharing "\<lambda>i. abs_gf (int i + 1)" 3328
  by unfold_locales (rule gf_pt_inj, rule gf_pt_nz)

interpretation ex_construction: construction_a "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _. []" "\<lambda>_ _ _. ()" "\<lambda>_ _. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x" "\<lambda>_ _ _ w. w"
  "\<lambda>_ _ (m :: unit). m" "\<lambda>_ _ b. (Inr b :: unit + unit)"
  by unfold_locales simp

interpretation ex_secrecy: secrecy_rom "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 1 [Atom ()]" "[()]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate)

text \<open>A policy with a rogue atom: two of two, the second member is corrupted and registers its
  own key. The opened set (the rogue atom alone) does not satisfy the formula.\<close>

interpretation ex_rogue: secrecy_rom "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{True}" "{True}" "\<lambda>(_ :: unit) (_ :: bool). ()"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2)

interpretation ex_scheme: scheme "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 1 [Atom ()]" "[()]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>_ _ _. []" "\<lambda>_ _ _. ()" "\<lambda>_ _. ()" "\<lambda>_ _ _ w. w" "\<lambda>_ _ b. (Inr b :: unit + unit)"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate)

text \<open>One member whose atom sits at depth two of its tree; the two siblings on the way are
  cuts (its state after puncturing the atom's tag).\<close>

interpretation ex_ggm: secrecy_ggm "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 1 [Atom ()]" "[()]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "[spine [True, False] (Tip ())]" "[]"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate)

text \<open>Linear release: three members, threshold two, over GF(3329); and a batch model.\<close>

interpretation ex_linear: linear_release "\<lambda>i. abs_gf (int i + 1)" 3 2
  by unfold_locales (simp add: gf_pt_nz)

interpretation ex_batch: linear_batch 3 "\<lambda>(_ :: unit \<times> unit list). ()"
  "\<lambda>(_ :: unit) (_ :: unit) (_ :: nat) (s :: nat). s" "\<lambda>_ _ _ w. w"
  by unfold_locales simp

text \<open>Route M as a game: three members over GF(3329), threshold two, member 2 corrupted, one
  honest order.\<close>

interpretation ex_route_m: route_m "\<lambda>i. abs_gf (int i + 1)" 3 2
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit \<times> (unit \<Rightarrow> gf3329)) \<times> unit list. ()" "\<lambda>(_ :: unit) (_ :: unit \<times> nat) (_ :: unit). (0 :: gf3329)"
  "{2}" 1
  by unfold_locales (simp_all add: gf_pt_nz)

interpretation ex_framing: framing
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit, unit, unit, unit, unit) pre. ()" "\<lambda>_ _. False" "()" "[()]"
  by unfold_locales simp_all

interpretation ex_framing_ggm: framing_ggm
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>_ :: (unit, unit, unit, unit, unit) pre. ()" "\<lambda>_ _. False" "()" "[()]"
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: nat) (_ :: unit). ()" "Tip 0"
  by unfold_locales simp_all

interpretation ex_recipient: recipient
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit). ()" "\<lambda>(_ :: unit) (_ :: unit) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  by unfold_locales simp_all

end
