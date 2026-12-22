theory Secrecy_Adaptive_Hash_Instance
  imports Secrecy_Adaptive_Hash_GGM "Threshold_MLKEM_Release.GF3329"
begin

text \<open>
  The assumptions of locales \<open>secrecy_adaptive_hash_ind\<close> and \<open>secrecy_adaptive_hash_ggm\<close> are
  consistent, and each gives an instance of \<open>secrecy_adaptive_hash\<close>. The instance is the
  two-of-two policy over GF(3329) of theory \<open>Secrecy_Adaptive_Instance\<close> with nothing opened at
  the start; a seed is a pair of a unit and a bit z, the label is a unit.

  The premises of the theorem are satisfiable: stage 0 below asks one hash point, one
  derivation point and one pad point; stage 1 opens an atom, asks the hash at the seed it got
  (that is how the adversary recomputes a label after an opening), and asks one pad and one
  derivation point. Both are lossless.
\<close>

type_synonym hq = "(unit \<times> unit \<times> bool) + (unit, unit, unit \<Rightarrow> gf3329, bool) aquery"
type_synonym hr = "unit + (unit \<Rightarrow> gf3329, (nat list \<Rightarrow> (unit \<Rightarrow> gf3329) list) \<times> (nat list \<Rightarrow> unit) \<times> unit,
    (unit \<times> bool) \<times> (bool \<Rightarrow> (unit \<times> bool) option)) aresp"

interpretation ex_hash: secrecy_adaptive_hash_ind "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ()" "\<lambda>(_ :: unit \<times> bool). ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: bool). ((), ())"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>(_ :: bool). ()"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2 pair_spmf_alt_def)

definition hash_A0 :: "(bool \<Rightarrow> unit \<times> unit) \<Rightarrow> (bool \<Rightarrow> (unit \<times> bool) option) \<times> (bool \<Rightarrow> (unit \<times> bool) option)
    \<Rightarrow> (unit \<times> unit \<times> unit \<times> unit, hq, hr) gpv" where
  "hash_A0 P os = Pause (Inl ((), (), False)) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Done ((), (), (), ()))))"

definition hash_A1 :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit \<Rightarrow> (bool, hq, hr) gpv" where
  "hash_A1 st ct = Pause (Inr (QOpen False)) (\<lambda>r.
     Pause (Inl ((), case r of Inr (ROpen (Some v)) \<Rightarrow> fst v | _ \<Rightarrow> ((), False))) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_. Done True))))"

lemma hash_premises:
  "lossless_gpv \<I>_full (hash_A0 P os)" "lossless_gpv \<I>_full (hash_A1 st ct)"
  "interaction_bounded_by' is_hder (hash_A0 P os) 1" "interaction_bounded_by' is_hder (hash_A1 st ct) 1"
  "interaction_bounded_by' is_hpad (hash_A0 P os) 1" "interaction_bounded_by' is_hpad (hash_A1 st ct) 1"
  "interaction_bounded_by' is_hsh (hash_A0 P os) 1" "interaction_bounded_by' is_hsh (hash_A1 st ct) 1"
  "spmf (return_spmf ()) k \<le> 1"
  by (simp_all add: hash_A0_def hash_A1_def one_enat_def zero_enat_def)

lemma hash_bound:
  "ex_hash.H.hadv hash_A0 hash_A1
     \<le> (\<Sum>i<length (leaf_paths (Gate 2 [Atom False, Atom True])). ex_hash.hileaf (1 + 1) 1 i hash_A0 hash_A1)
       + 2 * (real (1 + 1) / real CARD(unit \<Rightarrow> gf3329))
       + ex_hash.I.aead_adv (ex_hash.H.P.aead_redA1 (ex_hash.H.W0 hash_A0)) (ex_hash.H.P.aead_redA2 (ex_hash.H.W1 hash_A1))
       + real (length ex_hash.H.hs) * (2 * (real (length [False, True] + (1 + 1)) / real CARD(bool)))"
  by (rule ex_hash.adaptive_hash_secrecy_ind) (rule hash_premises)+

text \<open>Both atoms are honest, so the hiding term counts two atoms.\<close>

lemma hash_hs: "ex_hash.H.hs = [False, True]"
  by (simp add: ex_hash.H.hs_def)


text \<open>The tree instance: both atoms in one tree, at the two children of the root; z of an
  atom's seed is the atom. An opening is a seed or a node, and the answer carries the seeds of
  the atoms it covers.\<close>

type_synonym gr = "unit + (unit \<Rightarrow> gf3329, (nat list \<Rightarrow> (unit \<Rightarrow> gf3329) list) \<times> (nat list \<Rightarrow> unit) \<times> unit,
    ((unit \<times> bool) + unit) \<times> (bool \<Rightarrow> (unit \<times> bool) option)) aresp"
type_synonym gqq = "(unit \<times> unit \<times> bool) + (unit, unit, unit \<Rightarrow> gf3329, bool gq) aquery"

interpretation ex_hash_ggm: secrecy_adaptive_hash_ggm "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ()" "\<lambda>(_ :: unit \<times> bool). ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False, True]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: bool). ((), ())"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "return_spmf ()" "\<lambda>(_ :: unit). ((), ())" "\<lambda>(a :: bool) (_ :: unit). ((), a)"
  1 "\<lambda>(_ :: bool). Some 0" "\<lambda>a. [a]" "[]" "\<lambda>(_ :: bool). ()"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2 pair_spmf_alt_def)

definition tree_A0 :: "(bool \<Rightarrow> unit \<times> unit)
    \<Rightarrow> ((bool \<Rightarrow> (unit \<times> bool) option) \<times> (nat \<Rightarrow> unit option)) \<times> (bool \<Rightarrow> (unit \<times> bool) option)
    \<Rightarrow> (unit \<times> unit \<times> unit \<times> unit, gqq, gr) gpv" where
  "tree_A0 P os = Pause (Inl ((), (), False)) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Done ((), (), (), ()))))"

definition tree_A1 :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit \<Rightarrow> (bool, gqq, gr) gpv" where
  "tree_A1 st ct = Pause (Inr (QOpen (QNode 0 [False]))) (\<lambda>r.
     Pause (Inl ((), case r of Inr (ROpen (Some v)) \<Rightarrow> (case snd v False of Some \<sigma> \<Rightarrow> \<sigma> | None \<Rightarrow> ((), False)) | _ \<Rightarrow> ((), False))) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_. Done True))))"

lemma tree_premises:
  "lossless_gpv \<I>_full (tree_A0 P os)" "lossless_gpv \<I>_full (tree_A1 st ct)"
  "interaction_bounded_by' is_hder (tree_A0 P os) 1" "interaction_bounded_by' is_hder (tree_A1 st ct) 1"
  "interaction_bounded_by' is_hpad (tree_A0 P os) 1" "interaction_bounded_by' is_hpad (tree_A1 st ct) 1"
  "interaction_bounded_by' is_hsh (tree_A0 P os) 1" "interaction_bounded_by' is_hsh (tree_A1 st ct) 1"
  "spmf (return_spmf ()) k \<le> 1"
  by (simp_all add: tree_A0_def tree_A1_def one_enat_def zero_enat_def)

text \<open>The theorem applied to them: the bound of \<open>adaptive_hash_secrecy_ggm\<close> with every
  query count 1 and \<open>\<delta>\<close> = 1.\<close>

lemmas tree_bound = ex_hash_ggm.adaptive_hash_secrecy_ggm[where ?\<A>0.0=tree_A0 and ?\<A>1.0=tree_A1, OF tree_premises]

lemma tree_hs: "ex_hash_ggm.H.hs = [False, True]"
  by (simp add: ex_hash_ggm.H.hs_def)

text \<open>The node at path [False] covers the atom False and not the atom True; the root covers
  both, so asking for it is refused.\<close>

lemma tree_covers:
  "ex_hash_ggm.GG.gcov (QNode 0 [False]) = {False}" "ex_hash_ggm.GG.gcov (QNode 0 []) = UNIV"
  by (auto simp add: ex_hash_ggm.GG.gcov_def)

end
