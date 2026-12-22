theory Secrecy_Adaptive_Multi_Instance
  imports Secrecy_Adaptive_Hash_Multi Secrecy_Adaptive_Instance Secrecy_Adaptive_Hash_Instance
begin

text \<open>
  The premises of the theorems for several challenge ciphertexts are satisfiable, in the
  instances of theories \<open>Secrecy_Adaptive_Instance\<close> and \<open>Secrecy_Adaptive_Hash_Instance\<close> (no
  new locale is introduced by the theories for several challenges; the theorems are taken from
  the locales and applied to the instances' locale facts, because the instance theories and the
  theories for several challenges do not import one another). The adversaries are those
  of the two instance theories, with a step between challenges that asks one point of each
  oracle and names the next request; three challenges (n = 2).
\<close>

definition multi_Ac :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit
    \<Rightarrow> (unit \<times> unit \<times> unit \<times> unit, (unit, unit, unit \<Rightarrow> gf3329, bool) aquery,
        (unit \<Rightarrow> gf3329, (nat list \<Rightarrow> (unit \<Rightarrow> gf3329) list) \<times> (nat list \<Rightarrow> unit) \<times> unit, unit) aresp) gpv" where
  "multi_Ac st ct = Pause (QDer (\<lambda>_. 0) ()) (\<lambda>_. Pause (QPad () () [0]) (\<lambda>_. Done ((), (), (), ())))"

lemma multi_premises:
  "lossless_gpv \<I>_full (multi_Ac st ct)"
  "interaction_bounded_by' is_der (multi_Ac st ct) 1" "interaction_bounded_by' is_pad (multi_Ac st ct) 1"
  by (simp_all add: multi_Ac_def one_enat_def zero_enat_def)

text \<open>Independent seeds, no hash: \<open>multi_secrecy_ind\<close> applies.\<close>

lemmas multi_bound = secrecy_adaptive_ind.multi_secrecy_ind[OF ex_late.secrecy_adaptive_ind_axioms,
  where ?\<A>0.0=late_A0 and \<A>c=multi_Ac and ?\<A>1.0=late_A1 and n=2,
  OF multi_premises(1) late_premises(1) late_premises(2) multi_premises(2) late_premises(3)
     late_premises(4) multi_premises(3) late_premises(5) late_premises(6)]

text \<open>With the hash: the step between challenges also asks one hash point.\<close>

definition hmulti_Ac :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit \<Rightarrow> (unit \<times> unit \<times> unit \<times> unit, hq, hr) gpv" where
  "hmulti_Ac st ct = Pause (Inl ((), (), True)) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Done ((), (), (), ()))))"

lemma hmulti_premises:
  "lossless_gpv \<I>_full (hmulti_Ac st ct)"
  "interaction_bounded_by' is_hder (hmulti_Ac st ct) 1" "interaction_bounded_by' is_hpad (hmulti_Ac st ct) 1"
  "interaction_bounded_by' is_hsh (hmulti_Ac st ct) 1"
  by (simp_all add: hmulti_Ac_def one_enat_def zero_enat_def)

lemmas hmulti_bound = secrecy_adaptive_hash.multi_hash_secrecy[OF ex_hash.H.secrecy_adaptive_hash_axioms,
  where ?\<A>0.0=hash_A0 and \<A>c=hmulti_Ac and ?\<A>1.0=hash_A1 and n=2,
  OF hash_premises(1) hmulti_premises(1) hash_premises(2) hash_premises(3) hmulti_premises(2) hash_premises(4)
     hash_premises(5) hmulti_premises(3) hash_premises(6) hash_premises(7) hmulti_premises(4) hash_premises(8) hash_premises(9)]

text \<open>The tree instance: stage 1 opens the node at path [False] after the last challenge.\<close>

definition tmulti_Ac :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit \<Rightarrow> (unit \<times> unit \<times> unit \<times> unit, gqq, gr) gpv" where
  "tmulti_Ac st ct = Pause (Inl ((), (), True)) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Done ((), (), (), ()))))"

lemma tmulti_premises:
  "lossless_gpv \<I>_full (tmulti_Ac st ct)"
  "interaction_bounded_by' is_hder (tmulti_Ac st ct) 1" "interaction_bounded_by' is_hpad (tmulti_Ac st ct) 1"
  "interaction_bounded_by' is_hsh (tmulti_Ac st ct) 1"
  by (simp_all add: tmulti_Ac_def one_enat_def zero_enat_def)

lemmas tmulti_bound = secrecy_adaptive_hash_ggm.multi_hash_secrecy_ggm[OF ex_hash_ggm.secrecy_adaptive_hash_ggm_axioms,
  where ?\<A>0.0=tree_A0 and \<A>c=tmulti_Ac and ?\<A>1.0=tree_A1 and n=2,
  OF tree_premises(1) tmulti_premises(1) tree_premises(2) tree_premises(3) tmulti_premises(2) tree_premises(4)
     tree_premises(5) tmulti_premises(3) tree_premises(6) tree_premises(7) tmulti_premises(4) tree_premises(8) tree_premises(9)]

end
