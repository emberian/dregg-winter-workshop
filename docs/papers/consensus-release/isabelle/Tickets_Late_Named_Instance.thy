theory Tickets_Late_Named_Instance
  imports Tickets_Late_Named
begin

text \<open>
  An instance of locale \<open>ticket_late_named\<close>: member 0 honest, member 1 corrupted, a two-of-two
  policy; a lane with an empty path, the one-bit outcome [True], two tickets. And an adversary
  that meets the premises of \<open>ticket_late_named_secrecy\<close>: stage 0 asks the hash, the
  derivation oracle and the pad oracle once each and names ticket 1; stage 1 asks for the leaf
  node of ticket 0 of member 0 (another ticket's key) and hashes once.
\<close>

interpretation ex_late_named: ticket_late_named "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>(_ :: nat \<times> nat) (_ :: unit). ((), False)"
  "\<lambda>_. ()" "\<lambda>_. ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom 0, Atom 1]" 1 "[1]" Pair
  "\<lambda>(_ :: unit) (_ :: nat \<times> nat). ((), ())"
  "\<lambda>(_ :: (nat \<times> nat) formula \<times> (nat \<times> nat \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "[]" "[True]" 1 "\<lambda>j :: nat. even j"
  by unfold_locales
    (auto simp add: sat_Gate leaf_paths_Gate inj_on_def numeral_2_eq_2 less_Suc_eq tk_pt_inj tk_pt_nz)

definition lnA0 where
  "lnA0 P os = Pause (Inl (True, (), False)) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Done (1 :: nat, (), (), (), ()))))"

definition lnA1 where
  "lnA1 st ct = Pause (Inr (QOpen (QNode 0 [True, False]))) (\<lambda>_. Pause (Inl (True, (), False)) (\<lambda>_. Done True))"

lemma ln_premises:
  "lossless_gpv \<I>_full (lnA0 P os)" "lossless_gpv \<I>_full (lnA1 st ct)"
  "interaction_bounded_by' is_hder (lnA0 P1 os1) 1" "interaction_bounded_by' is_hder (lnA1 st1 ct1) 0"
  "interaction_bounded_by' is_hpad (lnA0 P2 os2) 1" "interaction_bounded_by' is_hpad (lnA1 st2 ct2) 0"
  "interaction_bounded_by' is_hsh (lnA0 P3 os3) 1" "interaction_bounded_by' is_hsh (lnA1 st3 ct3) 1"
  "spmf (return_spmf ()) k \<le> 1"
  by (simp_all add: lnA0_def lnA1_def one_enat_def zero_enat_def)

text \<open>The theorem applied to them.\<close>

lemmas ex_late_named_bound =
  ex_late_named.ticket_late_named_secrecy[where ?\<A>0.0 = lnA0 and ?\<A>1.0 = lnA1, OF ln_premises]

end
