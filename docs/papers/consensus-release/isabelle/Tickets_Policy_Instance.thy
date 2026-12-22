theory Tickets_Policy_Instance
  imports Tickets_Policy
begin

text \<open>
  An instance of locale \<open>ticket_pols\<close>: the instance of theory Tickets_Hash (two members, the
  second corrupted, a one-bit outcome, two tickets) with a list of two policies of different
  shapes, neither satisfied by the corrupted member: both members; and both of (one of the two
  members) and the first member. And an adversary that meets the premises of
  \<open>ticket_policy_secrecy\<close>: stage 1 asks the hash once and the derivation oracle once, at the
  shape of the first policy, and names the second policy and ticket 0; every later request
  names the first policy and ticket 1; the resolution includes no ticket.
\<close>

interpretation ex_pols: ticket_pols "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>(_ :: bool \<times> nat) (_ :: unit). ((), False)"
  "\<lambda>_. ()" "\<lambda>_. ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "[Gate 2 [Atom False, Atom True], Gate 2 [Gate 1 [Atom False, Atom True], Atom False]]" "[False]" "[True]" Pair
  "\<lambda>(_ :: unit) (_ :: bool \<times> nat). ((), ())"
  "\<lambda>(_ :: (bool \<times> nat) formula \<times> (bool \<times> nat \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "[]" "[True]" 1 "\<lambda>j :: nat. even j"
  "\<lambda>(_ :: bool) (_ :: unit list) (_ :: unit list). ()"
  by unfold_locales
    (auto simp add: sat_Gate leaf_paths_Gate inj_on_def numeral_2_eq_2 less_Suc_eq tk_pt_inj tk_pt_nz)

definition exA1 where
  "exA1 tb u = Pause (Inl (True, (), False)) (\<lambda>_. Pause (Inr (shp (Gate 2 [Atom (), Atom ()]), (\<lambda>_. 0), ()))
     (\<lambda>_. Done (1 :: nat, 0 :: nat, (), (), (), ())))"

definition exAc where
  "exAc st ct = Done (0 :: nat, 1 :: nat, (), (), (), ())"

definition exA2 where
  "exA2 st ct = Done ([True], (\<lambda>_ :: nat. False), ())"

definition exA3 where
  "exA3 st r = Done True"

lemma ex_policy_premises:
  "lossless_gpv \<I>_full (exA1 tb u)" "lossless_gpv \<I>_full (exAc st ct)"
  "lossless_gpv \<I>_full (exA2 st2 ct2)" "lossless_gpv \<I>_full (exA3 st3 r3)"
  "hcnt orc (Suc 0) (exA1 tb1 u1)" "hcnt orc 0 (exAc st4 ct4)" "hcnt orc 0 (exA2 st5 ct5)" "hcnt orc 0 (exA3 st6 r6)"
  "dq_le R (Suc 0) (exA1 tb2 u2)" "dq_le R 0 (exAc st7 ct7)" "dq_le R 0 (exA2 st8 ct8)" "dq_le R 0 (exA3 st9 r9)"
proof -
  show "lossless_gpv \<I>_full (exA1 tb u)" by (simp add: exA1_def)
  show "lossless_gpv \<I>_full (exAc st ct)" by (simp add: exAc_def)
  show "lossless_gpv \<I>_full (exA2 st2 ct2)" by (simp add: exA2_def)
  show "lossless_gpv \<I>_full (exA3 st3 r3)" by (simp add: exA3_def)
  show "hcnt orc (Suc 0) (exA1 tb1 u1)" unfolding exA1_def by (rule hcnt_hash, rule hcnt_query, simp)
  show "hcnt orc 0 (exAc st4 ct4)" by (simp add: exAc_def)
  show "hcnt orc 0 (exA2 st5 ct5)" by (simp add: exA2_def)
  show "hcnt orc 0 (exA3 st6 r6)" by (simp add: exA3_def)
  show "dq_le R (Suc 0) (exA1 tb2 u2)" unfolding exA1_def by (rule dq_le_hash, rule dq_le_query, simp)
  show "dq_le R 0 (exAc st7 ct7)" by (simp add: exAc_def)
  show "dq_le R 0 (exA2 st8 ct8)" by (simp add: exA2_def)
  show "dq_le R 0 (exA3 st9 r9)" by (simp add: exA3_def)
qed

text \<open>The theorem applied to them.\<close>

lemmas ex_policy_bound =
  ex_pols.ticket_policy_secrecy[where ?\<A>1.0 = exA1 and \<A>c = exAc and ?\<A>2.0 = exA2 and ?\<A>3.0 = exA3,
    OF ex_policy_premises]

end
