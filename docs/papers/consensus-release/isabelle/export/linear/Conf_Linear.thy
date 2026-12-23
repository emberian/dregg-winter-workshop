theory Conf_Linear
  imports
    Conf_Zp
    "Consensus_Release_A.Linear_Release"
    "HOL-Library.Function_Algebras"
begin

text \<open>
  Route M of @{theory Consensus_Release_A.Linear_Release} at the field of the code, for the test
  driver, against pqtr-sched's src/linear.rs.

  Part 1, the arithmetic: @{locale linear_release} with member j at the point j + 1 (the code
  shares at x = 1..n), interpreted for n = p - 1, the most members whose points are distinct
  and nonzero; @{const linear_release.share}, @{const linear_release.masked} and
  @{const linear_release.msum} do not depend on n. A vector of w ticks is a function from
  nat; the driver gives and reads its values at 0..w-1.

  Part 2, the batch: @{locale linear_batch} with finite tables for what the model leaves as
  parameters. An order is (head, KEM ciphertexts, padded shares), each head and ciphertext a
  number (the driver numbers distinct ones). The digest of (head, ciphertexts) is looked up
  in \<open>dg\<close>; a member's decapsulation of a ciphertext in \<open>dc\<close>; the pad of (secret, digest,
  member) in \<open>pv\<close>. Padding adds the pad, unpadding subtracts it (\<open>padded\<close>, \<open>unpadded\<close> in the
  code), which is the locale assumption \<open>unpad_pad\<close> whatever the tables hold. An entry missing
  from a table reads as 0 (a pad, a secret) or as the digest -1.
\<close>

section \<open>Part 1: shares, the masked vector, a member's sum\<close>

definition pt32 :: "nat \<Rightarrow> zp" where "pt32 j = of_nat (Suc j)"

lemma zp_of_nat: "rep_zp (of_nat k) = int k mod 4294967291"
proof (induction k)
  case 0
  then show ?case by (simp add: zero_zp.rep_eq)
next
  case (Suc k)
  then show ?case by (simp add: plus_zp.rep_eq one_zp.rep_eq mod_simps)
qed

lemma pt32_nz: "j < 4294967290 \<Longrightarrow> pt32 j \<noteq> 0"
proof
  assume j: "j < 4294967290" and z: "pt32 j = 0"
  from z have "rep_zp (of_nat (Suc j)) = rep_zp 0" by (simp add: pt32_def)
  then have "int (Suc j) mod 4294967291 = 0" by (simp add: zp_of_nat zero_zp.rep_eq)
  then show False using j by simp
qed

global_interpretation lr: linear_release pt32 4294967290 t for t
  defines lr_share = lr.share and lr_masked = lr.masked and lr_msum = lr.msum
  by unfold_locales (rule pt32_nz)

definition zvec :: "integer list \<Rightarrow> nat \<Rightarrow> zp" where
  "zvec ys = (\<lambda>m. if m < length ys then zpi (ys ! m) else 0)"

definition unzvec :: "nat \<Rightarrow> (nat \<Rightarrow> zp) \<Rightarrow> integer list" where
  "unzvec w v = map (\<lambda>m. zpo (v m)) [0..<w]"

text \<open>The randomness of an order: the mask r and the coefficient vectors of degrees 1 to t - 1.\<close>

definition omega :: "integer list \<Rightarrow> integer list list \<Rightarrow> (nat \<Rightarrow> zp) \<times> (nat \<Rightarrow> zp) list" where
  "omega r cs = (zvec r, map zvec cs)"

text \<open>Member j's share (j counted from 0), the masked vector, and member j's sum over orders.\<close>

definition conf_lin_share :: "integer list \<Rightarrow> integer list list \<Rightarrow> integer \<Rightarrow> integer list" where
  "conf_lin_share r cs j = unzvec (length r) (lr_share (omega r cs) (nat_of_integer j))"

definition conf_lin_masked :: "integer list \<Rightarrow> integer list \<Rightarrow> integer list" where
  "conf_lin_masked x r = unzvec (length x) (lr_masked (zvec x) (zvec r, []))"

definition conf_lin_msum :: "integer \<Rightarrow> (integer list \<times> integer list list) list \<Rightarrow> integer \<Rightarrow> integer list" where
  "conf_lin_msum w os j = unzvec (nat_of_integer w) (lr_msum (map (\<lambda>(r, cs). omega r cs) os) (nat_of_integer j))"

section \<open>Part 2: the batch rule and a member's sum over a batch\<close>

type_synonym corder = "(integer, integer, nat \<Rightarrow> zp) order"

definition c_digest :: "((integer \<times> integer list) \<times> integer) list \<Rightarrow> integer \<times> integer list \<Rightarrow> integer" where
  "c_digest dg x = (case map_of dg x of Some d \<Rightarrow> d | None \<Rightarrow> -1)"

definition c_padv :: "((integer \<times> integer \<times> nat) \<times> (nat \<Rightarrow> zp)) list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> zp" where
  "c_padv pv k h j = (case map_of pv (k, h, j) of Some v \<Rightarrow> v | None \<Rightarrow> 0)"

definition c_pad :: "((integer \<times> integer \<times> nat) \<times> (nat \<Rightarrow> zp)) list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> zp) \<Rightarrow> nat \<Rightarrow> zp" where
  "c_pad pv k h j s = s + c_padv pv k h j"

definition c_unpad :: "((integer \<times> integer \<times> nat) \<times> (nat \<Rightarrow> zp)) list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> zp) \<Rightarrow> nat \<Rightarrow> zp" where
  "c_unpad pv k h j u = u - c_padv pv k h j"

global_interpretation lb: linear_batch n "c_digest dg" "c_pad pv" "c_unpad pv" for n dg pv
  defines lb_accepts = lb.accepts and lb_member_sum = lb.member_sum and lb_contrib = lb.contrib
    and lb_odig = lb.odig and lb_ct = lb.ct
  by unfold_locales (simp add: c_pad_def c_unpad_def)

definition c_dec :: "(integer \<times> integer) list \<Rightarrow> integer \<Rightarrow> integer" where
  "c_dec dc c = (case map_of dc c of Some k \<Rightarrow> k | None \<Rightarrow> 0)"

definition c_order :: "integer \<times> integer list \<times> integer list list \<Rightarrow> corder" where
  "c_order o = (fst o, fst (snd o), map zvec (snd (snd o)))"

definition c_pv :: "((integer \<times> integer \<times> integer) \<times> integer list) list \<Rightarrow> ((integer \<times> integer \<times> nat) \<times> (nat \<Rightarrow> zp)) list" where
  "c_pv pv = map (\<lambda>((k, h, j), v). ((k, h, nat_of_integer j), zvec v)) pv"

text \<open>Does the batch rule accept the orders, for n members?\<close>

definition conf_lin_accepts :: "integer \<Rightarrow> (integer \<times> integer list \<times> integer list list) list \<Rightarrow> bool" where
  "conf_lin_accepts n B = lb_accepts (nat_of_integer n) (map c_order B)"

lemma conf_lin_accepts_code [code]:
  "conf_lin_accepts n B = (\<forall>j \<in> set [0..<nat_of_integer n]. distinct (map (\<lambda>ord. fst (snd ord) ! j) (map c_order B)))"
  by (auto simp add: conf_lin_accepts_def lb.accepts_def lb.ct_def lb_accepts_def)

text \<open>Member j's sum over the orders, w ticks, with the member's decapsulations \<open>dc\<close>.\<close>

definition conf_lin_member_sum :: "((integer \<times> integer list) \<times> integer) list
    \<Rightarrow> ((integer \<times> integer \<times> integer) \<times> integer list) list \<Rightarrow> (integer \<times> integer) list
    \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> (integer \<times> integer list \<times> integer list list) list \<Rightarrow> integer list" where
  "conf_lin_member_sum dg pv dc w j B = unzvec (nat_of_integer w)
     (lb_member_sum dg (c_pv pv) (c_dec dc) (nat_of_integer j) (map c_order B))"

export_code conf_zp_add conf_zp_sub conf_zp_mul conf_zp_inv
  conf_lin_share conf_lin_masked conf_lin_msum conf_lin_accepts conf_lin_member_sum
  in SML module_name Conf_Linear file_prefix conf_linear

end
