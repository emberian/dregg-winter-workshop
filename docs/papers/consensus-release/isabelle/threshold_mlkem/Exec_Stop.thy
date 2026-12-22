theory Exec_Stop
  imports CryptHOL.CryptHOL
begin

text \<open>
  If an oracle fails exactly when the original oracle would move into a bad state, and bad
  states are never left, then running against the failing oracle is the same as running
  against the original one and discarding the runs that end in a bad state.
\<close>

definition keep :: "('x \<Rightarrow> bool) \<Rightarrow> 'x \<Rightarrow> 'x spmf" where
  "keep P x = (if P x then return_spmf x else return_pmf None)"

lemma restrict_conv_keep: "p \<upharpoonleft> {x. P x} = p \<bind> keep P"
proof -
  have "p \<upharpoonleft> {x. P x} = bind_spmf (p \<upharpoonleft> {x. P x}) return_spmf" by simp
  also have "\<dots> = p \<bind> keep P" unfolding bind_restrict_spmf keep_def by simp
  finally show ?thesis .
qed

lemma exec_gpv_stop:
  fixes Q Q' :: "'s \<Rightarrow> 'c \<Rightarrow> ('r \<times> 's) spmf" and bad :: "'s \<Rightarrow> bool"
  assumes stepQ: "\<And>s x. \<not> bad s \<Longrightarrow> Q' s x = Q s x \<bind> keep (\<lambda>(y, s'). \<not> bad s')"
    and sticky: "\<And>s x y s'. bad s \<Longrightarrow> (y, s') \<in> set_spmf (Q s x) \<Longrightarrow> bad s'"
    and good: "\<not> bad s"
  shows "exec_gpv Q' A s = exec_gpv Q A s \<bind> keep (\<lambda>(a, s'). \<not> bad s')"
proof -
  let ?k = "keep (\<lambda>(a :: 'a, s'). \<not> bad s')"
  have le1: "\<not> bad s \<longrightarrow> ord_spmf (=) (exec_gpv Q' A s) (exec_gpv Q A s \<bind> ?k)" for A s
  proof (induction arbitrary: A s rule: exec_gpv_fixp_parallel_induct)
    case adm show ?case by simp
  next
    case bottom show ?case by simp
  next
    case (step f1 f2)
    show ?case
    proof (intro impI)
      assume ns: "\<not> bad s"
      have inner: "ord_spmf (=) (keep (\<lambda>(y, s'). \<not> bad s') z \<bind> (\<lambda>(x, y). f1 (c x) y))
          ((case z of (x, y) \<Rightarrow> f2 (c x) y) \<bind> ?k)" for z c
        using step.IH by (cases z) (auto simp add: keep_def[abs_def])
      show "ord_spmf (=) (the_gpv A \<bind> case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q' s out \<bind> (\<lambda>(x, y). f1 (c x) y)))
          (the_gpv A \<bind> case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q s out \<bind> (\<lambda>(x, y). f2 (c x) y)) \<bind> ?k)"
        unfolding bind_spmf_assoc
        using step.IH
        by (intro ord_spmf_bind_reflI)
           (auto simp add: ns stepQ bind_spmf_assoc keep_def[abs_def] split: generat.split intro!: ord_spmf_bind_reflI)
    qed
  qed
  have le2: "(\<not> bad s \<longrightarrow> ord_spmf (=) (exec_gpv Q A s \<bind> ?k) (exec_gpv Q' A s))
           \<and> (bad s \<longrightarrow> ord_spmf (=) (exec_gpv Q A s \<bind> ?k) (return_pmf None))" for A s
  proof (induction arbitrary: A s rule: exec_gpv_fixp_parallel_induct)
    case adm show ?case by simp
  next
    case bottom show ?case by simp
  next
    case (step f1 f2)
    have inner1: "ord_spmf (=) ((case z of (x, y) \<Rightarrow> f2 (c x) y) \<bind> ?k)
          (keep (\<lambda>(y, s'). \<not> bad s') z \<bind> (\<lambda>(x, y). f1 (c x) y))" for z c
      using step.IH by (cases z) (auto simp add: keep_def[abs_def])
    have inner2: "ord_spmf (=) ((case z of (x, y) \<Rightarrow> f2 (c x) y) \<bind> ?k) (return_pmf None)"
      if "z \<in> set_spmf (Q s out)" "bad s" for z c out
    proof (cases z)
      case (Pair y s')
      with that sticky have "bad s'" by blast
      then show ?thesis using step.IH[of s' "c y"] Pair by simp
    qed
    show ?case
    proof (intro conjI impI)
      assume ns: "\<not> bad s"
      show "ord_spmf (=) (the_gpv A \<bind> case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q s out \<bind> (\<lambda>(x, y). f2 (c x) y)) \<bind> ?k)
          (the_gpv A \<bind> case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q' s out \<bind> (\<lambda>(x, y). f1 (c x) y)))"
        unfolding bind_spmf_assoc
        using step.IH
        by (intro ord_spmf_bind_reflI)
           (auto simp add: ns stepQ bind_spmf_assoc keep_def[abs_def] split: generat.split intro!: ord_spmf_bind_reflI)
    next
      assume bs: "bad s"
      have "ord_spmf (=) (the_gpv A \<bind> (\<lambda>x. case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q s out \<bind> (\<lambda>(x, y). f2 (c x) y)) x \<bind> ?k))
          (bind_spmf (the_gpv A) (\<lambda>_. return_pmf None))"
      proof (rule ord_spmf_bind_reflI)
        fix x
        show "ord_spmf (=) (case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q s out \<bind> (\<lambda>(x, y). f2 (c x) y)) x \<bind> ?k) (return_pmf None)"
        proof (cases x)
          case (Pure a) then show ?thesis using bs by (simp add: keep_def[abs_def])
        next
          case (IO out c)
          have "ord_spmf (=) (Q s out \<bind> (\<lambda>z. (case z of (x, y) \<Rightarrow> f2 (c x) y) \<bind> ?k)) (bind_spmf (Q s out) (\<lambda>_. return_pmf None))"
            by (rule ord_spmf_bind_reflI) (rule inner2[OF _ bs])
          then show ?thesis using IO by (simp add: bind_spmf_assoc split_def)
        qed
      qed
      then show "ord_spmf (=) (the_gpv A \<bind> case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. Q s out \<bind> (\<lambda>(x, y). f2 (c x) y)) \<bind> ?k)
          (return_pmf None)"
        by (simp add: bind_spmf_assoc)
    qed
  qed
  show ?thesis
    using le1[of s A] le2[of s A] good by (auto intro: spmf.leq_antisym)
qed

end
