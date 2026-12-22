theory Game_Tools
  imports CryptHOL.CryptHOL "HOL-Eisbach.Eisbach"
begin

text \<open>
  Proof tools for game-based proofs over \<open>spmf\<close> and \<open>gpv\<close>: named collections, a few interface
  lemmas, and methods for the steps that recur. Nothing here is about a particular scheme.
  \<open>Game_Tools_Examples\<close> shows each method on a small goal.
\<close>

section \<open>Collections\<close>

named_theorems game_defs "definitions of games and reductions that the game methods unfold"
named_theorems oracle_defs "definitions of oracle steps and of predicates on queries that oracle_cases unfolds"
named_theorems spmf_nf "rewrite rules that bring an spmf term into bind-normal form"
named_theorems oracle_splits "split rules for the case analysis of an oracle step (conclusion)"
named_theorems oracle_splits_asm "split rules for the case analysis of an oracle step (assumptions)"
named_theorems bound_intros "rules that take an inequality between probabilities under a bind"
named_theorems lossless_intros "introduction rules for lossless_spmf, tried by the lossless method"

lemmas [spmf_nf] =
  map_spmf_conv_bind_spmf bind_spmf_assoc bind_map_spmf pair_spmf_alt_def split_def Let_def o_def

lemmas [oracle_splits] = sum.split option.split prod.split
lemmas [oracle_splits_asm] = sum.split_asm option.split_asm prod.split_asm if_split_asm

section \<open>Interface lemmas\<close>

subsection \<open>Samples that are not used\<close>

text \<open>A lossless sample that is not used can be dropped. (The tree spelled this as the pair
  \<open>bind_spmf_const lossless_weight_spmfD\<close> in a simp list.)\<close>

lemma bind_spmf_lossless_const [simp]: "lossless_spmf p \<Longrightarrow> bind_spmf p (\<lambda>_. q) = q"
  by (simp add: bind_spmf_const lossless_weight_spmfD)

lemma lossless_bind_spmfI [lossless_intros]:
  "\<lbrakk> lossless_spmf p; \<And>x. x \<in> set_spmf p \<Longrightarrow> lossless_spmf (f x) \<rbrakk> \<Longrightarrow> lossless_spmf (bind_spmf p f)"
  by simp

lemma lossless_map_spmfI [lossless_intros]: "lossless_spmf p \<Longrightarrow> lossless_spmf (map_spmf f p)"
  by simp

lemma lossless_pair_spmfI [lossless_intros]:
  "\<lbrakk> lossless_spmf p; lossless_spmf q \<rbrakk> \<Longrightarrow> lossless_spmf (pair_spmf p q)"
  by (simp add: lossless_spmf_def)

lemma map_spmf_lossless_const [simp]: "lossless_spmf p \<Longrightarrow> map_spmf (\<lambda>_. c) p = return_spmf c"
  by (simp add: map_spmf_conv_bind_spmf)

subsection \<open>Averaging a bound over a sampled parameter\<close>

lemma integrable_spmf_fn: "integrable (measure_spmf p) (\<lambda>x. spmf (f x) y)"
  by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: pmf_le_1)

lemma spmf_bind_le_lin:
  fixes a b c :: real
  assumes le: "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> spmf (g x) y' + a * spmf (e1 x) True + b * spmf (e2 x) True + c"
    and c: "0 \<le> c"
  shows "spmf (p \<bind> f) y \<le> spmf (p \<bind> g) y' + a * spmf (p \<bind> e1) True + b * spmf (p \<bind> e2) True + c"
proof -
  let ?M = "measure_spmf p"
  note i = integrable_spmf_fn
  have w: "measure ?M (space ?M) * c \<le> c"
    using c measure_spmf.subprob_measure_le_1[of p "space ?M"] by (simp add: mult_left_le_one_le)
  have "spmf (p \<bind> f) y = (\<integral>x. spmf (f x) y \<partial>?M)" by (simp add: spmf_bind)
  also have "\<dots> \<le> (\<integral>x. spmf (g x) y' + a * spmf (e1 x) True + b * spmf (e2 x) True + c \<partial>?M)"
    by (rule integral_mono_AE) (auto simp add: i le intro!: Bochner_Integration.integrable_add)
  also have "\<dots> = spmf (p \<bind> g) y' + a * spmf (p \<bind> e1) True + b * spmf (p \<bind> e2) True + measure ?M (space ?M) * c"
    by (simp add: spmf_bind i Bochner_Integration.integral_add)
  finally show ?thesis using w by linarith
qed

lemma spmf_bind_le_const:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> c" and "0 \<le> c"
  shows "spmf (p \<bind> f) y \<le> c"
  using spmf_bind_le_lin[where p=p and f=f and y=y and g="\<lambda>_. return_pmf None" and y'=y
      and a=0 and b=0 and c=c and ?e1.0="\<lambda>_. return_pmf None" and ?e2.0="\<lambda>_. return_pmf None"] assms
  by simp

lemma spmf_bind_mono:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> spmf (g x) y'"
  shows "spmf (p \<bind> f) y \<le> spmf (p \<bind> g) y'"
  using spmf_bind_le_lin[where p=p and f=f and y=y and g=g and y'=y'
      and a=0 and b=0 and c=0 and ?e1.0="\<lambda>_. return_pmf None" and ?e2.0="\<lambda>_. return_pmf None"] assms
  by simp

lemma spmf_bind_le_add:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> spmf (g x) y' + spmf (e x) True"
  shows "spmf (p \<bind> f) y \<le> spmf (p \<bind> g) y' + spmf (p \<bind> e) True"
  using spmf_bind_le_lin[where p=p and f=f and y=y and g=g and y'=y'
      and a=1 and b=0 and c=0 and ?e1.0=e and ?e2.0="\<lambda>_. return_pmf None"] assms
  by simp

lemma abs_bind_le_lin:
  fixes a b c :: real
  assumes le: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<bar>spmf (f x) True - spmf (g x) True\<bar> \<le> a * spmf (e1 x) True + b * spmf (e2 x) True + c"
    and c: "0 \<le> c"
  shows "\<bar>spmf (p \<bind> f) True - spmf (p \<bind> g) True\<bar> \<le> a * spmf (p \<bind> e1) True + b * spmf (p \<bind> e2) True + c"
proof -
  have 1: "spmf (p \<bind> f) True \<le> spmf (p \<bind> g) True + a * spmf (p \<bind> e1) True + b * spmf (p \<bind> e2) True + c"
    by (rule spmf_bind_le_lin[OF _ c]) (use le in fastforce)
  have 2: "spmf (p \<bind> g) True \<le> spmf (p \<bind> f) True + a * spmf (p \<bind> e1) True + b * spmf (p \<bind> e2) True + c"
    by (rule spmf_bind_le_lin[OF _ c]) (use le in fastforce)
  show ?thesis using 1 2 by linarith
qed

lemma abs_bind_le:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<bar>spmf (f x) True - spmf (g x) True\<bar> \<le> spmf (e x) True"
  shows "\<bar>spmf (p \<bind> f) True - spmf (p \<bind> g) True\<bar> \<le> spmf (p \<bind> e) True"
  using abs_bind_le_lin[where p=p and f=f and g=g and a=1 and b=0 and c=0 and ?e1.0=e and ?e2.0="\<lambda>_. return_pmf None"] assms
  by simp

lemma spmf_map_pred: "spmf (map_spmf P p) True = measure (measure_spmf p) {x. P x}"
  by (simp add: spmf_map vimage_def)

lemma spmf_map_pred_mono:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> P x \<Longrightarrow> Q x"
  shows "spmf (map_spmf P p) True \<le> spmf (map_spmf Q p) True"
  unfolding spmf_map_pred by (rule measure_spmf.finite_measure_mono_AE) (auto dest: assms)

lemma spmf_map_pred_or:
  "spmf (map_spmf (\<lambda>x. P x \<or> Q x) p) True \<le> spmf (map_spmf P p) True + spmf (map_spmf Q p) True"
proof -
  have "{x. P x \<or> Q x} = {x. P x} \<union> {x. Q x}" by auto
  then show ?thesis unfolding spmf_map_pred
    by (simp add: measure_subadditive measure_spmf.emeasure_eq_measure)
qed

text \<open>An outcome that is \<open>Some i\<close> with i below n whenever it is not \<open>None\<close>: a union bound.\<close>

lemma spmf_some_union:
  fixes n :: nat
  assumes "\<And>y. y \<in> set_spmf p \<Longrightarrow> y \<noteq> None \<Longrightarrow> \<exists>i<n. y = Some i"
  shows "spmf (map_spmf (\<lambda>y. y \<noteq> None) p) True \<le> (\<Sum>i<n. spmf (map_spmf (\<lambda>y. y = Some i) p) True)"
proof -
  have "measure (measure_spmf p) {y. y \<noteq> None} \<le> measure (measure_spmf p) (\<Union>i\<in>{..<n}. {y. y = Some i})"
    by (rule measure_spmf.finite_measure_mono_AE) (auto dest: assms)
  also have "\<dots> \<le> (\<Sum>i<n. measure (measure_spmf p) {y. y = Some i})"
    by (rule measure_spmf.finite_measure_subadditive_finite) auto
  finally show ?thesis unfolding spmf_map_pred .
qed

lemma bind_pair_pmf:
  "spmf_of_pmf (pair_pmf A B) \<bind> f = spmf_of_pmf A \<bind> (\<lambda>a. spmf_of_pmf B \<bind> (\<lambda>b. f (a, b)))"
  unfolding pair_pmf_def
  by (simp add: spmf_of_pmf_bind bind_spmf_of_pmf[symmetric] bind_spmf_assoc del: bind_spmf_of_pmf)

lemma prob_pair_snd: "measure_pmf.prob (pair_pmf A B) {v. Q (snd v)} = measure_pmf.prob B {r. Q r}"
proof -
  have "measure_pmf.prob (map_pmf snd (pair_pmf A B)) {r. Q r} = measure_pmf.prob (pair_pmf A B) {v. Q (snd v)}"
    by (simp add: vimage_def)
  then show ?thesis by (simp add: map_snd_pair_pmf)
qed

lemma spmf_pred_of_pmf: "spmf (map_spmf P (spmf_of_pmf p)) True = measure_pmf.prob p {x. P x}"
  unfolding spmf_map_pred by simp

lemmas [bound_intros] = spmf_bind_mono spmf_bind_le_add abs_bind_le

text \<open>A probability that is a finite sum pointwise is the sum under a bind.\<close>

lemma spmf_bind_sum:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y = (\<Sum>a\<in>C. spmf (g a x) y)"
  shows "spmf (p \<bind> f) y = (\<Sum>a\<in>C. spmf (p \<bind> g a) y)"
proof -
  have "spmf (p \<bind> f) y = (\<integral>x. (\<Sum>a\<in>C. spmf (g a x) y) \<partial>measure_spmf p)"
    unfolding spmf_bind by (rule Bochner_Integration.integral_cong_AE) (simp_all add: assms)
  also have "\<dots> = (\<Sum>a\<in>C. \<integral>x. spmf (g a x) y \<partial>measure_spmf p)"
    by (rule Bochner_Integration.integral_sum) (rule integrable_spmf_fn)
  finally show ?thesis by (simp add: spmf_bind)
qed

subsection \<open>A bijection on a uniform sample\<close>

lemma bind_uniform_bij:
  fixes f :: "'a::finite \<Rightarrow> 'a"
  assumes "bij f"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>x. F (f x)) = bind_spmf (spmf_of_set UNIV) F"
proof -
  have "map_spmf f (spmf_of_set UNIV) = spmf_of_set UNIV"
    using assms by (simp add: bij_def)
  then have "bind_spmf (spmf_of_set UNIV) F = bind_spmf (map_spmf f (spmf_of_set UNIV)) F" by simp
  then show ?thesis by (simp add: bind_map_spmf o_def)
qed

subsection \<open>Runs\<close>

text \<open>Two runs whose results agree on the first component.\<close>

lemma rel_spmf_fst_eqD:
  assumes "rel_spmf (\<lambda>x y. fst x = fst y) p q"
  shows "map_spmf fst p = map_spmf fst q"
  using assms by (simp add: spmf_rel_eq[symmetric] spmf_rel_map)

text \<open>Counting along a run. A quantity \<open>cnt\<close> of the state grows by at most one at a query of
  kind P and not at all at the others, while an invariant I holds: after a run with at most n
  queries of kind P it has grown by at most n, and I still holds. (Full interface.)\<close>

lemma exec_gpv_count_inv:
  assumes bound: "interaction_bounded_by' P \<A> n"
    and mem: "(a, s') \<in> set_spmf (exec_gpv callee \<A> s)"
    and init: "I s"
    and step: "\<And>t q y t'. \<lbrakk> (y, t') \<in> set_spmf (callee t q); I t \<rbrakk>
       \<Longrightarrow> I t' \<and> cnt t' \<le> (if P q then Suc (cnt t) else cnt t)"
  shows "I s' \<and> cnt s' \<le> n + cnt s"
proof -
  have s1: "I t'" and s2: "P q \<Longrightarrow> cnt t' \<le> Suc (cnt t)" and s3: "\<not> P q \<Longrightarrow> cnt t' \<le> cnt t"
    if "(y, t') \<in> set_spmf (callee t q)" "I t" for t q y t'
    using step[OF that] by auto
  interpret ci: callee_invariant_on callee I \<I>_full
    by unfold_locales (auto intro: s1)
  have "I s'" using ci.exec_gpv_invariant[OF mem] init by simp
  moreover have "cnt s' \<le> n + cnt s"
    by (rule ci.interaction_bounded_by'_exec_gpv_count[OF bound mem, where count=cnt]) (auto intro: s2 s3 init)
  ultimately show ?thesis ..
qed

text \<open>The same with no invariant and the two kinds of query as two premises, from count 0.\<close>

lemma exec_gpv_count_le0:
  assumes "interaction_bounded_by' P \<A> n" and "(a, s') \<in> set_spmf (exec_gpv callee \<A> s)"
    and "\<And>t q y t'. \<lbrakk> (y, t') \<in> set_spmf (callee t q); P q \<rbrakk> \<Longrightarrow> cnt t' \<le> Suc (cnt t)"
    and "\<And>t q y t'. \<lbrakk> (y, t') \<in> set_spmf (callee t q); \<not> P q \<rbrakk> \<Longrightarrow> cnt t' \<le> cnt t"
    and "cnt s = 0"
  shows "cnt s' \<le> n"
  using exec_gpv_count_inv[where I="\<lambda>_. True" and cnt=cnt, OF assms(1,2)] assms(3-5) by auto

text \<open>Inlining a callee that asks at most one counted query for each query of one kind and
  none for the others.\<close>

lemma interaction_bounded_by_inline_if:
  assumes "interaction_bounded_by' Q \<A> m"
    and c: "\<And>s x. interaction_bounded_by P (callee s x) (if Q x then 1 else 0)"
  shows "interaction_bounded_by' P (inline callee \<A> s) m"
proof -
  have "interaction_bounded_by P (inline callee \<A> s) (enat m * 1)"
  proof (rule interaction_bounded_by_inline[where consider'=Q, OF assms(1)])
    show "interaction_bounded_by P (callee s x) 1" if "Q x" for s x using c[of s x] that by simp
    show "interaction_bounded_by P (callee s x) 0" if "\<not> Q x" for s x using c[of s x] that by simp
  qed
  then show ?thesis by simp
qed

subsection \<open>Identical until bad\<close>

text \<open>
  Two oracles over one state type. From a state that satisfies the invariant I and is not bad,
  their answers can be coupled so that the two runs either go to bad states together or give the
  same answer and the same state, with I again; bad states stay bad. Then the outputs of the
  two runs differ with probability at most that of ending in a bad state. This is CryptHOL's
  \<open>exec_gpv_oracle_bisim_bad_plossless\<close> followed by \<open>fundamental_lemma\<close>, with the relation fixed.
  The adversary has to end with probability 1.
\<close>

theorem exec_gpv_until_bad:
  fixes c1 c2 :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and \<A> :: "(bool, 'q, 'r) gpv"
  assumes step: "\<And>s q. \<lbrakk> I s; \<not> bad s; q \<in> outs_\<I> \<I> \<rbrakk> \<Longrightarrow>
        rel_spmf (\<lambda>(a, s1) (b, s2). bad s1 = bad s2 \<and> (\<not> bad s2 \<longrightarrow> a = b \<and> s1 = s2 \<and> I s2)) (c1 s q) (c2 s q)"
    and sticky1: "\<And>s q y s'. \<lbrakk> bad s; (y, s') \<in> set_spmf (c1 s q) \<rbrakk> \<Longrightarrow> bad s'"
    and sticky2: "\<And>s q y s'. \<lbrakk> bad s; (y, s') \<in> set_spmf (c2 s q) \<rbrakk> \<Longrightarrow> bad s'"
    and ll1: "\<And>s q. \<lbrakk> bad s; q \<in> outs_\<I> \<I> \<rbrakk> \<Longrightarrow> lossless_spmf (c1 s q)"
    and ll2: "\<And>s q. \<lbrakk> bad s; q \<in> outs_\<I> \<I> \<rbrakk> \<Longrightarrow> lossless_spmf (c2 s q)"
    and WT1: "\<And>s. \<I> \<turnstile>c c1 s \<surd>" and WT2: "\<And>s. \<I> \<turnstile>c c2 s \<surd>"
    and ll: "plossless_gpv \<I> \<A>" and WT: "\<I> \<turnstile>g \<A> \<surd>"
    and init: "I s0" "\<not> bad s0"
  shows "\<bar>spmf (map_spmf fst (exec_gpv c1 \<A> s0)) True - spmf (map_spmf fst (exec_gpv c2 \<A> s0)) True\<bar>
       \<le> spmf (map_spmf (\<lambda>ys. bad (snd ys)) (exec_gpv c2 \<A> s0)) True"
proof -
  let ?X = "\<lambda>s1 s2. s1 = s2 \<and> I s2 \<and> \<not> bad s2"
  let ?R = "\<lambda>(a, s1') (b, s2'). bad s1' = bad s2' \<and> (if bad s2' then True else a = b \<and> ?X s1' s2')"
  have rel: "rel_spmf ?R (exec_gpv c1 \<A> s0) (exec_gpv c2 \<A> s0)"
  proof (rule exec_gpv_oracle_bisim_bad_plossless[where X="?X" and X_bad="\<lambda>_ _. True" and ?bad1.0=bad and ?bad2.0=bad and \<I>=\<I>])
    show "if bad s0 then True else s0 = s0 \<and> I s0 \<and> \<not> bad s0" using init by simp
    show "bad s0 = bad s0" ..
  next
    fix s1 s2 q assume a: "s1 = s2 \<and> I s2 \<and> \<not> bad s2" and q: "q \<in> outs_\<I> \<I>"
    from a have e: "s1 = s2" by simp
    have r: "rel_spmf (\<lambda>(a, s1) (b, s2). bad s1 = bad s2 \<and> (\<not> bad s2 \<longrightarrow> a = b \<and> s1 = s2 \<and> I s2)) (c1 s2 q) (c2 s2 q)"
      using a q by (intro step) simp_all
    show "rel_spmf ?R (c1 s1 q) (c2 s2 q)" unfolding e by (rule rel_spmf_mono[OF r]) auto
  next
    fix s2 assume "bad s2"
    show "callee_invariant_on c1 (\<lambda>s1. bad s1 \<and> True) \<I>"
      by unfold_locales (auto intro: sticky1 WT1)
  next
    fix s1 assume "bad s1"
    show "callee_invariant_on c2 (\<lambda>s2. bad s2 \<and> True) \<I>"
      by unfold_locales (auto intro: sticky2 WT2)
  qed (rule ll1 ll2 ll WT1 WT2 WT | assumption)+
  let ?p = "exec_gpv c1 \<A> s0" and ?q = "exec_gpv c2 \<A> s0"
  have rel': "rel_spmf (\<lambda>x y. bad (snd x) = bad (snd y) \<and> (\<not> bad (snd y) \<longrightarrow> fst x \<longleftrightarrow> fst y)) ?p ?q"
    by (rule rel_spmf_mono[OF rel]) auto
  have "\<bar>measure (measure_spmf ?p) {x. fst x} - measure (measure_spmf ?q) {y. fst y}\<bar> \<le> measure (measure_spmf ?p) {x. bad (snd x)}"
    by (rule fundamental_lemma[OF rel'])
  moreover have "measure (measure_spmf ?p) {x. bad (snd x)} = measure (measure_spmf ?q) {y. bad (snd y)}"
    by (rule fundamental_lemma_bad[OF rel'])
  ultimately show ?thesis by (simp add: spmf_map_pred)
qed

section \<open>Methods\<close>

text \<open>\<open>monad_simp\<close>: the simplifier with the normalisation of commutative monads of the AFP entry
  \<open>Monad_Normalisation\<close> switched on (what \<open>including monad_normalisation\<close> does for one proof),
  as a method, so that it can be used inside other methods. Takes the arguments of \<open>simp\<close>.\<close>

method_setup monad_simp = \<open>
  Method.sections (Splitter.split_modifiers @ Simplifier.simp_modifiers') >> (fn _ => fn ctxt =>
    let val ctxt' = Bundle.includes [(true, \<^bundle>\<open>monad_normalisation\<close>)] ctxt
    in SIMPLE_METHOD' (CHANGED_PROP o Simplifier.asm_full_simp_tac ctxt') end)
\<close> "simp with normalisation of commutative monads"

text \<open>
  \<open>game_nf\<close>: unfold the given definitions (and \<open>game_defs\<close>) and bring both sides into
  bind-normal form. Proves equalities between games that differ by inlining and regrouping.

  \<open>game_reorder\<close>: the same, and independent samples are put into one order. Proves equalities
  between games that also differ in the order of independent samples: "the reduction run in
  the assumption's game is the hybrid".
\<close>

method game_nf uses defs add =
  (simp add: defs game_defs add spmf_nf)

method game_reorder uses defs add =
  (monad_simp add: defs game_defs add spmf_nf)

text \<open>\<open>oracle_cases\<close>: one step of an oracle or of a state machine, by cases on what the
  definitions split on.\<close>

method oracle_cases uses defs add =
  (auto simp add: defs oracle_defs add split: oracle_splits oracle_splits_asm)

text \<open>\<open>lossless\<close>: a losslessness side condition, by the rules of \<open>lossless_intros\<close> and the given
  facts, and the simplifier for what remains. The rules do not unfold the sampler (the simplifier
  would unfold \<open>iid (Suc n) p\<close>, for instance).\<close>

method lossless uses add = ((intro add lossless_intros)?; (simp add: add)?)

text \<open>\<open>until_bad bad I\<close>: start an identical-until-bad step with the bad event and the invariant
  (\<open>exec_gpv_until_bad\<close>). It leaves the coupling of one oracle step, that bad states stay bad,
  and the side conditions on losslessness and typing.\<close>

method until_bad for bad I :: "'s \<Rightarrow> bool" =
  (rule exec_gpv_until_bad[where bad=bad and I=I])

text \<open>\<open>bound_bind\<close>: take a bound on a probability under the binds that both sides share.\<close>

method bound_bind uses add = (intro add bound_intros)

end
