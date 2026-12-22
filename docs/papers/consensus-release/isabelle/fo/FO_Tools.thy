theory FO_Tools
  imports Threshold_MLKEM_Release.Random_Function Game_Tools.Game_Tools
begin

text \<open>
  Tools for the Fujisaki-Okamoto proof of theory \<open>FO_Transform\<close>. Nothing here is about
  encryption.

  \<^item> (averaging a bound over a sampled parameter is in \<open>Game_Tools\<close>);
  \<^item> a construction that queries a random oracle: with the function drawn at the start it is
    the same as with the values sampled on demand (\<open>construction_lazy\<close>, from
    \<open>Random_Function.rand_fun_exec\<close>);
  \<^item> a value the oracle needs once may be drawn before the run (\<open>presample\<close>);
  \<^item> two deterministic oracles that agree until a bad state (\<open>det_until_bad\<close>);
  \<^item> a bound on a run by a potential that does not grow in expectation (\<open>exec_gpv_potential\<close>).
\<close>

declare bind_spmf_of_pmf [simp del]

section \<open>Runs related by a projection of the state\<close>

lemma exec_gpv_proj:
  assumes step: "\<And>t q. map_spmf (apsnd \<pi>) (C t q) = Q (\<pi> t) q"
  shows "map_spmf (apsnd \<pi>) (exec_gpv C \<A> t) = exec_gpv Q \<A> (\<pi> t)"
proof -
  have "rel_spmf (\<lambda>(a, t') (b, s'). a = b \<and> s' = \<pi> t') (exec_gpv C \<A> t) (exec_gpv Q \<A> (\<pi> t))"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>t s. s = \<pi> t"])
    show "\<pi> t = \<pi> t" ..
  next
    fix t1 s2 q assume e: "s2 = \<pi> t1"
    show "rel_spmf (\<lambda>(a, t') (b, s'). a = b \<and> s' = \<pi> t') (C t1 q) (Q s2 q)"
      unfolding e step[symmetric] spmf_rel_map by (rule rel_spmf_reflI) (auto simp add: apsnd_def map_prod_def)
  qed
  then have "rel_spmf (=) (map_spmf (apsnd \<pi>) (exec_gpv C \<A> t)) (exec_gpv Q \<A> (\<pi> t))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

section \<open>A construction over a random oracle\<close>

text \<open>
  A construction answers a query of the adversary by a computation that may ask the hash
  oracle. \<open>eager_of C h\<close> runs it against the fixed function h; \<open>lazy_of zp C\<close> runs it against
  a table that is filled on demand with draws from \<open>zp\<close>.
\<close>

definition eager_of :: "('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's, 'x, 'z) gpv) \<Rightarrow> ('x \<Rightarrow> 'z) \<Rightarrow> 's \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" where
  "eager_of C h s q = map_spmf fst (exec_gpv (hO h) (C s q) ())"

definition lazy_of :: "'z pmf \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's, 'x, 'z) gpv) \<Rightarrow> 's \<times> ('x \<rightharpoonup> 'z) \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's \<times> ('x \<rightharpoonup> 'z)) spmf" where
  "lazy_of zp C = (\<lambda>(s, T) q. map_spmf (\<lambda>((r, s'), T'). (r, s', T')) (exec_gpv (ro (spmf_of_pmf zp)) (C s q) T))"

lemma exec_eager_inline:
  "exec_gpv (eager_of C h) \<A> s = map_spmf fst (exec_gpv (hO h) (inline C \<A> s) ())"
proof -
  let ?CC = "\<lambda>(s', u :: unit) y. map_spmf (\<lambda>((x, s'), u). (x, s', u)) (exec_gpv (hO h) (C s' y) u)"
  have step: "?CC (s, ()) q = map_spmf (apsnd (\<lambda>s. (s, ()))) (eager_of C h s q)" for s q
    by (simp add: eager_of_def spmf.map_comp o_def split_def apsnd_def map_prod_def)
  have "exec_gpv ?CC \<A> (s, ()) = map_spmf (apsnd (\<lambda>s. (s, ()))) (exec_gpv (eager_of C h) \<A> s)"
    by (rule exec_gpv_state_emb[where emb="\<lambda>s. (s, ())"]) (rule step)
  then show ?thesis
    unfolding exec_gpv_inline
    by (simp add: spmf.map_comp o_def split_def apsnd_def map_prod_def)
qed

lemma exec_ro_st:
  "exec_gpv (ro_st zp) \<G> (T, ()) = map_spmf (apsnd (\<lambda>T. (T, ()))) (exec_gpv (ro (spmf_of_pmf zp)) \<G> T)"
  by (rule exec_gpv_state_emb[where emb="\<lambda>T. (T, ())"])
     (simp add: ro_st_def spmf.map_comp o_def split_def apsnd_def map_prod_def)

lemma exec_lazy_inline:
  "exec_gpv (ro_st zp) (inline C \<A> s) (T, ())
   = map_spmf (\<lambda>(a, s', T'). ((a, s'), (T', ()))) (exec_gpv (lazy_of zp C) \<A> (s, T))"
proof -
  let ?CC = "\<lambda>(s', \<sigma>) y. map_spmf (\<lambda>((x, s'), \<sigma>). (x, s', \<sigma>)) (exec_gpv (ro_st zp) (C s' y) \<sigma>)"
  have step: "?CC ((\<lambda>(s, T). (s, (T, ()))) st) q = map_spmf (apsnd (\<lambda>(s, T). (s, (T, ())))) (lazy_of zp C st q)" for st q
    by (cases st) (simp add: lazy_of_def exec_ro_st spmf.map_comp o_def split_def apsnd_def map_prod_def)
  have "exec_gpv ?CC \<A> ((\<lambda>(s, T). (s, (T, ()))) (s, T))
      = map_spmf (apsnd (\<lambda>(s, T). (s, (T, ())))) (exec_gpv (lazy_of zp C) \<A> (s, T))"
    by (rule exec_gpv_state_emb[where emb="\<lambda>(s, T). (s, (T, ()))"]) (rule step)
  then show ?thesis
    unfolding exec_gpv_inline
    by (simp add: spmf.map_comp o_def split_def apsnd_def map_prod_def)
qed

text \<open>Lazy sampling under a construction: drawing the function first and running the
  construction on it gives the same (answer, state of the construction) as filling a table on
  demand.\<close>

theorem construction_lazy:
  fixes T :: "'x::finite \<rightharpoonup> 'z" and C :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's, 'x, 'z) gpv"
  shows "rand_fun zp T \<bind> (\<lambda>h. exec_gpv (eager_of C h) \<A> s)
       = map_spmf (\<lambda>(a, s', T'). (a, s')) (exec_gpv (lazy_of zp C) \<A> (s, T))"
proof -
  define Q0 :: "unit \<Rightarrow> unit \<Rightarrow> (unit \<times> unit) spmf" where "Q0 = (\<lambda>_ _. return_pmf None)"
  let ?G = "inline C \<A> s"
  have "rand_fun zp T \<bind> (\<lambda>h. exec_gpv (eager_of C h) \<A> s)
      = map_spmf fst (rand_fun zp T \<bind> (\<lambda>h. exec_gpv (plus_oracle Q0 (hO h)) (right_gpv ?G) ()))"
    by (simp add: exec_eager_inline exec_gpv_plus_oracle_right map_bind_spmf o_def)
  also have "\<dots> = map_spmf fst (map_spmf drop_tab (exec_gpv (lazy_plus zp Q0) (right_gpv ?G) (T, ())))"
    by (simp only: rand_fun_exec)
  also have "exec_gpv (lazy_plus zp Q0) (right_gpv ?G) (T, ()) = exec_gpv (ro_st zp) ?G (T, ())"
    unfolding lazy_plus_def by (rule exec_gpv_plus_oracle_right)
  finally show ?thesis
    by (simp add: exec_lazy_inline spmf.map_comp o_def split_def drop_tab_def)
qed

text \<open>The table of a lazy run is often a function of the construction's own state (it
  remembers what it asked). Then the table can be dropped.\<close>

definition low :: "'z pmf \<Rightarrow> ('t \<Rightarrow> 'x \<rightharpoonup> 'z) \<Rightarrow> ('t \<Rightarrow> 'q \<Rightarrow> ('r \<times> 't, 'x, 'z) gpv) \<Rightarrow> 't \<Rightarrow> 'q \<Rightarrow> ('r \<times> 't) spmf" where
  "low zp tab C t q = map_spmf fst (exec_gpv (ro (spmf_of_pmf zp)) (C t q) (tab t))"

lemma exec_lazy_low:
  assumes cons: "\<And>t q r t' T'. ((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp)) (C t q) (tab t)) \<Longrightarrow> T' = tab t'"
  shows "exec_gpv (lazy_of zp C) \<A> (t, tab t) = map_spmf (apsnd (\<lambda>t. (t, tab t))) (exec_gpv (low zp tab C) \<A> t)"
proof (rule exec_gpv_state_emb[where emb="\<lambda>t. (t, tab t)"])
  fix t q
  show "lazy_of zp C (t, tab t) q = map_spmf (apsnd (\<lambda>t. (t, tab t))) (low zp tab C t q)"
    unfolding lazy_of_def low_def spmf.map_comp o_def prod.case
    by (rule map_spmf_cong[OF refl]) (auto simp add: apsnd_def map_prod_def dest: cons)
qed

lemma in_exec_pause:
  assumes "((r, t'), T') \<in> set_spmf (exec_gpv (ro Z) (Pause x (\<lambda>v. Done (f v))) T)"
  shows "\<exists>v. T' = T(x \<mapsto> v) \<and> (T x = None \<or> T x = Some v) \<and> (r, t') = f v"
  using assms by (auto simp add: ro_def map_upd_triv split: option.split_asm)

theorem construction_low:
  fixes C :: "'t \<Rightarrow> 'q \<Rightarrow> ('r \<times> 't, 'x::finite, 'z) gpv"
  assumes cons: "\<And>t q r t' T'. ((r, t'), T') \<in> set_spmf (exec_gpv (ro (spmf_of_pmf zp)) (C t q) (tab t)) \<Longrightarrow> T' = tab t'"
  shows "rand_fun zp (tab t) \<bind> (\<lambda>h. exec_gpv (eager_of C h) \<A> t) = exec_gpv (low zp tab C) \<A> t"
proof -
  have "exec_gpv (lazy_of zp C) \<A> (t, tab t) = map_spmf (apsnd (\<lambda>t. (t, tab t))) (exec_gpv (low zp tab C) \<A> t)"
    by (rule exec_lazy_low) (rule cons)
  then show ?thesis
    unfolding construction_lazy by (simp add: spmf.map_comp o_def split_def apsnd_def map_prod_def)
qed

section \<open>The random function at one point\<close>

lemma rand_fun_upd:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  shows "map_spmf (\<lambda>h. h(x := v)) (rand_fun zp T) = rand_fun zp (T(x \<mapsto> v))"
proof -
  let ?A = "UNIV - {x}"
  have U: "Pi_pmf UNIV undefined p = Pi_pmf (insert x ?A) undefined p" for p :: "'x \<Rightarrow> 'z pmf"
    by (rule arg_cong[where f="\<lambda>B. Pi_pmf B undefined p"]) auto
  have t1: "tab_pmf zp (T(x \<mapsto> v)) x = return_pmf v" by (simp add: tab_pmf_def)
  have c: "Pi_pmf ?A undefined (tab_pmf zp (T(x \<mapsto> v))) = Pi_pmf ?A undefined (tab_pmf zp T)"
    by (rule Pi_pmf_cong) (auto simp add: tab_pmf_def)
  have a: "Pi_pmf UNIV undefined (tab_pmf zp (T(x \<mapsto> v)))
      = bind_pmf (Pi_pmf ?A undefined (tab_pmf zp T)) (\<lambda>f. return_pmf (f(x := v)))"
    unfolding U by (subst Pi_pmf_insert') (simp_all add: c t1 bind_return_pmf)
  have b: "Pi_pmf UNIV undefined (tab_pmf zp T)
      = bind_pmf (tab_pmf zp T x) (\<lambda>y. bind_pmf (Pi_pmf ?A undefined (tab_pmf zp T)) (\<lambda>f. return_pmf (f(x := y))))"
    unfolding U by (subst Pi_pmf_insert') simp_all
  have "map_pmf (\<lambda>h. h(x := v)) (Pi_pmf UNIV undefined (tab_pmf zp T)) = Pi_pmf UNIV undefined (tab_pmf zp (T(x \<mapsto> v)))"
    unfolding a unfolding b by (simp add: map_bind_pmf bind_return_pmf map_pmf_def[symmetric] pmf.map_comp o_def)
  then show ?thesis unfolding rand_fun_def by simp
qed

text \<open>The value of a random function at a point x is independent of the rest: draw the value
  v, draw another function, and put v at x.\<close>

lemma rand_fun_point:
  fixes F :: "('x::finite \<Rightarrow> 'z) \<Rightarrow> 'a spmf"
  shows "rand_fun zp Map.empty \<bind> F = spmf_of_pmf zp \<bind> (\<lambda>v. rand_fun zp Map.empty \<bind> (\<lambda>h. F (h(x := v))))"
proof -
  have "spmf_of_pmf zp \<bind> (\<lambda>v. rand_fun zp Map.empty \<bind> (\<lambda>h. F (h(x := v))))
      = spmf_of_pmf zp \<bind> (\<lambda>v. map_spmf (\<lambda>h. h(x := v)) (rand_fun zp Map.empty) \<bind> F)"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = spmf_of_pmf zp \<bind> (\<lambda>v. rand_fun zp (Map.empty(x \<mapsto> v)) \<bind> F)"
    by (simp only: rand_fun_upd)
  also have "\<dots> = rand_fun zp Map.empty \<bind> F"
    by (subst (2) rand_fun_step[where x=x]) (simp_all add: bind_spmf_assoc)
  finally show ?thesis ..
qed

text \<open>A random function on a one-point domain is one draw.\<close>

lemma rand_fun_unit:
  fixes F :: "(unit \<Rightarrow> 'z) \<Rightarrow> 'a spmf"
  shows "rand_fun zp Map.empty \<bind> F = spmf_of_pmf zp \<bind> (\<lambda>v. F (\<lambda>_. v))"
proof -
  have e: "rand_fun zp (Map.empty(() \<mapsto> v)) \<bind> F = F (\<lambda>_. v)" for v
  proof -
    have "rand_fun zp (Map.empty(() \<mapsto> v)) \<bind> F = bind_spmf (rand_fun zp (Map.empty(() \<mapsto> v))) (\<lambda>_. F (\<lambda>_. v))"
    proof (rule bind_spmf_cong[OF refl])
      fix h assume "h \<in> set_spmf (rand_fun zp (Map.empty(() \<mapsto> v)))"
      then have "h () = v" by (rule rand_fun_fixed) simp
      then have "h = (\<lambda>_. v)" by (auto simp add: fun_eq_iff)
      then show "F h = F (\<lambda>_. v)" by simp
    qed
    then show ?thesis by (simp add: bind_spmf_const lossless_weight_spmfD)
  qed
  show ?thesis
    by (subst rand_fun_step[where x="()"]) (simp_all add: bind_spmf_assoc e)
qed

text \<open>A value that a construction asks for at most at one point of the run may be drawn
  before the run.\<close>

theorem presample:
  fixes C :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's, unit, 'z) gpv"
  shows "spmf_of_pmf zp \<bind> (\<lambda>v. exec_gpv (eager_of C (\<lambda>_. v)) \<A> s)
       = map_spmf (\<lambda>(a, s', T'). (a, s')) (exec_gpv (lazy_of zp C) \<A> (s, Map.empty))"
  unfolding construction_lazy[symmetric] by (rule rand_fun_unit[symmetric])

section \<open>Deterministic oracles that agree until a bad state\<close>

definition dfun :: "('s \<Rightarrow> 'q \<Rightarrow> 'r \<times> 's) \<Rightarrow> 's \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" where
  "dfun f s q = return_spmf (f s q)"

lemma exec_det_proj:
  assumes "\<And>t q. apsnd \<pi> (f t q) = g (\<pi> t) q"
  shows "map_spmf (apsnd \<pi>) (exec_gpv (dfun f) \<A> t) = exec_gpv (dfun g) \<A> (\<pi> t)"
  by (rule exec_gpv_proj) (simp add: dfun_def assms)

text \<open>
  Two oracles over the interface (other queries + hash queries) that answer every query with
  one definite answer of the right kind. From a state that satisfies the invariant and is not
  bad they give the same result, or both go to a bad state; bad states stay bad. Then the
  outputs of the two runs differ with probability at most that of ending in a bad state.
  The adversary has to end with probability 1 (\<open>plossless_gpv\<close>).
\<close>

theorem det_until_bad:
  fixes f1 f2 :: "'s \<Rightarrow> 'q + 'x \<Rightarrow> ('r + 'z) \<times> 's"
  assumes step: "\<And>s q. \<lbrakk> I s; \<not> bad s \<rbrakk> \<Longrightarrow> (f1 s q = f2 s q \<and> I (snd (f2 s q))) \<or> (bad (snd (f1 s q)) \<and> bad (snd (f2 s q)))"
    and sticky: "\<And>s q. bad s \<Longrightarrow> bad (snd (f1 s q)) \<and> bad (snd (f2 s q))"
    and typed: "\<And>s q. isl (fst (f1 s q)) = isl q \<and> isl (fst (f2 s q)) = isl q"
    and ll: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
    and init: "I s0" "\<not> bad s0"
  shows "\<bar>spmf (map_spmf fst (exec_gpv (dfun f1) \<A> s0)) True - spmf (map_spmf fst (exec_gpv (dfun f2) \<A> s0)) True\<bar>
       \<le> spmf (map_spmf (\<lambda>ys. bad (snd ys)) (exec_gpv (dfun f2) \<A> s0)) True"
proof -
  let ?\<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full :: ('q + 'x, 'r + 'z) \<I>"
  have WT: "?\<I> \<turnstile>c dfun f s \<surd>" if "\<And>s q. isl (fst (f s q)) = isl q" for f :: "'s \<Rightarrow> 'q + 'x \<Rightarrow> ('r + 'z) \<times> 's" and s
  proof (rule WT_calleeI)
    fix q y s' assume "(y, s') \<in> set_spmf (dfun f s q)"
    then have y: "y = fst (f s q)" by (cases "f s q") (simp add: dfun_def)
    show "y \<in> responses_\<I> ?\<I> q" using that[of s q] unfolding y by (cases q; cases "fst (f s q)") auto
  qed
  have t1: "isl (fst (f1 s q)) = isl q" and t2: "isl (fst (f2 s q)) = isl q" for s q using typed[of s q] by simp_all
  show ?thesis
  proof (until_bad bad I)
    fix s q assume "I s" "\<not> bad s"
    then show "rel_spmf (\<lambda>(a, s1) (b, s2). bad s1 = bad s2 \<and> (\<not> bad s2 \<longrightarrow> a = b \<and> s1 = s2 \<and> I s2)) (dfun f1 s q) (dfun f2 s q)"
      using step[of s q] by (auto simp add: dfun_def split_def)
  next
    fix s q y s' assume "bad s" "(y, s') \<in> set_spmf (dfun f1 s q)"
    then show "bad s'" using sticky[of s q] by (cases "f1 s q") (auto simp add: dfun_def)
  next
    fix s q y s' assume "bad s" "(y, s') \<in> set_spmf (dfun f2 s q)"
    then show "bad s'" using sticky[of s q] by (cases "f2 s q") (auto simp add: dfun_def)
  qed (rule WT[OF t1] WT[OF t2] ll WT_gpv_full_plus init | simp add: dfun_def)+
qed

section \<open>A potential that does not grow\<close>

text \<open>
  \<open>W s\<close> is a test on the state; its probability of success is the potential of s. If no
  oracle call increases the potential in expectation, the test succeeds at the end of the run
  with probability at most the potential at the start. (A count of calls is not needed.)
\<close>

theorem exec_gpv_potential:
  fixes W :: "'s \<Rightarrow> bool spmf"
  assumes step: "\<And>s x. spmf (callee s x \<bind> (\<lambda>ys. W (snd ys))) True \<le> spmf (W s) True"
  shows "spmf (exec_gpv callee gpv s \<bind> (\<lambda>ys. W (snd ys))) True \<le> spmf (W s) True"
proof -
  have "ennreal (spmf (exec_gpv callee gpv s \<bind> (\<lambda>ys. W (snd ys))) True) \<le> ennreal (spmf (W s) True)"
  proof (induction arbitrary: gpv s rule: exec_gpv_fixp_induct)
  case adm show ?case by (rule cont_intro ccpo_class.admissible_leI)+
next
  case bottom show ?case by simp
next
  case (step exec_gpv')
  have IH: "spmf (exec_gpv' gpv s \<bind> (\<lambda>ys. W (snd ys))) True \<le> spmf (W s) True" for gpv s
    using step.IH[of gpv s] by simp
  have "(the_gpv gpv \<bind> case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. callee s out \<bind> (\<lambda>(x, y). exec_gpv' (c x) y))) \<bind> (\<lambda>ys. W (snd ys))
      = the_gpv gpv \<bind> (\<lambda>g. case g of Pure x \<Rightarrow> W s | IO out c \<Rightarrow> callee s out \<bind> (\<lambda>(x, y). exec_gpv' (c x) y \<bind> (\<lambda>ys. W (snd ys))))"
    by (auto simp add: bind_spmf_assoc split_def intro!: bind_spmf_cong split: generat.split)
  also have "spmf \<dots> True \<le> spmf (W s) True"
  proof (rule spmf_bind_le_const)
    fix g assume "g \<in> set_spmf (the_gpv gpv)"
    show "spmf (case g of Pure x \<Rightarrow> W s | IO out c \<Rightarrow> callee s out \<bind> (\<lambda>(x, y). exec_gpv' (c x) y \<bind> (\<lambda>ys. W (snd ys)))) True \<le> spmf (W s) True"
    proof (cases g)
      case (Pure x) then show ?thesis by simp
    next
      case (IO out c)
      have "spmf (callee s out \<bind> (\<lambda>(x, y). exec_gpv' (c x) y \<bind> (\<lambda>ys. W (snd ys)))) True
          \<le> spmf (callee s out \<bind> (\<lambda>ys. W (snd ys))) True"
        by (rule spmf_bind_mono) (auto simp add: split_def intro: IH)
      also have "\<dots> \<le> spmf (W s) True" by (rule assms)
      finally show ?thesis using IO by simp
    qed
  qed simp
  finally show ?case by simp
qed
  then show ?thesis by simp
qed

end
