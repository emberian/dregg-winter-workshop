theory Commit_Hit
  imports Commit_Program "HOL-Library.Numeral_Type"
begin

text \<open>
  The flag of the programmed commitment game (\<open>Commit_Program\<close>): the adversary hashes the
  point of a commitment before that commitment is opened. Here the points get their structure.
  The point of party j is \<open>mk j v (b j)\<close>: its index, a salt v, and a body (for the opening
  commitment of the packed session: the blind share and the shares of the public vector). The
  salts are independent and uniform on a finite set, and independent of the bodies and of the
  state of the rest of the game, so the rest of the game cannot use a salt: a salt appears only
  in the answer to the request to open its commitment. Two points with different indices or
  different salts differ (\<open>mk_inj\<close>).

  \<open>commit_hit_bound\<close>: against an adversary that makes at most q hash queries, the flag has
  probability at most q divided by the number of salts. The number of parties does not enter:
  a query names one index, so it can hit the point of one party only.

  The proof does not move the drawing of the salts. It is an induction over the run in which the
  salts of the commitments that are not open are averaged at every step: those salts have not
  influenced the run so far, the answer to a hash query does not depend on them, and the
  request to open party j fixes the salt of j and leaves the others averaged
  (\<open>Pi_pmf_insert'\<close>). The statement is for a classical adversary.
\<close>

section \<open>Salted points\<close>

definition is_hq :: "'q + 'x + nat \<Rightarrow> bool" where
  "is_hq q = (case q of Inl _ \<Rightarrow> False | Inr (Inl _) \<Rightarrow> True | Inr (Inr _) \<Rightarrow> False)"

lemma is_hq_simps [simp]: "\<not> is_hq (Inl q)" "is_hq (Inr (Inl x))" "\<not> is_hq (Inr (Inr j))"
  by (simp_all add: is_hq_def)

definition spts :: "nat \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> 'x) \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> 'x list" where
  "spts n pt \<tau> = map (\<lambda>j. pt j (\<tau> j)) [0..<n]"

lemma length_spts [simp]: "length (spts n pt \<tau>) = n"
  by (simp add: spts_def)

lemma spts_nth [simp]: "j < n \<Longrightarrow> spts n pt \<tau> ! j = pt j (\<tau> j)"
  by (simp add: spts_def)

lemma spts_cong: "(\<And>j. j < n \<Longrightarrow> \<tau> j = \<tau>' j) \<Longrightarrow> spts n pt \<tau> = spts n pt \<tau>'"
  by (simp add: spts_def)

lemma is_unop_spts: "is_unop (spts n pt \<tau>) R x \<longleftrightarrow> (\<exists>i<n. i \<notin> R \<and> pt i (\<tau> i) = x)"
  by (auto simp add: is_unop_def)

text \<open>The salts in force: those of \<open>\<rho>\<close> for the commitments that are not open, those of
  \<open>\<tau>\<close> for the others.\<close>

definition ovr :: "nat \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> nat \<Rightarrow> 'v" where
  "ovr n R \<tau> \<rho> = (\<lambda>j. if j < n \<and> j \<notin> R then \<rho> j else \<tau> j)"

lemma ovr_open: "j < n \<Longrightarrow> j \<notin> R \<Longrightarrow> ovr n R \<tau> (\<rho>(j := v)) = ovr n (insert j R) (\<tau>(j := v)) \<rho>"
  by (auto simp add: ovr_def fun_eq_iff)

lemma ovr_same: "\<not> (j < n \<and> j \<notin> R) \<Longrightarrow> ovr n (insert j R) \<tau> \<rho> = ovr n R \<tau> \<rho>"
  by (auto simp add: ovr_def fun_eq_iff)

text \<open>The programmed oracle with the salts as a component of the state that never changes.\<close>

definition csalt :: "'z spmf \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> 'x) \<Rightarrow> 'z list
    \<Rightarrow> (('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool) \<times> (nat \<Rightarrow> 'v) \<Rightarrow> 'q + 'x + nat
    \<Rightarrow> (('r + 'z + 'x option) \<times> (('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool) \<times> (nat \<Rightarrow> 'v)) spmf" where
  "csalt zgen Q n pt cs = (\<lambda>(t, \<tau>) q. map_spmf (\<lambda>(a, t'). (a, t', \<tau>)) (cprog zgen Q (spts n pt \<tau>) cs t q))"

lemma csalt_Q:
  "csalt zgen Q n pt cs ((T, s, R, b), \<tau>) (Inl qq) = map_spmf (\<lambda>(r, s'). (Inl r, (T, s', R, b), \<tau>)) (Q s qq)"
  by (simp add: csalt_def spmf.map_comp o_def split_def)

lemma csalt_H:
  "csalt zgen Q n pt cs ((T, s, R, b), \<tau>) (Inr (Inl x))
   = map_spmf (\<lambda>(y, T'). (Inr (Inl y), (T', s, R, b \<or> is_unop (spts n pt \<tau>) R x), \<tau>)) (ro zgen T x)"
  by (simp add: csalt_def spmf.map_comp o_def split_def)

lemma csalt_O:
  "csalt zgen Q n pt cs ((T, s, R, b), \<tau>) (Inr (Inr j))
   = return_spmf (Inr (Inr (if j < n then Some (pt j (\<tau> j)) else None)),
       ((if j < n \<and> j \<notin> R then T(pt j (\<tau> j) \<mapsto> cs ! j) else T), s, insert j R, b), \<tau>)"
  by (simp add: csalt_def)

lemma csalt_exec:
  "exec_gpv (csalt zgen Q n pt cs) \<A> (t, \<tau>)
   = map_spmf (apsnd (\<lambda>t'. (t', \<tau>))) (exec_gpv (cprog zgen Q (spts n pt \<tau>) cs) \<A> t)"
  by (rule exec_gpv_state_emb[where emb="\<lambda>t'. (t', \<tau>)"])
     (simp add: csalt_def apsnd_def map_prod_def split_def)

definition endbad :: "'a \<times> (('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool) \<times> 'w \<Rightarrow> bool" where
  "endbad z = cbad (fst (snd z))"

section \<open>One hash query hits with probability at most one over the number of salts\<close>

lemma pmf_integrable_bdd:
  fixes f :: "'a \<Rightarrow> real"
  assumes "\<And>x. \<bar>f x\<bar> \<le> B"
  shows "integrable (measure_pmf p) f"
  by (rule measure_pmf.integrable_const_bound[where B=B]) (use assms in auto)

lemma hit_one:
  fixes pt :: "nat \<Rightarrow> 'v \<Rightarrow> 'x"
  assumes fin: "finite SALT" and ne: "SALT \<noteq> {}" and fU: "finite U"
    and inj: "\<And>i v i' v'. i \<in> U \<Longrightarrow> i' \<in> U \<Longrightarrow> pt i v = pt i' v' \<Longrightarrow> i = i' \<and> v = v'"
  shows "measure (measure_pmf (Pi_pmf U dflt (\<lambda>_. pmf_of_set SALT))) {\<rho>. \<exists>i\<in>U. pt i (\<rho> i) = x}
       \<le> 1 / real (card SALT)"
proof (cases "\<exists>i\<in>U. \<exists>v. pt i v = x")
  case False
  then have "{\<rho>. \<exists>i\<in>U. pt i (\<rho> i) = x} = {}" by auto
  then show ?thesis by simp
next
  case True
  then obtain i0 v0 where i0: "i0 \<in> U" and e: "pt i0 v0 = x" by blast
  let ?P = "Pi_pmf U dflt (\<lambda>_. pmf_of_set SALT)"
  have sub: "{\<rho>. \<exists>i\<in>U. pt i (\<rho> i) = x} \<subseteq> (\<lambda>\<rho>. \<rho> i0) -` {v0}"
  proof
    fix \<rho> assume "\<rho> \<in> {\<rho>. \<exists>i\<in>U. pt i (\<rho> i) = x}"
    then obtain i where i: "i \<in> U" and p: "pt i (\<rho> i) = x" by blast
    have "i = i0 \<and> \<rho> i = v0" by (rule inj[OF i i0]) (simp add: p e)
    then show "\<rho> \<in> (\<lambda>\<rho>. \<rho> i0) -` {v0}" by auto
  qed
  have "measure (measure_pmf ?P) {\<rho>. \<exists>i\<in>U. pt i (\<rho> i) = x} \<le> measure (measure_pmf ?P) ((\<lambda>\<rho>. \<rho> i0) -` {v0})"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> = measure (measure_pmf (map_pmf (\<lambda>\<rho>. \<rho> i0) ?P)) {v0}"
    by simp
  also have "\<dots> = pmf (pmf_of_set SALT) v0"
    using i0 by (simp add: Pi_pmf_component[OF fU] measure_pmf_single)
  also have "\<dots> \<le> 1 / real (card SALT)"
    using fin ne by (simp add: indicator_def)
  finally show ?thesis .
qed

section \<open>The run, with the salts that are not open averaged\<close>

lemma hit_run:
  fixes zgen :: "'z spmf" and Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and pt :: "nat \<Rightarrow> 'v \<Rightarrow> 'x"
    and \<A> :: "('a, 'q + 'x + nat, 'r + 'z + 'x option) gpv"
  assumes fin: "finite SALT" and ne: "SALT \<noteq> {}"
    and inj: "\<And>i v i' v'. i < n \<Longrightarrow> i' < n \<Longrightarrow> pt i v = pt i' v' \<Longrightarrow> i = i' \<and> v = v'"
    and bnd: "interaction_bounded_by is_hq \<A> (enat q)"
  shows "ennreal (spmf (bind_spmf (spmf_of_pmf (Pi_pmf ({..<n} - R) dflt (\<lambda>_. pmf_of_set SALT)))
            (\<lambda>\<rho>. map_spmf endbad (exec_gpv (csalt zgen Q n pt cs) \<A> ((T, s, R, False), ovr n R \<tau> \<rho>)))) True)
       \<le> ennreal (real q / real (card SALT))"
  using bnd
proof (induction arbitrary: \<A> q T s R \<tau> rule: exec_gpv_fixp_induct)
  case adm show ?case by (rule cont_intro ccpo_class.admissible_leI)+
next
  case bottom show ?case by simp
next
  case (step f)
  define N where "N = real (card SALT)"
  have N0: "0 < N" using fin ne by (simp add: N_def card_gt_0_iff)
  define PP where "PP R = spmf_of_pmf (Pi_pmf ({..<n} - R) dflt (\<lambda>_. pmf_of_set SALT))" for R
  have IH: "spmf (bind_spmf (PP R') (\<lambda>\<rho>. map_spmf endbad (f \<A>' ((T', s', R', False), ovr n R' \<tau>' \<rho>)))) True \<le> real q' / N"
    if "interaction_bounded_by is_hq \<A>' (enat q')" for \<A>' q' T' s' R' \<tau>'
  proof -
    have "ennreal (spmf (bind_spmf (PP R') (\<lambda>\<rho>. map_spmf endbad (f \<A>' ((T', s', R', False), ovr n R' \<tau>' \<rho>)))) True)
        \<le> ennreal (real q' / N)"
      unfolding PP_def N_def by (rule step.IH[OF that])
    moreover have "0 \<le> real q' / N" using N0 by simp
    ultimately show ?thesis by (simp only: ennreal_le_iff)
  qed
  have comm: "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (bind_spmf (the_gpv \<A>) (K \<rho>)))
      = bind_spmf (the_gpv \<A>) (\<lambda>gn. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (K \<rho> gn)))" for K :: "_ \<Rightarrow> _ \<Rightarrow> ('a \<times> (('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool) \<times> (nat \<Rightarrow> 'v)) spmf"
    unfolding map_bind_spmf o_def by (rule bind_commute_spmf)
  have main: "spmf (bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (case_generat (\<lambda>x. return_spmf (x, (T, s, R, False), ovr n R \<tau> \<rho>))
            (\<lambda>out c. csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) out \<bind> (\<lambda>(x, y). f (c x) y)) gn))) True
        \<le> real q / N"
    if gn: "gn \<in> set_spmf (the_gpv \<A>)" for gn
  proof (cases gn)
    case (Pure x)
    have "spmf (bind_spmf (PP R) (\<lambda>\<rho>. return_spmf False)) True = 0"
      by (simp add: bind_spmf_const spmf_scale_spmf)
    then show ?thesis using N0 by (simp add: Pure endbad_def cbad_def)
  next
    case (IO out c)
    have mem: "IO out c \<in> set_spmf (the_gpv \<A>)" using gn IO by simp
    show ?thesis
    proof (cases out)
      case (Inl qq)
      have b': "interaction_bounded_by is_hq (c r) (enat q)" for r
        by (rule interaction_bounded_by_contD_ignore[OF step.prems mem])
      have "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inl qq) \<bind> (\<lambda>(x, y). f (c x) y)))
          = bind_spmf (PP R) (\<lambda>\<rho>. Q s qq \<bind> (\<lambda>rs. map_spmf endbad (f (c (Inl (fst rs))) ((T, snd rs, R, False), ovr n R \<tau> \<rho>))))"
        by (simp add: csalt_Q map_bind_spmf bind_map_spmf o_def split_def)
      also have "\<dots> = Q s qq \<bind> (\<lambda>rs. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inl (fst rs))) ((T, snd rs, R, False), ovr n R \<tau> \<rho>))))"
        by (rule bind_commute_spmf)
      finally have e: "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inl qq) \<bind> (\<lambda>(x, y). f (c x) y)))
          = Q s qq \<bind> (\<lambda>rs. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inl (fst rs))) ((T, snd rs, R, False), ovr n R \<tau> \<rho>))))" .
      have "spmf (Q s qq \<bind> (\<lambda>rs. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inl (fst rs))) ((T, snd rs, R, False), ovr n R \<tau> \<rho>))))) True
          \<le> real q / N"
        by (rule spmf_bind_leI) (use N0 in \<open>auto intro!: IH b'\<close>)
      then show ?thesis by (simp add: IO Inl e)
    next
      case (Inr o2)
      show ?thesis
      proof (cases o2)
        case x: (Inl x)
        have cd: "0 < enat q \<and> interaction_bounded_by is_hq (c r) (enat q - 1)" for r
          by (rule interaction_bounded_by_contD[OF step.prems mem]) (simp add: Inr x)
        from cd have "0 < q" by (simp add: zero_enat_def)
        then obtain q' where q: "q = Suc q'" by (cases q) auto
        have b': "interaction_bounded_by is_hq (c r) (enat q')" for r
          using cd[of r] by (simp add: q one_enat_def)
        define hit where "hit \<rho> = is_unop (spts n pt (ovr n R \<tau> \<rho>)) R x" for \<rho>
        have "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inr (Inl x)) \<bind> (\<lambda>(x, y). f (c x) y)))
            = bind_spmf (PP R) (\<lambda>\<rho>. ro zgen T x \<bind> (\<lambda>yT. map_spmf endbad (f (c (Inr (Inl (fst yT)))) ((snd yT, s, R, hit \<rho>), ovr n R \<tau> \<rho>))))"
          by (simp add: csalt_H map_bind_spmf bind_map_spmf o_def split_def hit_def)
        also have "\<dots> = ro zgen T x \<bind> (\<lambda>yT. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inl (fst yT)))) ((snd yT, s, R, hit \<rho>), ovr n R \<tau> \<rho>))))"
          by (rule bind_commute_spmf)
        finally have e: "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inr (Inl x)) \<bind> (\<lambda>(x, y). f (c x) y)))
            = ro zgen T x \<bind> (\<lambda>yT. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inl (fst yT)))) ((snd yT, s, R, hit \<rho>), ovr n R \<tau> \<rho>))))" .
        have one: "spmf (bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inl y))) ((T', s, R, hit \<rho>), ovr n R \<tau> \<rho>)))) True \<le> real q / N"
          for y T'
        proof -
          let ?Pi = "Pi_pmf ({..<n} - R) dflt (\<lambda>_. pmf_of_set SALT)"
          define F where "F \<rho> b = spmf (map_spmf endbad (f (c (Inr (Inl y))) ((T', s, R, b), ovr n R \<tau> \<rho>))) True" for \<rho> b
          have F01: "0 \<le> F \<rho> b" "F \<rho> b \<le> 1" for \<rho> b
            by (simp_all add: F_def pmf_le_1)
          have iF: "integrable (measure_pmf ?Pi) (\<lambda>\<rho>. F \<rho> (g \<rho>))" for g
          proof (rule pmf_integrable_bdd[where B=1])
            fix \<rho> show "\<bar>F \<rho> (g \<rho>)\<bar> \<le> 1" using F01[of \<rho> "g \<rho>"] by simp
          qed
          have iI: "integrable (measure_pmf ?Pi) (\<lambda>\<rho>. indicat_real {\<rho>. hit \<rho>} \<rho>)"
            by (rule pmf_integrable_bdd[where B=1]) (simp add: indicator_def)
          have "spmf (bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inl y))) ((T', s, R, hit \<rho>), ovr n R \<tau> \<rho>)))) True
              = (\<integral>\<rho>. F \<rho> (hit \<rho>) \<partial>measure_pmf ?Pi)"
            by (simp add: PP_def F_def pmf_bind)
          also have "\<dots> \<le> (\<integral>\<rho>. indicat_real {\<rho>. hit \<rho>} \<rho> + F \<rho> False \<partial>measure_pmf ?Pi)"
          proof (rule integral_mono[OF iF])
            show "integrable (measure_pmf ?Pi) (\<lambda>\<rho>. indicat_real {\<rho>. hit \<rho>} \<rho> + F \<rho> False)"
              by (rule Bochner_Integration.integrable_add[OF iI iF])
            fix \<rho>
            show "F \<rho> (hit \<rho>) \<le> indicat_real {\<rho>. hit \<rho>} \<rho> + F \<rho> False"
              using F01[of \<rho> True] F01[of \<rho> False] by (cases "hit \<rho>") (simp_all add: indicator_def)
          qed
          also have "\<dots> = measure (measure_pmf ?Pi) {\<rho>. hit \<rho>} + (\<integral>\<rho>. F \<rho> False \<partial>measure_pmf ?Pi)"
            by (subst Bochner_Integration.integral_add[OF iI iF]) simp
          also have "(\<integral>\<rho>. F \<rho> False \<partial>measure_pmf ?Pi)
              = spmf (bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inl y))) ((T', s, R, False), ovr n R \<tau> \<rho>)))) True"
            by (simp add: PP_def F_def pmf_bind)
          also have "\<dots> \<le> real q' / N" by (rule IH[OF b'])
          also have "{\<rho>. hit \<rho>} = {\<rho>. \<exists>i\<in>{..<n} - R. pt i (\<rho> i) = x}"
            by (auto simp add: hit_def is_unop_spts ovr_def)
          also have "measure (measure_pmf ?Pi) {\<rho>. \<exists>i\<in>{..<n} - R. pt i (\<rho> i) = x} \<le> 1 / N"
            unfolding N_def by (rule hit_one[OF fin ne]) (use inj in auto)
          finally show ?thesis by (simp add: q add_divide_distrib)
        qed
        have "spmf (ro zgen T x \<bind> (\<lambda>yT. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inl (fst yT)))) ((snd yT, s, R, hit \<rho>), ovr n R \<tau> \<rho>))))) True
            \<le> real q / N"
          by (rule spmf_bind_leI) (use N0 in \<open>auto intro!: one\<close>)
        then show ?thesis by (simp add: IO Inr x e)
      next
        case j: (Inr j)
        have b': "interaction_bounded_by is_hq (c r) (enat q)" for r
          by (rule interaction_bounded_by_contD_ignore[OF step.prems mem])
        show ?thesis
        proof (cases "j < n \<and> j \<notin> R")
          case True
          then have jn: "j < n" and jR: "j \<notin> R" by simp_all
          have U: "{..<n} - R = insert j ({..<n} - insert j R)" using jn jR by auto
          have split: "PP R = spmf_of_pmf (pmf_of_set SALT) \<bind> (\<lambda>v. bind_spmf (PP (insert j R)) (\<lambda>\<rho>'. return_spmf (\<rho>'(j := v))))"
            unfolding PP_def U
            by (subst Pi_pmf_insert') (simp_all add: spmf_of_pmf_bind)
          have "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inr (Inr j)) \<bind> (\<lambda>(x, y). f (c x) y)))
              = bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inr (Some (pt j (\<rho> j)))))) ((T(pt j (\<rho> j) \<mapsto> cs ! j), s, insert j R, False), ovr n R \<tau> \<rho>)))"
            using jn jR by (simp add: csalt_O ovr_def)
          also have "\<dots> = spmf_of_pmf (pmf_of_set SALT) \<bind> (\<lambda>v. bind_spmf (PP (insert j R)) (\<lambda>\<rho>'.
                map_spmf endbad (f (c (Inr (Inr (Some (pt j v))))) ((T(pt j v \<mapsto> cs ! j), s, insert j R, False), ovr n (insert j R) (\<tau>(j := v)) \<rho>'))))"
            unfolding split bind_spmf_assoc return_bind_spmf by (simp add: ovr_open[OF jn jR])
          finally have e: "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inr (Inr j)) \<bind> (\<lambda>(x, y). f (c x) y)))
              = spmf_of_pmf (pmf_of_set SALT) \<bind> (\<lambda>v. bind_spmf (PP (insert j R)) (\<lambda>\<rho>'.
                map_spmf endbad (f (c (Inr (Inr (Some (pt j v))))) ((T(pt j v \<mapsto> cs ! j), s, insert j R, False), ovr n (insert j R) (\<tau>(j := v)) \<rho>'))))" .
          have "spmf (spmf_of_pmf (pmf_of_set SALT) \<bind> (\<lambda>v. bind_spmf (PP (insert j R)) (\<lambda>\<rho>'.
                map_spmf endbad (f (c (Inr (Inr (Some (pt j v))))) ((T(pt j v \<mapsto> cs ! j), s, insert j R, False), ovr n (insert j R) (\<tau>(j := v)) \<rho>'))))) True
              \<le> real q / N"
            by (rule spmf_bind_leI) (use N0 in \<open>auto intro!: IH b'\<close>)
          then show ?thesis unfolding IO Inr j generat.case e .
        next
          case False
          have same: "PP (insert j R) = PP R"
          proof -
            have "{..<n} - insert j R = {..<n} - R" using False by auto
            then show ?thesis by (simp add: PP_def)
          qed
          have ans: "(if j < n then Some (pt j (ovr n R \<tau> \<rho> j)) else None) = (if j < n then Some (pt j (\<tau> j)) else None)" for \<rho>
            using False by (simp add: ovr_def)
          have "bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) (Inr (Inr j)) \<bind> (\<lambda>(x, y). f (c x) y)))
              = bind_spmf (PP (insert j R)) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inr (if j < n then Some (pt j (\<tau> j)) else None))))
                  ((T, s, insert j R, False), ovr n (insert j R) \<tau> \<rho>)))"
            using False by (simp add: csalt_O ans same ovr_same[OF False])
          moreover have "spmf (bind_spmf (PP (insert j R)) (\<lambda>\<rho>. map_spmf endbad (f (c (Inr (Inr (if j < n then Some (pt j (\<tau> j)) else None))))
                  ((T, s, insert j R, False), ovr n (insert j R) \<tau> \<rho>)))) True \<le> real q / N"
            by (rule IH[OF b'])
          ultimately show ?thesis unfolding IO Inr j generat.case by simp
        qed
      qed
    qed
  qed
  have "spmf (the_gpv \<A> \<bind> (\<lambda>gn. bind_spmf (PP R) (\<lambda>\<rho>. map_spmf endbad (case_generat (\<lambda>x. return_spmf (x, (T, s, R, False), ovr n R \<tau> \<rho>))
            (\<lambda>out c. csalt zgen Q n pt cs ((T, s, R, False), ovr n R \<tau> \<rho>) out \<bind> (\<lambda>(x, y). f (c x) y)) gn)))) True
      \<le> real q / N"
    by (rule spmf_bind_leI) (use N0 in \<open>auto intro!: main\<close>)
  moreover have "0 \<le> real q / N" using N0 by simp
  ultimately show ?case
    unfolding PP_def[symmetric] N_def[symmetric] comm by (simp only: ennreal_le_iff)
qed

section \<open>The bound on the flag\<close>

text \<open>
  \<open>ini0\<close> draws the bodies of the points and the state of the rest of the game; the salts are
  drawn independently of both, one per party, uniformly from \<open>SALT\<close>. So the rest of the game
  holds no salt: the only query whose answer depends on the salt of party j is the request to
  open j.
\<close>

locale commit_salted =
  fixes zgen :: "'z spmf"
    and Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf"
    and n :: nat
    and SALT :: "'v set"
    and mk :: "nat \<Rightarrow> 'v \<Rightarrow> 'b \<Rightarrow> 'x"
    and ini0 :: "((nat \<Rightarrow> 'b) \<times> 's) spmf"
  assumes fin: "finite SALT" and ne: "SALT \<noteq> {}"
    and mk_inj: "mk i v b = mk i' v' b' \<Longrightarrow> i = i' \<and> v = v'"
begin

definition salts :: "(nat \<Rightarrow> 'v) pmf" where
  "salts = Pi_pmf {..<n} (SOME v. v \<in> SALT) (\<lambda>_. pmf_of_set SALT)"

definition sini :: "('x list \<times> 's) spmf" where
  "sini = ini0 \<bind> (\<lambda>(b, s0). bind_pmf salts (\<lambda>\<rho>. return_spmf (spts n (\<lambda>j v. mk j v (b j)) \<rho>, s0)))"

lemma spts_distinct: "distinct (spts n (\<lambda>j v. mk j v (b j)) \<rho>)"
  unfolding spts_def distinct_map
  by (auto intro!: inj_onI dest: mk_inj)

sublocale commit_program zgen Q sini
  by unfold_locales (auto simp add: sini_def set_bind_spmf set_spmf_bind_pmf spts_distinct)

theorem commit_hit_bound:
  assumes bnd: "\<And>cs. interaction_bounded_by is_hq (\<A> cs) (enat q)"
  shows "commit_hit \<A> \<le> real q / real (card SALT)"
proof -
  let ?N = "real (card SALT)"
  have N0: "0 < ?N" using fin ne by (simp add: card_gt_0_iff)
  let ?d = "SOME v. v \<in> SALT"
  have one: "spmf (bind_pmf salts (\<lambda>\<rho>. map_spmf (\<lambda>(a, t). cbad t)
        (exec_gpv (cprog zgen Q (spts n (\<lambda>j v. mk j v (b j)) \<rho>) cs) (\<A> cs) (Map.empty, s0, {}, False)))) True
      \<le> real q / ?N" for b cs s0
  proof -
    let ?pt = "\<lambda>j v. mk j v (b j)"
    have e: "map_spmf endbad (exec_gpv (csalt zgen Q n ?pt cs) (\<A> cs) (t, ovr n {} \<tau> \<rho>))
        = map_spmf (\<lambda>(a, t). cbad t) (exec_gpv (cprog zgen Q (spts n ?pt \<rho>) cs) (\<A> cs) t)" for \<rho> \<tau> t
    proof -
      have o: "spts n ?pt (ovr n {} \<tau> \<rho>) = spts n ?pt \<rho>" by (rule spts_cong) (simp add: ovr_def)
      have g: "endbad \<circ> apsnd (\<lambda>t'. (t', ovr n {} \<tau> \<rho>)) = (\<lambda>(a, t). cbad t)"
        by (auto simp add: endbad_def fun_eq_iff)
      show ?thesis unfolding csalt_exec spmf.map_comp o g ..
    qed
    have "ennreal (spmf (bind_spmf (spmf_of_pmf (Pi_pmf ({..<n} - {}) ?d (\<lambda>_. pmf_of_set SALT)))
            (\<lambda>\<rho>. map_spmf endbad (exec_gpv (csalt zgen Q n ?pt cs) (\<A> cs) ((Map.empty, s0, {}, False), ovr n {} (\<lambda>_. ?d) \<rho>)))) True)
        \<le> ennreal (real q / ?N)"
      by (rule hit_run[OF fin ne _ bnd]) (auto dest: mk_inj)
    then show ?thesis using N0 by (simp add: e salts_def ennreal_le_iff)
  qed
  define G where "G b s0 \<rho> cs = map_spmf (\<lambda>(a, t). cbad t)
      (exec_gpv (cprog zgen Q (spts n (\<lambda>j v. mk j v (b j)) \<rho>) cs) (\<A> cs) (Map.empty, s0, {}, False))"
    for b :: "nat \<Rightarrow> 'b" and s0 :: 's and \<rho> :: "nat \<Rightarrow> 'v" and cs :: "'z list"
  have one': "spmf (bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs)) True \<le> real q / ?N" for b s0 cs
    using one[of b cs s0] by (simp add: G_def)
  have sini': "sini = bind_spmf ini0 (\<lambda>(b, s0). bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. return_spmf (spts n (\<lambda>j v. mk j v (b j)) \<rho>, s0)))"
    by (simp add: sini_def)
  have cp: "commit_prog \<A> = bind_spmf sini (\<lambda>(pts, s0). bind_spmf (iid (length pts) zgen) (\<lambda>cs.
     map_spmf (\<lambda>(b, t). (b, cbad t)) (exec_gpv (cprog zgen Q pts cs) (\<A> cs) (Map.empty, s0, {}, False))))"
    by (rule commit_prog_def)
  have "map_spmf snd (commit_prog \<A>)
      = bind_spmf ini0 (\<lambda>(b, s0). bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. bind_spmf (iid n zgen) (\<lambda>cs. G b s0 \<rho> cs)))"
    unfolding cp unfolding sini' G_def
    by (simp add: map_bind_spmf o_def bind_spmf_assoc split_def spmf.map_comp del: bind_spmf_of_pmf)
  also have "\<dots> = bind_spmf ini0 (\<lambda>(b, s0). bind_spmf (iid n zgen) (\<lambda>cs. bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs)))"
  proof (rule bind_spmf_cong[OF refl])
    fix x :: "(nat \<Rightarrow> 'b) \<times> 's"
    obtain b s0 where x: "x = (b, s0)" by (cases x)
    have "bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. bind_spmf (iid n zgen) (\<lambda>cs. G b s0 \<rho> cs))
        = bind_spmf (iid n zgen) (\<lambda>cs. bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs))"
      by (rule bind_commute_spmf)
    then show "(case x of (b, s0) \<Rightarrow> bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. bind_spmf (iid n zgen) (\<lambda>cs. G b s0 \<rho> cs)))
        = (case x of (b, s0) \<Rightarrow> bind_spmf (iid n zgen) (\<lambda>cs. bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs)))"
      unfolding x prod.case .
  qed
  finally have sn: "map_spmf snd (commit_prog \<A>)
      = bind_spmf ini0 (\<lambda>(b, s0). bind_spmf (iid n zgen) (\<lambda>cs. bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs)))" .
  have q0: "0 \<le> real q / ?N" using N0 by simp
  have "commit_hit \<A> = spmf (map_spmf snd (commit_prog \<A>)) True"
    by (simp add: commit_hit_def spmf_map vimage_def)
  also have "\<dots> \<le> real q / ?N"
    unfolding sn
  proof (rule spmf_bind_leI[OF _ q0])
    fix x :: "(nat \<Rightarrow> 'b) \<times> 's"
    obtain b s0 where x: "x = (b, s0)" by (cases x)
    have "spmf (bind_spmf (iid n zgen) (\<lambda>cs. bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs))) True \<le> real q / ?N"
      by (rule spmf_bind_leI[OF one' q0])
    then show "spmf (case x of (b, s0) \<Rightarrow> bind_spmf (iid n zgen) (\<lambda>cs. bind_spmf (spmf_of_pmf salts) (\<lambda>\<rho>. G b s0 \<rho> cs))) True \<le> real q / ?N"
      unfolding x prod.case .
  qed
  finally show ?thesis .
qed

text \<open>The step of \<open>Commit_Program\<close> with the flag bounded: real commitments against programmed
  ones, for an adversary with at most q hash queries.\<close>

corollary commit_program_bound:
  assumes bnd: "\<And>cs. interaction_bounded_by is_hq (\<A> cs) (enat q)"
  shows "\<bar>spmf (commit_real \<A>) True - spmf (map_spmf fst (commit_prog \<A>)) True\<bar>
       \<le> real q / real (card SALT) + (1 - weight_spmf (commit_prog \<A>))"
  using commit_program_step[of \<A>] commit_hit_bound[where \<A>=\<A> and q=q, OF bnd] by linarith

text \<open>If nothing in the game can fail, the programmed game ends and the last term is zero.\<close>

lemma commit_prog_lossless:
  assumes "lossless_spmf ini0" "lossless_spmf zgen" "\<And>s q. lossless_spmf (Q s q)"
    and "\<And>cs. lossless_gpv \<I>_full (\<A> cs)"
  shows "lossless_spmf (commit_prog \<A>)"
proof -
  have c: "lossless_spmf (cprog zgen Q pts cs t x)" for pts cs t x
  proof -
    obtain T s R b where t: "t = (T, s, R, b)" by (cases t)
    show ?thesis
    proof (cases x)
      case (Inl q) then show ?thesis using assms(3) by (simp add: t)
    next
      case x2: (Inr x2)
      show ?thesis using assms(2) by (cases x2) (simp_all add: t x2 ro_def split: option.split)
    qed
  qed
  have e: "lossless_spmf (exec_gpv (cprog zgen Q pts cs) (\<A> cs) t)" for pts cs t
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: assms(4) c)
  have s: "lossless_spmf sini"
    unfolding sini_def by (simp add: assms(1) split_def bind_pmf_return_spmf)
  show ?thesis
    unfolding commit_prog_def by (simp add: s e lossless_iid assms(2) split_def)
qed

corollary commit_program_bound_lossless:
  assumes bnd: "\<And>cs. interaction_bounded_by is_hq (\<A> cs) (enat q)"
    and "lossless_spmf ini0" "lossless_spmf zgen" "\<And>s q. lossless_spmf (Q s q)"
    and "\<And>cs. lossless_gpv \<I>_full (\<A> cs)"
  shows "\<bar>spmf (commit_real \<A>) True - spmf (map_spmf fst (commit_prog \<A>)) True\<bar> \<le> real q / real (card SALT)"
  using commit_program_bound[where \<A>=\<A> and q=q, OF bnd] commit_prog_lossless[where \<A>=\<A>, OF assms(2-5)] by (simp add: lossless_spmf_def)

end

section \<open>The three commitments of the packed session\<close>

text \<open>
  \<^item> The opening commitment (\<open>packed::opening_commitment\<close>): the hash of tag, session, party and
    the opening body, which is a salt of \<open>SEED_LEN = 22\<close> field elements, the blind share and
    the shares of the public vector, all of fixed length. A point is the triple of party, salt
    and the rest of the body; the encoding is injective.
  \<^item> A coin commitment (\<open>packed::coin_commitment\<close>): the hash of tag, session, party, the index
    of the coin and the coin, 32 bytes. The index j of the locale runs over the pairs of party
    and coin index; the coin itself is the salt, a number below \<open>2 ^ 256\<close>, and there is no
    body.
  \<^item> The leaf of a point-to-point message under a signed round root (\<open>Msg::leaf_bytes\<close>,
    \<open>commit_round\<close>): the hash of tag, session, round, sender, recipient, length, body and a
    salt of \<open>LEAF_SALT = 32\<close> bytes drawn for that message. The index j runs over the leaves
    (round, sender, recipient), all of them together, and the bound does not grow with their
    number: a hash query names one leaf. The posted strings of the game are the leaf hashes; the
    root and the paths that the code posts and sends are functions of them and of hash values at
    node inputs, which are no leaf inputs (the two hashes have different tags), so an adversary
    given the leaf hashes has at least what the code shows.
  In each the salt is drawn independently of everything else in the game, which is the
  hypothesis of \<open>commit_salted\<close> through \<open>salts\<close> and \<open>ini0\<close>.
\<close>

interpretation opening_commit: commit_salted zgen Q n "UNIV :: (22 \<Rightarrow> gf3329) set"
  "\<lambda>j v (b :: 'b). (j, v, b)" ini0
  for zgen :: "'z spmf" and Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and n and ini0 :: "((nat \<Rightarrow> 'b) \<times> 's) spmf"
  by unfold_locales auto

lemma card_opening_salts: "card (UNIV :: (22 \<Rightarrow> gf3329) set) = 3329 ^ 22"
  by (simp add: card_fun card_gf3329)

text \<open>The step for the opening commitment: for an adversary with at most q hash queries the real
  game and the programmed one differ by at most \<open>q / 3329 ^ 22\<close> and the weight the programmed
  game loses.\<close>

lemmas opening_commitment_bound = opening_commit.commit_program_bound[unfolded card_opening_salts]
lemmas opening_commitment_bound_lossless = opening_commit.commit_program_bound_lossless[unfolded card_opening_salts]

lemma h256_ne: "{..<2 ^ 256 :: nat} \<noteq> {}"
proof
  assume "{..<2 ^ 256 :: nat} = {}"
  moreover have "(0::nat) \<in> {..<2 ^ 256}" by simp
  ultimately show False by blast
qed

interpretation hash256_commit: commit_salted zgen Q n "{..<2 ^ 256 :: nat}"
  "\<lambda>j v (b :: 'b). (j, b, v)" ini0
  for zgen :: "'z spmf" and Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and n and ini0 :: "((nat \<Rightarrow> 'b) \<times> 's) spmf"
proof unfold_locales
  show "{..<2 ^ 256 :: nat} \<noteq> {}" by (rule h256_ne)
qed auto

text \<open>For the coins \<open>'b\<close> is \<open>unit\<close>; for the leaves it is the type of message bodies.\<close>

lemmas coin_or_leaf_commitment_bound = hash256_commit.commit_program_bound[unfolded card_lessThan]
lemmas coin_or_leaf_commitment_bound_lossless = hash256_commit.commit_program_bound_lossless[unfolded card_lessThan]

end
