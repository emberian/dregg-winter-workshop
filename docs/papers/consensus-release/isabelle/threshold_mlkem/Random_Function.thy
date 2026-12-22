theory Random_Function
  imports KEM_Steps "HOL-Probability.Product_PMF"
begin

text \<open>
  Tools for games in the random-oracle model.

  A random oracle is a function drawn once, with independent values from a fixed distribution.
  For a finite domain this is a distribution on functions (\<open>rand_fun\<close>), and a game is stated with
  the function drawn at the start. A reduction cannot draw a whole function; it answers queries
  by sampling a value the first time a point is asked (theory \<open>KEM_Steps\<close>, \<open>ro\<close>). The first
  part shows that the two agree for every adversary and every other oracle it talks to.

  The second part is about algorithms that use the oracle only through queries. \<open>with_h h \<G>\<close>
  answers the hash queries of \<open>\<G>\<close> with a fixed function h; \<open>pass C\<close> turns a construction C
  (a callee for \<open>inline\<close>) into one that hands hash queries through unchanged. Running a
  construction on \<open>with_h h \<G>\<close> is the same as running the passing construction on \<open>\<G>\<close> and
  answering its hash queries with h. This is what lets a statement proved for every fixed
  decapsulation function be used under a random oracle.
\<close>

section \<open>Runs related by an embedding of the state\<close>

lemma exec_gpv_state_emb:
  assumes step: "\<And>s q. C (emb s) q = map_spmf (apsnd emb) (Q s q)"
  shows "exec_gpv C \<G> (emb s) = map_spmf (apsnd emb) (exec_gpv Q \<G> s)"
proof -
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = emb s2') (exec_gpv C \<G> (emb s)) (exec_gpv Q \<G> s)"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s1 s2. s1 = emb s2"])
    show "emb s = emb s" ..
  next
    fix s1 s2 q assume e: "s1 = emb s2"
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = emb s2') (C s1 q) (Q s2 q)"
      unfolding e step spmf_rel_map by (rule rel_spmf_reflI) (auto simp add: apsnd_def map_prod_def)
  qed
  then have "rel_spmf (=) (exec_gpv C \<G> (emb s)) (map_spmf (apsnd emb) (exec_gpv Q \<G> s))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

text \<open>A run that marks a state as bad instead of failing, against the run that fails: the
  failing run is the marking run with the bad runs discarded. \<open>proj\<close> forgets the mark.\<close>

lemma exec_gpv_flag:
  fixes Cf :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and Ct :: "'t \<Rightarrow> 'q \<Rightarrow> ('r \<times> 't) spmf"
  assumes step: "\<And>t q. \<not> bad t \<Longrightarrow> Cf (proj t) q
        = Ct t q \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
    and sticky: "\<And>t q a t'. bad t \<Longrightarrow> (a, t') \<in> set_spmf (Ct t q) \<Longrightarrow> bad t'"
    and good: "\<not> bad t"
  shows "exec_gpv Cf \<G> (proj t)
       = exec_gpv Ct \<G> t \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
proof -
  define Ct' where "Ct' t q = Ct t q \<bind> keep (\<lambda>(a, t'). \<not> bad t')" for t q
  have stop: "exec_gpv Ct' \<G> t = exec_gpv Ct \<G> t \<bind> keep (\<lambda>(a, t'). \<not> bad t')"
    apply (rule exec_gpv_stop[where bad=bad])
      apply (simp add: Ct'_def)
     apply (erule (1) sticky)
    apply (rule good)
    done
  have mapped: "map_spmf (\<lambda>(a, t'). (a, proj t')) (p \<bind> keep (\<lambda>(a, t'). \<not> bad t'))
      = p \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))" for p :: "('x \<times> 't) spmf"
    unfolding map_spmf_conv_bind_spmf bind_spmf_assoc
    by (rule bind_spmf_cong[OF refl]) (auto simp add: keep_def)
  have bis: "rel_spmf (\<lambda>(a, s') (b, t'). a = b \<and> s' = proj t' \<and> \<not> bad t') (exec_gpv Cf \<G> (proj t)) (exec_gpv Ct' \<G> t)"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s t. s = proj t \<and> \<not> bad t"])
    show "proj t = proj t \<and> \<not> bad t" using good by simp
  next
    fix s1 t1 q assume a: "s1 = proj t1 \<and> \<not> bad t1"
    from a have s1: "s1 = proj t1" and nb: "\<not> bad t1" by simp_all
    have e: "Cf s1 q = map_spmf (\<lambda>(a, t'). (a, proj t')) (Ct' t1 q)"
      unfolding s1 step[OF nb] Ct'_def mapped ..
    have g: "\<not> bad t'" if "(a', t') \<in> set_spmf (Ct' t1 q)" for a' t'
      using that by (auto simp add: Ct'_def keep_def split: if_split_asm)
    show "rel_spmf (\<lambda>(a, s') (b, t'). a = b \<and> s' = proj t' \<and> \<not> bad t') (Cf s1 q) (Ct' t1 q)"
      unfolding e spmf_rel_map by (rule rel_spmf_reflI) (auto dest: g)
  qed
  have "rel_spmf (=) (exec_gpv Cf \<G> (proj t)) (map_spmf (\<lambda>(a, t'). (a, proj t')) (exec_gpv Ct' \<G> t))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF bis]) auto
  then have "exec_gpv Cf \<G> (proj t) = map_spmf (\<lambda>(a, t'). (a, proj t')) (exec_gpv Ct' \<G> t)"
    by (simp add: spmf_rel_eq)
  also have "\<dots> = exec_gpv Ct \<G> t \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
    unfolding stop mapped ..
  finally show ?thesis .
qed

lemma spmf_bind_pointwise:
  fixes p :: "'a spmf" and f g :: "'a \<Rightarrow> 'b spmf"
  assumes "\<And>x. spmf (f x) y = spmf (g x) y"
  shows "spmf (p \<bind> f) y = spmf (p \<bind> g) y"
  using assms by (simp add: spmf_bind)

section \<open>A fixed function as an oracle\<close>

text \<open>The table that is defined everywhere, with the values of h.\<close>

definition ftab :: "('x \<Rightarrow> 'z) \<Rightarrow> ('x \<rightharpoonup> 'z)" where
  "ftab h = (\<lambda>x. Some (h x))"

definition hO :: "('x \<Rightarrow> 'z) \<Rightarrow> 's \<Rightarrow> 'x \<Rightarrow> ('z \<times> 's) spmf" where
  "hO h s x = return_spmf (h x, s)"

text \<open>Answer the hash queries (\<open>Inr\<close>) of a computation with the function h; its other queries
  (\<open>Inl\<close>) remain.\<close>

definition hcallee :: "('x \<Rightarrow> 'z) \<Rightarrow> unit \<Rightarrow> 'q + 'x \<Rightarrow> (('r + 'z) \<times> unit, 'q, 'r) gpv" where
  "hcallee h u q = (case q of Inl q' \<Rightarrow> Pause q' (\<lambda>r. Done (Inl r, ())) | Inr x \<Rightarrow> Done (Inr (h x), ()))"

definition with_h :: "('x \<Rightarrow> 'z) \<Rightarrow> ('a, 'q + 'x, 'r + 'z) gpv \<Rightarrow> ('a, 'q, 'r) gpv" where
  "with_h h \<G> = map_gpv fst id (inline (hcallee h) \<G> ())"

lemma exec_with_h:
  "exec_gpv Q (with_h h \<G>) s = exec_gpv (plus_oracle Q (hO h)) \<G> s"
proof -
  have step: "(\<lambda>(s' :: unit, s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv Q (hcallee h s' y) s)) ((), s) q
      = map_spmf (apsnd (Pair ())) (plus_oracle Q (hO h) s q)" for s q
    by (cases q)
       (simp_all add: hcallee_def hO_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def apfst_def apsnd_def map_prod_def)
  show ?thesis
    unfolding with_h_def exec_gpv_map_gpv_id exec_gpv_inline
    by (subst exec_gpv_state_emb[where emb="Pair ()" and Q="plus_oracle Q (hO h)", OF step])
       (simp add: spmf.map_comp o_def split_def apfst_def apsnd_def map_prod_def)
qed

text \<open>A construction that hands hash queries through.\<close>

definition pass :: "('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's, 'q2, 'r2) gpv) \<Rightarrow> 's \<Rightarrow> 'q + 'x \<Rightarrow> (('r + 'z) \<times> 's, 'q2 + 'x, 'r2 + 'z) gpv" where
  "pass C s q = (case q of
       Inl q' \<Rightarrow> map_gpv (apfst Inl) id (left_gpv (C s q'))
     | Inr x \<Rightarrow> Pause (Inr x) (\<lambda>r. case r of Inr z \<Rightarrow> Done (Inr z, s) | Inl _ \<Rightarrow> Fail))"

lemma exec_pass:
  "exec_gpv (plus_oracle Q1 Q2) (pass C s1 q) s =
   (case q of Inl q' \<Rightarrow> map_spmf (apfst (apfst Inl)) (exec_gpv Q1 (C s1 q') s)
            | Inr x \<Rightarrow> map_spmf (\<lambda>(z, s'). ((Inr z, s1), s')) (Q2 s x))"
  by (cases q)
     (simp_all add: pass_def exec_gpv_map_gpv_id exec_gpv_plus_oracle_left map_spmf_conv_bind_spmf bind_spmf_assoc
        split_def apfst_def map_prod_def)

lemma pass_composite:
  "(\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv (plus_oracle Q1 Q2) (pass C s' y) s))
   = plus_oracle (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv Q1 (C s' y) s))
       (\<lambda>(s', s) x. map_spmf (\<lambda>(z, s). (z, s', s)) (Q2 s x))"
  by (auto simp add: fun_eq_iff exec_pass map_spmf_conv_bind_spmf bind_spmf_assoc split_def apfst_def map_prod_def
      split: sum.split)

lemma hO_composite: "(\<lambda>(s', s) x. map_spmf (\<lambda>(z, s). (z, s', s)) (hO h s x)) = hO h"
  by (simp add: fun_eq_iff hO_def)

text \<open>Running a construction on a computation whose hash queries are answered by h is running
  the passing construction and answering by h afterwards.\<close>

lemma exec_inline_with_h:
  "exec_gpv Q (inline C (with_h h \<G>) s1) s2 = exec_gpv (plus_oracle Q (hO h)) (inline (pass C) \<G> s1) s2"
  unfolding exec_gpv_inline pass_composite hO_composite exec_with_h ..

text \<open>
  Termination of the passing construction, over the typed interface: a release answer to a
  release query and a hash value to a hash query. \<open>pass\<close> fails on an answer of the wrong kind,
  so it does not terminate under every answer, but it does under every well-typed one.
  \<open>plossless_gpv\<close> is termination with probability 1.
\<close>

lemma WT_gpv_full_plus: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>g gpv \<surd>"
  by (simp add: WT_gpv_iff_outs_gpv)

text \<open>A computation that terminates under every answer, well-typed or not, terminates with
  probability 1 over the typed interface.\<close>

lemma plossless_full_plus:
  assumes "lossless_gpv \<I>_full gpv"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) gpv"
proof (rule plossless_gpv_mono)
  show "plossless_gpv \<I>_full gpv" using assms by (rule lossless_imp_plossless_gpv) simp
  show "\<I>_full \<le> \<I>_full \<oplus>\<^sub>\<I> \<I>_full" by (simp add: le_\<I>_def)
  show "\<I>_full \<turnstile>g gpv \<surd>" by simp
qed

lemma plossless_pass:
  assumes "\<And>s q. plossless_gpv \<I>_full (C s q)"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (pass C s q)"
  by (cases q) (auto simp add: pass_def assms)

lemma results_pass:
  "results_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (pass C s q) \<subseteq> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q \<times> UNIV"
  by (cases q) (auto simp add: pass_def)

lemma plossless_inline_pass:
  assumes "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<G>"
    and "\<And>s q. plossless_gpv \<I>_full (C s q)"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (inline (pass C) \<G> s)"
  using assms(1)
  by (rule plossless_inline) (simp_all add: plossless_pass assms(2) results_pass WT_gpv_full_plus)

lemma plus_oracle_typed:
  "set_spmf (plus_oracle L R s q) \<subseteq> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q \<times> UNIV"
  by (cases q) auto

text \<open>Asking the oracle at a list of points, and the function tabulated by the answers.\<close>

primrec prequery :: "'x list \<Rightarrow> ('z list, 'q + 'x, 'r + 'z) gpv" where
  "prequery [] = Done []"
| "prequery (x # xs) = Pause (Inr x) (\<lambda>r. case r of
       Inr z \<Rightarrow> prequery xs \<bind> (\<lambda>zs. Done (z # zs))
     | Inl _ \<Rightarrow> Fail)"

definition tab_fun :: "'x list \<Rightarrow> 'z list \<Rightarrow> 'x \<Rightarrow> 'z" where
  "tab_fun xs zs x = (case map_of (zip xs zs) x of Some z \<Rightarrow> z | None \<Rightarrow> undefined)"

lemma exec_prequery: "exec_gpv (plus_oracle Q (hO h)) (prequery xs) s = return_spmf (map h xs, s)"
  by (induction xs) (simp_all add: hO_def exec_gpv_bind)

lemma tab_fun_map: "x \<in> set xs \<Longrightarrow> tab_fun xs (map h xs) x = h x"
  by (simp add: tab_fun_def map_of_zip_map)

section \<open>The random function and lazy sampling\<close>

context
  fixes zp :: "'z pmf"
begin

text \<open>\<open>rand_fun T\<close>: a function whose value at x is \<open>T x\<close> where the table T is defined, and an
  independent draw from \<open>zp\<close> elsewhere. \<open>rand_fun Map.empty\<close> is the random oracle.\<close>

definition tab_pmf :: "('x \<rightharpoonup> 'z) \<Rightarrow> 'x \<Rightarrow> 'z pmf" where
  "tab_pmf T x = (case T x of Some y \<Rightarrow> return_pmf y | None \<Rightarrow> zp)"

definition rand_fun :: "('x::finite \<rightharpoonup> 'z) \<Rightarrow> ('x \<Rightarrow> 'z) spmf" where
  "rand_fun T = spmf_of_pmf (Pi_pmf UNIV undefined (tab_pmf T))"

lemma lossless_rand_fun [simp]: "lossless_spmf (rand_fun T)"
  by (simp add: rand_fun_def)

lemma rand_fun_fixed:
  assumes "h \<in> set_spmf (rand_fun T)" "T x = Some y"
  shows "h x = y"
proof -
  have "h \<in> PiE_dflt UNIV undefined (set_pmf \<circ> tab_pmf T)"
    using assms(1) set_Pi_pmf_subset'[of UNIV undefined "tab_pmf T"] by (auto simp add: rand_fun_def)
  then have "h x \<in> set_pmf (tab_pmf T x)" by (simp add: PiE_dflt_def)
  then show ?thesis using assms(2) by (simp add: tab_pmf_def)
qed

lemma rand_fun_step:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  assumes "T x = None"
  shows "rand_fun T = spmf_of_pmf zp \<bind> (\<lambda>y. rand_fun (T(x \<mapsto> y)))"
proof -
  let ?A = "UNIV - {x}"
  have U: "Pi_pmf UNIV undefined p = Pi_pmf (insert x ?A) undefined p" for p :: "'x \<Rightarrow> 'z pmf"
    by (rule arg_cong[where f="\<lambda>B. Pi_pmf B undefined p"]) auto
  have t1: "tab_pmf (T(x \<mapsto> y)) x = return_pmf y" for y by (simp add: tab_pmf_def)
  have t2: "tab_pmf T x = zp" using assms by (simp add: tab_pmf_def)
  have c: "Pi_pmf ?A undefined (tab_pmf (T(x \<mapsto> y))) = Pi_pmf ?A undefined (tab_pmf T)" for y
    by (rule Pi_pmf_cong) (auto simp add: tab_pmf_def)
  have a: "Pi_pmf UNIV undefined (tab_pmf (T(x \<mapsto> y)))
      = bind_pmf (Pi_pmf ?A undefined (tab_pmf T)) (\<lambda>f. return_pmf (f(x := y)))" for y
    unfolding U by (subst Pi_pmf_insert') (simp_all add: c t1 bind_return_pmf)
  have b: "Pi_pmf UNIV undefined (tab_pmf T)
      = bind_pmf zp (\<lambda>y. bind_pmf (Pi_pmf ?A undefined (tab_pmf T)) (\<lambda>f. return_pmf (f(x := y))))"
    unfolding U by (subst Pi_pmf_insert') (simp_all add: t2)
  have "spmf_of_pmf (Pi_pmf UNIV undefined (tab_pmf T))
      = spmf_of_pmf (bind_pmf zp (\<lambda>y. Pi_pmf UNIV undefined (tab_pmf (T(x \<mapsto> y)))))"
    unfolding a by (rule arg_cong[where f=spmf_of_pmf]) (rule b)
  then show ?thesis unfolding rand_fun_def by (simp add: spmf_of_pmf_bind)
qed

text \<open>The lazily sampled oracle next to an oracle Q with state s: the state is (table, s).\<close>

definition ro_st :: "('x \<rightharpoonup> 'z) \<times> 's \<Rightarrow> 'x \<Rightarrow> ('z \<times> ('x \<rightharpoonup> 'z) \<times> 's) spmf" where
  "ro_st = (\<lambda>(T, s) x. map_spmf (\<lambda>(y, T'). (y, T', s)) (ro (spmf_of_pmf zp) T x))"

definition lazy_plus :: "('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> ('x \<rightharpoonup> 'z) \<times> 's \<Rightarrow> 'q + 'x \<Rightarrow> (('r + 'z) \<times> ('x \<rightharpoonup> 'z) \<times> 's) spmf" where
  "lazy_plus Q = plus_oracle (\<dagger>Q) ro_st"

lemma lazy_plus_simps:
  "lazy_plus Q (T, s) (Inl q) = map_spmf (\<lambda>(r, s'). (Inl r, T, s')) (Q s q)"
  "lazy_plus Q (T, s) (Inr x) = map_spmf (\<lambda>(y, T'). (Inr y, T', s)) (ro (spmf_of_pmf zp) T x)"
  by (simp_all add: lazy_plus_def ro_st_def spmf.map_comp o_def split_def apfst_def map_prod_def)

definition drop_tab :: "'a \<times> ('x \<rightharpoonup> 'z) \<times> 's \<Rightarrow> 'a \<times> 's" where
  "drop_tab = (\<lambda>(a, T, s). (a, s))"

text \<open>One step: drawing the function consistent with the table and answering from it is
  answering lazily and drawing the function afterwards.\<close>

lemma lazy_step_rf:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  shows "rand_fun T \<bind> (\<lambda>h. lazy_plus Q (ftab h, s) q \<bind> k)
       = lazy_plus Q (T, s) q \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. k (a, ftab h, s')))"
proof (cases q)
  case (Inl q')
  have "rand_fun T \<bind> (\<lambda>h. lazy_plus Q (ftab h, s) q \<bind> k)
      = rand_fun T \<bind> (\<lambda>h. Q s q' \<bind> (\<lambda>rs. k (Inl (fst rs), ftab h, snd rs)))"
    unfolding Inl by (simp add: lazy_plus_simps bind_map_spmf o_def split_def)
  also have "\<dots> = Q s q' \<bind> (\<lambda>rs. rand_fun T \<bind> (\<lambda>h. k (Inl (fst rs), ftab h, snd rs)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = lazy_plus Q (T, s) q \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. k (a, ftab h, s')))"
    unfolding Inl by (simp add: lazy_plus_simps bind_map_spmf o_def split_def)
  finally show ?thesis .
next
  case (Inr x)
  have L: "rand_fun T \<bind> (\<lambda>h. lazy_plus Q (ftab h, s) q \<bind> k) = rand_fun T \<bind> (\<lambda>h. k (Inr (h x), ftab h, s))"
    unfolding Inr by (simp add: lazy_plus_simps ro_def ftab_def)
  show ?thesis
  proof (cases "T x")
    case (Some y)
    have "rand_fun T \<bind> (\<lambda>h. k (Inr (h x), ftab h, s)) = rand_fun T \<bind> (\<lambda>h. k (Inr y, ftab h, s))"
      by (rule bind_spmf_cong[OF refl]) (simp add: rand_fun_fixed[where T=T and x=x, OF _ Some])
    also have "\<dots> = lazy_plus Q (T, s) q \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. k (a, ftab h, s')))"
      unfolding Inr by (simp add: lazy_plus_simps ro_def Some)
    finally show ?thesis unfolding L .
  next
    case None
    have "rand_fun T \<bind> (\<lambda>h. k (Inr (h x), ftab h, s))
        = spmf_of_pmf zp \<bind> (\<lambda>y. rand_fun (T(x \<mapsto> y)) \<bind> (\<lambda>h. k (Inr (h x), ftab h, s)))"
      by (subst rand_fun_step[where T=T and x=x, OF None]) (simp only: bind_spmf_assoc)
    also have "\<dots> = spmf_of_pmf zp \<bind> (\<lambda>y. rand_fun (T(x \<mapsto> y)) \<bind> (\<lambda>h. k (Inr y, ftab h, s)))"
    proof (intro bind_spmf_cong refl)
      fix y h assume "h \<in> set_spmf (rand_fun (T(x \<mapsto> y)))"
      then have "h x = y" by (rule rand_fun_fixed) simp
      then show "k (Inr (h x), ftab h, s) = k (Inr y, ftab h, s)" by simp
    qed
    also have "\<dots> = lazy_plus Q (T, s) q \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. k (a, ftab h, s')))"
      unfolding Inr by (simp add: lazy_plus_simps ro_def None bind_map_spmf bind_map_pmf o_def split_def)
    finally show ?thesis unfolding L .
  qed
qed

lemma rf_round:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  shows "rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, ftab h, s))
           (\<lambda>out c. lazy_plus Q (ftab h, s) out \<bind> (\<lambda>(x, y). f (c x) y))))
       = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, s))
           (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s')))))"
proof -
  have "rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, ftab h, s))
           (\<lambda>out c. lazy_plus Q (ftab h, s) out \<bind> (\<lambda>(x, y). f (c x) y))))
      = the_gpv \<A> \<bind> (\<lambda>gn. rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (case_generat (\<lambda>x. return_spmf (x, ftab h, s))
           (\<lambda>out c. lazy_plus Q (ftab h, s) out \<bind> (\<lambda>(x, y). f (c x) y)) gn)))"
    by (simp add: map_bind_spmf o_def bind_commute_spmf[of "rand_fun T"])
  also have "\<dots> = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, s))
           (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s')))))"
  proof (intro bind_spmf_cong refl)
    fix gn
    show "rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (case_generat (\<lambda>x. return_spmf (x, ftab h, s))
           (\<lambda>out c. lazy_plus Q (ftab h, s) out \<bind> (\<lambda>(x, y). f (c x) y)) gn))
        = case_generat (\<lambda>x. return_spmf (x, s))
           (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s'))))) gn"
    proof (cases gn)
      case (Pure x) then show ?thesis by (simp add: bind_spmf_const lossless_weight_spmfD drop_tab_def)
    next
      case (IO out c)
      have "rand_fun T \<bind> (\<lambda>h. lazy_plus Q (ftab h, s) out \<bind> (\<lambda>(x, y). map_spmf drop_tab (f (c x) y)))
          = lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s'))))"
        using lazy_step_rf[of T Q s out "\<lambda>(x, y). map_spmf drop_tab (f (c x) y)"] by (simp add: split_def)
      then show ?thesis using IO by (simp add: map_bind_spmf o_def split_def)
    qed
  qed
  finally show ?thesis .
qed

lemma unfold_lazy_plus:
  "map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (T, s))
   = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, s))
       (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). map_spmf drop_tab (exec_gpv (lazy_plus Q) (c a) (T', s'))))"
  by (subst exec_gpv.simps)
     (auto simp add: map_bind_spmf o_def split_def drop_tab_def intro!: bind_spmf_cong split: generat.split)

lemma rf_le1:
  fixes Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and T :: "'x::finite \<rightharpoonup> 'z" and E2
  defines [simp]: "E2 \<equiv> exec_gpv (lazy_plus Q)"
  shows "ord_spmf (=)
           (rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (ftab h, s))))
           (map_spmf drop_tab (E2 \<A> (T, s)))"
proof (induction arbitrary: \<A> s T rule: exec_gpv_fixp_induct)
  case adm show ?case by simp
next
  case bottom show ?case by simp
next
  case (step f)
  show ?case
    unfolding rf_round E2_def unfold_lazy_plus[where \<A>=\<A> and s=s and T=T and Q=Q]
  proof (rule ord_spmf_bind_reflI)
    fix gn
    show "ord_spmf (=)
        (case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s'))))) gn)
        (case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). map_spmf drop_tab (exec_gpv (lazy_plus Q) (c a) (T', s')))) gn)"
    proof (cases gn)
      case (Pure x) then show ?thesis by simp
    next
      case (IO out c)
      have "ord_spmf (=) (lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s')))))
          (lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). map_spmf drop_tab (exec_gpv (lazy_plus Q) (c a) (T', s'))))"
      proof (rule ord_spmf_bind_reflI, clarify)
        fix a T' s'
        show "ord_spmf (=) (rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (f (c a) (ftab h, s'))))
            (map_spmf drop_tab (exec_gpv (lazy_plus Q) (c a) (T', s')))"
          using step.IH by simp
      qed
      then show ?thesis using IO by simp
    qed
  qed
qed

lemma rf_le2:
  fixes Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" and T :: "'x::finite \<rightharpoonup> 'z" and E1
  defines [simp]: "E1 \<equiv> exec_gpv (lazy_plus Q)"
  shows "ord_spmf (=)
           (map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (T, s)))
           (rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (E1 \<A> (ftab h, s))))"
proof (induction arbitrary: \<A> s T rule: exec_gpv_fixp_induct)
  case adm show ?case by simp
next
  case bottom show ?case by simp
next
  case (step f)
  have lhs: "map_spmf drop_tab (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, T, s))
       (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(x, y). f (c x) y)))
      = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, s))
       (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). map_spmf drop_tab (f (c a) (T', s'))))"
    by (auto simp add: map_bind_spmf o_def split_def drop_tab_def intro!: bind_spmf_cong split: generat.split)
  have rhs: "rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (E1 \<A> (ftab h, s)))
      = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, s))
       (\<lambda>out c. lazy_plus Q (T, s) out \<bind> (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (E1 (c a) (ftab h, s')))))"
    unfolding E1_def by (subst exec_gpv.simps) (rule rf_round)
  show ?case unfolding lhs rhs
  proof (rule ord_spmf_bind_reflI)
    fix gn
    show "ord_spmf (=)
        (case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). map_spmf drop_tab (f (c a) (T', s')))) gn)
        (case_generat (\<lambda>x. return_spmf (x, s)) (\<lambda>out c. lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (E1 (c a) (ftab h, s'))))) gn)"
    proof (cases gn)
      case (Pure x) then show ?thesis by simp
    next
      case (IO out c)
      have "ord_spmf (=) (lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). map_spmf drop_tab (f (c a) (T', s'))))
          (lazy_plus Q (T, s) out \<bind>
           (\<lambda>(a, T', s'). rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (E1 (c a) (ftab h, s')))))"
      proof (rule ord_spmf_bind_reflI, clarify)
        fix a T' s'
        show "ord_spmf (=) (map_spmf drop_tab (f (c a) (T', s')))
            (rand_fun T' \<bind> (\<lambda>h. map_spmf drop_tab (E1 (c a) (ftab h, s'))))"
          using step.IH by simp
      qed
      then show ?thesis using IO by simp
    qed
  qed
qed

lemma lazy_plus_full:
  "exec_gpv (lazy_plus Q) \<A> (ftab h, s) = map_spmf (apsnd (Pair (ftab h))) (exec_gpv (plus_oracle Q (hO h)) \<A> s)"
proof (rule exec_gpv_state_emb[where emb="Pair (ftab h)"])
  fix s q
  show "lazy_plus Q (ftab h, s) q = map_spmf (apsnd (Pair (ftab h))) (plus_oracle Q (hO h) s q)"
    by (cases q)
       (simp_all add: lazy_plus_simps ro_def ftab_def hO_def spmf.map_comp o_def split_def apfst_def apsnd_def map_prod_def)
qed

text \<open>
  Lazy sampling is exact. For every adversary, every oracle Q next to the hash oracle and
  every table T: drawing a function consistent with T and answering hash queries from it gives
  the same distribution of (output, state of Q) as sampling the values on demand starting
  from T.
\<close>

theorem rand_fun_exec:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  shows "rand_fun T \<bind> (\<lambda>h. exec_gpv (plus_oracle Q (hO h)) \<A> s) = map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (T, s))"
proof -
  have "rand_fun T \<bind> (\<lambda>h. map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (ftab h, s)))
      = map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (T, s))"
    using rf_le1[where s=s and T=T and \<A>=\<A> and Q=Q] rf_le2[where s=s and T=T and \<A>=\<A> and Q=Q]
    by (auto intro: spmf.leq_antisym)
  moreover have "map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (ftab h, s)) = exec_gpv (plus_oracle Q (hO h)) \<A> s" for h
    unfolding lazy_plus_full
    by (simp add: spmf.map_comp o_def split_def drop_tab_def apsnd_def map_prod_def)
  ultimately show ?thesis by simp
qed

corollary rand_fun_exec_fst:
  fixes T :: "'x::finite \<rightharpoonup> 'z"
  shows "rand_fun T \<bind> (\<lambda>h. map_spmf fst (exec_gpv (plus_oracle Q (hO h)) \<A> s)) = map_spmf fst (exec_gpv (lazy_plus Q) \<A> (T, s))"
proof -
  have "rand_fun T \<bind> (\<lambda>h. map_spmf fst (exec_gpv (plus_oracle Q (hO h)) \<A> s))
      = map_spmf fst (rand_fun T \<bind> (\<lambda>h. exec_gpv (plus_oracle Q (hO h)) \<A> s))"
    by (simp add: map_bind_spmf o_def)
  also have "\<dots> = map_spmf fst (map_spmf drop_tab (exec_gpv (lazy_plus Q) \<A> (T, s)))"
    by (simp only: rand_fun_exec)
  also have "\<dots> = map_spmf fst (exec_gpv (lazy_plus Q) \<A> (T, s))"
    by (simp add: spmf.map_comp o_def split_def drop_tab_def)
  finally show ?thesis .
qed

end

end
