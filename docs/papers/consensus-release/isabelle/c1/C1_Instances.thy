theory C1_Instances
  imports C1_Pool C1_Decoder C1_Hybrid Consensus_Coupling.Tendermint_Model
begin

text \<open>Every locale of the C1 session has an instance, so no theorem above holds vacuously.\<close>

section \<open>The pool state machine over the Tendermint model, n = 3f + 1\<close>

text \<open>One height of the Tendermint model of session \<open>Consensus_Coupling\<close>, for any f: slots are
  values, all at height 0, and two different values conflict. The echo quorum is 2f + 1 = n - f.
  (The digest function does not occur in the assumptions of the locale, so it is not an
  argument of the locale predicate; the theorems hold for every digest function.)\<close>

lemma c1_pool_tendermint:
  "c1_pool tinit (tstep f False) (3 * f + 1) f corr (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>_. 0) (\<lambda>h. h) (\<lambda>_. {..<2 * f + 1}) (2 * f + 1)"
proof -
  interpret rad: release_after_decision tinit "tstep f False" f corr
    "\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)"
    "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    by (rule tm_release_after_decision)
  have C: "consensus tinit (tstep f False) (3 * f + 1) f corr (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)"
    by (rule rad.bft_consensus)
  show ?thesis by (intro c1_pool.intro C c1_pool_axioms.intro) (auto simp add: inj_on_def)
qed

section \<open>The pool state machine over the game's consensus, any n \<ge> 3f + 1\<close>

text \<open>
  The consensus of game G-ID-CPA-R (theorem.md section 1, step 5): an oracle that decides at
  most one outcome per height, for a fixed corrupt set C of at most f of the n validators. A
  slot is a pair (height, outcome); every validator has decided what the oracle decided.
\<close>

definition dstep :: "(nat \<Rightarrow> 'v option) \<Rightarrow> nat \<times> 'v \<Rightarrow> (nat \<Rightarrow> 'v option) option" where
  "dstep st e = (if st (fst e) = None then Some (st(fst e := Some (snd e))) else None)"

lemma decide_oracle_consensus:
  assumes "3 * f + 1 \<le> N" "C \<subseteq> {..<N}" "card C \<le> f"
  shows "consensus (\<lambda>_. None) dstep N f (\<lambda>_. C) (\<lambda>st i. {s. st (fst s) = Some (snd s)})
           (\<lambda>s s'. fst s = fst s' \<and> s \<noteq> s')"
  by unfold_locales (use assms in \<open>auto simp add: dstep_def prod_eq_iff split: if_splits\<close>)

text \<open>The pool machine with the echo quorum of the code, n - f.\<close>

lemma c1_pool_decide_oracle:
  assumes "3 * f + 1 \<le> N" "C \<subseteq> {..<N}" "card C \<le> f"
  shows "c1_pool (\<lambda>_. None) dstep N f (\<lambda>_. C) (\<lambda>st i. {s. st (fst s) = Some (snd s)})
           (\<lambda>s s'. fst s = fst s' \<and> s \<noteq> s') fst (\<lambda>h. h) (\<lambda>p. {..<2 * f + 1}) (N - f)"
proof -
  have C: "consensus (\<lambda>_. None) dstep N f (\<lambda>_. C) (\<lambda>st i. {s. st (fst s) = Some (snd s)})
           (\<lambda>s s'. fst s = fst s' \<and> s \<noteq> s')"
    by (rule decide_oracle_consensus[OF assms])
  have q: "N + f + 1 \<le> 2 * (N - f)" using assms(1) by arith
  have c: "{..<2 * f + 1} \<subseteq> {..<N}" using assms(1) by auto
  show ?thesis by (intro c1_pool.intro C c1_pool_axioms.intro) (use q c in \<open>auto simp add: inj_on_def\<close>)
qed

text \<open>The two profiles of the code: n = 100, f = 33 and n = 2000, f = 666 (n = 3f + 2).\<close>

lemma c1_pool_profiles:
  "c1_pool (\<lambda>_. None) dstep 100 33 (\<lambda>_. {..<33}) (\<lambda>st i. {s. st (fst s) = Some (snd s)})
     (\<lambda>s s'. fst s = fst s' \<and> s \<noteq> s') fst (\<lambda>h. h) (\<lambda>p. {..<2 * 33 + 1}) (100 - 33)"
  "c1_pool (\<lambda>_. None) dstep 2000 666 (\<lambda>_. {..<666}) (\<lambda>st i. {s. st (fst s) = Some (snd s)})
     (\<lambda>s s'. fst s = fst s' \<and> s \<noteq> s') fst (\<lambda>h. h) (\<lambda>p. {..<2 * 666 + 1}) (2000 - 666)"
  by (rule c1_pool_decide_oracle; simp)+

text \<open>
  The guards of the machine can be met: with n = 4, f = 1 and validator 0 corrupt, after one
  decision, a dealing, three installations, three syndrome shares and three echoes, validator
  1 sends a release share. So the premises of \<open>unique_w\<close> hold in a reachable state.
\<close>

context
  fixes x :: 'v and w :: 'w
begin

interpretation P: c1_pool "\<lambda>_. None" "dstep :: (nat \<Rightarrow> 'v option) \<Rightarrow> nat \<times> 'v \<Rightarrow> (nat \<Rightarrow> 'v option) option"
  4 "Suc 0" "\<lambda>_. {0}" "\<lambda>st i. {s. st (fst s) = Some (snd s)}"
  "\<lambda>s s'. fst s = fst s' \<and> s \<noteq> s'" fst "\<lambda>h. h" "\<lambda>p. {..<3}" "\<lambda>p s (w :: 'w). (p, s, w)" 3
  using c1_pool_decide_oracle[of "Suc 0" 4 "{0}"] by simp

primrec run where
  "run st [] = Some st"
| "run st (e # es) = (case P.pstep st e of None \<Rightarrow> None | Some st' \<Rightarrow> run st' es)"

lemma reach_run: "P.sys.reach st \<Longrightarrow> run st es = Some st' \<Longrightarrow> P.sys.reach st'"
proof (induction es arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  from Cons.prems(2) obtain st1 where a: "P.pstep st e = Some st1" and b: "run st1 es = Some st'"
    by (auto split: option.splits)
  have "P.sys.reach st1" by (rule P.sys.reach_step[OF Cons.prems(1) a])
  then show ?case using b by (rule Cons.IH)
qed

lemma release_reachable: "\<exists>st. P.sys.reach st \<and> (1, 0, (0, x), w) \<in> C1_Pool.hrel st"
proof -
  let ?s = "(0 :: nat, x)"
  let ?T = "{1, 2, 3} :: nat set"
  let ?es = "[Consensus ?s, Deal 0 {0, 1}, Install 1 0, Install 2 0, Install 3 0,
              Pre 1 ?s, Pre 2 ?s, Pre 3 ?s, Echo 1 ?s w ?T, Echo 2 ?s w ?T, Echo 3 ?s w ?T,
              Rel 1 ?s w ?T ?T]"
  have "\<exists>st. run P.pinit ?es = Some st \<and> (1, 0, ?s, w) \<in> C1_Pool.hrel st"
    by (simp add: P.pinit_def P.wcert_def P.equorum_def dstep_def)
  then obtain st where st: "run P.pinit ?es = Some st" "(1, 0, ?s, w) \<in> C1_Pool.hrel st" by blast
  have "P.sys.reach st" by (rule reach_run[OF P.sys.reach_init st(1)])
  then show ?thesis using st(2) by blast
qed

end

section \<open>The decoder's setting\<close>

text \<open>Four validators at the points 0, 1, 2, 3 of the rationals, f = 1, validator 3 corrupt,
  one column, every row on the polynomial 1 + X.\<close>

lemma decoding_example:
  "decoding (of_nat :: nat \<Rightarrow> rat) 1 [0, 1, 2, 3] {3} [[:1, 1:]] (\<lambda>i. evalv [[:1, 1:]] (of_nat i))"
  by unfold_locales (auto simp add: inj_on_def evalv_def)

section \<open>The release oracle with uniform laws\<close>

text \<open>
  Over any finite commutative ring: every law uniform, the generator outputs a uniform h with
  an empty trapdoor, and the sampler picks p uniformly and solves for x. Both errors are 0.
  This shows that the assumptions of \<open>c1_core\<close> are consistent. It is not the scheme: uniform
  masks are not short, and no released key would pass the norm check.
\<close>

lemma uniform_add:
  fixes c :: "'a::{ab_group_add,finite}"
  shows "bind_spmf (spmf_of_set UNIV) F = bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (u + c))"
proof -
  have inj: "inj (\<lambda>u. u + c)" by (rule injI) simp
  have surj: "range (\<lambda>u. u + c) = (UNIV :: 'a set)"
    using inj by (rule finite_UNIV_inj_surj[OF finite])
  have m: "map_spmf (\<lambda>u. u + c) (spmf_of_set (UNIV :: 'a set)) = spmf_of_set (UNIV :: 'a set)"
    by (simp only: map_spmf_of_set_inj_on[OF inj] surj)
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (u + c))
      = bind_spmf (map_spmf (\<lambda>u. u + c) (spmf_of_set (UNIV :: 'a set))) F"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) F" by (simp only: m)
  finally show ?thesis by (rule sym)
qed

lemma uniform_pmf: "spmf_of_pmf (pmf_of_set (UNIV :: 'a::finite set)) = spmf_of_set UNIV"
  by (simp add: spmf_of_pmf_pmf_of_set)

context
  fixes \<beta> :: "'r::{comm_ring_1,finite}" and dec0 :: "'r \<Rightarrow> 'r" and D_s :: "'r pmf"
begin

interpretation uniform_core: c1_core
  "map_spmf (\<lambda>h. (h, ())) (spmf_of_set (UNIV :: 'r set))"
  "\<lambda>h (T :: unit) y. map_spmf (\<lambda>p. (y - h * p, p)) (spmf_of_set (UNIV :: 'r set))"
  "pmf_of_set (UNIV :: 'r set)" 0 \<beta> dec0 D_s "pmf_of_set (UNIV :: 'r set)" "pmf_of_set (UNIV :: 'r set)" 0
proof (unfold_locales, goal_cases)
  case 1
  show ?case by simp
next
  case (2 h T)
  have "do { x \<leftarrow> spmf_of_set (UNIV :: 'r set); p \<leftarrow> spmf_of_set (UNIV :: 'r set); return_spmf (x + h * p, x, p) }
      = do { p \<leftarrow> spmf_of_set (UNIV :: 'r set); x \<leftarrow> spmf_of_set (UNIV :: 'r set); return_spmf (x + h * p, x, p) }"
    by (rule bind_commute_spmf)
  also have "\<dots> = do { p \<leftarrow> spmf_of_set (UNIV :: 'r set); y \<leftarrow> spmf_of_set (UNIV :: 'r set); return_spmf (y, y - h * p, p) }"
  proof (rule bind_spmf_cong[OF refl])
    fix p :: 'r
    have "spmf_of_set UNIV \<bind> (\<lambda>y. return_spmf (y, y - h * p, p))
        = spmf_of_set UNIV \<bind> (\<lambda>x. return_spmf (x + h * p, x + h * p - h * p, p))"
      by (rule uniform_add[where c = "h * p"])
    then show "spmf_of_set UNIV \<bind> (\<lambda>x. return_spmf (x + h * p, x, p))
        = spmf_of_set UNIV \<bind> (\<lambda>y. return_spmf (y, y - h * p, p))" by simp
  qed
  also have "\<dots> = do { y \<leftarrow> spmf_of_set (UNIV :: 'r set); p \<leftarrow> spmf_of_set (UNIV :: 'r set); return_spmf (y, y - h * p, p) }"
    by (rule bind_commute_spmf)
  finally have E: "do { x \<leftarrow> spmf_of_set (UNIV :: 'r set); p \<leftarrow> spmf_of_set (UNIV :: 'r set); return_spmf (x + h * p, x, p) }
      = do { y \<leftarrow> spmf_of_set (UNIV :: 'r set); p \<leftarrow> spmf_of_set (UNIV :: 'r set); return_spmf (y, y - h * p, p) }" .
  show ?case unfolding uniform_pmf
    by (rule close_eq) (simp_all add: E map_spmf_conv_bind_spmf)
next
  case 3
  have "spmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>y. spmf_of_set UNIV \<bind> (\<lambda>x. return_spmf (y + x)))
      = spmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>y :: 'r. spmf_of_set (UNIV :: 'r set))"
  proof (rule bind_spmf_cong[OF refl])
    fix y :: 'r
    have "spmf_of_set UNIV \<bind> (\<lambda>x. return_spmf (y + x)) = spmf_of_set UNIV \<bind> (\<lambda>u. return_spmf (u + y))"
      by (simp add: add.commute)
    also have "\<dots> = spmf_of_set UNIV \<bind> return_spmf"
      by (rule uniform_add[where c = y and F = return_spmf, symmetric])
    also have "\<dots> = spmf_of_set (UNIV :: 'r set)" by simp
    finally show "spmf_of_set UNIV \<bind> (\<lambda>x. return_spmf (y + x)) = spmf_of_set (UNIV :: 'r set)" .
  qed
  then have F: "spmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>y. spmf_of_set UNIV \<bind> (\<lambda>x. return_spmf (y + x)))
      = spmf_of_set (UNIV :: 'r set)" by (simp add: bind_spmf_const)
  have G: "spmf_of_pmf (pmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>y. pmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>x. return_pmf (y + x))))
      = spmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>y. spmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>x. return_spmf (y + x)))"
    by (simp only: spmf_of_pmf_bind spmf_of_pmf_return_pmf bind_spmf_of_pmf[symmetric] uniform_pmf)
  show ?case
    by (rule close_eq) (simp_all only: G F uniform_pmf order_refl)
qed

text \<open>So the order change holds with error 0 there, as it must.\<close>

lemma uniform_core_exact:
  "\<bar>spmf (uniform_core.core_game uniform_core.rel_real A1 chal absorb ask upd fin k) True
    - spmf (uniform_core.core_game uniform_core.rel_sim A1 chal absorb ask upd fin k) True\<bar> \<le> 0"
  using uniform_core.core_hyb4[of A1 chal absorb ask upd fin k] by simp

end

end
