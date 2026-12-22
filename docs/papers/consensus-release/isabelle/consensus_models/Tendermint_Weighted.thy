theory Tendermint_Weighted
  imports CometBFT_Model
begin

text \<open>
  The lock rule of Algorithm 1 of arXiv 1807.04938 (the rule of theory \<open>Tendermint_Model\<close>: a
  lock is never dropped, and a locked party prevotes another value only on a proposal whose
  valid round is at or after its locked round and has +2/3 prevotes for the value), for parties
  0..n-1 with voting power \<open>wt\<close>, corrupted power at most F and 3F below the total. With unit
  weights this is any n \<ge> 3f+1 with quorums of n - f.

  State, events and message sets are those of \<open>Tendermint_Model\<close>. Two guards are wider than
  there, so that the branch v1.x of CometBFT is covered as well as Algorithm 1: a precommit
  (for a block or nil) may be sent in the propose step, without a prevote of the round, as
  \<open>enterPrecommit\<close> does after +2/3 precommits of the round have arrived. With \<open>strict = True\<close> the
  guards are those of the strict mode of \<open>Tendermint_Model\<close>.

  The proof is the one of \<open>CometBFT_Model\<close> with a different reason why a party that precommitted
  (r, v) cannot prevote another block w later: there the party must first have dropped its
  lock, here the proposal must carry a valid round at or after r with +2/3 prevotes for w.
\<close>

fun wtstep :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> 'v tstate \<Rightarrow> 'v event \<Rightarrow> 'v tstate option" where
  "wtstep n wt F strict st (Prevote p v vr) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) = 0 \<and>
        (case vr of
           None \<Rightarrow> lockedR (ps st p) = None \<or> lockedV (ps st p) = Some v
         | Some r' \<Rightarrow> r' < rnd (ps st p) \<and> qvotes n wt F (prevotes st) r' (Some v)
                     \<and> ((case lockedR (ps st p) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> r') \<or> lockedV (ps st p) = Some v))
     then Some ((setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), Some v) (prevotes st)\<rparr>)
     else None)"
| "wtstep n wt F strict st (PrevoteNil p) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) = 0
     then Some ((setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), None) (prevotes st)\<rparr>)
     else None)"
| "wtstep n wt F strict st (Precommit p v) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) < 2 \<and> (strict \<longrightarrow> stp (ps st p) = 1)
        \<and> qvotes n wt F (prevotes st) (rnd (ps st p)) (Some v)
     then Some ((setp st p ((ps st p)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps st p))\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), Some v) (precommits st)\<rparr>)
     else None)"
| "wtstep n wt F strict st (PrecommitNil p) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) < 2
        \<and> (strict \<longrightarrow> stp (ps st p) = 1 \<and> qany n wt F (prevotes st) (rnd (ps st p)))
     then Some ((setp st p ((ps st p)\<lparr>stp := 2\<rparr>))\<lparr>precommits := insert (p, rnd (ps st p), None) (precommits st)\<rparr>)
     else None)"
| "wtstep n wt F strict st (Decide p r v) =
    (if p < n \<and> p \<notin> corr st \<and> dec (ps st p) = None \<and> qvotes n wt F (precommits st) r (Some v)
     then Some (setp st p ((ps st p)\<lparr>dec := Some (r, v)\<rparr>))
     else None)"
| "wtstep n wt F strict st (NextRound p r') =
    (if p < n \<and> p \<notin> corr st \<and> rnd (ps st p) < r'
        \<and> (strict \<longrightarrow> r' = rnd (ps st p) + 1 \<and> qany n wt F (precommits st) (rnd (ps st p)))
     then Some (setp st p ((ps st p)\<lparr>rnd := r', stp := 0\<rparr>))
     else None)"
| "wtstep n wt F strict st (Corrupt p) =
    (if p < n \<and> p \<notin> corr st \<and> weight n wt (insert p (corr st)) \<le> F
     then Some (st\<lparr>corr := insert p (corr st)\<rparr>)
     else None)"
| "wtstep n wt F strict st (ByzPrevote p r v) =
    (if p < n \<and> p \<in> corr st then Some (st\<lparr>prevotes := insert (p, r, v) (prevotes st)\<rparr>) else None)"
| "wtstep n wt F strict st (ByzPrecommit p r v) =
    (if p < n \<and> p \<in> corr st then Some (st\<lparr>precommits := insert (p, r, v) (precommits st)\<rparr>) else None)"

lemma wstrict_step: "wtstep n wt F True st e = Some st' \<Longrightarrow> wtstep n wt F False st e = Some st'"
  by (cases e) (auto split: if_split_asm)

lemma wstep_shape:
  assumes "wtstep n wt F b st e = Some st'"
  shows wsh_corr: "corr st \<subseteq> corr st'"
    and wsh_pvs: "prevotes st \<subseteq> prevotes st'"
    and wsh_pcs: "precommits st \<subseteq> precommits st'"
    and wsh_rnd: "rnd (ps st p) \<le> rnd (ps st' p)"
    and wsh_stp: "rnd (ps st p) = rnd (ps st' p)
      \<Longrightarrow> stp (ps st p) \<le> stp (ps st' p) \<and> (stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2)"
    and wsh_dec: "dec (ps st p) = Some x \<Longrightarrow> dec (ps st' p) = Some x"
    and wsh_decnew: "dec (ps st' p) = Some (r, v)
      \<Longrightarrow> dec (ps st p) = Some (r, v) \<or> qvotes n wt F (precommits st) r (Some v)"
    and wsh_corrnew: "corr st' \<subseteq> {..<n} \<union> corr st" "weight n wt (corr st) \<le> F \<Longrightarrow> weight n wt (corr st') \<le> F"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

lemma wstep_pv:
  assumes "wtstep n wt F b st e = Some st'" "(p, r, x) \<in> prevotes st'" "(p, r, x) \<notin> prevotes st" "p \<notin> corr st"
  shows "p < n" "r = rnd (ps st p)" "stp (ps st p) = 0" "rnd (ps st' p) = r" "stp (ps st' p) = 1"
    "precommits st' = precommits st"
    "\<And>y. y \<in> prevotes st' \<Longrightarrow> y \<notin> prevotes st \<Longrightarrow> y = (p, r, x)"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

text \<open>The guard of lines 22-33 for a prevote for a block.\<close>

lemma wstep_pv_guard:
  assumes "wtstep n wt F b st e = Some st'" "(p, r, Some w) \<in> prevotes st'" "(p, r, Some w) \<notin> prevotes st" "p \<notin> corr st"
  shows "lockedR (ps st p) = None \<or> lockedV (ps st p) = Some w
      \<or> (\<exists>r0<r. qvotes n wt F (prevotes st) r0 (Some w) \<and> (\<forall>lr. lockedR (ps st p) = Some lr \<longrightarrow> lr \<le> r0))"
proof (cases e)
  case (Prevote q v vr)
  with assms have g: "q = p" "v = w" "r = rnd (ps st p)"
    and c: "case vr of
           None \<Rightarrow> lockedR (ps st p) = None \<or> lockedV (ps st p) = Some w
         | Some r' \<Rightarrow> r' < rnd (ps st p) \<and> qvotes n wt F (prevotes st) r' (Some w)
                     \<and> ((case lockedR (ps st p) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> r') \<or> lockedV (ps st p) = Some w)"
    by (auto simp add: setp_def split: if_split_asm)
  show ?thesis
  proof (cases vr)
    case None then show ?thesis using c by auto
  next
    case (Some r0)
    then show ?thesis using c g(3) by (cases "lockedR (ps st p)") auto
  qed
qed (use assms in \<open>auto simp add: setp_def split: if_split_asm\<close>)

lemma wstep_pc:
  assumes "wtstep n wt F b st e = Some st'" "(p, r, x) \<in> precommits st'" "(p, r, x) \<notin> precommits st" "p \<notin> corr st"
  shows "p < n" "r = rnd (ps st p)" "stp (ps st p) < 2" "rnd (ps st' p) = r" "stp (ps st' p) = 2"
    "prevotes st' = prevotes st"
    "\<And>v. x = Some v \<Longrightarrow> qvotes n wt F (prevotes st) r (Some v) \<and> lockedV (ps st' p) = Some v \<and> lockedR (ps st' p) = Some r"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

text \<open>The lock changes only by a precommit on +2/3 prevotes of the round (line 36).\<close>

lemma wstep_lock:
  assumes "wtstep n wt F b st e = Some st'"
    and "lockedV (ps st' p) \<noteq> lockedV (ps st p) \<or> lockedR (ps st' p) \<noteq> lockedR (ps st p)"
  shows "\<exists>v. lockedV (ps st' p) = Some v \<and> lockedR (ps st' p) = Some (rnd (ps st p)) \<and> stp (ps st p) < 2
            \<and> qvotes n wt F (prevotes st) (rnd (ps st p)) (Some v)"
  using assms by (cases e) (auto simp add: setp_def split: if_split_asm)

context cmt
begin

abbreviation wreach :: "'v tstate \<Rightarrow> bool" where "wreach \<equiv> execution.reach tinit (wtstep n wt F False)"

text \<open>\<open>otherb st r v\<close>: some round after r has +2/3 prevotes for a block other than v.\<close>

definition otherb :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "otherb st r v \<longleftrightarrow> (\<exists>r' w. r < r' \<and> w \<noteq> v \<and> qv st r' (Some w))"

definition winv_lock :: "'v tstate \<Rightarrow> bool" where
  "winv_lock st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, Some v) \<in> precommits st
     \<longrightarrow> (\<exists>lr. lockedR (ps st p) = Some lr \<and> r \<le> lr \<and> lockedV (ps st p) = Some v) \<or> otherb st r v)"

definition winv_switch :: "'v tstate \<Rightarrow> bool" where
  "winv_switch st \<longleftrightarrow> (\<forall>p r r' v w. hon st p \<and> (p, r, Some v) \<in> precommits st \<and> (p, r', Some w) \<in> prevotes st
        \<and> r < r' \<and> w \<noteq> v \<longrightarrow> otherb st r v)"

definition winv_first :: "'v tstate \<Rightarrow> bool" where
  "winv_first st \<longleftrightarrow> (\<forall>r v. otherb st r v \<longrightarrow> weight n wt (loyal st r v) \<le> F)"

definition WInv :: "'v tstate \<Rightarrow> bool" where
  "WInv st \<longleftrightarrow> cinv_corr st \<and> cinv_pv st \<and> cinv_pc st \<and> cinv_uniq st \<and> cinv_pcpolka st \<and> winv_lock st
     \<and> winv_switch st \<and> cinv_dec st \<and> winv_first st"

lemma WInv_init: "WInv (tinit :: 'v tstate)"
proof -
  have "\<not> otherb (tinit :: 'v tstate) r v" for r v
    using no_quorum_init by (auto simp add: otherb_def)
  then show ?thesis
    by (simp add: WInv_def tinit_def cinv_corr_def cinv_pv_def cinv_pc_def cinv_uniq_def cinv_pcpolka_def
        winv_lock_def winv_switch_def cinv_dec_def winv_first_def weight_alt)
qed

context
  fixes st st' :: "'v tstate" and b :: bool and e :: "'v event"
  assumes s: "wtstep n wt F b st e = Some st'"
begin

interpretation vstep n wt F st st'
proof (unfold_locales, goal_cases)
  case 1 show ?case by (rule wsh_corr[OF s])
next
  case 2 show ?case by (rule wsh_pvs[OF s])
next
  case 3 show ?case by (rule wsh_pcs[OF s])
next
  case (4 p) show ?case by (rule wsh_rnd[OF s])
next
  case (5 p) then show ?case by (rule wsh_stp[OF s])
next
  case (6 p r v) then show ?case by (rule wsh_decnew[OF s])
next
  case 7 show ?case by (rule wsh_corrnew(1)[OF s])
next
  case 8 then show ?case by (rule wsh_corrnew(2)[OF s])
next
  case (9 p r x) then show ?case using wstep_pv[OF s, of p r x] by blast
next
  case (10 p r x) then show ?case using wstep_pc[OF s, of p r x] by blast
qed

lemma otherb_step: "otherb st r v \<Longrightarrow> otherb st' r v"
  unfolding otherb_def using qv_step by blast

lemma wstep_inv_lock:
  assumes "winv_lock st" "cinv_pc st"
  shows "winv_lock st'"
  unfolding winv_lock_def
proof (intro allI impI, elim conjE)
  fix p r v
  assume h: "p < n" "p \<notin> corr st'" and m: "(p, r, Some v) \<in> precommits st'"
  have h0: "p \<notin> corr st" using hon_step h by blast
  show "(\<exists>lr. lockedR (ps st' p) = Some lr \<and> r \<le> lr \<and> lockedV (ps st' p) = Some v) \<or> otherb st' r v"
  proof (cases "(p, r, Some v) \<in> precommits st")
    case False
    then show ?thesis using wstep_pc(7)[OF s m False h0] by blast
  next
    case True
    then consider (A) lr where "lockedR (ps st p) = Some lr" "r \<le> lr" "lockedV (ps st p) = Some v" | (B) "otherb st r v"
      using assms(1) h(1) h0 unfolding winv_lock_def by blast
    then show ?thesis
    proof cases
      case B then show ?thesis using otherb_step by blast
    next
      case A
      show ?thesis
      proof (cases "lockedV (ps st' p) \<noteq> lockedV (ps st p) \<or> lockedR (ps st' p) \<noteq> lockedR (ps st p)")
        case False then show ?thesis using A by auto
      next
        case ch: True
        from wstep_lock[OF s ch] obtain w where w: "lockedV (ps st' p) = Some w"
          "lockedR (ps st' p) = Some (rnd (ps st p))" "stp (ps st p) < 2" "qv st (rnd (ps st p)) (Some w)" by blast
        have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2)"
          using assms(2) h(1) h0 True unfolding cinv_pc_def by blast
        then have lt: "r < rnd (ps st p)" using w(3) by auto
        show ?thesis
        proof (cases "w = v")
          case True then show ?thesis using w(1,2) lt by auto
        next
          case False
          then have "otherb st r v" unfolding otherb_def using lt w(4) by blast
          then show ?thesis using otherb_step by blast
        qed
      qed
    qed
  qed
qed

text \<open>An honest party that has precommitted (r, v) and has prevoted another block w in a later
  round, in the state after the step: before the step some round after r had +2/3 prevotes for
  a block other than v.\<close>

lemma wstep_pair:
  assumes I: "cinv_corr st" "cinv_uniq st" "cinv_pcpolka st" "winv_lock st" "winv_switch st" "cinv_pv st"
    and h: "p < n" "p \<notin> corr st'"
    and pc: "(p, r, Some v) \<in> precommits st'" and pv: "(p, r', Some w) \<in> prevotes st'"
    and lt: "r < r'" and ne: "w \<noteq> v"
  shows "otherb st r v"
proof -
  have h0: "p \<notin> corr st" using hon_step h by blast
  show ?thesis
  proof (cases "(p, r', Some w) \<in> prevotes st")
    case False
    note g = wstep_pv[OF s pv False h0]
    have pc0: "(p, r, Some v) \<in> precommits st" using pc g(6) by simp
    from I(4) h(1) h0 pc0 consider (A) lr where "lockedR (ps st p) = Some lr" "r \<le> lr" "lockedV (ps st p) = Some v"
      | (B) "otherb st r v" unfolding winv_lock_def by blast
    then show ?thesis
    proof cases
      case A
      from wstep_pv_guard[OF s pv False h0] A ne
      obtain r0 where r0: "r0 < r'" "qv st r0 (Some w)" "lr \<le> r0" by auto
      show ?thesis
      proof (cases "r0 = r")
        case True
        have "qv st r (Some v)" using I(3) h(1) h0 pc0 unfolding cinv_pcpolka_def by blast
        then have "Some v = Some w" using one_polka'[OF I(1,2)] r0(2) True by blast
        then show ?thesis using ne by simp
      next
        case False
        then have "r < r0" using A(2) r0(3) by simp
        then show ?thesis unfolding otherb_def using r0(2) ne by blast
      qed
    qed
  next
    case True
    show ?thesis
    proof (cases "(p, r, Some v) \<in> precommits st")
      case pcT: True
      then show ?thesis using I(5) h(1) h0 True lt ne unfolding winv_switch_def by blast
    next
      case False
      have "r = rnd (ps st p)" using wstep_pc(2)[OF s pc False h0] .
      moreover have "r' \<le> rnd (ps st p)" using I(6) h(1) h0 True unfolding cinv_pv_def by blast
      ultimately show ?thesis using lt by simp
    qed
  qed
qed

lemma wstep_inv_switch:
  assumes "cinv_corr st" "cinv_uniq st" "cinv_pcpolka st" "winv_lock st" "winv_switch st" "cinv_pv st"
  shows "winv_switch st'"
  unfolding winv_switch_def using wstep_pair[OF assms] otherb_step by blast

lemma wstep_inv_first:
  assumes I: "cinv_corr st" "cinv_uniq st" "cinv_pcpolka st" "winv_lock st" "winv_switch st" "cinv_pv st"
    and fi: "winv_first st"
  shows "winv_first st'"
  unfolding winv_first_def
proof (intro allI impI)
  fix r v
  assume o': "otherb st' r v"
  show "weight n wt (loyal st' r v) \<le> F"
  proof (cases "otherb st r v")
    case True
    then have "weight n wt (loyal st r v) \<le> F" using fi unfolding winv_first_def by blast
    then show ?thesis using weight_mono[OF loyal_step, of n wt r v] by linarith
  next
    case False
    show ?thesis
    proof (rule ccontr)
      assume "\<not> weight n wt (loyal st' r v) \<le> F"
      then have heavy: "F < weight n wt (loyal st' r v)" by simp
      from o' obtain r' w where q: "r < r'" "w \<noteq> v" "qv st' r' (Some w)" unfolding otherb_def by blast
      from quorum_meets_heavy[OF q(3)[unfolded qvotes_def] heavy]
      obtain p where p: "p < n" "p \<in> voters (prevotes st') r' (Some w)" "p \<in> loyal st' r v" by blast
      then have h: "p \<notin> corr st'" and pv: "(p, r', Some w) \<in> prevotes st'"
        and c: "(p, r, Some v) \<in> precommits st' \<or> rnd (ps st' p) < r \<or> (rnd (ps st' p) = r \<and> stp (ps st' p) < 2)"
        by (auto simp add: loyal_def voters_def)
      have h0: "p \<notin> corr st" using hon_step p(1) h by blast
      have "r' \<le> rnd (ps st' p)"
      proof (cases "(p, r', Some w) \<in> prevotes st")
        case True
        then have "r' \<le> rnd (ps st p)" using I(6) p(1) h0 unfolding cinv_pv_def by blast
        then show ?thesis using sh_rnd[of p] by linarith
      next
        case False
        then show ?thesis using sh_pv(4)[OF pv False h0] by simp
      qed
      then have pc: "(p, r, Some v) \<in> precommits st'" using c q(1) by auto
      from wstep_pair[OF I p(1) h pc pv q(1,2)] False show False by simp
    qed
  qed
qed

lemma WInv_step: "WInv st \<Longrightarrow> WInv st'"
  unfolding WInv_def
  using step_corr step_inv_pv step_inv_pc step_inv_uniq step_inv_pcpolka wstep_inv_lock
    wstep_inv_switch step_inv_dec wstep_inv_first by blast

end

lemma wreach_WInv: "wreach st \<Longrightarrow> WInv st"
proof (erule execution.reach.induct)
  show "WInv tinit" by (rule WInv_init)
next
  fix st e st'
  assume "WInv st" "wtstep n wt F False st e = Some st'"
  then show "WInv st'" using WInv_step by blast
qed

lemma wlockers_agree:
  assumes I: "WInv st" and "F < weight n wt (lockers st r v)" "F < weight n wt (lockers st r' w)"
  shows "v = w"
proof -
  have c: "cinv_corr st" and u: "cinv_uniq st" and pp: "cinv_pcpolka st" and fi: "winv_first st"
    using I by (simp_all add: WInv_def)
  have no: "\<not> otherb st a v'" if "F < weight n wt (lockers st a v')" for a v'
  proof
    assume "otherb st a v'"
    then have "weight n wt (loyal st a v') \<le> F" using fi by (simp add: winv_first_def)
    moreover have "{p \<in> lockers st a v'. p < n} \<subseteq> loyal st a v'" by (auto simp add: lockers_def loyal_def)
    then have "weight n wt (lockers st a v') \<le> weight n wt (loyal st a v')"
      using weight_mono[of "{p \<in> lockers st a v'. p < n}" "loyal st a v'" n wt] by (simp add: weight_restrict)
    ultimately show False using that by linarith
  qed
  have ord: "v' = w'" if "F < weight n wt (lockers st a v')" "F < weight n wt (lockers st a' w')" "a \<le> a'"
    for a a' v' w'
  proof (cases "a = a'")
    case True
    have "Some v' = Some w'"
      using one_polka'[OF c u lockers_polka'[OF pp that(1)], of "Some w'"] lockers_polka'[OF pp that(2)] True by blast
    then show ?thesis by simp
  next
    case False
    then have "a < a'" using that(3) by simp
    show ?thesis
    proof (rule ccontr)
      assume "v' \<noteq> w'"
      then have "otherb st a v'" unfolding otherb_def using \<open>a < a'\<close> lockers_polka'[OF pp that(2)]
        by (intro exI[of _ a'] exI[of _ w']) auto
      then show False using no[OF that(1)] by simp
    qed
  qed
  show ?thesis
  proof (cases "r \<le> r'")
    case True then show ?thesis using ord[OF assms(2,3)] by simp
  next
    case False then show ?thesis using ord[OF assms(3,2)] by simp
  qed
qed

theorem wt_agreement:
  assumes "wreach st" "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"
proof -
  have I: "WInv st" using assms(1) by (rule wreach_WInv)
  then have d: "cinv_dec st" and c: "cinv_corr st" by (simp_all add: WInv_def)
  show ?thesis
    using wlockers_agree[OF I quorum_lockers'[OF c] quorum_lockers'[OF c]] d assms(2,3) unfolding cinv_dec_def by blast
qed

theorem wt_locking:
  assumes "wreach st" "F < weight n wt {p. p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"
proof -
  have I: "WInv st" using assms(1) by (rule wreach_WInv)
  then have d: "cinv_dec st" and c: "cinv_corr st" by (simp_all add: WInv_def)
  have "F < weight n wt (lockers st r' w)" using quorum_lockers'[OF c] d assms(3) unfolding cinv_dec_def by blast
  then show ?thesis using wlockers_agree[OF I, of r' w r v] assms(2) by (simp add: lockers_def)
qed

lemma wreach_corr: "wreach st \<Longrightarrow> corr st \<subseteq> {..<n} \<and> weight n wt (corr st) \<le> F"
  using wreach_WInv[of st] by (simp add: WInv_def cinv_corr_def)

end

text \<open>Every step of the model of \<open>Tendermint_Model\<close> (n = 3f+1, unit weights) is a step of this
  one, from a reachable state. So every state reachable there is reachable here.\<close>

lemma quorum_unit_card:
  assumes "finite M" "\<And>p r x. (p, r, x) \<in> M \<Longrightarrow> p < 3 * f + 1"
  shows "qvotes (3 * f + 1) (\<lambda>_. 1) f M r x \<longleftrightarrow> 2 * f + 1 \<le> card (voters M r x)"
    and "qany (3 * f + 1) (\<lambda>_. 1) f M r \<longleftrightarrow> 2 * f + 1 \<le> card (senders M r)"
proof -
  have e1: "{p \<in> voters M r x. p < 3 * f + 1} = voters M r x" using assms(2) by (auto simp add: voters_def)
  show "qvotes (3 * f + 1) (\<lambda>_. 1) f M r x \<longleftrightarrow> 2 * f + 1 \<le> card (voters M r x)"
    unfolding qvotes_def quorum_unit e1 by (rule refl)
  have e2: "{p \<in> senders M r. p < 3 * f + 1} = senders M r" using assms(2) by (auto simp add: senders_def)
  show "qany (3 * f + 1) (\<lambda>_. 1) f M r \<longleftrightarrow> 2 * f + 1 \<le> card (senders M r)"
    unfolding qany_def quorum_unit e2 by (rule refl)
qed

lemma tstep_is_wtstep:
  assumes "Inv f st" "tstep f b st e = Some st'"
  shows "wtstep (3 * f + 1) (\<lambda>_. 1) f b st e = Some st'"
proof -
  have m: "finite (prevotes st)" "finite (precommits st)"
    "\<And>p r x. (p, r, x) \<in> prevotes st \<Longrightarrow> p < 3 * f + 1" "\<And>p r x. (p, r, x) \<in> precommits st \<Longrightarrow> p < 3 * f + 1"
    and c: "corr st \<subseteq> {..<3 * f + 1}" "card (corr st) \<le> f"
    using assms(1) by (auto simp add: Inv_def inv_msgs_def inv_corr_def)
  note q = quorum_unit_card[OF m(1,3)] quorum_unit_card[OF m(2,4)]
  have fc: "finite (corr st)" using c(1) by (auto intro: finite_subset)
  have w: "weight (3 * f + 1) (\<lambda>_. 1) (insert p (corr st)) \<le> f" if "p < 3 * f + 1" "p \<notin> corr st" "card (corr st) < f" for p
  proof -
    have "card {q \<in> insert p (corr st). q < 3 * f + 1} \<le> card (insert p (corr st))" by (rule card_mono) (use fc in auto)
    then show ?thesis unfolding weight_unit using that fc by simp
  qed
  show ?thesis
    using assms(2) q w by (cases e) (auto simp add: polka_def split: if_split_asm option.splits)
qed

lemma reach_tstep_wtstep:
  "execution.reach tinit (tstep f False) st \<Longrightarrow> execution.reach tinit (wtstep (3 * f + 1) (\<lambda>_. 1) f False) st"
proof (induction rule: execution.reach.induct[consumes 1])
  case 1 show ?case by (rule execution.reach_init)
next
  case (2 st e st')
  then show ?case using tstep_is_wtstep[OF reach_Inv] by (blast intro: execution.reach_step)
qed

end
