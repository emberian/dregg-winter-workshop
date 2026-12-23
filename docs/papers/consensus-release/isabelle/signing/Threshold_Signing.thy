theory Threshold_Signing
  imports Consensus_Coupling.Coupled_Release
begin

text \<open>
  Threshold and accountable quorum signatures on BFT consensus outcomes.

  Unlike threshold decryption—where premature share release is a passive confidentiality leak—
  reconstructing a committee's threshold signature produces a standalone token that external
  verifiers (bridges, settlement contracts, light clients without consensus state) execute
  irreversibly.

  This theory mechanizes four pillars of post-quantum threshold signing on consensus outcomes:
  1. Timing impossibility for vote-attached threshold signing:
     - \<open>precommit_signing_forges_undecided\<close>: attaching signature shares of an un-rounded external
       outcome \<open>a\<close> to Tendermint precommits lets an adversary controlling \<open>f\<close> validators from the
       start obtain all \<open>3f + 1 \<ge> k\<close> valid partial signatures—and thus a complete externally
       verifiable signature \<open>\<sigma>(a)\<close>—on an outcome \<open>a\<close> that is never decided while every honest
       validator decides a conflicting block.
     - \<open>round_bound_precommit_signs_before_decision\<close>: for every \<open>f \<ge> 1\<close>, even under round-bound
       payloads \<open>(r, v)\<close> at threshold \<open>k = 2f + 1\<close>, an external verifier checking only \<open>\<sigma>\<close> without
       a consensus commit certificate accepts a reconstructed signature in a reachable strict
       Tendermint state where zero validators have decided.
  2. Multi-slot consensus-coupled EUF-CMA reduction (\<open>decision_rule_threshold_euf_cma\<close>):
     under the Decision Rule (honest validators sign outcome \<open>(s, m)\<close> only after deciding it),
     in every reachable state the adversary holds at most \<open>f < k\<close> shares for any undecided outcome;
     composing with degree-\<open>d\<close> (\<open>f \<le> d < 3f + 1\<close>) Shamir share simulation reduces \<open>M\<close>-slot
     adaptive-corruption consensus-coupled unforgeability cleanly to single-key EUF-CMA with
     exact loss factor \<open>M\<close>.
  3. Durable pre-sign \<open>Lock\<close> fork prevention (\<open>lock_prevents_two_challenge_pool_fork\<close>) and
     erasure-free lazy-designation simulation (\<open>lemma_x_signing_sim\<close>):
     - Quorum intersection on \<open>n - f\<close> durable \<open>Lock\<close>s (\<open>3f + 1 \<le> n\<close>, \<open>|C| \<le> f\<close>) guarantees that
       across arbitrary forked boards and adaptive corruptions, at most one message digest ever
       obtains an honest partial signature on any signing pool \<open>\<pi>\<close>.
     - Exchangeability of \<open>m\<close> i.i.d. dealer fresh parts conditioned on their public sum (\<open>Lemma X\<close>)
       simulates up to \<open>m - r\<close> (\<open>r \<ge> 1\<close>) adaptive dealer corruptions from \<open>m - r\<close> pre-sampled
       draws plus the unknown \<open>r\<close>-dealer sum \<open>U\<close>, with zero randomness erasure.
  4. Exact cyclotomic-trace positivity bound (\<open>trace_pow_bounds_max_sq\<close>), durable-puncture
     one-time quorum accountability (\<open>durable_puncture_no_double_sign\<close>), and concrete non-trivial
     locale interpretations verifying zero vacuous hypotheses.
\<close>

section \<open>1. Threshold signature completeness and vote-attached timing impossibility\<close>

locale threshold_sig_scheme =
  fixes n k :: nat
    and ts_keygen :: "('vk \<times> 'sk \<times> 'sh list) spmf"
    and ts_part :: "'sh \<Rightarrow> 'msg \<Rightarrow> 'psig"
    and ts_combine :: "'vk \<Rightarrow> 'msg \<Rightarrow> (nat \<times> 'psig) list \<Rightarrow> 'sig option"
    and ts_verify :: "'vk \<Rightarrow> 'msg \<Rightarrow> 'sig \<Rightarrow> bool"
  assumes k_bounds: "1 \<le> k" "k \<le> n"
    and lossless_ts_keygen: "lossless_spmf ts_keygen"
    and keygen_shares_len: "(vk, sk, shs) \<in> set_spmf ts_keygen \<Longrightarrow> length shs = n"
    and reconstruct_valid:
      "\<lbrakk> (vk, sk, shs) \<in> set_spmf ts_keygen; distinct js; set js \<subseteq> {..<n}; k \<le> length js \<rbrakk>
       \<Longrightarrow> \<exists>\<sigma>. ts_combine vk m (map (\<lambda>j. (j, ts_part (shs ! j) m)) js) = Some \<sigma> \<and> ts_verify vk m \<sigma>"
begin

definition precommit_exposed :: "'v tstate \<Rightarrow> 'v \<Rightarrow> nat set" where
  "precommit_exposed st v = {j. j < n \<and> (j \<in> corr st \<or> (\<exists>r. (j, r, Some v) \<in> precommits st))}"

definition round_precommit_exposed :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> nat set" where
  "round_precommit_exposed st r v = {j. j < n \<and> (j \<in> corr st \<or> (j, r, Some v) \<in> precommits st)}"

end

subsection \<open>1a. Un-rounded precommit signing forges an undecided external outcome at every threshold\<close>

theorem (in threshold_sig_scheme) precommit_signing_forges_undecided:
  assumes n4: "n = 4"
    and key: "(vk, sk, shs) \<in> set_spmf ts_keygen"
    and outcomes: "realize False \<noteq> realize True"
  shows "\<exists>st :: bool tstate. \<exists>js \<sigma>.
     run 1 True tinit six_rounds = Some st
     \<and> execution.reach tinit (tstep 1 False) st
     \<and> card (corr st) = 1
     \<and> 0 \<notin> corr st \<and> dec (ps st 0) = Some (5, True)
     \<and> (\<forall>st' q r'. execution.later (tstep 1 False) st st' \<longrightarrow> dec (ps st' q) \<noteq> Some (r', False))
     \<and> distinct js \<and> set js \<subseteq> precommit_exposed st False \<and> k \<le> length js
     \<and> ts_combine vk (realize False) (map (\<lambda>j. (j, ts_part (shs ! j) (realize False))) js) = Some \<sigma>
     \<and> ts_verify vk (realize False) \<sigma>"
proof -
  define js :: "nat list" where "js = [0, 1, 2, 3]"
  have dj: "distinct js" and sj: "set js \<subseteq> {..<n}" and lj: "k \<le> length js"
    using k_bounds(2) unfolding js_def n4 by auto
  from reconstruct_valid[OF key dj sj lj, of "realize False"]
  obtain \<sigma> where comb: "ts_combine vk (realize False)
      (map (\<lambda>j. (j, ts_part (shs ! j) (realize False))) js) = Some \<sigma>"
    and ver: "ts_verify vk (realize False) \<sigma>" by blast
  have exp_sub: "set js \<subseteq> precommit_exposed six_final False"
    unfolding js_def precommit_exposed_def using six_facts(1,3,4,5) n4 by force
  have never_false: "dec (ps st' q) \<noteq> Some (r', False)"
    if lat: "execution.later (tstep 1 False) six_final st'" for st' q r'
  proof
    assume d_false: "dec (ps st' q) = Some (r', False)"
    have r': "execution.reach tinit (tstep 1 False) st'"
      using lat six_reach by (rule execution.reach_later)
    have d_true: "dec (ps st' 0) = Some (5, True)"
      using later_mono[OF lat] six_facts(2) by blast
    have "True = False" using tm_agreement[OF r' d_true d_false] .
    then show False by simp
  qed
  show ?thesis
    by (intro exI[of _ six_final] exI[of _ js] exI[of _ \<sigma>] conjI)
       (use six_runs six_reach six_facts(1,2) never_false dj exp_sub lj comb ver in \<open>simp_all\<close>)
qed

subsection \<open>1b. Round-bound precommit signing at k = 2f + 1 reconstructs before any validator decides\<close>

lemma run_append:
  "run f b st (xs @ ys) = (case run f b st xs of None \<Rightarrow> None | Some st' \<Rightarrow> run f b st' ys)"
  by (induction xs arbitrary: st) (auto split: option.split)

lemma run_corrupt_upt:
  assumes "b \<le> 3 * f + 1" "a \<le> b" "corr st \<subseteq> {..<a}" "card (corr st) + (b - a) \<le> f"
  shows "run f True st (map Corrupt [a ..< b]) = Some (st\<lparr>corr := corr st \<union> {a ..< b}\<rparr>)"
  using assms
proof (induction b)
  case 0
  then show ?case by simp
next
  case (Suc b)
  show ?case
  proof (cases "a \<le> b")
    case True
    have ih: "run f True st (map Corrupt [a ..< b]) = Some (st\<lparr>corr := corr st \<union> {a ..< b}\<rparr>)"
      using Suc.IH True Suc.prems by auto
    let ?st1 = "st\<lparr>corr := corr st \<union> {a ..< b}\<rparr>"
    have fin1: "finite (corr st)" using Suc.prems(3) by (rule finite_subset) simp
    have disj: "corr st \<inter> {a ..< b} = {}" using Suc.prems(3) by auto
    have c1: "card (corr ?st1) = card (corr st) + (b - a)"
      using fin1 disj True by (simp add: card_Un_disjoint)
    then have lt_f: "card (corr ?st1) < f" using True Suc.prems(4) by linarith
    have b_not: "b \<notin> corr ?st1" using True Suc.prems(3) by auto
    have b_lt: "b < 3 * f + 1" using Suc.prems(1) by linarith
    have step_b: "tstep f True ?st1 (Corrupt b) = Some (st\<lparr>corr := insert b (corr st \<union> {a ..< b})\<rparr>)"
      using b_lt b_not lt_f by simp
    have eq_set: "insert b (corr st \<union> {a ..< b}) = corr st \<union> {a ..< Suc b}"
      using True by auto
    show ?thesis
      using True ih step_b by (simp add: run_append eq_set)
  next
    case False
    then have "a = Suc b" using Suc.prems(2) by linarith
    then show ?thesis by simp
  qed
qed

lemma run_prevote_upt:
  assumes "m \<le> 3 * f + 1"
    and "\<forall>p < m. p \<notin> corr st \<and> rnd (ps st p) = 0 \<and> stp (ps st p) = 0 \<and> lockedR (ps st p) = None"
  shows "\<exists>st'. run f True st (map (\<lambda>p. Prevote p v None) [0 ..< m]) = Some st'
     \<and> corr st' = corr st
     \<and> precommits st' = precommits st
     \<and> prevotes st' = prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<m}
     \<and> (\<forall>p < m. rnd (ps st' p) = 0 \<and> stp (ps st' p) = 1 \<and> dec (ps st' p) = dec (ps st p))
     \<and> (\<forall>p \<ge> m. ps st' p = ps st p)"
  using assms
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have m_le: "m \<le> 3 * f + 1" and pre_m: "\<forall>p < m. p \<notin> corr st \<and> rnd (ps st p) = 0 \<and> stp (ps st p) = 0 \<and> lockedR (ps st p) = None"
    using Suc.prems by auto
  from Suc.IH[OF m_le pre_m] obtain st1 where
    r1: "run f True st (map (\<lambda>p. Prevote p v None) [0 ..< m]) = Some st1"
    and c1: "corr st1 = corr st"
    and pc1: "precommits st1 = precommits st"
    and pv1: "prevotes st1 = prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<m}"
    and lo1: "\<forall>p < m. rnd (ps st1 p) = 0 \<and> stp (ps st1 p) = 1 \<and> dec (ps st1 p) = dec (ps st p)"
    and hi1: "\<forall>p \<ge> m. ps st1 p = ps st p" by blast
  have pm: "ps st1 m = ps st m" using hi1 by simp
  have gm: "m < 3 * f + 1" "m \<notin> corr st1" "rnd (ps st1 m) = 0" "stp (ps st1 m) = 0" "lockedR (ps st1 m) = None"
    using Suc.prems c1 pm by auto
  let ?st2 = "(setp st1 m ((ps st1 m)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (m, 0, Some v) (prevotes st1)\<rparr>"
  have s2: "tstep f True st1 (Prevote m v None) = Some ?st2"
    using gm by simp
  have img_eq: "insert (m, 0, Some v) (prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<m})
      = prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<Suc m}"
    by (auto simp add: less_Suc_eq)
  show ?case
  proof (intro exI[of _ ?st2] conjI)
    show "run f True st (map (\<lambda>p. Prevote p v None) [0 ..< Suc m]) = Some ?st2"
      using r1 s2 by (simp add: run_append)
    show "corr ?st2 = corr st" "precommits ?st2 = precommits st"
      using c1 pc1 by (simp_all add: setp_def)
    show "prevotes ?st2 = prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<Suc m}"
      using pv1 img_eq by (simp add: setp_def)
    show "\<forall>p < Suc m. rnd (ps ?st2 p) = 0 \<and> stp (ps ?st2 p) = 1 \<and> dec (ps ?st2 p) = dec (ps st p)"
      using lo1 gm pm by (auto simp add: setp_def less_Suc_eq)
    show "\<forall>p \<ge> Suc m. ps ?st2 p = ps st p"
      using hi1 by (auto simp add: setp_def)
  qed
qed

lemma run_byz_prevote_upt:
  assumes "b \<le> 3 * f + 1" "a \<le> b" "{a ..< b} \<subseteq> corr st"
  shows "run f True st (map (\<lambda>p. ByzPrevote p 0 (Some v)) [a ..< b])
       = Some (st\<lparr>prevotes := prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {a ..< b}\<rparr>)"
  using assms
proof (induction b)
  case 0
  then show ?case by simp
next
  case (Suc b)
  show ?case
  proof (cases "a \<le> b")
    case True
    have sub: "{a ..< b} \<subseteq> corr st" using Suc.prems(3) by auto
    have ih: "run f True st (map (\<lambda>p. ByzPrevote p 0 (Some v)) [a ..< b])
        = Some (st\<lparr>prevotes := prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {a ..< b}\<rparr>)"
      using Suc.IH True Suc.prems(1) sub by simp
    let ?st1 = "st\<lparr>prevotes := prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {a ..< b}\<rparr>"
    have b_in: "b < 3 * f + 1" "b \<in> corr ?st1" using True Suc.prems(1,3) by auto
    have eq_img: "insert (b, 0, Some v) (prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {a ..< b})
        = prevotes st \<union> (\<lambda>p. (p, 0, Some v)) ` {a ..< Suc b}"
      using True by (auto simp add: atLeastLessThanSuc)
    show ?thesis using True ih b_in eq_img by (simp add: run_append)
  next
    case False
    then have "a = Suc b" using Suc.prems(2) by linarith
    then show ?thesis by simp
  qed
qed

lemma run_precommit_upt:
  assumes "m \<le> 3 * f + 1" "polka f (prevotes st) 0 v"
    and "\<forall>p < m. p \<notin> corr st \<and> rnd (ps st p) = 0 \<and> stp (ps st p) = 1"
  shows "\<exists>st'. run f True st (map (\<lambda>p. Precommit p v) [0 ..< m]) = Some st'
     \<and> corr st' = corr st
     \<and> prevotes st' = prevotes st
     \<and> precommits st' = precommits st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<m}
     \<and> (\<forall>q. dec (ps st' q) = dec (ps st q))
     \<and> (\<forall>p \<ge> m. ps st' p = ps st p)"
  using assms
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have m_le: "m \<le> 3 * f + 1" and pre_m: "\<forall>p < m. p \<notin> corr st \<and> rnd (ps st p) = 0 \<and> stp (ps st p) = 1"
    using Suc.prems by auto
  from Suc.IH[OF m_le Suc.prems(2) pre_m] obtain st1 where
    r1: "run f True st (map (\<lambda>p. Precommit p v) [0 ..< m]) = Some st1"
    and c1: "corr st1 = corr st" and pv1: "prevotes st1 = prevotes st"
    and pc1: "precommits st1 = precommits st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<m}"
    and d1: "\<forall>q. dec (ps st1 q) = dec (ps st q)"
    and hi1: "\<forall>p \<ge> m. ps st1 p = ps st p" by blast
  have pm: "ps st1 m = ps st m" using hi1 by simp
  have gm: "m < 3 * f + 1" "m \<notin> corr st1" "rnd (ps st1 m) = 0" "stp (ps st1 m) = 1"
    "polka f (prevotes st1) 0 v"
    using Suc.prems c1 pv1 pm by auto
  let ?st2 = "(setp st1 m ((ps st1 m)\<lparr>stp := 2, lockedV := Some v, lockedR := Some 0\<rparr>))
                \<lparr>precommits := insert (m, 0, Some v) (precommits st1)\<rparr>"
  have s2: "tstep f True st1 (Precommit m v) = Some ?st2"
    using gm by simp
  have img_eq: "insert (m, 0, Some v) (precommits st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<m})
      = precommits st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<Suc m}"
    by (auto simp add: less_Suc_eq)
  show ?case
  proof (intro exI[of _ ?st2] conjI)
    show "run f True st (map (\<lambda>p. Precommit p v) [0 ..< Suc m]) = Some ?st2"
      using r1 s2 by (simp add: run_append)
    show "corr ?st2 = corr st" "prevotes ?st2 = prevotes st"
      using c1 pv1 by (simp_all add: setp_def)
    show "precommits ?st2 = precommits st \<union> (\<lambda>p. (p, 0, Some v)) ` {..<Suc m}"
      using pc1 img_eq by (simp add: setp_def)
    show "\<forall>q. dec (ps ?st2 q) = dec (ps st q)"
      using d1 pm by (auto simp add: setp_def)
    show "\<forall>p \<ge> Suc m. ps ?st2 p = ps st p"
      using hi1 by (auto simp add: setp_def)
  qed
qed

definition pre_decide_events :: "nat \<Rightarrow> 'v \<Rightarrow> 'v event list" where
  "pre_decide_events f v =
     map Corrupt [2 * f + 1 ..< 3 * f + 1] @
     map (\<lambda>p. Prevote p v None) [0 ..< f + 1] @
     map (\<lambda>p. ByzPrevote p 0 (Some v)) [2 * f + 1 ..< 3 * f + 1] @
     map (\<lambda>p. Precommit p v) [0 ..< f + 1]"

theorem (in threshold_sig_scheme) round_bound_precommit_signs_before_decision:
  assumes n_eq: "n = 3 * f + 1"
    and k_eq: "k = 2 * f + 1"
    and f_pos: "1 \<le> f"
    and key: "(vk, sk, shs) \<in> set_spmf ts_keygen"
  shows "\<exists>st :: 'v tstate. \<exists>js \<sigma>.
     run f True tinit (pre_decide_events f v) = Some st
     \<and> execution.reach tinit (tstep f False) st
     \<and> card (corr st) = f
     \<and> (\<forall>q. dec (ps st q) = None)
     \<and> distinct js \<and> set js \<subseteq> round_precommit_exposed st 0 v \<and> k \<le> length js
     \<and> ts_combine vk (round_msg 0 v) (map (\<lambda>j. (j, ts_part (shs ! j) (round_msg 0 v))) js) = Some \<sigma>
     \<and> ts_verify vk (round_msg 0 v) \<sigma>"
proof -
  let ?st1 = "(tinit :: 'v tstate)\<lparr>corr := {2 * f + 1 ..< 3 * f + 1}\<rparr>"
  have r1: "run f True (tinit :: 'v tstate) (map Corrupt [2 * f + 1 ..< 3 * f + 1]) = Some ?st1"
    using run_corrupt_upt[of "3 * f + 1" f "2 * f + 1" "tinit :: 'v tstate"] by (simp add: tinit_def)
  have pre_pv: "\<forall>p < f + 1. p \<notin> corr ?st1 \<and> rnd (ps ?st1 p) = 0 \<and> stp (ps ?st1 p) = 0 \<and> lockedR (ps ?st1 p) = None"
    by (auto simp add: tinit_def)
  from run_prevote_upt[of "f + 1" f ?st1 v] pre_pv
  obtain st2 where
    r2: "run f True ?st1 (map (\<lambda>p. Prevote p v None) [0 ..< f + 1]) = Some st2"
    and c2: "corr st2 = {2 * f + 1 ..< 3 * f + 1}"
    and pc2: "precommits st2 = {}"
    and pv2: "prevotes st2 = (\<lambda>p. (p, 0, Some v)) ` {..<f + 1}"
    and lo2: "\<forall>p < f + 1. rnd (ps st2 p) = 0 \<and> stp (ps st2 p) = 1 \<and> dec (ps st2 p) = None"
    and hi2: "\<forall>p \<ge> f + 1. ps st2 p = ps ?st1 p"
    by (auto simp add: tinit_def)
  have dec2: "dec (ps st2 q) = None" for q
    using lo2 hi2 by (cases "q < f + 1") (auto simp add: tinit_def)
  let ?st3 = "st2\<lparr>prevotes := prevotes st2 \<union> (\<lambda>p. (p, 0, Some v)) ` {2 * f + 1 ..< 3 * f + 1}\<rparr>"
  have r3: "run f True st2 (map (\<lambda>p. ByzPrevote p 0 (Some v)) [2 * f + 1 ..< 3 * f + 1]) = Some ?st3"
    using run_byz_prevote_upt[of "3 * f + 1" f "2 * f + 1" st2 v] c2 by simp
  have vot3: "voters (prevotes ?st3) 0 (Some v) = {..<f + 1} \<union> {2 * f + 1 ..< 3 * f + 1}"
    using pv2 by (auto simp add: voters_def)
  have card_vot3: "card (voters (prevotes ?st3) 0 (Some v)) = 2 * f + 1"
    unfolding vot3 by (subst card_Un_disjoint) auto
  have polka3: "polka f (prevotes ?st3) 0 v"
    unfolding polka_def card_vot3 by simp
  have pre_pc: "\<forall>p < f + 1. p \<notin> corr ?st3 \<and> rnd (ps ?st3 p) = 0 \<and> stp (ps ?st3 p) = 1"
    using c2 lo2 by auto
  have m3_le: "f + 1 \<le> 3 * f + 1" by simp
  from run_precommit_upt[OF m3_le polka3 pre_pc]
  obtain st4 where
    r4: "run f True ?st3 (map (\<lambda>p. Precommit p v) [0 ..< f + 1]) = Some st4"
    and c4_raw: "corr st4 = corr ?st3"
    and pc4_raw: "precommits st4 = precommits ?st3 \<union> (\<lambda>p. (p, 0, Some v)) ` {..<f + 1}"
    and d4_raw: "\<forall>q. dec (ps st4 q) = dec (ps ?st3 q)"
    by blast
  have c4: "corr st4 = {2 * f + 1 ..< 3 * f + 1}" using c4_raw c2 by simp
  have pc4: "precommits st4 = (\<lambda>p. (p, 0, Some v)) ` {..<f + 1}" using pc4_raw pc2 by simp
  have d4: "\<forall>q. dec (ps st4 q) = None" using d4_raw dec2 by simp
  have run_all: "run f True (tinit :: 'v tstate) (pre_decide_events f v) = Some st4"
    unfolding pre_decide_events_def by (simp only: run_append r1 r2 r3 r4 option.case)
  have reach4: "execution.reach tinit (tstep f False) st4"
    using run_reach[OF execution.reach_init run_all] .

  define js :: "nat list" where "js = [0 ..< f + 1] @ [2 * f + 1 ..< 3 * f + 1]"
  have dj: "distinct js" and sj: "set js \<subseteq> {..<n}" and lj: "k \<le> length js"
    using f_pos unfolding js_def n_eq k_eq by auto
  have exp_sub: "set js \<subseteq> round_precommit_exposed st4 0 v"
    unfolding js_def round_precommit_exposed_def using c4 pc4 n_eq by force
  from reconstruct_valid[OF key dj sj lj, of "round_msg 0 v"]
  obtain \<sigma> where comb: "ts_combine vk (round_msg 0 v)
      (map (\<lambda>j. (j, ts_part (shs ! j) (round_msg 0 v))) js) = Some \<sigma>"
    and ver: "ts_verify vk (round_msg 0 v) \<sigma>" by blast
  have card_c4: "card (corr st4) = f" using c4 by simp
  show ?thesis
    by (intro exI[of _ st4] exI[of _ js] exI[of _ \<sigma>] conjI)
       (use run_all reach4 card_c4 d4 dj exp_sub lj comb ver in \<open>simp_all\<close>)
qed

section \<open>2. Multi-slot consensus-coupled EUF-CMA reduction under the Decision Rule\<close>

datatype 'msg sign_call = CSign 'msg

locale single_key_sig =
  fixes ts_keygen :: "('vk \<times> 'sk) spmf"
    and ts_sign :: "'vk \<Rightarrow> 'sk \<Rightarrow> 'msg \<Rightarrow> 'sig spmf"
    and ts_verify :: "'vk \<Rightarrow> 'msg \<Rightarrow> 'sig \<Rightarrow> bool"
begin

definition euf_oracle :: "'vk \<Rightarrow> 'sk \<Rightarrow> 'msg set \<Rightarrow> 'msg sign_call \<Rightarrow> ('sig \<times> 'msg set) spmf" where
  "euf_oracle vk sk signed q = (case q of
     CSign m \<Rightarrow> map_spmf (\<lambda>\<sigma>. (\<sigma>, insert m signed)) (ts_sign vk sk m))"

definition euf_cma_game :: "('vk \<Rightarrow> ('msg \<times> 'sig, 'msg sign_call, 'sig) gpv) \<Rightarrow> bool spmf" where
  "euf_cma_game \<B> = do {
     (vk, sk) \<leftarrow> ts_keygen;
     ((m_star, \<sigma>_star), signed) \<leftarrow> exec_gpv (euf_oracle vk sk) (\<B> vk) {};
     return_spmf (m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star)
   }"

definition euf_adv :: "('vk \<Rightarrow> ('msg \<times> 'sig, 'msg sign_call, 'sig) gpv) \<Rightarrow> real" where
  "euf_adv \<B> = spmf (euf_cma_game \<B>) True"

end

datatype ('ev, 'slot, 'msg) csign_query =
    CSVk 'slot
  | CSStep 'ev
  | CSShare nat 'slot 'msg
  | CSSign 'slot 'msg
  | CSOpen 'slot

datatype ('vk, 'sk, 'sh, 'sig) csign_ans =
    CAVk 'vk | CAShare 'sh | CASig 'sig | CASk 'sk | CAOk | CARefused

datatype ('st, 'slot) csign_marker = CSMark

lemma ts_iid_update:
  assumes "i < k" and "lossless_spmf q"
  shows "bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i := x]))) = iid k q"
  using assms(1)
proof (induction k arbitrary: i)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases i)
    case 0
    have "bind_spmf (iid (Suc k) q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i := x])))
        = bind_spmf q (\<lambda>y. bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (x # xs))))"
      using 0 by (simp add: bind_spmf_assoc)
    also have "\<dots> = bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (x # xs)))"
      using assms(2) by (simp add: bind_spmf_const lossless_weight_spmfD)
    also have "\<dots> = iid (Suc k) q"
      by (simp add: bind_commute_spmf[of "iid k q"])
    finally show ?thesis .
  next
    case (Suc i')
    with Suc.prems have "i' < k" by simp
    have "bind_spmf (iid (Suc k) q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i := x])))
        = bind_spmf q (\<lambda>y. bind_spmf (bind_spmf (iid k q) (\<lambda>xs. bind_spmf q (\<lambda>x. return_spmf (xs[i' := x])))) (\<lambda>xs. return_spmf (y # xs)))"
      using Suc by (simp add: bind_spmf_assoc)
    also have "\<dots> = iid (Suc k) q"
      using Suc.IH[OF \<open>i' < k\<close>] by simp
    finally show ?thesis .
  qed
qed

lemma ts_map_of_zip_update:
  assumes "distinct xs" "length ys = length xs" "i < length xs"
  shows "map_of (zip xs (ys[i := y])) = (map_of (zip xs ys))(xs ! i \<mapsto> y)"
proof
  fix s
  show "map_of (zip xs (ys[i := y])) s = ((map_of (zip xs ys))(xs ! i \<mapsto> y)) s"
  proof (cases "s \<in> set xs")
    case True
    then obtain j where "j < length xs" "s = xs ! j" by (auto simp add: in_set_conv_nth)
    then show ?thesis
      using assms by (cases "j = i") (auto simp add: map_of_zip_nth nth_eq_iff_index_eq)
  next
    case False
    have "s \<noteq> xs ! i" using False assms(3) by auto
    moreover have "map_of (zip xs (ys[i := y])) s = None" "map_of (zip xs ys) s = None"
      using False assms by (simp_all add: map_of_zip_is_None)
    ultimately show ?thesis by simp
  qed
qed

record ('st, 'slot) csign_state =
  cs_cst :: 'st
  cs_opened :: "'slot set"

locale consensus_threshold_signing =
  single_key_sig ts_keygen ts_sign ts_verify +
  release_after_decision cinit cstep f corrupted decided conflict shared
  for ts_keygen :: "('vk \<times> ('m::finite \<Rightarrow> 'f::{field,finite})) spmf"
    and ts_sign :: "'vk \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'msg \<Rightarrow> 'sig spmf"
    and ts_verify :: "'vk \<Rightarrow> 'msg \<Rightarrow> 'sig \<Rightarrow> bool"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and f :: nat
    and corrupted :: "'st \<Rightarrow> nat set"
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> ('slot \<times> 'msg) set"
    and conflict :: "('slot \<times> 'msg) \<Rightarrow> ('slot \<times> 'msg) \<Rightarrow> bool"
    and shared :: "'st \<Rightarrow> (nat \<times> ('slot \<times> 'msg)) set" +
  fixes d :: nat
    and xs :: "'f list"
    and slot_list :: "'slot list"
  assumes cts_distinct_slots: "distinct slot_list"
    and cts_slots_nonempty: "slot_list \<noteq> []"
    and cts_f_le_d: "f \<le> d"
    and cts_d_lt_n: "d < 3 * f + 1"
    and cts_points: "distinct xs" "0 \<notin> set xs" "length xs = 3 * f + 1"
    and cts_lossless_keygen: "lossless_spmf ts_keygen"
    and cts_slot_exclusive: "m1 \<noteq> m2 \<Longrightarrow> conflict (s, m1) (s, m2)"
begin

abbreviation slots :: "'slot set" where "slots \<equiv> set slot_list"

definition slot_key_shares :: "('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf" where
  "slot_key_shares = do {
     (vk, sk) \<leftarrow> ts_keygen;
     sh \<leftarrow> shamir_share xs d sk;
     return_spmf (vk, sk, sh)
   }"

lemma lossless_slot_key_shares: "lossless_spmf slot_key_shares"
  by (simp add: slot_key_shares_def cts_lossless_keygen lossless_shamir_share split_def)

definition f_sign_keygen :: "('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list)) spmf" where
  "f_sign_keygen = map_spmf (\<lambda>ks. map_of (zip slot_list ks)) (iid (length slot_list) slot_key_shares)"

definition svk_of :: "('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list)) \<Rightarrow> 'slot \<Rightarrow> 'vk" where
  "svk_of K s = fst (the (K s))"
definition ssk_of :: "('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list)) \<Rightarrow> 'slot \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "ssk_of K s = fst (snd (the (K s)))"
definition ssh_of :: "('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list)) \<Rightarrow> 'slot \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "ssh_of K s = snd (snd (the (K s)))"

subsection \<open>Exposure bound under the Decision Rule\<close>

theorem decision_rule_undecided_share_bound:
  assumes "reach cst" "\<forall>i. (s, m_star) \<notin> decided cst i"
  shows "honest_shares cst (s, m_star) = {}"
    and "card (exposed cst (s, m_star)) \<le> f"
    and "card (exposed cst (s, m_star)) \<le> d"
  using undecided_sealed[OF assms] cts_f_le_d by auto

theorem decision_rule_conflicting_share_bound:
  assumes "reach cst" "(s, m) \<in> decided cst i" "m_star \<noteq> m" "later cst cst'"
  shows "\<forall>j. (s, m_star) \<notin> decided cst' j"
    and "honest_shares cst' (s, m_star) = {}"
    and "card (exposed cst' (s, m_star)) \<le> f"
  using conflicting_decision_seals[OF assms(1,2) cts_slot_exclusive[OF assms(3)] assms(4)] by simp_all

subsection \<open>The consensus-coupled multi-slot signing game and single-key EUF-CMA reduction\<close>

definition cs_init :: "('st, 'slot) csign_state" where
  "cs_init = \<lparr>cs_cst = cinit, cs_opened = {}\<rparr>"

definition s_lazy_share :: "(nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> nat \<Rightarrow> (('m \<Rightarrow> 'f) \<times> (nat \<rightharpoonup> ('m \<Rightarrow> 'f))) spmf" where
  "s_lazy_share L j = (case L j of
     Some v \<Rightarrow> return_spmf (v, L)
   | None \<Rightarrow> map_spmf (\<lambda>v. (v, L(j \<mapsto> v))) (spmf_of_set UNIV))"

definition s_get_share :: "bool \<Rightarrow> 'slot option \<Rightarrow> ('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list))
    \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> 'slot \<Rightarrow> nat \<Rightarrow> (('m \<Rightarrow> 'f) \<times> (nat \<rightharpoonup> ('m \<Rightarrow> 'f))) spmf" where
  "s_get_share lz guess K L s j =
     (if lz \<and> guess = Some s then s_lazy_share L j else return_spmf (ssh_of K s ! j, L))"

definition s_full :: "('m \<Rightarrow> 'f) list \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> 'f))" where
  "s_full sh = (\<lambda>j. if j < n then Some (sh ! j) else None)"

type_synonym ('st', 'slot', 'm', 'f') cs_gstate = "('st', 'slot') csign_state \<times> (nat \<rightharpoonup> ('m' \<Rightarrow> 'f'))"

primrec csign_oracle :: "'slot option \<Rightarrow> bool \<Rightarrow> ('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list))
    \<Rightarrow> ('st, 'slot, 'm, 'f) cs_gstate \<Rightarrow> ('ev, 'slot, 'msg) csign_query
    \<Rightarrow> (('vk, ('m \<Rightarrow> 'f), ('m \<Rightarrow> 'f), 'sig) csign_ans \<times> ('st, 'slot, 'm, 'f) cs_gstate) spmf" where
  "csign_oracle guess lz K stL (CSVk s) =
     return_spmf (if s \<in> slots then CAVk (svk_of K s) else CARefused, stL)"
| "csign_oracle guess lz K stL (CSStep e) =
     return_spmf (case cstep (cs_cst (fst stL)) e of
       None \<Rightarrow> (CARefused, stL)
     | Some cst' \<Rightarrow> (CAOk, ((fst stL)\<lparr>cs_cst := cst'\<rparr>, snd stL)))"
| "csign_oracle guess lz K stL (CSShare j s m) =
     (if j < n \<and> s \<in> slots \<and> (j \<in> corrupted (cs_cst (fst stL))
           \<or> ((j, (s, m)) \<in> shared (cs_cst (fst stL)) \<and> (\<forall>i. (s, m) \<notin> decided (cs_cst (fst stL)) i)))
      then map_spmf (\<lambda>(v, L'). (CAShare v, (fst stL, L'))) (s_get_share lz guess K (snd stL) s j)
      else return_spmf (CARefused, stL))"
| "csign_oracle guess lz K stL (CSSign s m) =
     (if s \<in> slots \<and> (\<exists>i. (s, m) \<in> decided (cs_cst (fst stL)) i)
      then map_spmf (\<lambda>\<sigma>. (CASig \<sigma>, stL)) (ts_sign (svk_of K s) (ssk_of K s) m)
      else return_spmf (CARefused, stL))"
| "csign_oracle guess lz K stL (CSOpen s) =
     (if s \<in> slots then
        (if guess = Some s then return_pmf None
         else return_spmf (CASk (ssk_of K s), ((fst stL)\<lparr>cs_opened := insert s (cs_opened (fst stL))\<rparr>, snd stL)))
      else return_spmf (CARefused, stL))"

definition win_csign :: "'slot option \<Rightarrow> ('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list))
    \<Rightarrow> ('slot \<times> 'msg \<times> 'sig) \<Rightarrow> ('st, 'slot) csign_state \<Rightarrow> bool" where
  "win_csign guess K out st \<longleftrightarrow>
     (let (s_star, m_star, \<sigma>_star) = out in
      s_star \<in> slots
      \<and> (case guess of None \<Rightarrow> True | Some g \<Rightarrow> s_star = g)
      \<and> s_star \<notin> cs_opened st
      \<and> (\<forall>i. (s_star, m_star) \<notin> decided (cs_cst st) i)
      \<and> ts_verify (svk_of K s_star) m_star \<sigma>_star)"

definition coupled_sign_guessed :: "'slot option \<Rightarrow> bool
    \<Rightarrow> (('slot \<times> 'msg \<times> 'sig), ('ev, 'slot, 'msg) csign_query, ('vk, ('m \<Rightarrow> 'f), ('m \<Rightarrow> 'f), 'sig) csign_ans) gpv
    \<Rightarrow> bool spmf" where
  "coupled_sign_guessed guess lz \<A> = do {
     K \<leftarrow> f_sign_keygen;
     (out, (st, _)) \<leftarrow> exec_gpv (csign_oracle guess lz K) \<A> (cs_init, Map.empty);
     return_spmf (win_csign guess K out st)
   }"

definition coupled_sign_game ::
    "(('slot \<times> 'msg \<times> 'sig), ('ev, 'slot, 'msg) csign_query, ('vk, ('m \<Rightarrow> 'f), ('m \<Rightarrow> 'f), 'sig) csign_ans) gpv
    \<Rightarrow> bool spmf" where
  "coupled_sign_game \<A> = coupled_sign_guessed None False \<A>"

definition coupled_euf_adv ::
    "(('slot \<times> 'msg \<times> 'sig), ('ev, 'slot, 'msg) csign_query, ('vk, ('m \<Rightarrow> 'f), ('m \<Rightarrow> 'f), 'sig) csign_ans) gpv
    \<Rightarrow> real" where
  "coupled_euf_adv \<A> = spmf (coupled_sign_game \<A>) True"

primrec sign_red_oracle :: "'slot \<Rightarrow> ('slot \<rightharpoonup> ('vk \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list))
    \<Rightarrow> ('st, 'slot, 'm, 'f) cs_gstate \<Rightarrow> ('ev, 'slot, 'msg) csign_query
    \<Rightarrow> (('vk, ('m \<Rightarrow> 'f), ('m \<Rightarrow> 'f), 'sig) csign_ans \<times> ('st, 'slot, 'm, 'f) cs_gstate, 'msg sign_call, 'sig) gpv" where
  "sign_red_oracle g K stL (CSVk s) = lift_spmf (csign_oracle (Some g) True K stL (CSVk s))"
| "sign_red_oracle g K stL (CSStep e) = lift_spmf (csign_oracle (Some g) True K stL (CSStep e))"
| "sign_red_oracle g K stL (CSShare j s m) = lift_spmf (csign_oracle (Some g) True K stL (CSShare j s m))"
| "sign_red_oracle g K stL (CSSign s m) =
     (if s = g \<and> s \<in> slots \<and> (\<exists>i. (s, m) \<in> decided (cs_cst (fst stL)) i) then do {
        \<sigma> \<leftarrow> Pause (CSign m) Done;
        Done (CASig \<sigma>, stL) }
      else lift_spmf (csign_oracle (Some g) True K stL (CSSign s m)))"
| "sign_red_oracle g K stL (CSOpen s) = lift_spmf (csign_oracle (Some g) True K stL (CSOpen s))"

definition sign_reduction ::
    "(('slot \<times> 'msg \<times> 'sig), ('ev, 'slot, 'msg) csign_query, ('vk, ('m \<Rightarrow> 'f), ('m \<Rightarrow> 'f), 'sig) csign_ans) gpv
    \<Rightarrow> 'vk \<Rightarrow> ('msg \<times> 'sig, 'msg sign_call, 'sig) gpv" where
  "sign_reduction \<A> vk_star = do {
     g \<leftarrow> lift_spmf (spmf_of_set slots);
     K \<leftarrow> lift_spmf f_sign_keygen;
     ((s_star, m_star, \<sigma>_star), (st, _)) \<leftarrow>
       inline (sign_red_oracle g (K(g \<mapsto> (vk_star, undefined, undefined)))) \<A> (cs_init, Map.empty);
     if s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
     then Done (m_star, \<sigma>_star)
     else Fail
   }"

subsection \<open>Step 1: Guessing the target slot loses exactly M\<close>

definition cs_bad :: "'slot \<Rightarrow> ('st, 'slot, 'm, 'f) cs_gstate \<Rightarrow> bool" where
  "cs_bad g stL \<longleftrightarrow> g \<in> cs_opened (fst stL)"

lemma csign_guessed_keep:
  assumes nb: "\<not> cs_bad g stL"
  shows "csign_oracle (Some g) False K stL q
       = csign_oracle None False K stL q \<bind> keep (\<lambda>(a, stL'). \<not> cs_bad g stL')"
  using nb by (cases q)
    (auto simp add: keep_def cs_bad_def s_get_share_def map_spmf_conv_bind_spmf bind_spmf_assoc split: option.split)

lemma cs_bad_sticky:
  assumes "cs_bad g stL" "(a, stL') \<in> set_spmf (csign_oracle None False K stL q)"
  shows "cs_bad g stL'"
  using assms by (cases q) (auto simp add: cs_bad_def s_get_share_def split: if_split_asm option.split_asm)

lemma guess_sum_csign:
  "(\<Sum>g\<in>slots. spmf (coupled_sign_guessed (Some g) False \<A>) True) = spmf (coupled_sign_game \<A>) True"
proof -
  define H where "H guess K = spmf (exec_gpv (csign_oracle guess False K) \<A> (cs_init, Map.empty)
      \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign guess K out st))) True" for guess K
  have fixed_K: "(\<Sum>g\<in>slots. H (Some g) K) = H None K" for K
  proof -
    define R where "R = exec_gpv (csign_oracle None False K) \<A> (cs_init, Map.empty)"
    have init_nb: "\<not> cs_bad g (cs_init, Map.empty)" for g
      by (simp add: cs_bad_def cs_init_def)
    have stop_g: "exec_gpv (csign_oracle (Some g) False K) \<A> (cs_init, Map.empty)
        = R \<bind> keep (\<lambda>(a, s'). \<not> cs_bad g s')" for g
      unfolding R_def
      by (rule exec_gpv_stop[where bad="cs_bad g"])
         (auto intro: csign_guessed_keep cs_bad_sticky simp add: init_nb)
    define W_g where "W_g g = {x :: ('slot \<times> 'msg \<times> 'sig) \<times> ('st, 'slot, 'm, 'f) cs_gstate.
        win_csign (Some g) K (fst x) (fst (snd x))}" for g
    define W_all where "W_all = {x :: ('slot \<times> 'msg \<times> 'sig) \<times> ('st, 'slot, 'm, 'f) cs_gstate.
        win_csign None K (fst x) (fst (snd x))}"
    have hg: "H (Some g) K = measure (measure_spmf R) (W_g g)" for g
    proof -
      have "H (Some g) K = spmf (map_spmf (\<lambda>x. win_csign (Some g) K (fst x) (fst (snd x)))
              (R \<bind> keep (\<lambda>(a, s'). \<not> cs_bad g s'))) True"
        unfolding H_def stop_g by (simp add: map_spmf_conv_bind_spmf split_def)
      also have "\<dots> = measure (measure_spmf (R \<upharpoonleft> {x. \<not> cs_bad g (snd x)})) (W_g g)"
        by (simp add: restrict_conv_keep spmf_map vimage_def W_g_def split_def)
      also have "\<dots> = measure (measure_spmf R) (W_g g \<inter> {x. \<not> cs_bad g (snd x)})"
        by simp
      also have "\<dots> = measure (measure_spmf R) (W_g g)"
      proof -
        have "W_g g \<inter> {x. \<not> cs_bad g (snd x)} = W_g g"
          by (auto simp add: W_g_def win_csign_def cs_bad_def split_def)
        then show ?thesis by simp
      qed
      finally show ?thesis .
    qed
    have hall: "H None K = measure (measure_spmf R) W_all"
      unfolding H_def R_def W_all_def by (simp add: map_spmf_conv_bind_spmf[symmetric] spmf_map vimage_def split_def)
    have part_eq: "(\<Union>g\<in>slots. W_g g) = W_all"
      by (auto simp add: W_g_def W_all_def win_csign_def split_def)
    have disj: "disjoint_family_on W_g slots"
      by (auto simp add: disjoint_family_on_def W_g_def win_csign_def split_def)
    have "(\<Sum>g\<in>slots. measure (measure_spmf R) (W_g g)) = measure (measure_spmf R) (\<Union>g\<in>slots. W_g g)"
      by (rule measure_spmf.finite_measure_finite_Union[symmetric]) (use disj in auto)
    then show ?thesis unfolding hg hall part_eq .
  qed
  have gg: "spmf (coupled_sign_guessed guess False \<A>) True = (\<integral>K. H guess K \<partial>measure_spmf f_sign_keygen)" for guess
    by (simp add: coupled_sign_guessed_def H_def spmf_bind split_def)
  have int: "integrable (measure_spmf f_sign_keygen) (H guess)" for guess
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: H_def pmf_le_1)
  have "(\<Sum>g\<in>slots. spmf (coupled_sign_guessed (Some g) False \<A>) True)
      = (\<integral>K. (\<Sum>g\<in>slots. H (Some g) K) \<partial>measure_spmf f_sign_keygen)"
    unfolding gg by (simp add: integral_sum int)
  also have "\<dots> = (\<integral>K. H None K \<partial>measure_spmf f_sign_keygen)"
    by (simp only: fixed_K)
  also have "\<dots> = spmf (coupled_sign_game \<A>) True"
    by (simp add: coupled_sign_game_def gg)
  finally show ?thesis .
qed

subsection \<open>Step 2: Adaptive Shamir share simulation on the target slot\<close>

definition s_agrees :: "(nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> bool" where
  "s_agrees L sh \<longleftrightarrow> (\<forall>j \<in> dom L. L j = Some (sh ! j))"

definition s_small :: "(nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> bool" where
  "s_small L \<longleftrightarrow> dom L \<subseteq> {..<n} \<and> card (dom L) \<le> d"

definition s_condL :: "('m \<Rightarrow> 'f) \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> ('m \<Rightarrow> 'f) list spmf" where
  "s_condL sk L = cond_spmf (shamir_share xs d sk) {sh. s_agrees L sh}"

lemma s_shares_uniform:
  fixes sk :: "'m \<Rightarrow> 'f"
  assumes "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d sk) = iid (length js) (spmf_of_set UNIV)"
  using shamir_shares_uniform[OF cts_points cts_d_lt_n assms] .

lemma s_spmf_iid_uniform:
  "length ys = k \<Longrightarrow> spmf (iid k (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))) ys = (1 / real CARD('m \<Rightarrow> 'f)) ^ k"
proof (induction k arbitrary: ys)
  case 0
  then show ?case by simp
next
  case (Suc k)
  then obtain y ys' where ys: "ys = y # ys'" "length ys' = k" by (cases ys) auto
  have "iid (Suc k) (spmf_of_set UNIV)
      = map_spmf (\<lambda>(y, ys). y # ys) (pair_spmf (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)) (iid k (spmf_of_set UNIV)))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  moreover have "inj (\<lambda>(y :: 'm \<Rightarrow> 'f, ys). y # ys)" by (auto simp add: inj_on_def)
  ultimately have "spmf (iid (Suc k) (spmf_of_set UNIV)) (y # ys')
      = spmf (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)) y * spmf (iid k (spmf_of_set UNIV)) ys'"
    by (metis (no_types, lifting) case_prod_conv spmf_map_inj' spmf_pair)
  then show ?case using Suc.IH[OF ys(2)] unfolding ys(1) by (simp add: spmf_of_set)
qed

lemma s_measure_agrees:
  assumes "s_small L"
  shows "measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees L sh}
       = (1 / real CARD('m \<Rightarrow> 'f)) ^ card (dom L)"
proof -
  define js where "js = sorted_list_of_set (dom L)"
  have fin: "finite (dom L)" using assms by (auto simp add: s_small_def intro: finite_subset)
  have js: "distinct js" "set js = dom L" "length js = card (dom L)"
    using fin by (simp_all add: js_def)
  have eq: "{sh. s_agrees L sh} = (\<lambda>sh. map ((!) sh) js) -` {map (\<lambda>j. the (L j)) js}"
    using js(2) by (auto simp add: s_agrees_def map_eq_conv domIff)
  have "measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees L sh}
      = spmf (map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d sk)) (map (\<lambda>j. the (L j)) js)"
    by (simp add: spmf_map eq)
  also have "\<dots> = spmf (iid (length js) (spmf_of_set UNIV)) (map (\<lambda>j. the (L j)) js)"
    using s_shares_uniform[of js sk] js assms by (auto simp add: s_small_def)
  also have "\<dots> = (1 / real CARD('m \<Rightarrow> 'f)) ^ card (dom L)"
    by (simp add: s_spmf_iid_uniform js(3))
  finally show ?thesis .
qed

lemma s_agrees_nonempty:
  assumes "s_small L"
  shows "set_spmf (shamir_share xs d sk) \<inter> {sh. s_agrees L sh} \<noteq> {}"
proof -
  have pos: "0 < real CARD('m \<Rightarrow> 'f)" by simp
  have "0 < measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees L sh}"
    using s_measure_agrees[OF assms, of sk] pos by simp
  then have "measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees L sh} \<noteq> 0" by simp
  then show ?thesis by (simp add: measure_spmf_zero_iff)
qed

lemma lossless_s_condL:
  assumes "s_small L"
  shows "lossless_spmf (s_condL sk L)"
proof -
  obtain sh where "sh \<in> set_spmf (shamir_share xs d sk)" "s_agrees L sh"
    using s_agrees_nonempty[OF assms, of sk] by blast
  then have "set_pmf (shamir_share xs d sk) \<inter> Some ` {sh. s_agrees L sh} \<noteq> {}"
    by (auto simp add: in_set_spmf)
  then have "None \<notin> set_pmf (cond_pmf (shamir_share xs d sk) (Some ` {sh. s_agrees L sh}))"
    by (simp add: set_cond_pmf)
  moreover have "s_condL sk L = cond_pmf (shamir_share xs d sk) (Some ` {sh. s_agrees L sh})"
    using s_agrees_nonempty[OF assms] by (simp add: s_condL_def cond_spmf_def)
  ultimately show ?thesis by (simp add: lossless_iff_set_pmf_None)
qed

lemma s_condL_empty: "s_condL sk Map.empty = shamir_share xs d sk"
proof (rule spmf_eqI)
  fix sh
  show "spmf (s_condL sk Map.empty) sh = spmf (shamir_share xs d sk) sh"
    using lossless_weight_spmfD[OF lossless_shamir_share[of xs d sk]]
    by (simp add: s_condL_def s_agrees_def weight_spmf_def)
qed

lemma s_condL_next:
  assumes L: "s_small L" and lt: "card (dom L) < d" and j: "j < n" "j \<notin> dom L"
  shows "s_condL sk L = spmf_of_set UNIV \<bind> (\<lambda>u. s_condL sk (L(j \<mapsto> u)))"
proof (rule spmf_eqI)
  fix sh
  define w where "w = measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees L sh}"
  have fin: "finite (dom L)" using L by (auto simp add: s_small_def intro: finite_subset)
  have Lu: "s_small (L(j \<mapsto> u))" for u
  proof -
    have "card (dom (L(j \<mapsto> u))) = Suc (card (dom L))" using j(2) fin by simp
    then show ?thesis using L lt j(1) by (auto simp add: s_small_def)
  qed
  have wu: "measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees (L(j \<mapsto> u)) sh}
      = w / real CARD('m \<Rightarrow> 'f)" for u
  proof -
    have m1: "measure (measure_spmf (shamir_share xs d sk)) {sh. s_agrees (L(j \<mapsto> u)) sh}
        = (1 / real CARD('m \<Rightarrow> 'f)) ^ Suc (card (dom L))"
      using s_measure_agrees[OF Lu[of u], of sk] j fin by simp
    have m2: "w = (1 / real CARD('m \<Rightarrow> 'f)) ^ card (dom L)"
      unfolding w_def by (rule s_measure_agrees[OF L])
    show ?thesis unfolding m1 m2 by simp
  qed
  have agr: "s_agrees (L(j \<mapsto> u)) sh \<longleftrightarrow> s_agrees L sh \<and> sh ! j = u" for u
    using j by (auto simp add: s_agrees_def)
  have c_pos: "0 < real CARD('m \<Rightarrow> 'f)" by simp
  have w_pos: "0 < w" using s_measure_agrees[OF L] c_pos by (simp add: w_def)
  have "spmf (spmf_of_set UNIV \<bind> (\<lambda>u. s_condL sk (L(j \<mapsto> u)))) sh
      = (\<Sum>u\<in>UNIV. spmf (s_condL sk (L(j \<mapsto> u))) sh) / real CARD('m \<Rightarrow> 'f)"
    by (simp add: spmf_bind integral_spmf_of_set)
  also have "\<dots> = (\<Sum>u\<in>UNIV. if sh ! j = u then (if s_agrees L sh then spmf (shamir_share xs d sk) sh / (w / real CARD('m \<Rightarrow> 'f)) else 0) else 0) / real CARD('m \<Rightarrow> 'f)"
    by (intro arg_cong[where f="\<lambda>x. x / real CARD('m \<Rightarrow> 'f)"] sum.cong refl) (auto simp add: s_condL_def wu agr)
  also have "\<dots> = (if s_agrees L sh then spmf (shamir_share xs d sk) sh / w else 0)"
    using c_pos w_pos by (simp add: sum.delta)
  also have "\<dots> = spmf (s_condL sk L) sh" by (simp add: s_condL_def w_def)
  finally show "spmf (s_condL sk L) sh = spmf (spmf_of_set UNIV \<bind> (\<lambda>u. s_condL sk (L(j \<mapsto> u)))) sh"
    by simp
qed

definition cs_good :: "('st, 'slot) csign_state \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> bool" where
  "cs_good st L \<longleftrightarrow> reach (cs_cst st) \<and> dom L \<subseteq> corrupted (cs_cst st)"

lemma cs_good_small:
  assumes "cs_good st L"
  shows "s_small L"
proof -
  have r: "reach (cs_cst st)" and sub: "dom L \<subseteq> corrupted (cs_cst st)"
    using assms by (auto simp add: cs_good_def)
  have cb: "corrupted (cs_cst st) \<subseteq> {..<n}" "card (corrupted (cs_cst st)) \<le> f"
    using corrupted_bound[OF r] by auto
  have "dom L \<subseteq> {..<n}" using sub cb(1) by blast
  moreover have "card (dom L) \<le> card (corrupted (cs_cst st))"
    using finite_corrupted[OF r] sub by (rule card_mono)
  ultimately show ?thesis using cb(2) cts_f_le_d by (simp add: s_small_def)
qed

lemma undecided_share_implies_corrupt:
  assumes "reach cst"
    and "j < n \<and> (j \<in> corrupted cst \<or> ((j, (s, m)) \<in> shared cst \<and> (\<forall>i. (s, m) \<notin> decided cst i)))"
  shows "j \<in> corrupted cst"
proof (cases "j \<in> corrupted cst")
  case True
  then show ?thesis .
next
  case False
  with assms(2) have "j < n" "(j, (s, m)) \<in> shared cst" "\<forall>i. (s, m) \<notin> decided cst i" by auto
  then have "j \<in> honest_shares cst (s, m)" using False by (simp add: honest_shares_def)
  moreover have "honest_shares cst (s, m) = {}"
    using undecided_sealed(1)[OF assms(1) \<open>\<forall>i. (s, m) \<notin> decided cst i\<close>] .
  ultimately show ?thesis by simp
qed

lemma cs_good_step:
  assumes "cs_good st L" "(a, st', L') \<in> set_spmf (csign_oracle (Some g) True K (st, L) q)"
  shows "cs_good st' L'"
proof (cases q)
  case (CSStep e)
  have r: "reach (cs_cst st)" and sub: "dom L \<subseteq> corrupted (cs_cst st)"
    using assms(1) by (auto simp add: cs_good_def)
  show ?thesis
  proof (cases "cstep (cs_cst st) e")
    case None
    then show ?thesis using assms CSStep by simp
  next
    case (Some cst')
    have "reach cst'" using r Some by (rule reach_step)
    moreover have "dom L \<subseteq> corrupted cst'" using sub corrupted_mono[OF r Some] by blast
    ultimately show ?thesis using assms CSStep Some by (auto simp add: cs_good_def)
  qed
next
  case (CSShare j s m)
  have r: "reach (cs_cst st)" and sub: "dom L \<subseteq> corrupted (cs_cst st)"
    using assms(1) by (auto simp add: cs_good_def)
  show ?thesis using assms(2) CSShare r sub undecided_share_implies_corrupt[OF r, of j s m]
    by (fastforce simp add: cs_good_def s_get_share_def s_lazy_share_def split: if_split_asm option.split_asm)
qed (use assms in \<open>auto simp add: cs_good_def split: if_split_asm\<close>)

lemma cs_lazy_step:
  assumes gd: "cs_good st L"
  shows "s_condL sk L \<bind> (\<lambda>sh. csign_oracle (Some g) True K (st, s_full sh) q \<bind> k)
       = csign_oracle (Some g) True K (st, L) q \<bind> (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. k (a, st', s_full sh)))"
proof -
  have sm: "s_small L" using gd by (rule cs_good_small)
  have ll: "lossless_spmf (s_condL sk L)" using sm by (rule lossless_s_condL)
  have full_read: "s_lazy_share (s_full sh) j = return_spmf (sh ! j, s_full sh)" if "j < n" for sh j
    using that by (simp add: s_lazy_share_def s_full_def)
  have commute: "s_condL sk L \<bind> (\<lambda>sh. p \<bind> fn sh) = p \<bind> (\<lambda>x. s_condL sk L \<bind> (\<lambda>sh. fn sh x))"
    for p :: "'z spmf" and fn :: "('m \<Rightarrow> 'f) list \<Rightarrow> 'z \<Rightarrow> 'w spmf"
    by (rule bind_commute_spmf)
  have const: "bind_spmf (s_condL sk L) (\<lambda>_. r) = r" for r :: "'z spmf"
    using ll by (simp add: bind_spmf_const lossless_weight_spmfD)
  show ?thesis
  proof (cases q)
    case (CSShare j s m)
    let ?ok = "j < n \<and> s \<in> slots \<and> (j \<in> corrupted (cs_cst st)
           \<or> ((j, (s, m)) \<in> shared (cs_cst st) \<and> (\<forall>i. (s, m) \<notin> decided (cs_cst st) i)))"
    show ?thesis
    proof (cases "?ok \<and> s = g")
      case True
      have r: "reach (cs_cst st)" and sub: "dom L \<subseteq> corrupted (cs_cst st)"
        using gd by (auto simp add: cs_good_def)
      have j_lt: "j < n" and sg: "s = g" using True by auto
      have j_corr: "j \<in> corrupted (cs_cst st)"
        using undecided_share_implies_corrupt[OF r] True by blast
      have read: "s_condL sk L \<bind> (\<lambda>sh. k (CAShare (sh ! j), st, s_full sh))
          = s_lazy_share L j \<bind> (\<lambda>(v, L'). s_condL sk L' \<bind> (\<lambda>sh. k (CAShare v, st, s_full sh)))"
      proof (cases "L j")
        case (Some v)
        have j_dom: "j \<in> dom L" using Some by auto
        have "s_condL sk L \<bind> (\<lambda>sh. k (CAShare (sh ! j), st, s_full sh))
            = s_condL sk L \<bind> (\<lambda>sh. k (CAShare v, st, s_full sh))"
        proof (rule bind_spmf_cong[OF refl])
          fix sh assume "sh \<in> set_spmf (s_condL sk L)"
          then have "s_agrees L sh" by (simp add: s_condL_def)
          then have "sh ! j = v" using Some j_dom by (auto simp add: s_agrees_def)
          then show "k (CAShare (sh ! j), st, s_full sh) = k (CAShare v, st, s_full sh)" by simp
        qed
        then show ?thesis using Some by (simp add: s_lazy_share_def)
      next
        case None
        have j_nd: "j \<notin> dom L" using None by auto
        have lt_d: "card (dom L) < d"
        proof -
          have "dom L \<subset> corrupted (cs_cst st)" using sub j_corr j_nd by blast
          then have "card (dom L) < card (corrupted (cs_cst st))"
            using finite_corrupted[OF r] by (rule psubset_card_mono[rotated])
          also have "\<dots> \<le> f" using corrupted_bound[OF r] by simp
          also have "\<dots> \<le> d" using cts_f_le_d .
          finally show ?thesis .
        qed
        have "s_condL sk L \<bind> (\<lambda>sh. k (CAShare (sh ! j), st, s_full sh))
            = spmf_of_set UNIV \<bind> (\<lambda>u. s_condL sk (L(j \<mapsto> u)) \<bind> (\<lambda>sh. k (CAShare (sh ! j), st, s_full sh)))"
          using s_condL_next[OF sm lt_d j_lt j_nd, of sk] by (simp add: bind_spmf_assoc)
        also have "\<dots> = spmf_of_set UNIV \<bind> (\<lambda>u. s_condL sk (L(j \<mapsto> u)) \<bind> (\<lambda>sh. k (CAShare u, st, s_full sh)))"
          by (intro bind_spmf_cong refl) (auto simp add: s_condL_def s_agrees_def)
        finally show ?thesis using None by (simp add: s_lazy_share_def map_spmf_conv_bind_spmf bind_spmf_assoc)
      qed
      show ?thesis using True j_lt sg read
        by (simp add: CSShare s_get_share_def full_read map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    next
      case False
      show ?thesis
      proof (cases ?ok)
        case ok: True
        with False have ne: "g \<noteq> s" by auto
        show ?thesis
          unfolding CSShare csign_oracle.simps fst_conv if_P[OF ok]
          using ne by (simp add: s_get_share_def const commute map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      next
        case nok: False
        show ?thesis
          unfolding CSShare csign_oracle.simps fst_conv if_not_P[OF nok]
          by (simp add: const)
      qed
    qed
  next
    case (CSSign s m)
    let ?ok = "s \<in> slots \<and> (\<exists>i. (s, m) \<in> decided (cs_cst st) i)"
    show ?thesis
    proof (cases ?ok)
      case ok: True
      show ?thesis
        unfolding CSSign csign_oracle.simps fst_conv if_P[OF ok]
        by (simp add: const commute map_spmf_conv_bind_spmf bind_spmf_assoc)
    next
      case nok: False
      show ?thesis
        unfolding CSSign csign_oracle.simps fst_conv if_not_P[OF nok]
        by (simp add: const)
    qed
  next
    case (CSStep e)
    then show ?thesis by (cases "cstep (cs_cst st) e") (simp_all add: const)
  qed (auto simp add: const)
qed

definition cs_drop_table :: "'a \<times> ('st, 'slot, 'm, 'f) cs_gstate \<Rightarrow> 'a \<times> ('st, 'slot) csign_state" where
  "cs_drop_table = (\<lambda>(a, st', L'). (a, st'))"

lemma cs_eager_round:
  assumes gd: "cs_good st L"
  shows "s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, s_full sh))
           (\<lambda>out c. csign_oracle (Some g) True K (st, s_full sh) out \<bind> (\<lambda>(x, y). h (c x) y))))
       = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (h (c a) (st', s_full sh)))))"
proof -
  have ll: "lossless_spmf (s_condL sk L)" using cs_good_small[OF gd] by (rule lossless_s_condL)
  have "s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, s_full sh))
           (\<lambda>out c. csign_oracle (Some g) True K (st, s_full sh) out \<bind> (\<lambda>(x, y). h (c x) y))))
      = the_gpv \<A> \<bind> (\<lambda>gn. s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (case_generat (\<lambda>x. return_spmf (x, st, s_full sh))
           (\<lambda>out c. csign_oracle (Some g) True K (st, s_full sh) out \<bind> (\<lambda>(x, y). h (c x) y)) gn)))"
    by (simp add: map_bind_spmf o_def bind_commute_spmf[of "s_condL sk L"])
  also have "\<dots> = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (h (c a) (st', s_full sh)))))"
  proof (intro bind_spmf_cong refl)
    fix gn
    show "s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (case_generat (\<lambda>x. return_spmf (x, st, s_full sh))
           (\<lambda>out c. csign_oracle (Some g) True K (st, s_full sh) out \<bind> (\<lambda>(x, y). h (c x) y)) gn))
        = case_generat (\<lambda>x. return_spmf (x, st))
           (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (h (c a) (st', s_full sh))))) gn"
    proof (cases gn)
      case (Pure x)
      then show ?thesis using ll by (simp add: bind_spmf_const lossless_weight_spmfD cs_drop_table_def)
    next
      case (IO out c)
      have "s_condL sk L \<bind> (\<lambda>sh. csign_oracle (Some g) True K (st, s_full sh) out \<bind> (\<lambda>(x, y). map_spmf cs_drop_table (h (c x) y)))
          = csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (h (c a) (st', s_full sh))))"
        using cs_lazy_step[OF gd, of sk g K out "\<lambda>(x, y). map_spmf cs_drop_table (h (c x) y)"] by (simp add: split_def)
      then show ?thesis using IO by (simp add: map_bind_spmf o_def split_def)
    qed
  qed
  finally show ?thesis .
qed

lemma cs_unfold_lazy:
  "map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) \<A> (st, L))
   = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
       (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) (c a) (st', L'))))"
  by (subst exec_gpv.simps)
     (auto simp add: map_bind_spmf o_def split_def cs_drop_table_def intro!: bind_spmf_cong split: generat.split)

lemma cs_lazy_le1:
  fixes g :: 'slot and K and E2
  defines [simp]: "E2 \<equiv> exec_gpv (csign_oracle (Some g) True K)"
  shows "cs_good st L \<longrightarrow> ord_spmf (=)
           (s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) \<A> (st, s_full sh))))
           (map_spmf cs_drop_table (E2 \<A> (st, L)))"
proof (induction arbitrary: \<A> st L rule: exec_gpv_fixp_induct)
  case adm show ?case by simp
next
  case bottom show ?case by simp
next
  case (step fn)
  show ?case
  proof
    assume gd: "cs_good st L"
    show "ord_spmf (=) (s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, s_full sh))
           (\<lambda>out c. csign_oracle (Some g) True K (st, s_full sh) out \<bind> (\<lambda>(x, y). fn (c x) y)))))
         (map_spmf cs_drop_table (E2 \<A> (st, L)))"
      unfolding cs_eager_round[OF gd] E2_def cs_unfold_lazy[where \<A>=\<A> and st=st and L=L and g=g and K=K]
    proof (rule ord_spmf_bind_reflI)
      fix gn
      show "ord_spmf (=)
          (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (fn (c a) (st', s_full sh))))) gn)
          (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) (c a) (st', L')))) gn)"
      proof (cases gn)
        case (Pure x) then show ?thesis by simp
      next
        case (IO out c)
        have "ord_spmf (=) (csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (fn (c a) (st', s_full sh)))))
            (csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) (c a) (st', L'))))"
        proof (rule ord_spmf_bind_reflI, clarify)
          fix a st' L' assume "(a, st', L') \<in> set_spmf (csign_oracle (Some g) True K (st, L) out)"
          then have "cs_good st' L'" by (rule cs_good_step[OF gd])
          then show "ord_spmf (=) (s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (fn (c a) (st', s_full sh))))
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) (c a) (st', L')))"
            using step.IH by simp
        qed
        then show ?thesis using IO by simp
      qed
    qed
  qed
qed

lemma cs_lazy_le2:
  fixes g :: 'slot and K and E1
  defines [simp]: "E1 \<equiv> exec_gpv (csign_oracle (Some g) True K)"
  shows "cs_good st L \<longrightarrow> ord_spmf (=)
           (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) \<A> (st, L)))
           (s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 \<A> (st, s_full sh))))"
proof (induction arbitrary: \<A> st L rule: exec_gpv_fixp_induct)
  case adm show ?case by simp
next
  case bottom show ?case by simp
next
  case (step fn)
  show ?case
  proof
    assume gd: "cs_good st L"
    have lhs: "map_spmf cs_drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, L))
         (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(x, y). fn (c x) y)))
        = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
         (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). map_spmf cs_drop_table (fn (c a) (st', L'))))"
      by (auto simp add: map_bind_spmf o_def split_def cs_drop_table_def intro!: bind_spmf_cong split: generat.split)
    have rhs: "s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 \<A> (st, s_full sh)))
        = the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st))
         (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 (c a) (st', s_full sh)))))"
      unfolding E1_def by (subst exec_gpv.simps) (rule cs_eager_round[OF gd])
    show "ord_spmf (=) (map_spmf cs_drop_table (the_gpv \<A> \<bind> case_generat (\<lambda>x. return_spmf (x, st, L))
           (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind> (\<lambda>(x, y). fn (c x) y))))
         (s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 \<A> (st, s_full sh))))"
      unfolding lhs rhs
    proof (rule ord_spmf_bind_reflI)
      fix gn
      show "ord_spmf (=)
          (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). map_spmf cs_drop_table (fn (c a) (st', L')))) gn)
          (case_generat (\<lambda>x. return_spmf (x, st)) (\<lambda>out c. csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 (c a) (st', s_full sh))))) gn)"
      proof (cases gn)
        case (Pure x) then show ?thesis by simp
      next
        case (IO out c)
        have "ord_spmf (=) (csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). map_spmf cs_drop_table (fn (c a) (st', L'))))
            (csign_oracle (Some g) True K (st, L) out \<bind>
             (\<lambda>(a, st', L'). s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 (c a) (st', s_full sh)))))"
        proof (rule ord_spmf_bind_reflI, clarify)
          fix a st' L' assume "(a, st', L') \<in> set_spmf (csign_oracle (Some g) True K (st, L) out)"
          then have "cs_good st' L'" by (rule cs_good_step[OF gd])
          then show "ord_spmf (=) (map_spmf cs_drop_table (fn (c a) (st', L')))
              (s_condL sk L' \<bind> (\<lambda>sh. map_spmf cs_drop_table (E1 (c a) (st', s_full sh))))"
            using step.IH by simp
        qed
        then show ?thesis using IO by simp
      qed
    qed
  qed
qed

lemma cs_lazy_exec:
  assumes gd: "cs_good st L"
  shows "s_condL sk L \<bind> (\<lambda>sh. map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) \<A> (st, s_full sh)))
       = map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True K) \<A> (st, L))"
  using cs_lazy_le1[where st=st and L=L and sk=sk and \<A>=\<A> and g=g and K=K]
        cs_lazy_le2[where st=st and L=L and sk=sk and \<A>=\<A> and g=g and K=K] gd
  by (auto intro: spmf.leq_antisym)

lemma cs_eager_is_full_table:
  "map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))
   = map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, s_full sh))"
proof -
  define X where "X = (\<lambda>(s1 :: ('st, 'slot, 'm, 'f) cs_gstate) (s2 :: ('st, 'slot, 'm, 'f) cs_gstate).
      fst s1 = fst s2 \<and> snd s2 = s_full sh)"
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2')
      (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))
      (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, s_full sh))"
  proof (rule exec_gpv_oracle_bisim'[where X=X])
    show "X (cs_init, Map.empty) (cs_init, s_full sh)" by (simp add: X_def)
  next
    fix s1 s2 q assume "X s1 s2"
    then obtain st L where s1: "s1 = (st, L)" and s2: "s2 = (st, s_full sh)"
      by (cases s1; cases s2) (auto simp add: X_def)
    show "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2')
        (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh))) s1 q)
        (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh))) s2 q)"
      unfolding s1 s2
      by (cases q) (auto simp add: X_def s_get_share_def s_lazy_share_def s_full_def ssh_of_def spmf_rel_map
          split: option.split intro!: rel_spmf_reflI)
  qed
  have "rel_spmf (=) (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)))
      (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, s_full sh)))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF bisim]) (auto simp add: X_def cs_drop_table_def)
  then show ?thesis by (simp add: spmf_rel_eq)
qed

lemma csign_oracle_ignores_guessed_shares:
  "csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh))) = csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh')))"
proof (intro ext)
  fix stL and q :: "('ev, 'slot, 'msg) csign_query"
  show "csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh))) stL q
      = csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh'))) stL q"
    by (cases q) (auto simp add: s_get_share_def ssh_of_def svk_of_def ssk_of_def)
qed

lemma f_sign_keygen_update:
  assumes "g \<in> slots"
  shows "bind_spmf f_sign_keygen (\<lambda>K. bind_spmf slot_key_shares (\<lambda>x. return_spmf (K(g \<mapsto> x)))) = f_sign_keygen"
proof -
  obtain i where i: "i < length slot_list" "slot_list ! i = g"
    using assms by (auto simp add: in_set_conv_nth)
  have "bind_spmf f_sign_keygen (\<lambda>K. bind_spmf slot_key_shares (\<lambda>x. return_spmf (K(g \<mapsto> x))))
      = map_spmf (\<lambda>ks. map_of (zip slot_list ks))
          (bind_spmf (iid (length slot_list) slot_key_shares) (\<lambda>ks. bind_spmf slot_key_shares (\<lambda>x. return_spmf (ks[i := x]))))"
    unfolding f_sign_keygen_def map_spmf_conv_bind_spmf bind_spmf_assoc
    by (intro bind_spmf_cong refl)
       (simp add: ts_map_of_zip_update[OF cts_distinct_slots] i set_iid_length)
  also have "\<dots> = f_sign_keygen"
    unfolding f_sign_keygen_def ts_iid_update[OF i(1) lossless_slot_key_shares] ..
  finally show ?thesis .
qed

lemma lazy_equals_real_csign:
  assumes g: "g \<in> slots"
  shows "coupled_sign_guessed (Some g) True \<A> = coupled_sign_guessed (Some g) False \<A>"
proof -
  have gd0: "cs_good cs_init Map.empty" by (simp add: cs_good_def cs_init_def reach_init)
  have win_ign: "win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st
      = win_csign (Some g) (K(g \<mapsto> (vk, sk, undefined))) out st" for K vk sk sh out st
    by (auto simp add: win_csign_def svk_of_def split_def)
  have per_K: "slot_key_shares \<bind> (\<lambda>x.
        map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> x)) out st)
          (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> x))) \<A> (cs_init, Map.empty))))
      = slot_key_shares \<bind> (\<lambda>x.
        map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> x)) out st)
          (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> x))) \<A> (cs_init, Map.empty))))"
    for K
  proof -
    have inner: "shamir_share xs d sk \<bind> (\<lambda>sh.
          map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
            (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))))
        = shamir_share xs d sk \<bind> (\<lambda>sh.
          map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
            (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))))"
      for vk sk
    proof -
      let ?K0 = "K(g \<mapsto> (vk, sk, undefined))"
      have eq_f: "map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)))
          = map_spmf (\<lambda>(out, st). win_csign (Some g) ?K0 out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True ?K0) \<A> (cs_init, s_full sh)))" for sh
        unfolding cs_eager_is_full_table
          csign_oracle_ignores_guessed_shares[of g K vk sk sh undefined]
          win_ign[of K vk sk sh] ..
      have eq_t: "map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)))
          = map_spmf (\<lambda>(out, st). win_csign (Some g) ?K0 out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True ?K0) \<A> (cs_init, Map.empty)))" for sh
        unfolding csign_oracle_ignores_guessed_shares[of g K vk sk sh undefined]
          win_ign[of K vk sk sh] ..
      have bind_eq_t: "shamir_share xs d sk \<bind> (\<lambda>sh.
            map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))))
          = bind_spmf (shamir_share xs d sk) (\<lambda>_.
            map_spmf (\<lambda>(out, st). win_csign (Some g) ?K0 out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True ?K0) \<A> (cs_init, Map.empty))))"
        by (intro bind_spmf_cong refl eq_t)
      have "shamir_share xs d sk \<bind> (\<lambda>sh.
            map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) False (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))))
          = map_spmf (\<lambda>(out, st). win_csign (Some g) ?K0 out st)
              (s_condL sk Map.empty \<bind> (\<lambda>sh. map_spmf cs_drop_table
                (exec_gpv (csign_oracle (Some g) True ?K0) \<A> (cs_init, s_full sh))))"
        unfolding eq_f s_condL_empty
        by (simp add: map_bind_spmf o_def)
      also have "\<dots> = map_spmf (\<lambda>(out, st). win_csign (Some g) ?K0 out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True ?K0) \<A> (cs_init, Map.empty)))"
        unfolding cs_lazy_exec[OF gd0] ..
      also have "\<dots> = shamir_share xs d sk \<bind> (\<lambda>sh.
            map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))))"
        unfolding bind_eq_t
        by (simp add: bind_spmf_const lossless_shamir_share lossless_weight_spmfD)
      finally show ?thesis .
    qed
    show ?thesis
      unfolding slot_key_shares_def bind_spmf_assoc
      by (rule bind_spmf_cong[OF refl]) (auto simp add: inner)
  qed
  have fmt: "coupled_sign_guessed (Some g) lz \<A>
      = f_sign_keygen \<bind> (\<lambda>K. slot_key_shares \<bind> (\<lambda>x.
          map_spmf (\<lambda>(out, st). win_csign (Some g) (K(g \<mapsto> x)) out st)
            (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) lz (K(g \<mapsto> x))) \<A> (cs_init, Map.empty)))))"
    for lz
  proof -
    have "coupled_sign_guessed (Some g) lz \<A>
        = (f_sign_keygen \<bind> (\<lambda>K. slot_key_shares \<bind> (\<lambda>x. return_spmf (K(g \<mapsto> x))))) \<bind> (\<lambda>K'.
            map_spmf (\<lambda>(out, st). win_csign (Some g) K' out st)
              (map_spmf cs_drop_table (exec_gpv (csign_oracle (Some g) lz K') \<A> (cs_init, Map.empty))))"
      unfolding f_sign_keygen_update[OF g] coupled_sign_guessed_def
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc cs_drop_table_def split_def)
    then show ?thesis by (simp add: bind_spmf_assoc)
  qed
  show ?thesis unfolding fmt per_K ..
qed

subsection \<open>Step 3: Single-key EUF-CMA reduction theorem\<close>

lemma reduction_adv_lazy_guessed_csign:
  "euf_adv (sign_reduction \<A>) = spmf (spmf_of_set slots \<bind> (\<lambda>g. coupled_sign_guessed (Some g) True \<A>)) True"
proof -
  define Left where "Left g K vk sk = (\<lambda>(s', s) q. map_spmf (\<lambda>((a, s'), s). (a, s', s))
      (exec_gpv (euf_oracle vk sk) (sign_red_oracle g (K(g \<mapsto> (vk, undefined, undefined))) s' q) s))"
    for g K vk sk
  define Xrel where "Xrel g = (\<lambda>(s1 :: ('st, 'slot, 'm, 'f) cs_gstate \<times> 'msg set) (s2 :: ('st, 'slot, 'm, 'f) cs_gstate).
      fst s1 = s2 \<and> reach (cs_cst (fst s2))
      \<and> (\<forall>m \<in> snd s1. \<exists>i. (g, m) \<in> decided (cs_cst (fst s2)) i))" for g
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> Xrel g s1' s2')
      (exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}))
      (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty))"
    if g_in: "g \<in> slots" for g K vk sk sh
  proof (rule exec_gpv_oracle_bisim'[where X="Xrel g"])
    show "Xrel g ((cs_init, Map.empty), {}) (cs_init, Map.empty)"
      by (simp add: Xrel_def cs_init_def reach_init)
  next
    fix s1 s2 and q :: "('ev, 'slot, 'msg) csign_query"
    assume "Xrel g s1 s2"
    then obtain st L signed where s2: "s2 = (st, L)" and s1: "s1 = ((st, L), signed)"
      and r: "reach (cs_cst st)"
      and sg_dec: "\<And>m. m \<in> signed \<Longrightarrow> \<exists>i. (g, m) \<in> decided (cs_cst st) i"
      by (cases s1; cases s2) (auto simp add: Xrel_def)
    define K1 where "K1 = K(g \<mapsto> (vk, undefined, undefined))"
    define K2 where "K2 = K(g \<mapsto> (vk, sk, sh))"
    show "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> Xrel g s1' s2')
        (Left g K vk sk s1 q) (csign_oracle (Some g) True K2 s2 q)"
    proof (cases q)
      case (CSSign s m)
      show ?thesis
      proof (cases "s = g \<and> s \<in> slots \<and> (\<exists>i. (s, m) \<in> decided (cs_cst st) i)")
        case True
        from True have sg: "s = g" and gs: "g \<in> slots" and dec_gm: "\<exists>i. (g, m) \<in> decided (cs_cst st) i"
          by auto
        have x_ins: "Xrel g ((st, L), insert m signed) (st, L)"
          using r sg_dec dec_gm by (auto simp add: Xrel_def)
        show ?thesis
          unfolding CSSign s1 s2 Left_def K2_def sg using gs dec_gm x_ins
          by (simp add: euf_oracle_def svk_of_def ssk_of_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
             (intro rel_spmf_bind_reflI, simp)
      next
        case False
        have eq_o: "csign_oracle (Some g) True K1 (st, L) (CSSign s m)
            = csign_oracle (Some g) True K2 (st, L) (CSSign s m)"
          using False unfolding K1_def K2_def by (auto simp add: svk_of_def ssk_of_def)
        have x_keep: "Xrel g (s', signed) s'"
          if "(a, s') \<in> set_spmf (csign_oracle (Some g) True K2 (st, L) (CSSign s m))" for a s'
          using that r sg_dec by (auto simp add: Xrel_def split: if_split_asm)
        show ?thesis
          unfolding CSSign s1 s2 Left_def K1_def[symmetric] prod.case sign_red_oracle.simps fst_conv if_not_P[OF False]
          apply (simp only: exec_gpv_lift_spmf eq_o)
          apply (simp del: csign_oracle.simps add: map_spmf_conv_bind_spmf[symmetric] spmf_rel_map split_def)
          apply (rule rel_spmf_reflI)
          using x_keep apply (auto simp del: csign_oracle.simps)
          done
      qed
    next
      case (CSStep e)
      have eq_o: "csign_oracle (Some g) True K1 (st, L) (CSStep e)
          = csign_oracle (Some g) True K2 (st, L) (CSStep e)"
        by simp
      have x_step: "Xrel g (s', signed) s'"
        if "(a, s') \<in> set_spmf (csign_oracle (Some g) True K2 (st, L) (CSStep e))" for a s'
        using that r sg_dec decided_stable[OF r]
        by (fastforce simp add: Xrel_def split: option.split_asm intro: reach_step)
      show ?thesis
        unfolding CSStep s1 s2 Left_def K1_def[symmetric]
        apply (simp only: prod.case sign_red_oracle.simps exec_gpv_lift_spmf eq_o)
        apply (simp del: csign_oracle.simps add: map_spmf_conv_bind_spmf[symmetric] spmf_rel_map split_def)
        apply (rule rel_spmf_reflI)
        using x_step apply (auto simp del: csign_oracle.simps)
        done
    next
      case (CSVk s)
      have eq_o: "csign_oracle (Some g) True K1 (st, L) (CSVk s)
          = csign_oracle (Some g) True K2 (st, L) (CSVk s)"
        unfolding K1_def K2_def by (cases "s = g") (auto simp add: svk_of_def)
      have x_vk: "Xrel g (s', signed) s'"
        if "(a, s') \<in> set_spmf (csign_oracle (Some g) True K2 (st, L) (CSVk s))" for a s'
        using that r sg_dec by (auto simp add: Xrel_def)
      show ?thesis
        unfolding CSVk s1 s2 Left_def K1_def[symmetric]
        apply (simp only: prod.case sign_red_oracle.simps exec_gpv_lift_spmf eq_o)
        apply (simp del: csign_oracle.simps add: map_spmf_conv_bind_spmf[symmetric] spmf_rel_map split_def)
        apply (rule rel_spmf_reflI)
        using x_vk apply (auto simp del: csign_oracle.simps)
        done
    next
      case (CSShare j s m)
      have eq_o: "csign_oracle (Some g) True K1 (st, L) (CSShare j s m)
          = csign_oracle (Some g) True K2 (st, L) (CSShare j s m)"
        unfolding K1_def K2_def by (cases "s = g") (auto simp add: s_get_share_def ssh_of_def)
      have x_sh: "Xrel g (s', signed) s'"
        if "(a, s') \<in> set_spmf (csign_oracle (Some g) True K2 (st, L) (CSShare j s m))" for a s'
        using that r sg_dec by (auto simp add: Xrel_def s_get_share_def s_lazy_share_def split: if_split_asm option.split_asm)
      show ?thesis
        unfolding CSShare s1 s2 Left_def K1_def[symmetric]
        apply (simp only: prod.case sign_red_oracle.simps exec_gpv_lift_spmf eq_o)
        apply (simp del: csign_oracle.simps add: map_spmf_conv_bind_spmf[symmetric] spmf_rel_map split_def)
        apply (rule rel_spmf_reflI)
        using x_sh apply (auto simp del: csign_oracle.simps)
        done
    next
      case (CSOpen s)
      have eq_o: "csign_oracle (Some g) True K1 (st, L) (CSOpen s)
          = csign_oracle (Some g) True K2 (st, L) (CSOpen s)"
        unfolding K1_def K2_def by (cases "s = g") (simp_all add: ssk_of_def)
      have x_op: "Xrel g (s', signed) s'"
        if "(a, s') \<in> set_spmf (csign_oracle (Some g) True K2 (st, L) (CSOpen s))" for a s'
        using that r sg_dec by (auto simp add: Xrel_def split: if_split_asm)
      show ?thesis
        unfolding CSOpen s1 s2 Left_def K1_def[symmetric]
        apply (simp only: prod.case sign_red_oracle.simps exec_gpv_lift_spmf eq_o)
        apply (simp del: csign_oracle.simps add: map_spmf_conv_bind_spmf[symmetric] spmf_rel_map split_def)
        apply (rule rel_spmf_reflI)
        using x_op apply (auto simp del: csign_oracle.simps)
        done
    qed
  qed

  define PostL where "PostL g vk = (\<lambda>((s_star, m_star, \<sigma>_star), ((st :: ('st, 'slot) csign_state, _ :: (nat \<rightharpoonup> ('m \<Rightarrow> 'f))), signed)).
      if s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
      then return_spmf (m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star)
      else return_pmf None)" for g vk

  have spmf_eq: "spmf (exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> PostL g vk) True
      = spmf (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st))) True"
    if g_in: "g \<in> slots" for g K vk sk sh
  proof -
    have rel_post: "rel_spmf (\<lambda>b1 b2. (b1 \<longleftrightarrow> b2))
        (exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> (\<lambda>((s_star, m_star, \<sigma>_star), ((st, _), signed)).
           return_spmf (s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
                        \<and> m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star)))
        (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)))"
    proof (rule rel_spmf_bindI[OF bisim[OF g_in]])
      fix x :: "('slot \<times> 'msg \<times> 'sig) \<times> (('st, 'slot, 'm, 'f) cs_gstate \<times> 'msg set)"
        and y :: "('slot \<times> 'msg \<times> 'sig) \<times> ('st, 'slot, 'm, 'f) cs_gstate"
      assume "((\<lambda>(a, s1') (b', s2'). a = b' \<and> Xrel g s1' s2')) x y"
      then obtain s_star m_star \<sigma>_star st L signed where
        x: "x = ((s_star, m_star, \<sigma>_star), ((st, L), signed))"
        and y: "y = ((s_star, m_star, \<sigma>_star), (st, L))"
        and sg_dec: "\<And>m. m \<in> signed \<Longrightarrow> \<exists>i. (g, m) \<in> decided (cs_cst st) i"
        by (cases x; cases y) (auto simp add: Xrel_def)
      have not_signed: "(\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i) \<Longrightarrow> m_star \<notin> signed"
        using sg_dec by blast
      show "rel_spmf (\<lambda>b1 b2. b1 = b2)
          ((\<lambda>((s_star, m_star, \<sigma>_star), ((st, _), signed)).
              return_spmf (s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
                           \<and> m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star)) x)
          ((\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)) y)"
        unfolding x y using g_in not_signed
        by (auto simp add: win_csign_def svk_of_def)
    qed
    have eq_bool: "exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> (\<lambda>((s_star, m_star, \<sigma>_star), ((st, _), signed)).
           return_spmf (s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
                        \<and> m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star))
        = exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st))"
      using rel_post by (simp add: spmf_rel_eq)
    have pt: "spmf (PostL g vk z) True = spmf ((\<lambda>((s_star, m_star, \<sigma>_star), ((st, _), signed)).
         return_spmf (s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
                      \<and> m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star)) z) True" for z
      by (cases z) (fastforce simp add: PostL_def split_def indicator_def)
    have "spmf (exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> PostL g vk) True
        = spmf (exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> (\<lambda>((s_star, m_star, \<sigma>_star), ((st, _), signed)).
            return_spmf (s_star = g \<and> g \<notin> cs_opened st \<and> (\<forall>i. (g, m_star) \<notin> decided (cs_cst st) i)
                         \<and> m_star \<notin> signed \<and> ts_verify vk m_star \<sigma>_star))) True"
      unfolding spmf_bind by (intro Bochner_Integration.integral_cong refl pt)
    also have "\<dots> = spmf (exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st))) True"
      unfolding eq_bool ..
    finally show ?thesis .
  qed

  have euf_expand: "euf_cma_game (sign_reduction \<A>)
      = ts_keygen \<bind> (\<lambda>(vk, sk). spmf_of_set slots \<bind> (\<lambda>g. f_sign_keygen \<bind> (\<lambda>K.
          exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> PostL g vk)))"
    unfolding euf_cma_game_def sign_reduction_def Left_def PostL_def
    by (auto simp add: exec_gpv_bind exec_gpv_inline bind_spmf_assoc map_spmf_conv_bind_spmf split_def
        intro!: bind_spmf_cong split: if_split)
  have cong1: "spmf (exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> PostL g vk) True
      = spmf (shamir_share xs d sk \<bind> (\<lambda>sh.
          exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)))) True"
    if g_in: "g \<in> slots" for g K vk sk
  proof -
    have win_ign: "win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st
        = win_csign (Some g) (K(g \<mapsto> (vk, sk, undefined))) out st" for sh out st
      by (auto simp add: win_csign_def svk_of_def split_def)
    have eq_t: "exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st))
        = exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, undefined)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, undefined))) out st))" for sh
      unfolding csign_oracle_ignores_guessed_shares[of g K vk sk sh undefined]
      by (intro bind_spmf_cong refl) (simp add: split_def win_ign[of sh])
    have bind_eq_t: "shamir_share xs d sk \<bind> (\<lambda>sh.
          exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)))
        = bind_spmf (shamir_share xs d sk) (\<lambda>_.
          exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, undefined)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, undefined))) out st)))"
      by (intro bind_spmf_cong refl eq_t)
    have rhs_const: "shamir_share xs d sk \<bind> (\<lambda>sh.
          exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)))
        = exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, undefined)))) \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, undefined))) out st))"
      unfolding bind_eq_t
      by (simp add: bind_spmf_const lossless_shamir_share lossless_weight_spmfD)
    show ?thesis unfolding rhs_const using spmf_eq[OF g_in, of K vk sk undefined] .
  qed
  have inner_g: "spmf (spmf_of_set slots \<bind> (\<lambda>g. f_sign_keygen \<bind> (\<lambda>K.
          exec_gpv (Left g K vk sk) \<A> ((cs_init, Map.empty), {}) \<bind> PostL g vk))) True
      = spmf (spmf_of_set slots \<bind> (\<lambda>g. f_sign_keygen \<bind> (\<lambda>K.
          shamir_share xs d sk \<bind> (\<lambda>sh.
            exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
            \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st)))))) True"
    for vk sk
    apply (subst (1 2) spmf_bind)
    apply (simp only: integral_spmf_of_set)
    apply (intro arg_cong[where f="\<lambda>x. x / real (card slots)"] sum.cong refl)
    apply (subst (1 2) spmf_bind)
    apply (intro Bochner_Integration.integral_cong refl cong1)
    apply simp
    done
  have step1: "spmf (euf_cma_game (sign_reduction \<A>)) True
      = spmf (ts_keygen \<bind> (\<lambda>(vk, sk). spmf_of_set slots \<bind> (\<lambda>g. f_sign_keygen \<bind> (\<lambda>K.
          shamir_share xs d sk \<bind> (\<lambda>sh.
            exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
            \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st))))))) True"
    unfolding euf_expand
    apply (subst (1 2) spmf_bind)
    apply (intro Bochner_Integration.integral_cong refl)
    using inner_g apply (auto simp add: split_def)
    done
  have reorder: "ts_keygen \<bind> (\<lambda>(vk, sk). spmf_of_set slots \<bind> (\<lambda>g. f_sign_keygen \<bind> (\<lambda>K.
          shamir_share xs d sk \<bind> (\<lambda>sh.
            exec_gpv (csign_oracle (Some g) True (K(g \<mapsto> (vk, sk, sh)))) \<A> (cs_init, Map.empty)
            \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) (K(g \<mapsto> (vk, sk, sh))) out st))))))
      = spmf_of_set slots \<bind> (\<lambda>g. (f_sign_keygen \<bind> (\<lambda>K. slot_key_shares \<bind> (\<lambda>x. return_spmf (K(g \<mapsto> x))))) \<bind> (\<lambda>K'.
          exec_gpv (csign_oracle (Some g) True K') \<A> (cs_init, Map.empty)
          \<bind> (\<lambda>(out, (st, _)). return_spmf (win_csign (Some g) K' out st))))"
    unfolding slot_key_shares_def
    by (simp add: bind_spmf_assoc split_def bind_commute_spmf[of ts_keygen] bind_commute_spmf[of ts_keygen f_sign_keygen])
  also have "\<dots> = spmf_of_set slots \<bind> (\<lambda>g. coupled_sign_guessed (Some g) True \<A>)"
    by (intro bind_spmf_cong refl) (simp add: f_sign_keygen_update coupled_sign_guessed_def)
  finally show ?thesis unfolding euf_adv_def step1 by simp
qed

theorem decision_rule_threshold_euf_cma:
  "coupled_euf_adv \<A> = real (length slot_list) * euf_adv (sign_reduction \<A>)"
proof -
  have fin: "finite slots" and ne: "slots \<noteq> {}"
    using cts_slots_nonempty by simp_all
  have card_eq: "card slots = length slot_list"
    using distinct_card[OF cts_distinct_slots] .
  have pos: "0 < real (length slot_list)"
    using cts_slots_nonempty by simp
  have "euf_adv (sign_reduction \<A>)
      = (\<Sum>g\<in>slots. spmf (coupled_sign_guessed (Some g) True \<A>) True) / real (card slots)"
    unfolding reduction_adv_lazy_guessed_csign
    using fin ne by (simp add: spmf_bind integral_spmf_of_set)
  also have "\<dots> = (\<Sum>g\<in>slots. spmf (coupled_sign_guessed (Some g) False \<A>) True) / real (length slot_list)"
    unfolding card_eq by (intro arg_cong[where f="\<lambda>x. x / real (length slot_list)"] sum.cong refl)
      (simp add: lazy_equals_real_csign)
  also have "\<dots> = coupled_euf_adv \<A> / real (length slot_list)"
    unfolding guess_sum_csign coupled_euf_adv_def ..
  finally show ?thesis using pos by (simp add: field_simps)
qed

corollary decision_rule_threshold_euf_cma_le:
  "coupled_euf_adv \<A> \<le> real (length slot_list) * euf_adv (sign_reduction \<A>)"
  by (simp add: decision_rule_threshold_euf_cma)

end

section \<open>3. Durable pre-sign Lock fork prevention and Lemma X erasure-free simulation\<close>

subsection \<open>3a. Quorum intersection on n - f durable Locks prevents two-challenge pool forks\<close>

locale durable_pool_locks = execution binit bstep
  for binit :: 'bst and bstep :: "'bst \<Rightarrow> 'bev \<Rightarrow> 'bst option" +
  fixes n f :: nat
    and b_corrupted :: "'bst \<Rightarrow> nat set"
    and locked_pool :: "'bst \<Rightarrow> (nat \<times> 'pool \<times> 'digest) set"
    and signed_pool :: "'bst \<Rightarrow> (nat \<times> 'pool \<times> 'digest) set"
  assumes n_bft: "3 * f + 1 \<le> n"
    and b_corr_bound: "reach st \<Longrightarrow> b_corrupted st \<subseteq> {..<n} \<and> card (b_corrupted st) \<le> f"
    and b_corr_mono: "\<lbrakk> reach st; bstep st e = Some st' \<rbrakk> \<Longrightarrow> b_corrupted st \<subseteq> b_corrupted st'"
    and locked_mono: "\<lbrakk> reach st; bstep st e = Some st' \<rbrakk> \<Longrightarrow> locked_pool st \<subseteq> locked_pool st'"
    and signed_mono: "\<lbrakk> reach st; bstep st e = Some st' \<rbrakk> \<Longrightarrow> signed_pool st \<subseteq> signed_pool st'"
    and honest_single_lock:
      "\<lbrakk> reach st; i < n; i \<notin> b_corrupted st; (i, \<pi>, d1) \<in> locked_pool st; (i, \<pi>, d2) \<in> locked_pool st \<rbrakk>
       \<Longrightarrow> d1 = d2"
    and sign_needs_lock_quorum:
      "\<lbrakk> reach st; (i, \<pi>, d) \<in> signed_pool st \<rbrakk> \<Longrightarrow> n - f \<le> card {j. j < n \<and> (j, \<pi>, d) \<in> locked_pool st}"
begin

lemma locked_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> locked_pool st \<subseteq> locked_pool st'"
proof (induction rule: later.induct)
  case (later_step st st' e st'')
  then show ?case using locked_mono[of st' e st''] reach_later[of st st'] by blast
qed simp

lemma signed_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> signed_pool st \<subseteq> signed_pool st'"
proof (induction rule: later.induct)
  case (later_step st st' e st'')
  then show ?case using signed_mono[of st' e st''] reach_later[of st st'] by blast
qed simp

theorem lock_quorums_unique_digest:
  assumes r: "reach st"
    and q1: "n - f \<le> card {j. j < n \<and> (j, \<pi>, d1) \<in> locked_pool st}"
    and q2: "n - f \<le> card {j. j < n \<and> (j, \<pi>, d2) \<in> locked_pool st}"
  shows "d1 = d2"
proof -
  let ?Q1 = "{j. j < n \<and> (j, \<pi>, d1) \<in> locked_pool st}"
  let ?Q2 = "{j. j < n \<and> (j, \<pi>, d2) \<in> locked_pool st}"
  have fin1: "finite ?Q1" and fin2: "finite ?Q2" by auto
  have u_sub: "?Q1 \<union> ?Q2 \<subseteq> {..<n}" by auto
  have card_u: "card (?Q1 \<union> ?Q2) \<le> n"
    using card_mono[OF _ u_sub] by simp
  have inter_eq: "card (?Q1 \<union> ?Q2) + card (?Q1 \<inter> ?Q2) = card ?Q1 + card ?Q2"
    using card_Un_Int[OF fin1 fin2] by simp
  have inter_ge: "f + 1 \<le> card (?Q1 \<inter> ?Q2)"
    using q1 q2 card_u inter_eq n_bft by linarith
  have fin_c: "finite (b_corrupted st)"
    using b_corr_bound[OF r] by (auto intro: finite_subset)
  have "card (?Q1 \<inter> ?Q2) - card (b_corrupted st) \<le> card ((?Q1 \<inter> ?Q2) - b_corrupted st)"
    using fin_c by (rule diff_card_le_card_Diff)
  then have "1 \<le> card ((?Q1 \<inter> ?Q2) - b_corrupted st)"
    using inter_ge b_corr_bound[OF r] by linarith
  then have "((?Q1 \<inter> ?Q2) - b_corrupted st) \<noteq> {}"
    by (metis card.empty not_one_le_zero)
  then obtain h where "h < n" "h \<notin> b_corrupted st"
    "(h, \<pi>, d1) \<in> locked_pool st" "(h, \<pi>, d2) \<in> locked_pool st" by auto
  then show "d1 = d2" using honest_single_lock[OF r] by blast
qed

theorem lock_prevents_two_challenge_pool_fork:
  assumes r1: "reach st1" and s1: "(i, \<pi>, d1) \<in> signed_pool st1"
    and lat1: "later st1 st" and lat2: "later st2 st"
    and r2: "reach st2" and s2: "(k, \<pi>, d2) \<in> signed_pool st2"
  shows "d1 = d2"
proof -
  have r: "reach st" using lat1 r1 by (rule reach_later)
  have s1': "(i, \<pi>, d1) \<in> signed_pool st" using signed_later[OF lat1 r1] s1 by blast
  have s2': "(k, \<pi>, d2) \<in> signed_pool st" using signed_later[OF lat2 r2] s2 by blast
  show "d1 = d2"
    by (rule lock_quorums_unique_digest[OF r
          sign_needs_lock_quorum[OF r s1']
          sign_needs_lock_quorum[OF r s2']])
qed

end

subsection \<open>3b. Lemma X: Erasure-free adaptive dealer corruption by i.i.d. sum exchangeability\<close>

lemma measure_spmf_inter_support:
  "measure (measure_spmf p) A = measure (measure_spmf p) (A \<inter> set_spmf p)"
proof -
  have eq: "A = (A \<inter> set_spmf p) \<union> (A - set_spmf p)" by auto
  have "measure (measure_spmf p) A
      = measure (measure_spmf p) ((A \<inter> set_spmf p) \<union> (A - set_spmf p))"
    using eq by simp
  also have "\<dots> = measure (measure_spmf p) (A \<inter> set_spmf p) + measure (measure_spmf p) (A - set_spmf p)"
    by (rule measure_spmf.finite_measure_Union) auto
  also have "measure (measure_spmf p) (A - set_spmf p) = 0"
    by (auto simp add: measure_spmf_zero_iff)
  finally show ?thesis by simp
qed

lemma measure_spmf_on_support:
  "A \<inter> set_spmf p = B \<inter> set_spmf p \<Longrightarrow> measure (measure_spmf p) A = measure (measure_spmf p) B"
  by (metis measure_spmf_inter_support)

lemma cond_spmf_conv_scale:
  assumes pos: "0 < measure (measure_spmf p) A"
  shows "cond_spmf p A = scale_spmf (1 / measure (measure_spmf p) A) (p \<upharpoonleft> A)"
proof (rule spmf_eqI)
  fix x
  define mA where "mA = measure (measure_spmf p) A"
  have mA_pos: "0 < mA" using pos by (simp add: mA_def)
  have w_rest: "weight_spmf (p \<upharpoonleft> A) = mA"
    by (simp add: weight_spmf_def mA_def)
  have inv_eq: "inverse (weight_spmf (p \<upharpoonleft> A)) = 1 / mA"
    using w_rest by (simp add: divide_inverse)
  show "spmf (cond_spmf p A) x = spmf (scale_spmf (1 / measure (measure_spmf p) A) (p \<upharpoonleft> A)) x"
    using mA_pos by (simp add: spmf_scale_spmf inv_eq spmf_restrict_spmf inverse_eq_divide mA_def[symmetric])
qed

lemma spmf_map_cond_spmf:
  assumes pos: "0 < measure (measure_spmf p) A"
  shows "spmf (map_spmf g (cond_spmf p A)) u
       = measure (measure_spmf p) (A \<inter> {w. g w = u}) / measure (measure_spmf p) A"
proof -
  define mA where "mA = measure (measure_spmf p) A"
  have mA_pos: "0 < mA" using pos by (simp add: mA_def)
  have w_map: "weight_spmf (map_spmf g (p \<upharpoonleft> A)) = mA"
    by (simp add: weight_spmf_def measure_map_spmf mA_def)
  have inv_eq: "inverse (weight_spmf (map_spmf g (p \<upharpoonleft> A))) = 1 / mA"
    using w_map by (simp add: divide_inverse)
  have int_eq: "(g -` {u}) \<inter> A = A \<inter> {w. g w = u}" by auto
  have "spmf (map_spmf g (cond_spmf p A)) u
      = spmf (scale_spmf (1 / mA) (map_spmf g (p \<upharpoonleft> A))) u"
    by (simp add: cond_spmf_conv_scale[OF pos] map_scale_spmf mA_def)
  also have "\<dots> = (1 / mA) * spmf (map_spmf g (p \<upharpoonleft> A)) u"
    using mA_pos by (simp add: spmf_scale_spmf inv_eq inverse_eq_divide mA_def[symmetric])
  also have "\<dots> = measure (measure_spmf p) (A \<inter> {w. g w = u}) / mA"
    by (simp add: spmf_map int_eq)
  finally show ?thesis by (simp add: mA_def)
qed

definition perm_list :: "(nat \<Rightarrow> nat) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "perm_list \<pi> w = map (\<lambda>i. w ! \<pi> i) [0 ..< length w]"

lemma spmf_iid_prod_nth:
  "length w = m \<Longrightarrow> spmf (iid m \<Phi>) w = (\<Prod>i < m. spmf \<Phi> (w ! i))"
proof (induction m arbitrary: w)
  case 0
  then show ?case by simp
next
  case (Suc m)
  then obtain x xs where w: "w = x # xs" "length xs = m" by (cases w) auto
  have "iid (Suc m) \<Phi> = map_spmf (\<lambda>(y, ys). y # ys) (pair_spmf \<Phi> (iid m \<Phi>))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  moreover have "inj (\<lambda>(y :: 'a, ys). y # ys)" by (auto simp add: inj_on_def)
  ultimately have "spmf (iid (Suc m) \<Phi>) (x # xs) = spmf \<Phi> x * spmf (iid m \<Phi>) xs"
    by (metis (no_types, lifting) case_prod_conv spmf_map_inj' spmf_pair)
  also have "\<dots> = spmf \<Phi> x * (\<Prod>i < m. spmf \<Phi> (xs ! i))"
    using Suc.IH[OF w(2)] by simp
  also have "\<dots> = (\<Prod>i < Suc m. spmf \<Phi> ((x # xs) ! i))"
    by (subst prod.lessThan_Suc_shift) simp
  finally show ?case unfolding w(1) .
qed

lemma iid_perm_invariant:
  assumes bij: "bij_betw \<pi> {..<m} {..<m}"
  shows "map_spmf (perm_list \<pi>) (iid m \<Phi>) = iid m \<Phi>"
proof (rule spmf_eqI)
  fix u :: "'a list"
  show "spmf (map_spmf (perm_list \<pi>) (iid m \<Phi>)) u = spmf (iid m \<Phi>) u"
  proof (cases "length u = m")
    case False
    have len_sup: "w \<in> set_spmf (iid m \<Phi>) \<Longrightarrow> length (perm_list \<pi> w) = m" for w
      by (simp add: perm_list_def set_iid_length)
    have "u \<notin> set_spmf (map_spmf (perm_list \<pi>) (iid m \<Phi>))"
      using False len_sup by auto
    then have s1: "spmf (map_spmf (perm_list \<pi>) (iid m \<Phi>)) u = 0"
      by (simp add: spmf_eq_0_set_spmf)
    have "u \<notin> set_spmf (iid m \<Phi>)"
      using False set_iid_length by blast
    then have s2: "spmf (iid m \<Phi>) u = 0"
      by (simp add: spmf_eq_0_set_spmf)
    show ?thesis using s1 s2 by simp
  next
    case len_u: True
    define \<psi> where "\<psi> = the_inv_into {..<m} \<pi>"
    have bij_inv: "bij_betw \<psi> {..<m} {..<m}"
      unfolding \<psi>_def by (rule bij_betw_the_inv_into[OF bij])
    have pi_psi: "i < m \<Longrightarrow> \<pi> (\<psi> i) = i" for i
      unfolding \<psi>_def using f_the_inv_into_f_bij_betw[OF bij] by simp
    have psi_pi: "i < m \<Longrightarrow> \<psi> (\<pi> i) = i" for i
      unfolding \<psi>_def using bij_betw_imp_inj_on[OF bij] the_inv_into_f_f by force
    define w0 where "w0 = map (\<lambda>i. u ! \<psi> i) [0 ..< m]"
    have len_w0: "length w0 = m" by (simp add: w0_def)
    have pre_eq: "perm_list \<pi> -` {u} \<inter> set_spmf (iid m \<Phi>) = {w0} \<inter> set_spmf (iid m \<Phi>)"
    proof (intro equalityI subsetI)
      fix w assume "w \<in> perm_list \<pi> -` {u} \<inter> set_spmf (iid m \<Phi>)"
      then have pu: "perm_list \<pi> w = u" and in_s: "w \<in> set_spmf (iid m \<Phi>)" by auto
      have lw: "length w = m" using set_iid_length[OF in_s] .
      have "w ! i = w0 ! i" if "i < m" for i
      proof -
        have psi_lt: "\<psi> i < m" using bij_betwE[OF bij_inv] that by auto
        have "u ! (\<psi> i) = perm_list \<pi> w ! (\<psi> i)" using pu by simp
        also have "\<dots> = w ! (\<pi> (\<psi> i))" using psi_lt lw by (simp add: perm_list_def)
        also have "\<dots> = w ! i" using pi_psi[OF that] by simp
        finally show ?thesis using that by (simp add: w0_def)
      qed
      then have "w = w0" using lw len_w0 by (intro nth_equalityI) simp_all
      then show "w \<in> {w0} \<inter> set_spmf (iid m \<Phi>)" using in_s by simp
    next
      fix w assume "w \<in> {w0} \<inter> set_spmf (iid m \<Phi>)"
      then have ww: "w = w0" and in_s: "w \<in> set_spmf (iid m \<Phi>)" by auto
      have "perm_list \<pi> w0 ! i = u ! i" if "i < m" for i
      proof -
        have pi_lt: "\<pi> i < m" using bij_betwE[OF bij] that by auto
        show ?thesis using that pi_lt len_w0 psi_pi[OF that] by (simp add: perm_list_def w0_def)
      qed
      then have "perm_list \<pi> w0 = u" using len_w0 len_u by (intro nth_equalityI) (simp_all add: perm_list_def)
      then show "w \<in> perm_list \<pi> -` {u} \<inter> set_spmf (iid m \<Phi>)" using ww in_s by simp
    qed
    have "spmf (map_spmf (perm_list \<pi>) (iid m \<Phi>)) u = measure (measure_spmf (iid m \<Phi>)) (perm_list \<pi> -` {u})"
      by (simp add: spmf_map)
    also have "\<dots> = measure (measure_spmf (iid m \<Phi>)) {w0}"
      by (rule measure_spmf_on_support[OF pre_eq])
    also have "\<dots> = spmf (iid m \<Phi>) w0" by (simp add: spmf_conv_measure_spmf)
    also have "\<dots> = (\<Prod>i < m. spmf \<Phi> (w0 ! i))"
      by (rule spmf_iid_prod_nth[OF len_w0])
    also have "\<dots> = (\<Prod>i < m. spmf \<Phi> (u ! \<psi> i))"
      by (intro prod.cong refl) (simp add: w0_def)
    also have "\<dots> = (\<Prod>i < m. spmf \<Phi> (u ! i))"
      by (rule prod.reindex_bij_betw[OF bij_inv])
    also have "\<dots> = spmf (iid m \<Phi>) u"
      by (rule spmf_iid_prod_nth[OF len_u, symmetric])
    finally show ?thesis .
  qed
qed

lemma sum_list_perm_list:
  fixes w :: "'a::ab_group_add list"
  assumes bij: "bij_betw \<pi> {..<m} {..<m}" and lw: "length w = m"
  shows "sum_list (perm_list \<pi> w) = sum_list w"
proof -
  have "sum_list (perm_list \<pi> w) = (\<Sum>i < m. w ! \<pi> i)"
    using lw by (simp add: perm_list_def sum_list_sum_nth atLeast0LessThan)
  also have "\<dots> = (\<Sum>i < m. w ! i)"
    by (rule sum.reindex_bij_betw[OF bij])
  also have "\<dots> = sum_list w"
    using lw by (simp add: sum_list_sum_nth atLeast0LessThan)
  finally show ?thesis .
qed

lemma exchangeable_sum_and_subset:
  fixes \<Phi> :: "'a::ab_group_add spmf"
  assumes js: "distinct js" "set js \<subseteq> {..<m}"
  shows "map_spmf (\<lambda>w. (sum_list w, map ((!) w) js)) (iid m \<Phi>)
       = map_spmf (\<lambda>w. (sum_list w, take (length js) w)) (iid m \<Phi>)"
proof -
  define rest where "rest = sorted_list_of_set ({..<m} - set js)"
  define idx where "idx = js @ rest"
  have d_rest: "distinct rest" and s_rest: "set rest = {..<m} - set js"
    by (simp_all add: rest_def)
  have d_idx: "distinct idx" and s_idx: "set idx = {..<m}"
    using js d_rest s_rest by (auto simp add: idx_def)
  have l_idx: "length idx = m"
    using distinct_card[OF d_idx] s_idx by simp
  define \<pi> where "\<pi> i = idx ! i" for i
  have bij: "bij_betw \<pi> {..<m} {..<m}"
  proof (rule bij_betw_imageI)
    show "inj_on \<pi> {..<m}"
      using d_idx l_idx unfolding \<pi>_def by (auto simp add: inj_on_def nth_eq_iff_index_eq)
    show "\<pi> ` {..<m} = {..<m}"
    proof (intro equalityI subsetI)
      fix x assume "x \<in> \<pi> ` {..<m}"
      then obtain i where "i < m" "x = idx ! i" by (auto simp add: \<pi>_def)
      then have "x \<in> set idx" using l_idx by simp
      then show "x \<in> {..<m}" using s_idx by simp
    next
      fix x assume "x \<in> {..<m}"
      then have "x \<in> set idx" using s_idx by simp
      then obtain i where "i < length idx" "idx ! i = x" by (meson in_set_conv_nth)
      then show "x \<in> \<pi> ` {..<m}" using l_idx by (auto simp add: \<pi>_def)
    qed
  qed
  have km: "length js \<le> m"
    using l_idx by (simp add: idx_def)
  have take_perm: "take (length js) (perm_list \<pi> w) = map ((!) w) js"
    if lw: "length w = m" for w :: "'a list"
  proof (intro nth_equalityI)
    show "length (take (length js) (perm_list \<pi> w)) = length (map ((!) w) js)"
      using lw km by (simp add: perm_list_def)
  next
    fix i assume "i < length (take (length js) (perm_list \<pi> w))"
    then have il: "i < length js" and im: "i < m" using km by auto
    then show "take (length js) (perm_list \<pi> w) ! i = map ((!) w) js ! i"
      using lw by (simp add: perm_list_def \<pi>_def idx_def nth_append)
  qed
  have "map_spmf (\<lambda>w. (sum_list w, take (length js) w)) (iid m \<Phi>)
      = map_spmf (\<lambda>w. (sum_list w, take (length js) w)) (map_spmf (perm_list \<pi>) (iid m \<Phi>))"
    unfolding iid_perm_invariant[OF bij] ..
  also have "\<dots> = map_spmf (\<lambda>w. (sum_list w, map ((!) w) js)) (iid m \<Phi>)"
    unfolding spmf.map_comp o_def
    by (intro map_spmf_cong refl)
       (simp add: sum_list_perm_list[OF bij] take_perm set_iid_length)
  finally show ?thesis by (rule sym)
qed

lemma iid_append_spmf:
  "map_spmf (\<lambda>(xs, ys). xs @ ys) (pair_spmf (iid a \<Phi>) (iid b \<Phi>)) = iid (a + b) \<Phi>"
proof (induction a)
  case 0
  then show ?case
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
next
  case (Suc a)
  have "iid (Suc a + b) \<Phi> = \<Phi> \<bind> (\<lambda>x. map_spmf ((#) x) (iid (a + b) \<Phi>))"
    by (simp add: map_spmf_conv_bind_spmf)
  also have "\<dots> = \<Phi> \<bind> (\<lambda>x. map_spmf ((#) x) (map_spmf (\<lambda>(xs, ys). xs @ ys) (pair_spmf (iid a \<Phi>) (iid b \<Phi>))))"
    unfolding Suc.IH ..
  also have "\<dots> = map_spmf (\<lambda>(xs, ys). xs @ ys) (pair_spmf (iid (Suc a) \<Phi>) (iid b \<Phi>))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc spmf.map_comp o_def)
  finally show ?case by (rule sym)
qed

text \<open>
  General disintegration of any countable sub-probability distribution \<open>p :: 'w spmf\<close> along
  an observable \<open>f :: 'w \<Rightarrow> 'c\<close> on a positive-measure conditioning event \<open>A\<close>: zero finiteness
  restriction on the underlying sample space.
\<close>

lemma cond_spmf_disintegrate:
  assumes pos: "0 < measure (measure_spmf p) A"
  shows "cond_spmf p A = map_spmf fn (cond_spmf p A) \<bind> (\<lambda>u. cond_spmf p (A \<inter> {w. fn w = u}))"
proof (rule spmf_eqI)
  fix w
  define mA where "mA = measure (measure_spmf p) A"
  define mAu where "mAu u = measure (measure_spmf p) (A \<inter> {w'. fn w' = u})" for u
  have mA_pos: "0 < mA" using pos by (simp add: mA_def)
  have marg: "spmf (map_spmf fn (cond_spmf p A)) u = mAu u / mA" for u
    using spmf_map_cond_spmf[OF pos, of fn u] by (simp add: mA_def mAu_def)
  have term_val: "spmf (map_spmf fn (cond_spmf p A)) u * spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w
      = (if u = fn w \<and> w \<in> A then spmf p w / mA else 0)" for u
  proof (cases "u = fn w \<and> w \<in> A \<and> 0 < spmf p w")
    case True
    have sub_w: "{w} \<subseteq> A \<inter> {w'. fn w' = u}" using True by auto
    have "spmf p w \<le> mAu u"
      unfolding spmf_conv_measure_spmf mAu_def
      by (rule measure_spmf.finite_measure_mono[OF sub_w]) simp
    then have u_pos: "0 < mAu u" using True by linarith
    have c_eq: "spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w = spmf p w / mAu u"
      using True by (simp add: mAu_def)
    show ?thesis
      unfolding marg[of u] c_eq using True u_pos by simp
  next
    case False
    then show ?thesis
    proof (cases "spmf p w = 0")
      case True
      then show ?thesis by simp
    next
      case sp_nz: False
      with pmf_nonneg[of p "Some w"] have "0 < spmf p w" by linarith
      with False have "\<not> (u = fn w \<and> w \<in> A)" by blast
      then show ?thesis by auto
    qed
  qed
  let ?q = "map_spmf fn (cond_spmf p A)"
  let ?c = "spmf (cond_spmf p A) w"
  have ind_eq: "ennreal (spmf ?q u) * ennreal (spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w)
      = ennreal ?c * indicator {fn w} u" for u
  proof (cases "u = fn w")
    case True
    have prod_eq: "spmf ?q u * spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w = ?c"
      using term_val[of u] True by (simp add: mA_def)
    have "ennreal (spmf ?q u) * ennreal (spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w)
        = ennreal (spmf ?q u * spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w)"
      by (rule ennreal_mult'[OF pmf_nonneg[of ?q "Some u"], symmetric])
    then show ?thesis using True prod_eq by (simp add: indicator_def)
  next
    case False
    have prod_eq: "spmf ?q u * spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w = 0"
      using term_val[of u] False by simp
    have "ennreal (spmf ?q u) * ennreal (spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w)
        = ennreal (spmf ?q u * spmf (cond_spmf p (A \<inter> {w'. fn w' = u})) w)"
      by (rule ennreal_mult'[OF pmf_nonneg[of ?q "Some u"], symmetric])
    then show ?thesis using False prod_eq by (simp add: indicator_def)
  qed
  have "ennreal (spmf (?q \<bind> (\<lambda>u. cond_spmf p (A \<inter> {w'. fn w' = u}))) w)
      = (\<integral>\<^sup>+ u. ennreal ?c * indicator {fn w} u \<partial>count_space UNIV)"
    by (simp del: spmf_cond_spmf add: ennreal_spmf_bind nn_integral_measure_spmf ind_eq)
  also have "\<dots> = ennreal ?c" by (simp del: spmf_cond_spmf)
  finally show "spmf (cond_spmf p A) w = spmf (?q \<bind> (\<lambda>u. cond_spmf p (A \<inter> {w'. fn w' = u}))) w"
    using pmf_nonneg[of "cond_spmf p A" "Some w"]
          pmf_nonneg[of "?q \<bind> (\<lambda>u. cond_spmf p (A \<inter> {w'. fn w' = u}))" "Some w"]
    by (simp add: ennreal_inj)
qed

text \<open>
  Real vs. simulated adaptive dealer corruption games (\<open>Lemma X\<close>):
  - \<open>real_dealer_game m r \<Phi> \<A>\<close>: \<open>m\<close> honest qualified dealers draw \<open>\<phi> \<leftarrow> iid m \<Phi>\<close> with NO erasure;
    \<open>\<A>\<close> receives \<open>S = sum_list \<phi>\<close> and adaptively corrupts up to \<open>m - r\<close> distinct dealers \<open>j < m\<close>,
    receiving \<open>Some (\<phi> ! j)\<close> (and \<open>None\<close> on out-of-range, duplicate, or over-budget queries).
  - \<open>sim_dealer_game m r \<Phi> \<A>\<close>: the simulator draws \<open>v \<leftarrow> iid (m - r) \<Phi>\<close> and receives ONLY the
    aggregate sum \<open>U \<leftarrow> map_spmf sum_list (iid r \<Phi>)\<close> of \<open>r \<ge> 1\<close> uncorrupted challenge dealers;
    it passes \<open>S = sum_list v + U\<close> to \<open>\<A>\<close> and answers the \<open>k\<close>-th valid adaptive dealer corruption
    (whichever index \<open>j\<close> was chosen!) with \<open>Some (v ! k)\<close>.
\<close>

definition real_dealer_oracle :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> ('a option \<times> nat list) spmf" where
  "real_dealer_oracle m r \<phi> js j = return_spmf
     (if j < m \<and> j \<notin> set js \<and> Suc (length js) \<le> m - r
      then (Some (\<phi> ! j), js @ [j])
      else (None, js))"

definition sim_dealer_oracle :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> ('a option \<times> nat list) spmf" where
  "sim_dealer_oracle m r v js j = return_spmf
     (if j < m \<and> j \<notin> set js \<and> Suc (length js) \<le> m - r
      then (Some (v ! length js), js @ [j])
      else (None, js))"

definition real_dealer_game :: "nat \<Rightarrow> nat \<Rightarrow> 'a::ab_group_add spmf \<Rightarrow> ('a \<Rightarrow> ('out, nat, 'a option) gpv) \<Rightarrow> 'out spmf" where
  "real_dealer_game m r \<Phi> \<A> = do {
     \<phi> \<leftarrow> iid m \<Phi>;
     (out, _) \<leftarrow> exec_gpv (real_dealer_oracle m r \<phi>) (\<A> (sum_list \<phi>)) [];
     return_spmf out
   }"

definition sim_dealer_game :: "nat \<Rightarrow> nat \<Rightarrow> 'a::ab_group_add spmf \<Rightarrow> ('a \<Rightarrow> ('out, nat, 'a option) gpv) \<Rightarrow> 'out spmf" where
  "sim_dealer_game m r \<Phi> \<A> = do {
     v \<leftarrow> iid (m - r) \<Phi>;
     U \<leftarrow> map_spmf sum_list (iid r \<Phi>);
     (out, _) \<leftarrow> exec_gpv (sim_dealer_oracle m r v) (\<A> (sum_list v + U)) [];
     return_spmf out
   }"

definition exch_event :: "nat \<Rightarrow> 'a::ab_group_add \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list set" where
  "exch_event m S js vs = {w. length w = m \<and> sum_list w = S \<and> map ((!) w) js = vs}"

definition exch_next :: "nat \<Rightarrow> 'a::ab_group_add spmf \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a spmf" where
  "exch_next m \<Phi> S vs =
     map_spmf (\<lambda>w. w ! length vs) (cond_spmf (iid m \<Phi>) (exch_event m S [0 ..< length vs] vs))"

definition exch_lazy_oracle :: "nat \<Rightarrow> nat \<Rightarrow> 'a::ab_group_add spmf \<Rightarrow> 'a
    \<Rightarrow> (nat list \<times> 'a list) \<Rightarrow> nat \<Rightarrow> ('a option \<times> (nat list \<times> 'a list)) spmf" where
  "exch_lazy_oracle m r \<Phi> S st j =
     (let (js, vs) = st in
      if j < m \<and> j \<notin> set js \<and> Suc (length js) \<le> m - r
      then map_spmf (\<lambda>u. (Some u, (js @ [j], vs @ [u]))) (exch_next m \<Phi> S vs)
      else return_spmf (None, st))"

lemma exch_event_measure_eq:
  fixes \<Phi> :: "'a::ab_group_add spmf"
  assumes js: "distinct js" "set js \<subseteq> {..<m}"
  shows "measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)
       = measure (measure_spmf (iid m \<Phi>)) (exch_event m S [0 ..< length js] vs)"
proof -
  have eq1: "exch_event m S idx vs \<inter> set_spmf (iid m \<Phi>)
      = ((\<lambda>w. (sum_list w, map ((!) w) idx)) -` {(S, vs)}) \<inter> set_spmf (iid m \<Phi>)" for idx
    by (auto simp add: exch_event_def set_iid_length)
  have m1: "measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)
      = spmf (map_spmf (\<lambda>w. (sum_list w, map ((!) w) js)) (iid m \<Phi>)) (S, vs)"
    unfolding spmf_map by (rule measure_spmf_on_support[OF eq1])
  have take_eq: "map ((!) w) [0 ..< length js] = take (length js) w"
    if "w \<in> set_spmf (iid m \<Phi>)" for w :: "'a list"
  proof -
    have lw: "length w = m" using set_iid_length[OF that] .
    have km: "length js \<le> m"
      using distinct_card[OF js(1)] card_mono[OF _ js(2)] by simp
    show ?thesis using lw km by (intro nth_equalityI) simp_all
  qed
  have m2: "measure (measure_spmf (iid m \<Phi>)) (exch_event m S [0 ..< length js] vs)
      = spmf (map_spmf (\<lambda>w. (sum_list w, take (length js) w)) (iid m \<Phi>)) (S, vs)"
  proof -
    have "measure (measure_spmf (iid m \<Phi>)) (exch_event m S [0 ..< length js] vs)
        = spmf (map_spmf (\<lambda>w. (sum_list w, map ((!) w) [0 ..< length js])) (iid m \<Phi>)) (S, vs)"
      unfolding spmf_map by (rule measure_spmf_on_support[OF eq1])
    also have "map_spmf (\<lambda>w. (sum_list w, map ((!) w) [0 ..< length js])) (iid m \<Phi>)
        = map_spmf (\<lambda>w. (sum_list w, take (length js) w)) (iid m \<Phi>)"
      by (intro map_spmf_cong refl) (simp add: take_eq)
    finally show ?thesis .
  qed
  show ?thesis unfolding m1 m2 exchangeable_sum_and_subset[OF js] ..
qed

lemma exch_marginal_eq:
  fixes \<Phi> :: "'a::ab_group_add spmf"
  assumes js: "distinct js" "set js \<subseteq> {..<m}" "length js = length vs"
    and j: "j < m" "j \<notin> set js"
    and pos: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"
  shows "map_spmf (\<lambda>w. w ! j) (cond_spmf (iid m \<Phi>) (exch_event m S js vs)) = exch_next m \<Phi> S vs"
proof (rule spmf_eqI)
  fix u :: 'a
  let ?P = "iid m \<Phi>"
  let ?k = "length vs"
  have js': "distinct (js @ [j])" "set (js @ [j]) \<subseteq> {..<m}"
    using js(1,2) j by auto
  have pos0: "0 < measure (measure_spmf ?P) (exch_event m S [0 ..< ?k] vs)"
    using pos exch_event_measure_eq[OF js(1,2), of \<Phi> S vs] js(3) by simp
  have int_l: "exch_event m S js vs \<inter> {w. w ! j = u} = exch_event m S (js @ [j]) (vs @ [u])"
    using js(3) by (auto simp add: exch_event_def)
  have int_r: "exch_event m S [0 ..< ?k] vs \<inter> {w. w ! ?k = u} = exch_event m S [0 ..< Suc ?k] (vs @ [u])"
    by (auto simp add: exch_event_def)
  have calc_marg: "spmf (map_spmf (\<lambda>w. w ! idx) (cond_spmf ?P A)) u
      = measure (measure_spmf ?P) (A \<inter> {w. w ! idx = u}) / measure (measure_spmf ?P) A"
    if "0 < measure (measure_spmf ?P) A" for idx A
    by (rule spmf_map_cond_spmf[OF that])
  show "spmf (map_spmf (\<lambda>w. w ! j) (cond_spmf ?P (exch_event m S js vs))) u
      = spmf (exch_next m \<Phi> S vs) u"
    unfolding exch_next_def calc_marg[OF pos, of j] calc_marg[OF pos0, of ?k] int_l int_r
    using exch_event_measure_eq[OF js(1,2), of \<Phi> S vs]
          exch_event_measure_eq[OF js', of \<Phi> S "vs @ [u]"] js(3)
    by simp
qed

definition exch_good_real :: "nat \<Rightarrow> nat \<Rightarrow> 'a::ab_group_add spmf \<Rightarrow> 'a \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "exch_good_real m r \<Phi> S js vs \<longleftrightarrow>
     distinct js \<and> set js \<subseteq> {..<m} \<and> length js = length vs \<and> length js \<le> m - r
     \<and> 0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"

lemma exch_good_real_step:
  fixes \<Phi> :: "'a::ab_group_add spmf"
  assumes gd: "exch_good_real m r \<Phi> S js vs"
    and step: "(ans, (js', vs')) \<in> set_spmf (exch_lazy_oracle m r \<Phi> S (js, vs) j)"
  shows "exch_good_real m r \<Phi> S js' vs'"
proof (cases "j < m \<and> j \<notin> set js \<and> Suc (length js) \<le> m - r")
  case False
  with step have "js' = js" "vs' = vs" by (auto simp add: exch_lazy_oracle_def)
  then show ?thesis using gd by simp
next
  case ok: True
  from step ok obtain u where u_in: "u \<in> set_spmf (exch_next m \<Phi> S vs)"
    and js': "js' = js @ [j]" and vs': "vs' = vs @ [u]"
    by (auto simp add: exch_lazy_oracle_def)
  have dj: "distinct js" and sj: "set js \<subseteq> {..<m}" and l_eq: "length js = length vs"
    and pos: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"
    using gd by (auto simp add: exch_good_real_def)
  have u_in_real: "u \<in> set_spmf (map_spmf (\<lambda>w. w ! j) (cond_spmf (iid m \<Phi>) (exch_event m S js vs)))"
    using u_in exch_marginal_eq[OF dj sj l_eq _ _ pos, of j] ok by simp
  then obtain w where w_in: "w \<in> set_spmf (cond_spmf (iid m \<Phi>) (exch_event m S js vs))"
    and wj: "w ! j = u" by auto
  have "w \<in> set_spmf (iid m \<Phi>)" "w \<in> exch_event m S js vs"
    using w_in pos by (auto simp add: set_cond_spmf)
  then have "w \<in> set_spmf (iid m \<Phi>) \<inter> exch_event m S (js @ [j]) (vs @ [u])"
    using wj l_eq by (auto simp add: exch_event_def)
  then have "measure (measure_spmf (iid m \<Phi>)) (exch_event m S (js @ [j]) (vs @ [u])) \<noteq> 0"
    by (auto simp add: measure_spmf_zero_iff)
  then have "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S (js @ [j]) (vs @ [u]))"
    by (simp add: less_le)
  then show ?thesis
    using dj sj l_eq ok unfolding js' vs' exch_good_real_def by auto
qed

lemma lossless_cond_pos:
  assumes "0 < measure (measure_spmf p) A"
  shows "lossless_spmf (cond_spmf p A)"
proof -
  have "measure (measure_spmf p) A \<noteq> 0" using assms by simp
  then obtain x where "x \<in> set_spmf p" "x \<in> A" by (auto simp add: measure_spmf_zero_iff)
  then have ne: "set_spmf p \<inter> A \<noteq> {}" and ne_pmf: "set_pmf p \<inter> Some ` A \<noteq> {}"
    by (auto simp add: in_set_spmf)
  have "None \<notin> set_pmf (cond_pmf p (Some ` A))"
    using ne_pmf by (simp add: set_cond_pmf)
  moreover have "cond_spmf p A = cond_pmf p (Some ` A)"
    using ne by (simp add: cond_spmf_def)
  ultimately show ?thesis by (simp add: lossless_iff_set_pmf_None)
qed

lemma real_matches_exch_lazy:
  fixes \<Phi> :: "'a::ab_group_add spmf"
    and G :: "('out, nat, 'a option) gpv"
  assumes gd0: "exch_good_real m r \<Phi> S js0 vs0"
  shows "cond_spmf (iid m \<Phi>) (exch_event m S js0 vs0) \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) G js0))
       = map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) G (js0, vs0))"
proof -
  let ?C = "\<lambda>js vs. cond_spmf (iid m \<Phi>) (exch_event m S js vs)"
  have one_step: "?C js vs \<bind> (\<lambda>\<phi>. real_dealer_oracle m r \<phi> js j \<bind> k \<phi>)
      = exch_lazy_oracle m r \<Phi> S (js, vs) j \<bind> (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. k \<phi> (a, js')))"
    if gd: "exch_good_real m r \<Phi> S js vs" for js vs j and k :: "'a list \<Rightarrow> 'a option \<times> nat list \<Rightarrow> 'z spmf"
  proof (cases "j < m \<and> j \<notin> set js \<and> Suc (length js) \<le> m - r")
    case False
    then show ?thesis
      by (auto simp add: real_dealer_oracle_def exch_lazy_oracle_def intro!: bind_spmf_cong)
  next
    case ok: True
    have dj: "distinct js" and sj: "set js \<subseteq> {..<m}" and l_eq: "length js = length vs"
      and pos: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"
      using gd by (auto simp add: exch_good_real_def)
    have dis: "?C js vs = exch_next m \<Phi> S vs \<bind> (\<lambda>u. ?C (js @ [j]) (vs @ [u]))"
    proof -
      have int_eq: "exch_event m S js vs \<inter> {w. w ! j = u} = exch_event m S (js @ [j]) (vs @ [u])" for u
        using l_eq by (auto simp add: exch_event_def)
      show ?thesis
        using cond_spmf_disintegrate[OF pos, of "\<lambda>w. w ! j"]
              exch_marginal_eq[OF dj sj l_eq _ _ pos, of j] ok int_eq
        by simp
    qed
    have in_sup: "\<phi> ! j = u" if "\<phi> \<in> set_spmf (?C (js @ [j]) (vs @ [u]))" for u \<phi>
    proof -
      have "\<phi> \<in> exch_event m S (js @ [j]) (vs @ [u])"
        using that by simp
      then show ?thesis using l_eq by (auto simp add: exch_event_def)
    qed
    show ?thesis
      using ok
      apply (simp add: real_dealer_oracle_def exch_lazy_oracle_def map_spmf_conv_bind_spmf bind_spmf_assoc)
      apply (subst dis)
      apply (simp add: bind_spmf_assoc)
      apply (intro bind_spmf_cong refl)
      using in_sup apply (simp del: set_cond_spmf)
      done
  qed

  have round_eq: "?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
          (\<lambda>out c. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). fn \<phi> (c x) y))))
      = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
          (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn \<phi> (c a) js'))))"
    if gd: "exch_good_real m r \<Phi> S js vs" for G' :: "('out, nat, 'a option) gpv" and js vs fn
  proof -
    have pos: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"
      using gd by (simp add: exch_good_real_def)
    have ll: "lossless_spmf (?C js vs)" by (rule lossless_cond_pos[OF pos])
    have "?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
            (\<lambda>out c. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). fn \<phi> (c x) y))))
        = the_gpv G' \<bind> (\<lambda>gn. ?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
            (\<lambda>out c. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). fn \<phi> (c x) y)) gn)))"
      by (simp add: map_bind_spmf o_def bind_commute_spmf[of "?C js vs"])
    also have "\<dots> = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn \<phi> (c a) js'))))"
    proof (intro bind_spmf_cong refl)
      fix gn
      show "?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
              (\<lambda>out c. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). fn \<phi> (c x) y)) gn))
          = case_generat (\<lambda>x. return_spmf x)
              (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn \<phi> (c a) js')))) gn"
      proof (cases gn)
        case (Pure x)
        then show ?thesis using ll by (simp add: bind_spmf_const lossless_weight_spmfD)
      next
        case (IO out c)
        have "?C js vs \<bind> (\<lambda>\<phi>. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). map_spmf fst (fn \<phi> (c x) y)))
            = exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn \<phi> (c a) js')))"
          using one_step[OF gd, of out "\<lambda>\<phi> (x, y). map_spmf fst (fn \<phi> (c x) y)"] by (simp add: split_def)
        then show ?thesis using IO by (simp add: map_bind_spmf o_def split_def)
      qed
    qed
    finally show ?thesis .
  qed

  have unfold_lz: "map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) G' (js, vs))
      = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
          (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs'))))"
    for G' :: "('out, nat, 'a option) gpv" and js vs
    by (subst exec_gpv.simps)
       (auto simp add: map_bind_spmf o_def split_def intro!: bind_spmf_cong split: generat.split)

  define Comb where "Comb = (\<lambda>(\<phi> :: 'a list, js) q. map_spmf (\<lambda>(a, js'). (a, (\<phi>, js'))) (real_dealer_oracle m r \<phi> js q))"
  have comb_eq: "map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) G' js)
      = map_spmf fst (exec_gpv Comb G' (\<phi>, js))" for \<phi> G' js
  proof -
    define Xc where "Xc (js1 :: nat list) s2 \<longleftrightarrow> js1 = snd s2 \<and> fst s2 = \<phi>" for js1 s2
    have b: "rel_spmf (\<lambda>(x, js1) (y, s2). x = y \<and> Xc js1 s2)
        (exec_gpv (real_dealer_oracle m r \<phi>) G' js) (exec_gpv Comb G' (\<phi>, js))"
      by (rule exec_gpv_oracle_bisim'[where X=Xc])
         (auto simp add: Xc_def Comb_def real_dealer_oracle_def spmf_rel_map split_def intro!: rel_spmf_reflI)
    have "rel_spmf (=) (map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) G' js))
        (map_spmf fst (exec_gpv Comb G' (\<phi>, js)))"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF b]) auto
    then show ?thesis by (simp add: spmf_rel_eq)
  qed

  define Ez where "Ez = (exec_gpv (exch_lazy_oracle m r \<Phi> S) :: ('out, nat, 'a option) gpv \<Rightarrow> _)"
  have le1: "exch_good_real m r \<Phi> S js vs \<longrightarrow> ord_spmf (=)
      (?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb G' (\<phi>, js))))
      (map_spmf fst (Ez G' (js, vs)))"
    for G' :: "('out, nat, 'a option) gpv" and js vs
  proof (induction arbitrary: G' js vs rule: exec_gpv_fixp_induct)
    case adm show ?case by simp
  next
    case bottom show ?case by simp
  next
    case (step fn)
    show ?case
    proof
      assume gd: "exch_good_real m r \<Phi> S js vs"
      have lhs_conv: "?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
            (\<lambda>out c. Comb (\<phi>, js) out \<bind> (\<lambda>(x, y). fn (c x) y))))
          = ?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
            (\<lambda>out c. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). fn (c x) (\<phi>, y)))))"
        by (auto simp add: Comb_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def
            intro!: bind_spmf_cong split: generat.split)
      show "ord_spmf (=) (?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
             (\<lambda>out c. Comb (\<phi>, js) out \<bind> (\<lambda>(x, y). fn (c x) y)))))
           (map_spmf fst (Ez G' (js, vs)))"
        unfolding lhs_conv round_eq[OF gd, of G' "\<lambda>\<phi> H y. fn H (\<phi>, y)"] Ez_def unfold_lz[of G' js vs]
      proof (rule ord_spmf_bind_reflI)
        fix gn
        show "ord_spmf (=)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn (c a) (\<phi>, js'))))) gn)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs')))) gn)"
        proof (cases gn)
          case (Pure x) then show ?thesis by simp
        next
          case (IO out c)
          have "ord_spmf (=) (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn (c a) (\<phi>, js')))))
              (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs'))))"
          proof (rule ord_spmf_bind_reflI, clarify)
            fix a js' vs' assume "(a, (js', vs')) \<in> set_spmf (exch_lazy_oracle m r \<Phi> S (js, vs) out)"
            then have "exch_good_real m r \<Phi> S js' vs'" by (rule exch_good_real_step[OF gd])
            then show "ord_spmf (=) (?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (fn (c a) (\<phi>, js'))))
                (map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs')))"
              using step.IH by (simp add: Ez_def)
          qed
          then show ?thesis using IO by simp
        qed
      qed
    qed
  qed

  define Ec where "Ec = (exec_gpv Comb :: ('out, nat, 'a option) gpv \<Rightarrow> _)"
  have le2: "exch_good_real m r \<Phi> S js vs \<longrightarrow> ord_spmf (=)
      (map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) G' (js, vs)))
      (?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (Ec G' (\<phi>, js))))"
    for G' :: "('out, nat, 'a option) gpv" and js vs
  proof (induction arbitrary: G' js vs rule: exec_gpv_fixp_induct)
    case adm show ?case by simp
  next
    case bottom show ?case by simp
  next
    case (step fn)
    show ?case
    proof
      assume gd: "exch_good_real m r \<Phi> S js vs"
      have lhs_u: "map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (js, vs)))
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(x, y). fn (c x) y)))
          = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). map_spmf fst (fn (c a) (js', vs'))))"
        by (auto simp add: map_bind_spmf o_def split_def intro!: bind_spmf_cong split: generat.split)
      have rhs_u: "?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb G' (\<phi>, js)))
          = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb (c a) (\<phi>, js')))))"
      proof -
        have "?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb G' (\<phi>, js)))
            = ?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (\<phi>, js)))
              (\<lambda>out c. real_dealer_oracle m r \<phi> js out \<bind> (\<lambda>(x, y). exec_gpv Comb (c x) (\<phi>, y)))))"
          by (subst exec_gpv.simps)
             (auto simp add: Comb_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def
              intro!: bind_spmf_cong split: generat.split)
        then show ?thesis unfolding round_eq[OF gd, of G' "\<lambda>\<phi> H y. exec_gpv Comb H (\<phi>, y)"] .
      qed
      show "ord_spmf (=) (map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (js, vs)))
             (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(x, y). fn (c x) y))))
           (?C js vs \<bind> (\<lambda>\<phi>. map_spmf fst (Ec G' (\<phi>, js))))"
        unfolding lhs_u Ec_def rhs_u
      proof (rule ord_spmf_bind_reflI)
        fix gn
        show "ord_spmf (=)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (fn (c a) (js', vs')))) gn)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb (c a) (\<phi>, js'))))) gn)"
        proof (cases gn)
          case (Pure x) then show ?thesis by simp
        next
          case (IO out c)
          have "ord_spmf (=) (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (fn (c a) (js', vs'))))
              (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb (c a) (\<phi>, js')))))"
          proof (rule ord_spmf_bind_reflI, clarify)
            fix a js' vs' assume "(a, (js', vs')) \<in> set_spmf (exch_lazy_oracle m r \<Phi> S (js, vs) out)"
            then have "exch_good_real m r \<Phi> S js' vs'" by (rule exch_good_real_step[OF gd])
            then show "ord_spmf (=) (map_spmf fst (fn (c a) (js', vs')))
                (?C js' vs' \<bind> (\<lambda>\<phi>. map_spmf fst (exec_gpv Comb (c a) (\<phi>, js'))))"
              using step.IH by (simp add: Ec_def)
          qed
          then show ?thesis using IO by simp
        qed
      qed
    qed
  qed

  show ?thesis
    using le1[of js0 vs0 G] le2[of js0 vs0 G] gd0
    by (simp add: Ez_def Ec_def comb_eq spmf.leq_antisym)
qed

lemma sim_matches_exch_lazy:
  fixes \<Phi> :: "'a::ab_group_add spmf"
    and G :: "('out, nat, 'a option) gpv"
  assumes rm: "r \<le> m" and gd0: "exch_good_real m r \<Phi> S js0 vs0"
  shows "cond_spmf (iid m \<Phi>) (exch_event m S [0 ..< length vs0] vs0) \<bind> (\<lambda>w. map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) G js0))
       = map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) G (js0, vs0))"
proof -
  let ?C0 = "\<lambda>vs. cond_spmf (iid m \<Phi>) (exch_event m S [0 ..< length vs] vs)"
  have one_step: "?C0 vs \<bind> (\<lambda>w. sim_dealer_oracle m r (take (m - r) w) js j \<bind> k w)
      = exch_lazy_oracle m r \<Phi> S (js, vs) j \<bind> (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. k w (a, js')))"
    if gd: "exch_good_real m r \<Phi> S js vs" for js vs j and k :: "'a list \<Rightarrow> 'a option \<times> nat list \<Rightarrow> 'z spmf"
  proof (cases "j < m \<and> j \<notin> set js \<and> Suc (length js) \<le> m - r")
    case False
    then show ?thesis
      by (auto simp add: sim_dealer_oracle_def exch_lazy_oracle_def intro!: bind_spmf_cong)
  next
    case ok: True
    have dj: "distinct js" and sj: "set js \<subseteq> {..<m}" and l_eq: "length js = length vs"
      and pos_js: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"
      using gd by (auto simp add: exch_good_real_def)
    have pos0: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S [0 ..< length vs] vs)"
      using pos_js exch_event_measure_eq[OF dj sj, of \<Phi> S vs] l_eq by simp
    have dis: "?C0 vs = exch_next m \<Phi> S vs \<bind> (\<lambda>u. ?C0 (vs @ [u]))"
    proof -
      have int_eq: "exch_event m S [0 ..< length vs] vs \<inter> {w. w ! length vs = u}
          = exch_event m S [0 ..< length (vs @ [u])] (vs @ [u])" for u
        by (auto simp add: exch_event_def)
      show ?thesis
        using cond_spmf_disintegrate[OF pos0, of "\<lambda>w. w ! length vs"] int_eq
        by (simp add: exch_next_def)
    qed
    have in_sup: "take (m - r) w ! length js = u"
      if "w \<in> set_spmf (?C0 (vs @ [u]))" for u w
    proof -
      have "w \<in> exch_event m S [0 ..< Suc (length vs)] (vs @ [u])"
        using that by simp
      then have "w ! length vs = u" by (auto simp add: exch_event_def)
      moreover have "length js < m - r" using ok by linarith
      ultimately show ?thesis using l_eq by simp
    qed
    show ?thesis
      using ok
      apply (simp add: sim_dealer_oracle_def exch_lazy_oracle_def map_spmf_conv_bind_spmf bind_spmf_assoc)
      apply (subst dis)
      apply (simp add: bind_spmf_assoc)
      apply (intro bind_spmf_cong refl)
      using in_sup apply (simp del: set_cond_spmf)
      done
  qed

  have round_eq: "?C0 vs \<bind> (\<lambda>w. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (w, js)))
          (\<lambda>out c. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). fn w (c x) y))))
      = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
          (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn w (c a) js'))))"
    if gd: "exch_good_real m r \<Phi> S js vs" for G' :: "('out, nat, 'a option) gpv" and js vs fn
  proof -
    have dj: "distinct js" and sj: "set js \<subseteq> {..<m}" and l_eq: "length js = length vs"
      and pos_js: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S js vs)"
      using gd by (auto simp add: exch_good_real_def)
    have pos0: "0 < measure (measure_spmf (iid m \<Phi>)) (exch_event m S [0 ..< length vs] vs)"
      using pos_js exch_event_measure_eq[OF dj sj, of \<Phi> S vs] l_eq by simp
    have ll: "lossless_spmf (?C0 vs)" by (rule lossless_cond_pos[OF pos0])
    have "?C0 vs \<bind> (\<lambda>w. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (w, js)))
            (\<lambda>out c. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). fn w (c x) y))))
        = the_gpv G' \<bind> (\<lambda>gn. ?C0 vs \<bind> (\<lambda>w. map_spmf fst (case_generat (\<lambda>x. return_spmf (x, (w, js)))
            (\<lambda>out c. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). fn w (c x) y)) gn)))"
      by (simp add: map_bind_spmf o_def bind_commute_spmf[of "?C0 vs"])
    also have "\<dots> = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn w (c a) js'))))"
    proof (intro bind_spmf_cong refl)
      fix gn
      show "?C0 vs \<bind> (\<lambda>w. map_spmf fst (case_generat (\<lambda>x. return_spmf (x, (w, js)))
              (\<lambda>out c. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). fn w (c x) y)) gn))
          = case_generat (\<lambda>x. return_spmf x)
              (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn w (c a) js')))) gn"
      proof (cases gn)
        case (Pure x)
        then show ?thesis using ll by (simp add: bind_spmf_const lossless_weight_spmfD)
      next
        case (IO out c)
        have "?C0 vs \<bind> (\<lambda>w. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). map_spmf fst (fn w (c x) y)))
            = exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn w (c a) js')))"
          using one_step[OF gd, of out "\<lambda>w (x, y). map_spmf fst (fn w (c x) y)"] by (simp add: split_def)
        then show ?thesis using IO by (simp add: map_bind_spmf o_def split_def)
      qed
    qed
    finally show ?thesis .
  qed

  have unfold_lz: "map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) G' (js, vs))
      = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
          (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs'))))"
    for G' :: "('out, nat, 'a option) gpv" and js vs
    by (subst exec_gpv.simps)
       (auto simp add: map_bind_spmf o_def split_def intro!: bind_spmf_cong split: generat.split)

  define CombS where "CombS = (\<lambda>(w :: 'a list, js) q. map_spmf (\<lambda>(a, js'). (a, (w, js'))) (sim_dealer_oracle m r (take (m - r) w) js q))"
  have comb_eq: "map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) G' js)
      = map_spmf fst (exec_gpv CombS G' (w, js))" for w G' js
  proof -
    define Xc where "Xc (js1 :: nat list) s2 \<longleftrightarrow> js1 = snd s2 \<and> fst s2 = w" for js1 s2
    have b: "rel_spmf (\<lambda>(x, js1) (y, s2). x = y \<and> Xc js1 s2)
        (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) G' js) (exec_gpv CombS G' (w, js))"
      by (rule exec_gpv_oracle_bisim'[where X=Xc])
         (auto simp add: Xc_def CombS_def sim_dealer_oracle_def spmf_rel_map split_def intro!: rel_spmf_reflI)
    have "rel_spmf (=) (map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) G' js))
        (map_spmf fst (exec_gpv CombS G' (w, js)))"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF b]) auto
    then show ?thesis by (simp add: spmf_rel_eq)
  qed

  define Ez where "Ez = (exec_gpv (exch_lazy_oracle m r \<Phi> S) :: ('out, nat, 'a option) gpv \<Rightarrow> _)"
  have le1: "exch_good_real m r \<Phi> S js vs \<longrightarrow> ord_spmf (=)
      (?C0 vs \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS G' (w, js))))
      (map_spmf fst (Ez G' (js, vs)))"
    for G' :: "('out, nat, 'a option) gpv" and js vs
  proof (induction arbitrary: G' js vs rule: exec_gpv_fixp_induct)
    case adm show ?case by simp
  next
    case bottom show ?case by simp
  next
    case (step fn)
    show ?case
    proof
      assume gd: "exch_good_real m r \<Phi> S js vs"
      have lhs_conv: "?C0 vs \<bind> (\<lambda>w. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (w, js)))
            (\<lambda>out c. CombS (w, js) out \<bind> (\<lambda>(x, y). fn (c x) y))))
          = ?C0 vs \<bind> (\<lambda>w. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (w, js)))
            (\<lambda>out c. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). fn (c x) (w, y)))))"
        by (auto simp add: CombS_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def
            intro!: bind_spmf_cong split: generat.split)
      show "ord_spmf (=) (?C0 vs \<bind> (\<lambda>w. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (w, js)))
             (\<lambda>out c. CombS (w, js) out \<bind> (\<lambda>(x, y). fn (c x) y)))))
           (map_spmf fst (Ez G' (js, vs)))"
        unfolding lhs_conv round_eq[OF gd, of G' "\<lambda>w H y. fn H (w, y)"] Ez_def unfold_lz[of G' js vs]
      proof (rule ord_spmf_bind_reflI)
        fix gn
        show "ord_spmf (=)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn (c a) (w, js'))))) gn)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs')))) gn)"
        proof (cases gn)
          case (Pure x) then show ?thesis by simp
        next
          case (IO out c)
          have "ord_spmf (=) (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn (c a) (w, js')))))
              (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs'))))"
          proof (rule ord_spmf_bind_reflI, clarify)
            fix a js' vs' assume "(a, (js', vs')) \<in> set_spmf (exch_lazy_oracle m r \<Phi> S (js, vs) out)"
            then have "exch_good_real m r \<Phi> S js' vs'" by (rule exch_good_real_step[OF gd])
            then show "ord_spmf (=) (?C0 vs' \<bind> (\<lambda>w. map_spmf fst (fn (c a) (w, js'))))
                (map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (c a) (js', vs')))"
              using step.IH by (simp add: Ez_def)
          qed
          then show ?thesis using IO by simp
        qed
      qed
    qed
  qed

  define Ec where "Ec = (exec_gpv CombS :: ('out, nat, 'a option) gpv \<Rightarrow> _)"
  have le2: "exch_good_real m r \<Phi> S js vs \<longrightarrow> ord_spmf (=)
      (map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) G' (js, vs)))
      (?C0 vs \<bind> (\<lambda>w. map_spmf fst (Ec G' (w, js))))"
    for G' :: "('out, nat, 'a option) gpv" and js vs
  proof (induction arbitrary: G' js vs rule: exec_gpv_fixp_induct)
    case adm show ?case by simp
  next
    case bottom show ?case by simp
  next
    case (step fn)
    show ?case
    proof
      assume gd: "exch_good_real m r \<Phi> S js vs"
      have lhs_u: "map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (js, vs)))
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(x, y). fn (c x) y)))
          = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). map_spmf fst (fn (c a) (js', vs'))))"
        by (auto simp add: map_bind_spmf o_def split_def intro!: bind_spmf_cong split: generat.split)
      have rhs_u: "?C0 vs \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS G' (w, js)))
          = the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf x)
            (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS (c a) (w, js')))))"
      proof -
        have "?C0 vs \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS G' (w, js)))
            = ?C0 vs \<bind> (\<lambda>w. map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (w, js)))
              (\<lambda>out c. sim_dealer_oracle m r (take (m - r) w) js out \<bind> (\<lambda>(x, y). exec_gpv CombS (c x) (w, y)))))"
          by (subst exec_gpv.simps)
             (auto simp add: CombS_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def
              intro!: bind_spmf_cong split: generat.split)
        then show ?thesis unfolding round_eq[OF gd, of G' "\<lambda>w H y. exec_gpv CombS H (w, y)"] .
      qed
      show "ord_spmf (=) (map_spmf fst (the_gpv G' \<bind> case_generat (\<lambda>x. return_spmf (x, (js, vs)))
             (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind> (\<lambda>(x, y). fn (c x) y))))
           (?C0 vs \<bind> (\<lambda>w. map_spmf fst (Ec G' (w, js))))"
        unfolding lhs_u Ec_def rhs_u
      proof (rule ord_spmf_bind_reflI)
        fix gn
        show "ord_spmf (=)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (fn (c a) (js', vs')))) gn)
            (case_generat (\<lambda>x. return_spmf x) (\<lambda>out c. exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS (c a) (w, js'))))) gn)"
        proof (cases gn)
          case (Pure x) then show ?thesis by simp
        next
          case (IO out c)
          have "ord_spmf (=) (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). map_spmf fst (fn (c a) (js', vs'))))
              (exch_lazy_oracle m r \<Phi> S (js, vs) out \<bind>
               (\<lambda>(a, (js', vs')). ?C0 vs' \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS (c a) (w, js')))))"
          proof (rule ord_spmf_bind_reflI, clarify)
            fix a js' vs' assume "(a, (js', vs')) \<in> set_spmf (exch_lazy_oracle m r \<Phi> S (js, vs) out)"
            then have "exch_good_real m r \<Phi> S js' vs'" by (rule exch_good_real_step[OF gd])
            then show "ord_spmf (=) (map_spmf fst (fn (c a) (js', vs')))
                (?C0 vs' \<bind> (\<lambda>w. map_spmf fst (exec_gpv CombS (c a) (w, js'))))"
              using step.IH by (simp add: Ec_def)
          qed
          then show ?thesis using IO by simp
        qed
      qed
    qed
  qed

  show ?thesis
    using le1[of js0 vs0 G] le2[of js0 vs0 G] gd0
    by (simp add: Ez_def Ec_def comb_eq spmf.leq_antisym)
qed

lemma spmf_disintegrate_full:
  "p = map_spmf fn p \<bind> (\<lambda>y. cond_spmf p {w. fn w = y})"
proof (cases "0 < weight_spmf p")
  case False
  then have "weight_spmf p = 0" using weight_spmf_nonneg[of p] by linarith
  then have "p = return_pmf None" by (simp add: weight_spmf_eq_0)
  then show ?thesis by simp
next
  case True
  have rest_u: "p \<upharpoonleft> UNIV = p"
    by (rule spmf_eqI) (simp add: spmf_restrict_spmf)
  have eq_u: "cond_spmf p UNIV = scale_spmf (1 / weight_spmf p) p"
    using cond_spmf_conv_scale[of p UNIV] True by (simp add: weight_spmf_def rest_u)
  have sc_p: "scale_spmf (weight_spmf p) (cond_spmf p UNIV) = p"
  proof (rule spmf_eqI)
    fix x
    show "spmf (scale_spmf (weight_spmf p) (cond_spmf p UNIV)) x = spmf p x"
      unfolding eq_u spmf_scale_spmf'[OF weight_spmf_le_1[of p]]
      using True by (simp add: spmf_scale_spmf inverse_eq_divide)
  qed
  have dis: "cond_spmf p UNIV = map_spmf fn (cond_spmf p UNIV) \<bind> (\<lambda>y. cond_spmf p {w. fn w = y})"
    using cond_spmf_disintegrate[of p UNIV fn] True by (simp add: weight_spmf_def)
  have scale_bind: "scale_spmf r (q \<bind> g) = scale_spmf r q \<bind> g"
    if r0: "0 \<le> r" and r1: "r \<le> 1"
    for r :: real and q :: "'b spmf" and g :: "'b \<Rightarrow> 'a spmf"
  proof (rule spmf_eqI)
    fix z
    have "ennreal (spmf (scale_spmf r (q \<bind> g)) z)
        = ennreal r * (\<integral>\<^sup>+ y. ennreal (spmf (g y) z) \<partial>measure_spmf q)"
      using r0 r1 by (simp add: spmf_scale_spmf' ennreal_mult'[OF r0] ennreal_spmf_bind)
    also have "\<dots> = (\<integral>\<^sup>+ y. ennreal r * ennreal (spmf (g y) z) \<partial>measure_spmf q)"
      by (simp add: nn_integral_cmult)
    also have "\<dots> = (\<integral>\<^sup>+ y. ennreal (spmf (scale_spmf r (g y)) z) \<partial>measure_spmf q)"
      using r0 r1 by (simp add: spmf_scale_spmf' ennreal_mult'[OF r0])
    also have "\<dots> = ennreal (spmf (scale_spmf r q \<bind> g) z)"
      by (simp add: bind_scale_spmf[OF r1] ennreal_spmf_bind)
    finally show "spmf (scale_spmf r (q \<bind> g)) z = spmf (scale_spmf r q \<bind> g) z"
      using pmf_nonneg[of "scale_spmf r (q \<bind> g)" "Some z"]
            pmf_nonneg[of "scale_spmf r q \<bind> g" "Some z"]
      by (simp add: ennreal_inj)
  qed
  have "p = scale_spmf (weight_spmf p) (map_spmf fn (cond_spmf p UNIV) \<bind> (\<lambda>y. cond_spmf p {w. fn w = y}))"
    unfolding dis[symmetric] sc_p ..
  also have "\<dots> = scale_spmf (weight_spmf p) (map_spmf fn (cond_spmf p UNIV)) \<bind> (\<lambda>y. cond_spmf p {w. fn w = y})"
    by (rule scale_bind[OF weight_spmf_nonneg[of p] weight_spmf_le_1[of p]])
  also have "scale_spmf (weight_spmf p) (map_spmf fn (cond_spmf p UNIV)) = map_spmf fn p"
    unfolding map_scale_spmf[symmetric] sc_p ..
  finally show ?thesis .
qed

theorem lemma_x_signing_sim:
  fixes \<Phi> :: "'a::ab_group_add spmf"
  assumes r_pos: "1 \<le> r" and rm: "r \<le> m"
  shows "real_dealer_game m r \<Phi> \<A> = sim_dealer_game m r \<Phi> \<A>"
proof -
  let ?P = "iid m \<Phi>"
  have sim_as_w: "sim_dealer_game m r \<Phi> \<A> = do {
      w \<leftarrow> ?P;
      (out, _) \<leftarrow> exec_gpv (sim_dealer_oracle m r (take (m - r) w)) (\<A> (sum_list w)) [];
      return_spmf out
    }"
  proof -
    have mr: "(m - r) + r = m" using rm by simp
    have split_w: "iid m \<Phi> = map_spmf (\<lambda>(v, u). v @ u) (pair_spmf (iid (m - r) \<Phi>) (iid r \<Phi>))"
      using iid_append_spmf[of "m - r" \<Phi> r] mr by simp
    show ?thesis
      unfolding sim_dealer_game_def split_w
      by (auto simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc
          set_iid_length intro!: bind_spmf_cong)
  qed

  have ev_init: "cond_spmf ?P {w. sum_list w = S} = cond_spmf ?P (exch_event m S [] [])" for S
  proof -
    have "{w. sum_list w = S} \<inter> set_spmf ?P = exch_event m S [] [] \<inter> set_spmf ?P"
      by (auto simp add: exch_event_def set_iid_length)
    then have m_eq: "measure (measure_spmf ?P) {w. sum_list w = S}
        = measure (measure_spmf ?P) (exch_event m S [] [])"
      by (rule measure_spmf_on_support)
    show ?thesis
      by (rule spmf_eqI) (auto simp add: m_eq exch_event_def set_iid_length spmf_eq_0_set_spmf)
  qed

  have gd_of_S: "exch_good_real m r \<Phi> S [] []"
    if "S \<in> set_spmf (map_spmf sum_list ?P)" for S
  proof -
    from that obtain w where w_in: "w \<in> set_spmf ?P" and sw: "sum_list w = S" by auto
    then have "w \<in> set_spmf ?P \<inter> exch_event m S [] []"
      by (auto simp add: exch_event_def set_iid_length)
    then have "measure (measure_spmf ?P) (exch_event m S [] []) \<noteq> 0"
      by (auto simp add: measure_spmf_zero_iff)
    then have "0 < measure (measure_spmf ?P) (exch_event m S [] [])"
      by (simp add: less_le)
    then show ?thesis by (simp add: exch_good_real_def)
  qed

  have "real_dealer_game m r \<Phi> \<A>
      = map_spmf sum_list ?P \<bind> (\<lambda>S. cond_spmf ?P (exch_event m S [] []) \<bind> (\<lambda>\<phi>.
          map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) (\<A> S) [])))"
  proof -
    have "real_dealer_game m r \<Phi> \<A>
        = (map_spmf sum_list ?P \<bind> (\<lambda>S. cond_spmf ?P {w. sum_list w = S})) \<bind> (\<lambda>\<phi>.
            map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) (\<A> (sum_list \<phi>)) []))"
      unfolding spmf_disintegrate_full[of ?P sum_list, symmetric] real_dealer_game_def
      by (simp add: map_spmf_conv_bind_spmf split_def)
    also have "\<dots> = map_spmf sum_list ?P \<bind> (\<lambda>S. cond_spmf ?P (exch_event m S [] []) \<bind> (\<lambda>\<phi>.
            map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) (\<A> S) [])))"
    proof (simp add: bind_spmf_assoc ev_init, intro bind_spmf_cong refl)
      fix S \<phi> assume "\<phi> \<in> set_spmf (cond_spmf ?P (exch_event m S [] []))"
      then have "\<phi> \<in> exch_event m S [] []" by simp
      then have "sum_list \<phi> = S" by (simp add: exch_event_def)
      then show "map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) (\<A> (sum_list \<phi>)) [])
          = map_spmf fst (exec_gpv (real_dealer_oracle m r \<phi>) (\<A> S) [])" by simp
    qed
    finally show ?thesis .
  qed
  also have "\<dots> = map_spmf sum_list ?P \<bind> (\<lambda>S. map_spmf fst (exec_gpv (exch_lazy_oracle m r \<Phi> S) (\<A> S) ([], [])))"
    by (intro bind_spmf_cong refl) (simp add: real_matches_exch_lazy[OF gd_of_S])
  also have "\<dots> = map_spmf sum_list ?P \<bind> (\<lambda>S. cond_spmf ?P (exch_event m S [] []) \<bind> (\<lambda>w.
          map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) (\<A> S) [])))"
    by (intro bind_spmf_cong refl) (simp add: sim_matches_exch_lazy[OF rm gd_of_S, symmetric])
  also have "\<dots> = sim_dealer_game m r \<Phi> \<A>"
  proof -
    have "sim_dealer_game m r \<Phi> \<A>
        = (map_spmf sum_list ?P \<bind> (\<lambda>S. cond_spmf ?P {w. sum_list w = S})) \<bind> (\<lambda>w.
            map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) (\<A> (sum_list w)) []))"
      unfolding spmf_disintegrate_full[of ?P sum_list, symmetric] sim_as_w
      by (simp add: map_spmf_conv_bind_spmf split_def)
    also have "\<dots> = map_spmf sum_list ?P \<bind> (\<lambda>S. cond_spmf ?P (exch_event m S [] []) \<bind> (\<lambda>w.
            map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) (\<A> S) [])))"
    proof (simp add: bind_spmf_assoc ev_init, intro bind_spmf_cong refl)
      fix S w assume "w \<in> set_spmf (cond_spmf ?P (exch_event m S [] []))"
      then have "w \<in> exch_event m S [] []" by simp
      then have "sum_list w = S" by (simp add: exch_event_def)
      then show "map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) (\<A> (sum_list w)) [])
          = map_spmf fst (exec_gpv (sim_dealer_oracle m r (take (m - r) w)) (\<A> S) [])" by simp
    qed
    finally show ?thesis by (rule sym)
  qed
  finally show ?thesis .
qed

section \<open>4. Exact cyclotomic-trace spectral bound, durable-puncture accountability, and instances\<close>

subsection \<open>4a. Positivity of cyclotomic trace powers bounds worst-case root norm\<close>

theorem trace_pow_bounds_max_sq:
  fixes xs :: "real list" and B :: real and k :: nat
  assumes i_lt: "i < length xs"
    and nonneg: "\<forall>x \<in> set xs. 0 \<le> x"
    and trace_bound: "sum_list (map (\<lambda>x. x ^ k) xs) \<le> B ^ k"
    and B_nonneg: "0 \<le> B"
    and k_pos: "0 < k"
  shows "xs ! i \<le> B"
proof -
  have xi_in: "xs ! i \<in> set xs" using i_lt by simp
  then have xi_nn: "0 \<le> xs ! i" using nonneg by blast
  have "(xs ! i) ^ k \<le> (\<Sum>j < length xs. (xs ! j) ^ k)"
    using i_lt nonneg by (intro member_le_sum) auto
  also have "\<dots> = sum_list (map (\<lambda>x. x ^ k) xs)"
    by (simp add: sum_list_sum_nth atLeast0LessThan)
  also have "\<dots> \<le> B ^ k" using trace_bound .
  finally have le_pow: "(xs ! i) ^ k \<le> B ^ k" .
  have strict_pow: "B < x \<Longrightarrow> B ^ Suc m < x ^ Suc m" for x and m :: nat
  proof (induction m)
    case 0
    then show ?case by simp
  next
    case (Suc m)
    have ih: "B ^ Suc m < x ^ Suc m" using Suc.IH[OF Suc.prems] .
    have x_pos: "0 < x" using B_nonneg Suc.prems by linarith
    have xp_pos: "0 < x ^ Suc m" using x_pos by simp
    have "B * B ^ Suc m \<le> B * x ^ Suc m"
      using ih B_nonneg by (simp add: mult_left_mono)
    also have "\<dots> < x * x ^ Suc m"
      using Suc.prems xp_pos by (simp add: mult_strict_right_mono)
    finally show ?case by simp
  qed
  obtain k' where k_suc: "k = Suc k'" using k_pos by (cases k) auto
  show "xs ! i \<le> B"
  proof (rule ccontr)
    assume "\<not> xs ! i \<le> B"
    then have lt_b: "B < xs ! i" by linarith
    have "B ^ k < (xs ! i) ^ k" unfolding k_suc by (rule strict_pow[OF lt_b])
    with le_pow show False by linarith
  qed
qed

subsection \<open>4b. Setup-free durable-puncture quorum accountability and closed-epoch erasure\<close>

locale durable_puncture_quorum = execution pinit pstep
  for pinit :: 'pst and pstep :: "'pst \<Rightarrow> 'pev \<Rightarrow> 'pst option" +
  fixes n :: nat
    and p_corrupted :: "'pst \<Rightarrow> nat set"
    and holds_leaf :: "'pst \<Rightarrow> nat \<Rightarrow> 'epoch \<Rightarrow> 'slot \<Rightarrow> bool"
    and ots_signed :: "'pst \<Rightarrow> (nat \<times> 'epoch \<times> 'slot \<times> 'digest) set"
    and epoch_closed :: "'pst \<Rightarrow> nat \<Rightarrow> 'epoch \<Rightarrow> bool"
  assumes puncture_before_sign:
      "\<lbrakk> reach st; i < n; i \<notin> p_corrupted st; (i, ep, sl, d) \<in> ots_signed st \<rbrakk> \<Longrightarrow> \<not> holds_leaf st i ep sl"
    and honest_no_double_leaf:
      "\<lbrakk> reach st; i < n; i \<notin> p_corrupted st; (i, ep, sl, d1) \<in> ots_signed st; (i, ep, sl, d2) \<in> ots_signed st \<rbrakk>
       \<Longrightarrow> d1 = d2"
    and close_erases_all:
      "\<lbrakk> reach st; epoch_closed st i ep \<rbrakk> \<Longrightarrow> \<not> holds_leaf st i ep sl"
begin

theorem durable_puncture_no_double_sign:
  assumes "reach st" "i < n" "(i, ep, sl, d1) \<in> ots_signed st" "(i, ep, sl, d2) \<in> ots_signed st" "d1 \<noteq> d2"
  shows "i \<in> p_corrupted st"
  using honest_no_double_leaf[OF assms(1,2) _ assms(3,4)] assms(5) by blast

theorem closed_epoch_erases_unused_slots:
  assumes "reach st" "epoch_closed st i ep"
  shows "\<forall>sl. \<not> holds_leaf st i ep sl"
  using close_erases_all[OF assms] by blast

end

section \<open>5. Concrete non-trivial locale interpretations (zero vacuous hypotheses)\<close>

text \<open>Instance 1: Concrete (k, 4)-threshold signature scheme for every k \<in> {1, 2, 3, 4}.\<close>

definition toy_ts_keygen :: "nat \<Rightarrow> (unit \<times> nat \<times> nat list) spmf" where
  "toy_ts_keygen ns = return_spmf ((), 42, [0 ..< ns])"

definition toy_ts_combine :: "nat \<Rightarrow> unit \<Rightarrow> 'msg \<Rightarrow> (nat \<times> (nat \<times> 'msg)) list \<Rightarrow> (nat list \<times> 'msg) option" where
  "toy_ts_combine k _ m psigs =
     (if k \<le> length psigs \<and> distinct (map fst psigs) \<and> (\<forall>(j, (s, m')) \<in> set psigs. s = j \<and> m' = m)
      then Some (map fst psigs, m) else None)"

definition toy_ts_verify :: "nat \<Rightarrow> nat \<Rightarrow> unit \<Rightarrow> 'msg \<Rightarrow> (nat list \<times> 'msg) \<Rightarrow> bool" where
  "toy_ts_verify ns k _ m \<sigma> \<longleftrightarrow>
     k \<le> length (fst \<sigma>) \<and> distinct (fst \<sigma>) \<and> set (fst \<sigma>) \<subseteq> {..<ns} \<and> snd \<sigma> = m"

lemma threshold_sig_scheme_4_instance:
  assumes "1 \<le> k" "k \<le> 4"
  shows "threshold_sig_scheme 4 k (toy_ts_keygen 4) Pair (toy_ts_combine k) (toy_ts_verify 4 k)"
proof (unfold_locales)
  show "1 \<le> k" "k \<le> 4" using assms by simp_all
  show "lossless_spmf (toy_ts_keygen 4)" by (simp add: toy_ts_keygen_def)
  show "(vk, sk, shs) \<in> set_spmf (toy_ts_keygen 4) \<Longrightarrow> length shs = 4" for vk sk shs
    by (simp add: toy_ts_keygen_def)
  fix vk sk shs and js :: "nat list" and m :: 'a
  assume "(vk, sk, shs) \<in> set_spmf (toy_ts_keygen 4)" "distinct js" "set js \<subseteq> {..<4}" "k \<le> length js"
  then have shs_eq: "shs = [0 ..< 4]" and dj: "distinct js" and sj: "set js \<subseteq> {..<4}" and kl: "k \<le> length js"
    by (auto simp add: toy_ts_keygen_def)
  have fst_eq: "map fst (map (\<lambda>j. (j, (shs ! j, m))) js) = js"
    by (simp add: o_def)
  have mem_ok: "\<forall>x \<in> set (map (\<lambda>j. (j, (shs ! j, m))) js). case x of (j, (s, m')) \<Rightarrow> s = j \<and> m' = m"
    using sj unfolding shs_eq by auto
  show "\<exists>\<sigma>. toy_ts_combine k vk m (map (\<lambda>j. (j, (shs ! j, m))) js) = Some \<sigma> \<and> toy_ts_verify 4 k vk m \<sigma>"
    using dj sj kl fst_eq mem_ok
    by (intro exI[of _ "(js, m)"]) (auto simp add: toy_ts_combine_def toy_ts_verify_def)
qed

text \<open>Instance 2: Concrete consensus_threshold_signing over 4-party Tendermint and GF(3329).\<close>

lemma consensus_threshold_signing_tm_instance:
  "consensus_threshold_signing
     (return_spmf ((), \<lambda>_ :: unit. (0 :: gf3329)))
     (tinit :: bool tstate) (tstep 1 False) 1 corr
     (\<lambda>st i. {((), v) | v. \<exists>r. dec (ps st i) = Some (r, v)})
     (\<lambda>s1 s2. snd s1 \<noteq> snd s2)
     (\<lambda>st. {(j, ((), v)) | j v. \<exists>r. dec (ps st j) = Some (r, v)})
     1 (gf_points 4) [()]"
proof -
  have rad: "release_after_decision (tinit :: bool tstate) (tstep 1 False) 1 corr
     (\<lambda>st i. {((), v) | v. \<exists>r. dec (ps st i) = Some (r, v)})
     (\<lambda>s1 s2. snd s1 \<noteq> snd s2)
     (\<lambda>st. {(j, ((), v)) | j v. \<exists>r. dec (ps st j) = Some (r, v)})"
  proof (unfold_locales, goal_cases)
    case (1 st)
    then show ?case using reach_Inv[of 1 st] by (simp add: Inv_def inv_corr_def)
  next
    case (2 st e st')
    then show ?case using step_mono(1) by blast
  next
    case (3 st e st' i)
    then show ?case using step_mono(3)[of 1 False st e st' i] by auto
  next
    case (4 st s i s' j)
    then show ?case using tm_agreement[of 1 st i _ "snd s" j _ "snd s'"] by auto
  next
    case (5 st e st')
    then show ?case using step_mono(3)[of 1 False st e st'] by auto
  next
    case (6 st j s)
    then show ?case by auto
  qed
  show ?thesis
    by (intro consensus_threshold_signing.intro consensus_threshold_signing_axioms.intro rad)
       (auto simp add: gf_points[of 4])
qed

text \<open>Instance 3: Concrete executable forked-board transition system for durable_pool_locks.\<close>

record bpool_state =
  bp_corr :: "nat set"
  bp_locks :: "(nat \<times> nat \<times> nat) set"
  bp_sigs :: "(nat \<times> nat \<times> nat) set"

datatype bpool_ev =
    BpLock nat nat nat
  | BpSign nat nat nat
  | BpCorrupt nat
  | BpByzLock nat nat nat

definition bp_init :: bpool_state where
  "bp_init = \<lparr>bp_corr = {}, bp_locks = {}, bp_sigs = {}\<rparr>"

fun bp_step :: "nat \<Rightarrow> bpool_state \<Rightarrow> bpool_ev \<Rightarrow> bpool_state option" where
  "bp_step f st (BpLock i \<pi> d) =
     (if i < 3 * f + 1 \<and> i \<notin> bp_corr st \<and> (\<forall>d'. (i, \<pi>, d') \<in> bp_locks st \<longrightarrow> d' = d)
      then Some (st\<lparr>bp_locks := insert (i, \<pi>, d) (bp_locks st)\<rparr>) else None)"
| "bp_step f st (BpSign i \<pi> d) =
     (if i < 3 * f + 1 \<and> i \<notin> bp_corr st \<and> 2 * f + 1 \<le> card {j. j < 3 * f + 1 \<and> (j, \<pi>, d) \<in> bp_locks st}
      then Some (st\<lparr>bp_sigs := insert (i, \<pi>, d) (bp_sigs st)\<rparr>) else None)"
| "bp_step f st (BpCorrupt i) =
     (if i < 3 * f + 1 \<and> i \<notin> bp_corr st \<and> card (bp_corr st) < f
      then Some (st\<lparr>bp_corr := insert i (bp_corr st)\<rparr>) else None)"
| "bp_step f st (BpByzLock i \<pi> d) =
     (if i < 3 * f + 1 \<and> i \<in> bp_corr st
      then Some (st\<lparr>bp_locks := insert (i, \<pi>, d) (bp_locks st)\<rparr>) else None)"

lemma bp_inv:
  assumes "execution.reach bp_init (bp_step f) st"
  shows "bp_corr st \<subseteq> {..<3 * f + 1} \<and> card (bp_corr st) \<le> f
       \<and> (\<forall>i \<pi> d1 d2. i < 3 * f + 1 \<and> i \<notin> bp_corr st \<and> (i, \<pi>, d1) \<in> bp_locks st \<and> (i, \<pi>, d2) \<in> bp_locks st \<longrightarrow> d1 = d2)
       \<and> (\<forall>i \<pi> d. (i, \<pi>, d) \<in> bp_sigs st \<longrightarrow> 2 * f + 1 \<le> card {j. j < 3 * f + 1 \<and> (j, \<pi>, d) \<in> bp_locks st})"
    (is "?P st")
proof (rule execution.reach.induct[OF assms])
  show "?P bp_init" by (simp add: bp_init_def)
next
  fix st e st'
  assume "execution.reach bp_init (bp_step f) st"
    and ih: "?P st" and step: "bp_step f st e = Some st'"
  have fin_c: "finite (bp_corr st)"
    using ih by (auto intro: finite_subset)
  have mono_q: "card {j. j < 3 * f + 1 \<and> (j, \<pi>, d) \<in> bp_locks st}
      \<le> card {j. j < 3 * f + 1 \<and> (j, \<pi>, d) \<in> insert x (bp_locks st)}" for \<pi> d x
    by (rule card_mono) auto
  show "?P st'"
  proof (cases e)
    case (BpCorrupt i)
    then show ?thesis using step ih fin_c
      by (auto split: if_split_asm)
  next
    case (BpLock i \<pi> d)
    have q_ins: "\<forall>ia \<pi>' da. (ia, \<pi>', da) \<in> bp_sigs st
        \<longrightarrow> 2 * f + 1 \<le> card {j. j < 3 * f + 1 \<and> (j, \<pi>', da) \<in> insert (i, \<pi>, d) (bp_locks st)}"
      using ih mono_q[of _ _ "(i, \<pi>, d)"] by (meson le_trans)
    show ?thesis using BpLock step ih q_ins
      by (auto simp del: insert_iff split: if_split_asm)
  next
    case (BpByzLock i \<pi> d)
    have q_ins: "\<forall>ia \<pi>' da. (ia, \<pi>', da) \<in> bp_sigs st
        \<longrightarrow> 2 * f + 1 \<le> card {j. j < 3 * f + 1 \<and> (j, \<pi>', da) \<in> insert (i, \<pi>, d) (bp_locks st)}"
      using ih mono_q[of _ _ "(i, \<pi>, d)"] by (meson le_trans)
    show ?thesis using BpByzLock step ih q_ins
      by (auto simp del: insert_iff split: if_split_asm)
  next
    case (BpSign i \<pi> d)
    then show ?thesis using step ih
      by (auto split: if_split_asm)
  qed
qed

lemma durable_pool_locks_board_instance:
  "durable_pool_locks bp_init (bp_step f) (3 * f + 1) f bp_corr bp_locks bp_sigs"
proof (unfold_locales, goal_cases)
  case 1 show ?case by simp
next
  case (2 st) then show ?case using bp_inv[of f st] by simp
next
  case (3 st e st') then show ?case by (cases e) (auto split: if_split_asm)
next
  case (4 st e st') then show ?case by (cases e) (auto split: if_split_asm)
next
  case (5 st e st') then show ?case by (cases e) (auto split: if_split_asm)
next
  case (6 st i \<pi> d1 d2) then show ?case using bp_inv[of f st] by blast
next
  case (7 st i \<pi> d) then show ?case using bp_inv[of f st] by fastforce
qed

text \<open>Instance 4: Concrete executable durable-puncture quorum state machine.\<close>

record punc_state =
  pu_corr :: "nat set"
  pu_leaves :: "(nat \<times> nat \<times> nat) set"
  pu_sigs :: "(nat \<times> nat \<times> nat \<times> nat) set"
  pu_closed :: "(nat \<times> nat) set"

datatype punc_ev =
    PuSign nat nat nat nat
  | PuClose nat nat
  | PuCorrupt nat
  | PuByzSign nat nat nat nat

definition pu_init :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> punc_state" where
  "pu_init ns ep_max sl_max = \<lparr>pu_corr = {},
     pu_leaves = {(i, ep, sl). i < ns \<and> ep < ep_max \<and> sl < sl_max},
     pu_sigs = {}, pu_closed = {}\<rparr>"

fun pu_step :: "nat \<Rightarrow> punc_state \<Rightarrow> punc_ev \<Rightarrow> punc_state option" where
  "pu_step ns st (PuSign i ep sl d) =
     (if i < ns \<and> i \<notin> pu_corr st \<and> (i, ep, sl) \<in> pu_leaves st
      then Some (st\<lparr>pu_leaves := pu_leaves st - {(i, ep, sl)},
                    pu_sigs := insert (i, ep, sl, d) (pu_sigs st)\<rparr>)
      else None)"
| "pu_step ns st (PuClose i ep) =
     (if i < ns \<and> i \<notin> pu_corr st
      then Some (st\<lparr>pu_leaves := {x \<in> pu_leaves st. \<not> (fst x = i \<and> fst (snd x) = ep)},
                    pu_closed := insert (i, ep) (pu_closed st)\<rparr>)
      else None)"
| "pu_step ns st (PuCorrupt i) =
     (if i < ns then Some (st\<lparr>pu_corr := insert i (pu_corr st)\<rparr>) else None)"
| "pu_step ns st (PuByzSign i ep sl d) =
     (if i < ns \<and> i \<in> pu_corr st
      then Some (st\<lparr>pu_sigs := insert (i, ep, sl, d) (pu_sigs st)\<rparr>)
      else None)"

lemma pu_inv:
  assumes "execution.reach (pu_init ns ep_max sl_max) (pu_step ns) st"
  shows "(\<forall>i ep sl d. i < ns \<and> i \<notin> pu_corr st \<and> (i, ep, sl, d) \<in> pu_sigs st \<longrightarrow> (i, ep, sl) \<notin> pu_leaves st)
       \<and> (\<forall>i ep sl d1 d2. i < ns \<and> i \<notin> pu_corr st \<and> (i, ep, sl, d1) \<in> pu_sigs st \<and> (i, ep, sl, d2) \<in> pu_sigs st \<longrightarrow> d1 = d2)
       \<and> (\<forall>i ep sl. (i, ep) \<in> pu_closed st \<longrightarrow> (i, ep, sl) \<notin> pu_leaves st)"
    (is "?P st")
proof (rule execution.reach.induct[OF assms])
  show "?P (pu_init ns ep_max sl_max)" by (simp add: pu_init_def)
next
  fix st e st'
  assume "execution.reach (pu_init ns ep_max sl_max) (pu_step ns) st"
    and ih: "?P st" and step: "pu_step ns st e = Some st'"
  show "?P st'" using ih step by (cases e) (auto split: if_split_asm; blast)+
qed

lemma durable_puncture_quorum_instance:
  "durable_puncture_quorum (pu_init 4 2 8) (pu_step 4) 4 pu_corr
     (\<lambda>st i ep sl. (i, ep, sl) \<in> pu_leaves st)
     pu_sigs (\<lambda>st i ep. (i, ep) \<in> pu_closed st)"
  by unfold_locales (use pu_inv[of 4 2 8] in \<open>blast+\<close>)

end
