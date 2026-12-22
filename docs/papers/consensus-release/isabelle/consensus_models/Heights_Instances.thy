theory Heights_Instances
  imports Tendermint_Alg1
begin

text \<open>
  A chain of heights (locale \<open>heights\<close> of theory \<open>Weighted\<close>) whose every height runs CometBFT's
  state machine, or Algorithm 1 line by line. The validator set, the weights and the bound of
  corrupted power may differ from height to height; the adversary's corruptions count against
  the bound of every height.
\<close>

lemma cometbft_heights_b:
  assumes "\<And>h. 3 * F h < total (n h) (wt h)"
  shows "heights_b (\<lambda>_. tinit) (\<lambda>h. cstep (n h) (wt h) (F h) False) n wt F corr
     (\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})"
proof -
  have L: "wrelease_on_locked_vote tinit (cstep (n h) (wt h) (F h) False) (\<lambda>_. n h) (\<lambda>_. wt h) (\<lambda>_. F h) corr
     (\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})" for h
    by (rule cmt.cb_release_on_locked_vote) (unfold_locales, rule assms)
  note R = wrelease_on_locked_vote.axioms(1)[OF L]
  show ?thesis
    by (rule heights_b.intro, rule heights.intro, rule R, simp add: tinit_def, rule heights_b_axioms.intro,
        erule (2) wrelease_on_locked_vote.locking[OF L], erule (1) wrelease_on_locked_vote.rule_b[OF L])
qed

lemma alg1_heights_a:
  assumes "\<And>h. 3 * F h < total (n h) (wt h)"
  shows "heights_a (\<lambda>_. ainit) (\<lambda>h. astep (n h) (wt h) (F h) (proposer h) (valid h)) n wt F a_corr
     (\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)})"
proof -
  have L: "wrelease_after_decision ainit (astep (n h) (wt h) (F h) (proposer h) (valid h)) (\<lambda>_. n h) (\<lambda>_. wt h) (\<lambda>_. F h) a_corr
     (\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)})" for h
    by (rule alg1.alg1_release_after_decision) (unfold_locales, rule assms)
  note R = wrelease_after_decision.axioms(1)[OF L]
  show ?thesis
    by (rule heights_a.intro, rule heights.intro, rule R, simp add: ainit_def, rule heights_a_axioms.intro,
        erule (1) wrelease_after_decision.rule_a[OF L])
qed

lemma alg1_heights_b:
  assumes "\<And>h. 3 * F h < total (n h) (wt h)"
  shows "heights_b (\<lambda>_. ainit) (\<lambda>h. astep (n h) (wt h) (F h) (proposer h) (valid h)) n wt F a_corr
     (\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})"
proof -
  have L: "wrelease_on_locked_vote ainit (astep (n h) (wt h) (F h) (proposer h) (valid h)) (\<lambda>_. n h) (\<lambda>_. wt h) (\<lambda>_. F h) a_corr
     (\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})" for h
    by (rule alg1.alg1_release_on_locked_vote) (unfold_locales, rule assms)
  note R = wrelease_on_locked_vote.axioms(1)[OF L]
  show ?thesis
    by (rule heights_b.intro, rule heights.intro, rule R, simp add: ainit_def, rule heights_b_axioms.intro,
        erule (2) wrelease_on_locked_vote.locking[OF L], erule (1) wrelease_on_locked_vote.rule_b[OF L])
qed

text \<open>Closed instances. A chain whose validator set grows with the height (h + 4 validators of
  unit weight, of which fewer than a third are corrupted) under CometBFT's rule with rule (b);
  and a chain of four validators with powers 1, 1, 1, 2 and corrupted power at most 1 that runs
  Algorithm 1, with rule (a) and with rule (b).\<close>

interpretation growing: heights_b "\<lambda>_. tinit" "\<lambda>h. cstep (h + 4) (\<lambda>_. 1) ((h + 3) div 3) False"
  "\<lambda>h. h + 4" "\<lambda>_ _. 1" "\<lambda>h. (h + 3) div 3" corr
  "\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
proof (rule cometbft_heights_b)
  fix h :: nat
  show "3 * ((h + 3) div 3) < total (h + 4) (\<lambda>_. 1)" unfolding total_unit by presburger
qed

definition stake4 :: "nat \<Rightarrow> nat" where "stake4 p = (if p = 3 then 2 else 1)"

lemma stake4_total: "total 4 stake4 = 5"
  by (simp add: total_code stake4_def upt_rec)

interpretation staked_a: heights_a "\<lambda>_. ainit" "\<lambda>_. astep 4 stake4 1 (\<lambda>r. r mod 4) (\<lambda>_. True)"
  "\<lambda>_. 4" "\<lambda>_. stake4" "\<lambda>_. 1" a_corr
  "\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)}"
  by (rule alg1_heights_a) (simp add: stake4_total)

interpretation staked_b: heights_b "\<lambda>_. ainit" "\<lambda>_. astep 4 stake4 1 (\<lambda>r. r mod 4) (\<lambda>_. True)"
  "\<lambda>_. 4" "\<lambda>_. stake4" "\<lambda>_. 1" a_corr
  "\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st}"
  by (rule alg1_heights_b) (simp add: stake4_total)

end
