theory Runs_Results
  imports Runs_Transfer Runs_Strict
begin

section \<open>Three executions and their observations\<close>

context copies
begin

section \<open>The line-by-line run and its projection\<close>

theorem asix_runs_general: "bigA ainit asix_many = Some many_final"
  using asix_transfer by blast

theorem asix_reach_general:
  "execution.reach ainit (astep N ones f leader all_valid) many_final"
  by (rule arun_reach[OF execution.reach_init asix_runs_general])

theorem six_reach_general:
  "execution.reach tinit (wtstep N ones f False) (aabs many_final)"
  using a1u.areach_abs[OF asix_reach_general] by blast

lemma proposer_receives:
  assumes "r < 6"
  shows "(r, odd r, proof_round r) \<in> l_props (a_procs many_final (leader r))"
proof -
  obtain D where d: "many_final = acopy D asix_final" using asix_transfer by blast
  show ?thesis using own4[OF assms] assms by (simp add: d acopy_def lc_def)
qed

theorem six_facts_general:
  "corr (aabs many_final) = G 2"
  "dec (ps (aabs many_final) 0) = Some (5,True)"
  "marks (G 2) (precommits (aabs many_final)) = copies_of losing_pc"
  "marks (G 2) (prevotes (aabs many_final)) = copies_of losing_pv"
proof -
  obtain D where d: "many_final = acopy D asix_final" using asix_transfer by blast
  have h: "a_corr asix_final = {2}" "l_decision (a_procs asix_final 0) = Some (5,True)"
      "marks {2} (a_pc asix_final) = losing_pc" "marks {2} (a_pv asix_final) = losing_pv"
    using asix_facts by (simp_all add: history4_def aabs_def absl_def)
  have eq: "\<And>M. marks (G 2) (copies_of M) = copies_of (marks {2} M)"
    by (auto simp: marks_def copies_of_def)
  show "corr (aabs many_final) = G 2"
    "dec (ps (aabs many_final) 0) = Some (5,True)"
    "marks (G 2) (precommits (aabs many_final)) = copies_of losing_pc"
    "marks (G 2) (prevotes (aabs many_final)) = copies_of losing_pv"
    by (simp_all add: d aabs_def absl_def acopy_def lc_def eq h)
qed

section \<open>CometBFT\<close>

lemma csix_reach_general: "execution.reach tinit (cstep N ones f False) (tcopy cfinal4)"
  by (rule crun_reach[OF execution.reach_init csix_runs_general])

theorem csix_facts_general:
  "corr (tcopy cfinal4) = G 2"
  "dec (ps (tcopy cfinal4) 0) = Some (5,True)"
  "marks (G 2) (precommits (tcopy cfinal4)) = copies_of losing_pc"
proof -
  have eq: "\<And>M. marks (G 2) (copies_of M) = copies_of (marks {2} M)"
    by (auto simp: marks_def copies_of_def)
  show "corr (tcopy cfinal4) = G 2" "dec (ps (tcopy cfinal4) 0) = Some (5,True)"
      "marks (G 2) (precommits (tcopy cfinal4)) = copies_of losing_pc"
    by (simp_all add: tcopy_def eq c4_facts)
qed

section \<open>Counts of distinct correct senders, restricted to this height\<close>

definition in_round where
  "in_round s M r = {p. p < N \<and> p \<notin> corr s \<and> (p,r,Some False) \<in> M}"
definition by_round where
  "by_round s r = {p. p < N \<and> p \<notin> corr s \<and> (\<exists>k\<le>r. (p,k,Some False) \<in> precommits s)}"

abbreviation finalT where "finalT \<equiv> aabs many_final"

lemma precommit_sets:
  assumes "corr s = G 2" "marks (G 2) (precommits s) = copies_of losing_pc"
  shows "in_round s (precommits s) r =
         (if r=0 then G 0 else if r=2 then G 1 else if r=4 then G 3 else {})"
proof -
  have "in_round s (precommits s) r = {p. p < N \<and> (p,r) \<in> marks (G 2) (precommits s)}"
    unfolding in_round_def assms(1) marks_def by auto
  also have "\<dots> = (if r=0 then G 0 else if r=2 then G 1 else if r=4 then G 3 else {})"
    unfolding assms(2) copies_of_def losing_pc_def by (auto split: if_splits)
  finally show ?thesis .
qed

lemma prevote_sets:
  "in_round finalT (prevotes finalT) r =
    (if r \<in> {0,2,4} then G 0 \<union> G 1 else {})"
proof -
  have "in_round finalT (prevotes finalT) r = {p. p < N \<and> (p,r) \<in> marks (G 2) (prevotes finalT)}"
    unfolding in_round_def six_facts_general(1) marks_def by auto
  also have "\<dots> = (if r \<in> {0,2,4} then G 0 \<union> G 1 else {})"
    unfolding six_facts_general(4) copies_of_def losing_pv_def by (auto split: if_splits)
  finally show ?thesis .
qed

lemma cumulative_sets:
  assumes "corr s = G 2" "marks (G 2) (precommits s) = copies_of losing_pc"
  shows "by_round s r = (if r < 2 then G 0 else if r < 4 then G 0 \<union> G 1 else (G 0 \<union> G 1) \<union> G 3)"
proof -
  have "by_round s r = {p. p < N \<and> (\<exists>k\<le>r. (p,k) \<in> marks (G 2) (precommits s))}"
    unfolding by_round_def assms(1) marks_def by auto
  also have "\<dots> = (if r < 2 then G 0 else if r < 4 then G 0 \<union> G 1 else (G 0 \<union> G 1) \<union> G 3)"
    unfolding assms(2) copies_of_def losing_pc_def
    by (auto split: if_splits; force)
  finally show ?thesis .
qed

lemma sizes:
  "card (G 0) = f" "card (G 1) = f" "card (G 2) = f" "card (G 3) = 1"
  "card (G 0 \<union> G 1) = 2*f" "card ((G 0 \<union> G 1) \<union> G 3) = 2*f+1"
proof -
  show a: "card (G 0) = f" "card (G 1) = f" "card (G 2) = f" "card (G 3) = 1"
    by (simp_all add: sizeG[simplified])
  show b: "card (G 0 \<union> G 1) = 2*f"
    by (subst card_Un_disjoint; auto simp: a[simplified])
  show "card ((G 0 \<union> G 1) \<union> G 3) = 2*f+1"
    by (subst card_Un_disjoint; auto simp: a[simplified] b[simplified])
qed

theorem six_cumulative:
  "card (by_round finalT r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"
  unfolding cumulative_sets[OF six_facts_general(1,3)] by (simp add: sizes[simplified] split: if_splits)

theorem six_prevotes:
  "card (in_round finalT (prevotes finalT) r) = (if r \<in> {0,2,4} then 2*f else 0)"
  unfolding prevote_sets by (simp add: sizes[simplified] split: if_splits)

theorem six_precommits:
  "card (in_round finalT (precommits finalT) r) =
     (if r=0 \<or> r=2 then f else if r=4 then 1 else 0)"
  unfolding precommit_sets[OF six_facts_general(1,3)] by (auto simp: sizes[simplified] split: if_splits)

theorem six_maxima:
  "card (in_round finalT (prevotes finalT) 0) = 2*f"
  "card (in_round finalT (prevotes finalT) r) \<le> 2*f"
  "card (in_round finalT (precommits finalT) 0) = f"
  "card (in_round finalT (precommits finalT) r) \<le> f"
  using positive by (auto simp: six_prevotes six_precommits[simplified])

definition outcome where
  "outcome s \<longleftrightarrow> card (corr s) = f \<and> 0 \<notin> corr s \<and> dec (ps s 0) = Some (5,True) \<and>
    {p. p < N \<and> (p \<in> corr s \<or> (\<exists>r. (p,r,Some False) \<in> precommits s))} = {..<N}"

lemma outcomeI:
  assumes "corr s = G 2" "dec (ps s 0) = Some (5,True)"
    "marks (G 2) (precommits s) = copies_of losing_pc"
  shows "outcome s"
proof -
  have all: "\<And>p. p < N \<Longrightarrow> p \<notin> G 2 \<Longrightarrow> p \<in> by_round s 4"
  proof -
    fix p assume p: "p < N" "p \<notin> G 2"
    have "seat p = 0 \<or> seat p = 1 \<or> seat p = 3" using p seat_lt[of p] by (simp; presburger)
    then show "p \<in> by_round s 4" using p by (simp add: cumulative_sets[OF assms(1,3)])
  qed
  show ?thesis using all unfolding outcome_def by_round_def assms(1,2) by (auto simp: sizes; blast)
qed

theorem round_free_binding_exposes_all_general:
  "execution.reach tinit (wtstep N ones f False) finalT \<and> outcome finalT"
  using six_reach_general outcomeI[OF six_facts_general(1-3)] by blast

theorem cb_round_free_binding_exposes_all_general:
  "execution.reach tinit (cstep N ones f False) (tcopy cfinal4) \<and> outcome (tcopy cfinal4)"
  using csix_reach_general outcomeI[OF csix_facts_general] by blast

section \<open>The projected event list, with stuttering events removed\<close>

fun project :: "bool astate \<Rightarrow> bool aevent list \<Rightarrow> bool event list" where
  "project s [] = []"
| "project s (e#es) =
    (let rest = project (the (astep N ones f leader all_valid s e)) es
     in case amap all_valid s e of None \<Rightarrow> rest | Some a \<Rightarrow> a # rest)"

fun wplay :: "bool tstate \<Rightarrow> bool event list \<Rightarrow> bool tstate option" where
  "wplay s [] = Some s"
| "wplay s (e#es) = (case wtstep N ones f False s e of None \<Rightarrow> None | Some t \<Rightarrow> wplay t es)"

lemma project_run:
  "RI s \<Longrightarrow> bigA s es = Some t \<Longrightarrow> wplay (aabs s) (project s es) = Some (aabs t)"
proof (induction es arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  then obtain m where step: "astep N ones f leader all_valid s e = Some m" and rest: "bigA m es = Some t"
    by (auto split: option.splits)
  have ri: "RI m" by (rule RI_step[OF Cons.prems(1) step])
  have ih: "wplay (aabs m) (project m es) = Some (aabs t)" by (rule Cons.IH[OF ri rest])
  show ?case using astep_simulates[OF Cons.prems(1) step] ih
    by (cases "amap all_valid s e"; simp add: step[simplified] Let_def)
qed

definition six_many where "six_many = project ainit asix_many"

theorem six_runs_general: "wplay tinit six_many = Some finalT"
  using project_run[OF RI_init asix_runs_general] by (simp add: six_many_def a1u.aabs_init)

theorem alg1_round_free_binding_exposes_all_general:
  "execution.reach ainit (astep N ones f leader all_valid) many_final \<and>
   card (a_corr many_final) = f \<and> 0 \<notin> a_corr many_final \<and>
   l_decision (a_procs many_final 0) = Some (5, True) \<and>
   {p. p < N \<and> (p \<in> a_corr many_final \<or> (\<exists>r. (p,r,Some False) \<in> a_pc many_final))} = {..<N}"
  using asix_reach_general outcomeI[OF six_facts_general(1-3)]
  by (simp add: outcome_def aabs_def absl_def)

end

text \<open>The adaptive trace delays corruption for two rounds. The eventual
  faulty group sends two additional nil precommits, and no other votes differ.\<close>

lemma votes4_agree:
  "a_pv asix_final = prevotes wfinal4"
  "a_pc asix_final = insert (2,0,None) (insert (2,1,None) (precommits wfinal4))"
  unfolding asix_eq row5 wfinal4_def w4_eval by (simp_all add: insert_commute numeral_2_eq_2)

context copies
begin

theorem six_agree:
  "prevotes finalT = prevotes (tcopy wfinal4)"
  "precommits finalT = spread (G 2) (0,None) (spread (G 2) (1,None) (precommits (tcopy wfinal4)))"
  "corr finalT = corr (tcopy wfinal4)"
  "dec (ps finalT 0) = dec (ps (tcopy wfinal4) 0)"
proof -
  obtain D where d: "many_final = acopy D asix_final" using asix_transfer by blast
  show "prevotes finalT = prevotes (tcopy wfinal4)"
    "precommits finalT = spread (G 2) (0,None) (spread (G 2) (1,None) (precommits (tcopy wfinal4)))"
    by (simp_all add: d acopy_def aabs_def tcopy_def votes4_agree)
  show "corr finalT = corr (tcopy wfinal4)" "dec (ps finalT 0) = dec (ps (tcopy wfinal4) 0)"
    unfolding six_facts_general(1,2) by (simp_all add: tcopy_def w4_facts)
qed

lemma strict_facts:
  "corr (tcopy wfinal4) = G 2" "dec (ps (tcopy wfinal4) 0) = Some (5,True)"
  "marks (G 2) (precommits (tcopy wfinal4)) = copies_of losing_pc"
proof -
  show "corr (tcopy wfinal4) = G 2" "dec (ps (tcopy wfinal4) 0) = Some (5,True)"
    by (simp_all add: tcopy_def w4_facts)
  show "marks (G 2) (precommits (tcopy wfinal4)) = copies_of losing_pc"
    using six_facts_general(3) unfolding six_agree(2) by (simp add: marks_def spread_def)
qed

theorem strict_outcome:
  "execution.reach tinit (wtstep N ones f True) (tcopy wfinal4) \<and> outcome (tcopy wfinal4)"
proof -
  have step: "\<And>s es t. execution.reach tinit (wtstep N ones f True) s \<Longrightarrow>
       bigW s es = Some t \<Longrightarrow> execution.reach tinit (wtstep N ones f True) t"
  proof -
    fix s es t
    show "execution.reach tinit (wtstep N ones f True) s \<Longrightarrow>
       bigW s es = Some t \<Longrightarrow> execution.reach tinit (wtstep N ones f True) t"
      by (induction es arbitrary: s; auto split: option.splits intro: execution.reach_step)
  qed
  show ?thesis using step[OF execution.reach_init strict_runs_general] outcomeI[OF strict_facts] by blast
qed

theorem strict_counts_agree:
  "by_round (tcopy wfinal4) r = by_round finalT r"
  "in_round (tcopy wfinal4) (prevotes (tcopy wfinal4)) r = in_round finalT (prevotes finalT) r"
  "in_round (tcopy wfinal4) (precommits (tcopy wfinal4)) r = in_round finalT (precommits finalT) r"
  unfolding by_round_def in_round_def six_agree by (auto simp: spread_def)

end
end
