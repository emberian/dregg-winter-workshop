theory Runs_Results
  imports Runs_Transfer Runs_Strict
begin

section \<open>The two four-seat lists of the line-by-line model against the strict list\<close>

text \<open>With seat 2 corrupt from the start, the line-by-line list sends exactly the
  votes of the strict abstract list. The adaptive list also has seat 2's two nil
  precommits of rounds 0 and 1, sent while it was still correct.\<close>

lemma votes4s_agree:
  "a_pv ssix_final = prevotes wfinal4" "a_pc ssix_final = precommits wfinal4"
  unfolding ssix_eq srow5 wfinal4_def w4_eval by (simp_all add: insert_commute numeral_2_eq_2)

lemma votes4_agree:
  "a_pv asix_final = prevotes wfinal4"
  "a_pc asix_final = insert (2,0,None) (insert (2,1,None) (precommits wfinal4))"
  unfolding asix_eq row5 wfinal4_def w4_eval by (simp_all add: insert_commute numeral_2_eq_2)

lemma w4_prevotes: "marks {2} (prevotes wfinal4) = losing_pv"
  using ssix_facts votes4s_agree(1) by (simp add: history4_def aabs_def)

definition losing_pv_cb :: "(nat \<times> nat) set" where
  "losing_pv_cb = {(3,5),(1,4),(0,4),(1,3),(1,2),(0,2),(0,1),(1,0),(0,0)}"

lemma c4_prevotes: "marks {2} (prevotes cfinal4) = losing_pv_cb"
  unfolding cfinal4_def c4_eval by (simp add: mark_simps losing_pv_cb_def numeral_2_eq_2 insert_commute)

fun corrupt_ev :: "'v event \<Rightarrow> bool" where
  "corrupt_ev (Corrupt _) = True"
| "corrupt_ev _ = False"

fun ccorrupt_ev :: "'v cevent \<Rightarrow> bool" where
  "ccorrupt_ev (CCorrupt _) = True"
| "ccorrupt_ev _ = False"

lemma w4_from_start: "w4 = Corrupt 2 # tl w4 \<and> (\<forall>e \<in> set (tl w4). \<not> corrupt_ev e)"
  by (simp add: w4_def six_rounds_def next_all_def)

lemma c4_from_start: "c4 = CCorrupt 2 # tl c4 \<and> (\<forall>e \<in> set (tl c4). \<not> ccorrupt_ev e)"
  by (simp add: c4_def csix_rounds_def cnext_all_def)

context copies
begin

section \<open>What every run below reaches\<close>

text \<open>u is False and w is True. The corrupt validators are among the 3f+1 and number
  f, validator 0 is correct and has decided w in round 5, and every correct
  validator has sent a precommit for u in some round.\<close>

definition outcome where
  "outcome s \<longleftrightarrow> corr s \<subseteq> {..<N} \<and> card (corr s) = f \<and> 0 \<notin> corr s \<and> dec (ps s 0) = Some (5, True) \<and>
     (\<forall>p<N. p \<notin> corr s \<longrightarrow> (\<exists>r. (p, r, Some False) \<in> precommits s))"

lemma outcome_correct_count:
  assumes "outcome s" shows "card {p. p < N \<and> p \<notin> corr s} = 2*f+1"
proof -
  have c: "corr s \<subseteq> {..<N}" "card (corr s) = f" using assms by (simp_all add: outcome_def)
  have fc: "finite (corr s)" by (rule finite_subset[OF c(1) finite_lessThan])
  have "{p. p < N \<and> p \<notin> corr s} = {..<N} - corr s" by auto
  then show ?thesis using c fc by (simp add: card_Diff_subset)
qed

definition in_round where
  "in_round s M r = {p. p < N \<and> p \<notin> corr s \<and> (p,r,Some False) \<in> M}"
definition by_round where
  "by_round s r = {p. p < N \<and> p \<notin> corr s \<and> (\<exists>k\<le>r. (p,k,Some False) \<in> precommits s)}"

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

lemma marks_spread: "marks Z (spread Z x M) = marks Z M"
  by (auto simp: marks_def spread_def)

lemma marks_copies: "marks (G 2) (copies_of M) = copies_of (marks {2} M)"
  by (auto simp: marks_def copies_of_def)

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

lemma prevote_sets:
  assumes "corr s = G 2" "marks (G 2) (prevotes s) = copies_of losing_pv"
  shows "in_round s (prevotes s) r = (if r \<in> {0,2,4} then G 0 \<union> G 1 else {})"
proof -
  have "in_round s (prevotes s) r = {p. p < N \<and> (p,r) \<in> marks (G 2) (prevotes s)}"
    unfolding in_round_def assms(1) marks_def by auto
  also have "\<dots> = (if r \<in> {0,2,4} then G 0 \<union> G 1 else {})"
    unfolding assms(2) copies_of_def losing_pv_def by (auto split: if_splits)
  finally show ?thesis .
qed

lemma prevote_sets_cb:
  assumes "corr s = G 2" "marks (G 2) (prevotes s) = copies_of losing_pv_cb"
  shows "in_round s (prevotes s) r =
    (if r \<in> {0,2,4} then G 0 \<union> G 1 else if r = 1 then G 0 else if r = 3 then G 1 else if r = 5 then G 3 else {})"
proof -
  have "in_round s (prevotes s) r = {p. p < N \<and> (p,r) \<in> marks (G 2) (prevotes s)}"
    unfolding in_round_def assms(1) marks_def by auto
  also have "\<dots> = (if r \<in> {0,2,4} then G 0 \<union> G 1 else if r = 1 then G 0 else if r = 3 then G 1
                    else if r = 5 then G 3 else {})"
    unfolding assms(2) copies_of_def losing_pv_cb_def by (auto split: if_splits)
  finally show ?thesis .
qed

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
  have sub: "G 2 \<subseteq> {..<N}" by auto
  show ?thesis using all sub unfolding outcome_def by_round_def assms(1,2) by (auto simp: sizes)
qed

text \<open>The numbers of Table 1: the corrupt validators together with the correct ones
  that have sent the vote, for a key conflicting with the decision w.\<close>

lemma disjoint_card:
  assumes "corr s = G 2" "X \<subseteq> {p. p < N \<and> p \<notin> corr s}"
  shows "card (corr s \<union> X) = f + card X"
proof -
  have fx: "finite X" by (rule finite_subset[OF _ finite_lessThan[of N]]) (use assms(2) in auto)
  have d: "corr s \<inter> X = {}" using assms(2) by auto
  have "card (corr s \<union> X) = card (corr s) + card X" using fx d assms(1) by (simp add: card_Un_disjoint)
  then show ?thesis using assms(1) by (simp add: sizes)
qed

lemma rows_precommit:
  assumes "corr s = G 2" "marks (G 2) (precommits s) = copies_of losing_pc"
  shows "card (corr s \<union> {p. p < N \<and> (\<exists>r. (p, r, Some False) \<in> precommits s)}) = 3*f+1"
    and "card (corr s \<union> in_round s (precommits s) 0) = 2*f"
    and "card (corr s \<union> in_round s (precommits s) r) \<le> 2*f"
proof -
  have "corr s \<union> {p. p < N \<and> (\<exists>r. (p, r, Some False) \<in> precommits s)} = {..<N}"
  proof -
    have all: "\<And>p. p < N \<Longrightarrow> p \<notin> G 2 \<Longrightarrow> \<exists>r. (p, r, Some False) \<in> precommits s"
    proof -
      fix p assume p: "p < N" "p \<notin> G 2"
      have "seat p = 0 \<or> seat p = 1 \<or> seat p = 3" using p seat_lt[of p] by (simp; presburger)
      then have "p \<in> by_round s 4" using p by (simp add: cumulative_sets[OF assms])
      then show "\<exists>r. (p, r, Some False) \<in> precommits s" unfolding by_round_def by blast
    qed
    have sub: "G 2 \<subseteq> {..<N}" by auto
    show ?thesis unfolding assms(1) using all sub by blast
  qed
  then show "card (corr s \<union> {p. p < N \<and> (\<exists>r. (p, r, Some False) \<in> precommits s)}) = 3*f+1" by simp
  have sub: "\<And>r. in_round s (precommits s) r \<subseteq> {p. p < N \<and> p \<notin> corr s}" by (auto simp: in_round_def)
  show "card (corr s \<union> in_round s (precommits s) 0) = 2*f"
    using disjoint_card[OF assms(1) sub[of 0]] by (simp add: precommit_sets[OF assms] sizes sizes[simplified] split: if_split)
  show "card (corr s \<union> in_round s (precommits s) r) \<le> 2*f"
    using disjoint_card[OF assms(1) sub[of r]] positive by (simp add: precommit_sets[OF assms] sizes sizes[simplified] split: if_split)
qed

lemma rows_prevote:
  assumes "corr s = G 2" "marks (G 2) (prevotes s) = copies_of losing_pv"
  shows "card (corr s \<union> in_round s (prevotes s) 0) = 3*f"
    and "card (corr s \<union> in_round s (prevotes s) r) \<le> 3*f"
proof -
  have sub: "\<And>r. in_round s (prevotes s) r \<subseteq> {p. p < N \<and> p \<notin> corr s}" by (auto simp: in_round_def)
  show "card (corr s \<union> in_round s (prevotes s) 0) = 3*f"
    using disjoint_card[OF assms(1) sub[of 0]] by (simp add: prevote_sets[OF assms] sizes sizes[simplified] split: if_split)
  show "card (corr s \<union> in_round s (prevotes s) r) \<le> 3*f"
    using disjoint_card[OF assms(1) sub[of r]] by (simp add: prevote_sets[OF assms] sizes sizes[simplified] split: if_split)
qed

lemma rows_prevote_cb:
  assumes "corr s = G 2" "marks (G 2) (prevotes s) = copies_of losing_pv_cb"
  shows "card (corr s \<union> in_round s (prevotes s) 0) = 3*f"
    and "card (corr s \<union> in_round s (prevotes s) r) \<le> 3*f"
proof -
  have sub: "\<And>r. in_round s (prevotes s) r \<subseteq> {p. p < N \<and> p \<notin> corr s}" by (auto simp: in_round_def)
  show "card (corr s \<union> in_round s (prevotes s) 0) = 3*f"
    using disjoint_card[OF assms(1) sub[of 0]] by (simp add: prevote_sets_cb[OF assms] sizes sizes[simplified] split: if_split)
  show "card (corr s \<union> in_round s (prevotes s) r) \<le> 3*f"
    using disjoint_card[OF assms(1) sub[of r]] positive by (simp add: prevote_sets_cb[OF assms] sizes sizes[simplified] split: if_split)
qed

lemma row_decision:
  assumes "corr s = G 2" "\<And>p r. p < N \<Longrightarrow> p \<notin> corr s \<Longrightarrow> dec (ps s p) \<noteq> Some (r, False)"
  shows "card (corr s \<union> {p. p < N \<and> p \<notin> corr s \<and> (\<exists>r. dec (ps s p) = Some (r, False))}) = f"
proof -
  have e: "{p. p < N \<and> p \<notin> corr s \<and> (\<exists>r. dec (ps s p) = Some (r, False))} = {}" using assms(2) by blast
  show ?thesis unfolding e using assms(1) by (simp add: sizes)
qed

section \<open>The abstract model: the strict list, for every f\<close>

abbreviation finalS where "finalS \<equiv> tcopy wfinal4"

lemma strict_facts:
  "corr finalS = G 2" "dec (ps finalS 0) = Some (5,True)"
  "marks (G 2) (precommits finalS) = copies_of losing_pc"
  "marks (G 2) (prevotes finalS) = copies_of losing_pv"
  by (simp_all add: tcopy_def w4_facts marks_copies w4_prevotes)

theorem strict_from_start:
  "\<exists>rest. strict_many = map Corrupt (ids 2) @ rest \<and> (\<forall>e \<in> set rest. \<not> corrupt_ev e)"
proof -
  have s: "w4 = Corrupt 2 # tl w4" "\<forall>e \<in> set (tl w4). \<not> corrupt_ev e" using w4_from_start by blast+
  have e: "strict_many = concat (map wexpand (Corrupt 2 # tl w4))"
    unfolding strict_many_def by (rule arg_cong[where f="\<lambda>l. concat (map wexpand l)", OF s(1)])
  have keep: "\<And>e e'. \<not> corrupt_ev e \<Longrightarrow> e' \<in> set (wexpand e) \<Longrightarrow> \<not> corrupt_ev e'"
    by (case_tac e; auto)
  have "strict_many = map Corrupt (ids 2) @ concat (map wexpand (tl w4))"
    unfolding e by (simp add: concat_singletons)
  moreover have "\<forall>e \<in> set (concat (map wexpand (tl w4))). \<not> corrupt_ev e"
    using s(2) keep by fastforce
  ultimately show ?thesis by blast
qed

theorem strict_outcome:
  "execution.reach tinit (wtstep N ones f True) finalS \<and> outcome finalS"
proof -
  have step: "\<And>s es t. execution.reach tinit (wtstep N ones f True) s \<Longrightarrow>
       bigW s es = Some t \<Longrightarrow> execution.reach tinit (wtstep N ones f True) t"
  proof -
    fix s es t
    show "execution.reach tinit (wtstep N ones f True) s \<Longrightarrow>
       bigW s es = Some t \<Longrightarrow> execution.reach tinit (wtstep N ones f True) t"
      by (induction es arbitrary: s; auto split: option.splits intro: execution.reach_step)
  qed
  show ?thesis using step[OF execution.reach_init strict_runs_general] outcomeI[OF strict_facts(1-3)] by blast
qed

subsection \<open>The same list is a list of steps of the model of Tendermint_Model\<close>

text \<open>The converse of \<open>tstep_is_wtstep\<close> in strict mode: with unit weights and
  n = 3f+1 a strict step of the weighted model, from a state whose messages and
  corrupt validators are among the n, is a strict step of \<open>tstep f\<close>.\<close>

definition tinv where
  "tinv st \<longleftrightarrow> finite (prevotes st) \<and> finite (precommits st) \<and> corr st \<subseteq> {..<N} \<and>
     fst ` prevotes st \<subseteq> {..<N} \<and> fst ` precommits st \<subseteq> {..<N}"

lemma tinv_init: "tinv tinit" by (simp add: tinv_def tinit_def)

lemma tinv_step: "tinv st \<Longrightarrow> wtstep N ones f b st e = Some st' \<Longrightarrow> tinv st'"
  unfolding tinv_def by (cases e; auto simp: setp_def image_subset_iff split: if_split_asm)

lemma wtstep_tstep:
  assumes s: "wtstep N ones f True st e = Some st'" and i: "tinv st"
  shows "tstep f True st e = Some st'"
proof -
  have m: "finite (prevotes st)" "finite (precommits st)"
    "\<And>p r x. (p, r, x) \<in> prevotes st \<Longrightarrow> p < 3 * f + 1" "\<And>p r x. (p, r, x) \<in> precommits st \<Longrightarrow> p < 3 * f + 1"
    and c: "corr st \<subseteq> {..<3 * f + 1}"
    using i by (force simp: tinv_def)+
  note q = quorum_unit_card[OF m(1,3)] quorum_unit_card[OF m(2,4)]
  have fc: "finite (corr st)" using c by (auto intro: finite_subset)
  have w: "card (corr st) < f" if "p < 3 * f + 1" "p \<notin> corr st" "weight (3 * f + 1) (\<lambda>_. 1) (insert p (corr st)) \<le> f" for p
  proof -
    have "{q \<in> insert p (corr st). q < 3 * f + 1} = insert p (corr st)" using that(1) c by auto
    then show ?thesis using that fc unfolding weight_unit by simp
  qed
  show ?thesis
    using s q w by (cases e) (auto simp add: polka_def split: if_split_asm option.splits)
qed

lemma strict_run_tstep: "bigW s es = Some t \<Longrightarrow> tinv s \<Longrightarrow> run f True s es = Some t"
proof (induction es arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  then obtain m where h: "wtstep N ones f True s e = Some m" "bigW m es = Some t"
    by (auto split: option.splits)
  show ?case using wtstep_tstep[OF h(1) Cons.prems(2)] Cons.IH[OF h(2) tinv_step[OF Cons.prems(2) h(1)]] by simp
qed

theorem six_runs_every_f: "run f True tinit strict_many = Some finalS"
  by (rule strict_run_tstep[OF strict_runs_general tinv_init])

theorem six_reach_every_f: "execution.reach tinit (tstep f False) finalS"
  by (rule run_reach[OF execution.reach_init six_runs_every_f])

lemma strict_no_u_decision: "p < N \<Longrightarrow> p \<notin> corr finalS \<Longrightarrow> dec (ps finalS p) \<noteq> Some (r, False)"
  using tm_agreement[OF six_reach_every_f, of p r False 0 5 True] strict_facts(2) by auto

section \<open>Counts in the strict list\<close>

theorem six_cumulative:
  "card (by_round finalS r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"
  unfolding cumulative_sets[OF strict_facts(1,3)] by (simp add: sizes[simplified] split: if_splits)

theorem six_prevotes:
  "card (in_round finalS (prevotes finalS) r) = (if r \<in> {0,2,4} then 2*f else 0)"
  unfolding prevote_sets[OF strict_facts(1,4)] by (simp add: sizes[simplified] split: if_splits)

theorem six_precommits:
  "card (in_round finalS (precommits finalS) r) =
     (if r=0 \<or> r=2 then f else if r=4 then 1 else 0)"
  unfolding precommit_sets[OF strict_facts(1,3)] by (auto simp: sizes[simplified] split: if_splits)

theorem six_maxima:
  "card (in_round finalS (prevotes finalS) 0) = 2*f"
  "card (in_round finalS (prevotes finalS) r) \<le> 2*f"
  "card (in_round finalS (precommits finalS) 0) = f"
  "card (in_round finalS (precommits finalS) r) \<le> f"
  using positive by (auto simp: six_prevotes six_precommits[simplified])

theorem table1_rows:
  "card (corr finalS \<union> {p. p < N \<and> (\<exists>r. (p, r, Some False) \<in> precommits finalS)}) = 3*f+1"
  "card (corr finalS \<union> in_round finalS (prevotes finalS) 0) = 3*f"
  "card (corr finalS \<union> in_round finalS (prevotes finalS) r) \<le> 3*f"
  "card (corr finalS \<union> in_round finalS (precommits finalS) 0) = 2*f"
  "card (corr finalS \<union> in_round finalS (precommits finalS) r) \<le> 2*f"
  "card (corr finalS \<union> {p. p < N \<and> p \<notin> corr finalS \<and> (\<exists>r. dec (ps finalS p) = Some (r, False))}) = f"
  using rows_precommit[OF strict_facts(1,3)] rows_prevote[OF strict_facts(1,4)]
    row_decision[OF strict_facts(1) strict_no_u_decision] by blast+

section \<open>The line-by-line model, seat 2 corrupt from the start\<close>

abbreviation finalA where "finalA \<equiv> aabs static_final"

theorem alg1_static_runs_general: "bigA ainit ssix_many = Some static_final"
  using ssix_transfer by blast

theorem alg1_static_reach:
  "execution.reach ainit (astep N ones f leader all_valid) static_final"
  by (rule arun_reach[OF execution.reach_init alg1_static_runs_general])

theorem alg1_static_agrees:
  "a_corr static_final = G 2" "l_decision (a_procs static_final 0) = Some (5, True)"
  "a_pv static_final = prevotes finalS" "a_pc static_final = precommits finalS"
proof -
  obtain D where d: "static_final = acopy D ssix_final" using ssix_transfer by blast
  have h: "a_corr ssix_final = {2}" "l_decision (a_procs ssix_final 0) = Some (5,True)"
    using ssix_facts by (simp_all add: history4_def aabs_def absl_def)
  show "a_corr static_final = G 2" "l_decision (a_procs static_final 0) = Some (5, True)"
    "a_pv static_final = prevotes finalS" "a_pc static_final = precommits finalS"
    by (simp_all add: d acopy_def lc_def tcopy_def h votes4s_agree)
qed

text \<open>Each round's proposer is \<open>leader r\<close>. The correct ones have their own
  proposals in their logs; the proposer of round 2 is corrupt from the start and
  its proposal (u with valid round 0) is one it sent as a corrupt validator.\<close>

theorem alg1_static_proposers:
  "r < 6 \<Longrightarrow> r \<noteq> 2 \<Longrightarrow> leader r \<notin> a_corr static_final \<and>
     (r, odd r, proof_round r) \<in> l_props (a_procs static_final (leader r))"
  "leader 2 \<in> a_corr static_final" "(leader 2, 2, False, Some 0) \<in> a_props static_final"
proof -
  obtain D where d: "static_final = acopy D ssix_final" using ssix_transfer by blast
  assume r: "r < 6" "r \<noteq> 2"
  show "leader r \<notin> a_corr static_final \<and> (r, odd r, proof_round r) \<in> l_props (a_procs static_final (leader r))"
    using own4s(1)[OF r] r(1) by (simp add: d acopy_def lc_def)
next
  obtain D where d: "static_final = acopy D ssix_final" using ssix_transfer by blast
  show "leader 2 \<in> a_corr static_final" using own4s(2) by (simp add: d acopy_def)
  show "(leader 2, 2, False, Some 0) \<in> a_props static_final"
    using msg_in[OF own4s(3)] by (simp add: d acopy_def)
qed

lemma static_outcome: "outcome finalA"
  by (rule outcomeI) (use alg1_static_agrees strict_facts(3) in \<open>simp_all add: aabs_def absl_def\<close>)

theorem alg1_static_counts:
  "by_round finalA r = by_round finalS r"
  "in_round finalA (prevotes finalA) r = in_round finalS (prevotes finalS) r"
  "in_round finalA (precommits finalA) r = in_round finalS (precommits finalS) r"
  using alg1_static_agrees strict_facts(1)
  unfolding by_round_def in_round_def by (simp_all add: aabs_def absl_def)

section \<open>The image of a line-by-line list in the weighted model\<close>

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

theorem alg1_static_projection: "wplay tinit (project ainit ssix_many) = Some finalA"
  using project_run[OF RI_init alg1_static_runs_general] by (simp add: a1u.aabs_init)

section \<open>The line-by-line model, seat 2 corrupted during the execution\<close>

abbreviation finalT where "finalT \<equiv> aabs many_final"

theorem alg1_adaptive_runs_general: "bigA ainit asix_many = Some many_final"
  using asix_transfer by blast

theorem alg1_adaptive_reach:
  "execution.reach ainit (astep N ones f leader all_valid) many_final"
  by (rule arun_reach[OF execution.reach_init alg1_adaptive_runs_general])

theorem alg1_adaptive_agrees:
  "a_corr many_final = G 2" "l_decision (a_procs many_final 0) = Some (5, True)"
  "a_pv many_final = prevotes finalS"
  "a_pc many_final = spread (G 2) (0,None) (spread (G 2) (1,None) (precommits finalS))"
proof -
  obtain D where d: "many_final = acopy D asix_final" using asix_transfer by blast
  have h: "a_corr asix_final = {2}" "l_decision (a_procs asix_final 0) = Some (5,True)"
    using asix_facts by (simp_all add: history4_def aabs_def absl_def)
  show "a_corr many_final = G 2" "l_decision (a_procs many_final 0) = Some (5, True)"
    "a_pv many_final = prevotes finalS"
    "a_pc many_final = spread (G 2) (0,None) (spread (G 2) (1,None) (precommits finalS))"
    by (simp_all add: d acopy_def lc_def tcopy_def h votes4_agree)
qed

theorem alg1_adaptive_proposers:
  "r < 6 \<Longrightarrow> (r, odd r, proof_round r) \<in> l_props (a_procs many_final (leader r))"
proof -
  obtain D where d: "many_final = acopy D asix_final" using asix_transfer by blast
  assume "r < 6" then show ?thesis using own4 by (simp add: d acopy_def lc_def)
qed

lemma adaptive_outcome: "outcome finalT"
  by (rule outcomeI) (use alg1_adaptive_agrees strict_facts(3) in \<open>simp_all add: aabs_def absl_def marks_spread\<close>)

theorem alg1_adaptive_counts:
  "by_round finalT r = by_round finalS r"
  "in_round finalT (prevotes finalT) r = in_round finalS (prevotes finalS) r"
  "in_round finalT (precommits finalT) r = in_round finalS (precommits finalS) r"
  using alg1_adaptive_agrees strict_facts(1)
  unfolding by_round_def in_round_def by (auto simp: aabs_def absl_def spread_def)

theorem alg1_adaptive_projection: "wplay tinit (project ainit asix_many) = Some finalT"
  using project_run[OF RI_init alg1_adaptive_runs_general] by (simp add: a1u.aabs_init)

section \<open>CometBFT's lock rule\<close>

abbreviation finalC where "finalC \<equiv> tcopy cfinal4"

lemma cb_facts:
  "corr finalC = G 2" "dec (ps finalC 0) = Some (5,True)"
  "marks (G 2) (precommits finalC) = copies_of losing_pc"
  "marks (G 2) (prevotes finalC) = copies_of losing_pv_cb"
  by (simp_all add: tcopy_def marks_copies c4_facts c4_prevotes)

theorem cb_from_start:
  "\<exists>rest. csix_many = map CCorrupt (ids 2) @ rest \<and> (\<forall>e \<in> set rest. \<not> ccorrupt_ev e)"
proof -
  have s: "c4 = CCorrupt 2 # tl c4" "\<forall>e \<in> set (tl c4). \<not> ccorrupt_ev e" using c4_from_start by blast+
  have e: "csix_many = concat (map cexpand (CCorrupt 2 # tl c4))"
    unfolding csix_many_def by (rule arg_cong[where f="\<lambda>l. concat (map cexpand l)", OF s(1)])
  have keep: "\<And>e e'. \<not> ccorrupt_ev e \<Longrightarrow> e' \<in> set (cexpand e) \<Longrightarrow> \<not> ccorrupt_ev e'"
    by (case_tac e; auto)
  have "csix_many = map CCorrupt (ids 2) @ concat (map cexpand (tl c4))"
    unfolding e by (simp add: concat_singletons)
  moreover have "\<forall>e \<in> set (concat (map cexpand (tl c4))). \<not> ccorrupt_ev e"
    using s(2) keep by fastforce
  ultimately show ?thesis by blast
qed

lemma csix_reach_general: "execution.reach tinit (cstep N ones f False) finalC"
  by (rule crun_reach[OF execution.reach_init csix_runs_general])

lemma cb_outcome: "outcome finalC"
  by (rule outcomeI[OF cb_facts(1-3)])

lemma cb_no_u_decision: "p < N \<Longrightarrow> p \<notin> corr finalC \<Longrightarrow> dec (ps finalC p) \<noteq> Some (r, False)"
  using cbu.cb_agreement[OF csix_reach_general, of p r False 0 5 True] cb_facts(2) by auto

theorem cb_counts:
  "card (by_round finalC r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"
  "card (in_round finalC (precommits finalC) r) = (if r=0 \<or> r=2 then f else if r=4 then 1 else 0)"
  "card (in_round finalC (prevotes finalC) r) =
     (if r \<in> {0,2,4} then 2*f else if r = 1 \<or> r = 3 then f else if r = 5 then 1 else 0)"
proof -
  show "card (by_round finalC r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"
    unfolding cumulative_sets[OF cb_facts(1,3)] by (simp add: sizes[simplified] split: if_splits)
  show "card (in_round finalC (precommits finalC) r) = (if r=0 \<or> r=2 then f else if r=4 then 1 else 0)"
    unfolding precommit_sets[OF cb_facts(1,3)] by (auto simp: sizes[simplified] split: if_splits)
  show "card (in_round finalC (prevotes finalC) r) =
     (if r \<in> {0,2,4} then 2*f else if r = 1 \<or> r = 3 then f else if r = 5 then 1 else 0)"
    unfolding prevote_sets_cb[OF cb_facts(1,4)] by (auto simp: sizes[simplified] split: if_splits)
qed

theorem cb_table1_rows:
  "card (corr finalC \<union> {p. p < N \<and> (\<exists>r. (p, r, Some False) \<in> precommits finalC)}) = 3*f+1"
  "card (corr finalC \<union> in_round finalC (prevotes finalC) 0) = 3*f"
  "card (corr finalC \<union> in_round finalC (prevotes finalC) r) \<le> 3*f"
  "card (corr finalC \<union> in_round finalC (precommits finalC) 0) = 2*f"
  "card (corr finalC \<union> in_round finalC (precommits finalC) r) \<le> 2*f"
  "card (corr finalC \<union> {p. p < N \<and> p \<notin> corr finalC \<and> (\<exists>r. dec (ps finalC p) = Some (r, False))}) = f"
  using rows_precommit[OF cb_facts(1,3)] rows_prevote_cb[OF cb_facts(1,4)]
    row_decision[OF cb_facts(1) cb_no_u_decision] by blast+

end

section \<open>The four executions, for every f \<ge> 1\<close>

text \<open>Stated as the four-validator theorem \<open>round_free_binding_exposes_all\<close> of
  \<open>Tendermint_Model\<close> is, with 3f+1 for 4 and f for 1. False is u and True is w.
  In the first three the list of events begins with the corruption of f distinct
  validators and no later event corrupts anyone. The relations are those of the
  session: \<open>tstep\<close>, \<open>cstep\<close> and \<open>astep\<close>, the last with the proposer of round r the
  validator r mod (3f+1) and every block valid.\<close>

theorem round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "\<exists>es (st :: bool tstate). run f True tinit es = Some st
     \<and> (\<exists>Z rest. es = map Corrupt Z @ rest \<and> distinct Z \<and> set Z = corr st \<and> (\<forall>e \<in> set rest. \<not> corrupt_ev e))
     \<and> execution.reach tinit (tstep f False) st
     \<and> corr st \<subseteq> {..<3*f+1} \<and> card (corr st) = f
     \<and> (\<exists>i r. i < 3*f+1 \<and> i \<notin> corr st \<and> dec (ps st i) = Some (r, True))
     \<and> (\<forall>j < 3*f+1. j \<notin> corr st \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits st))
     \<and> {j. j < 3*f+1 \<and> (j \<in> corr st \<or> (\<exists>r. (j, r, Some False) \<in> precommits st))} = {..<3*f+1}"
proof -
  interpret copies f by unfold_locales (rule assms)
  obtain rest where r: "strict_many = map Corrupt (ids 2) @ rest" "\<forall>e \<in> set rest. \<not> corrupt_ev e"
    using strict_from_start by blast
  have o: "outcome finalS" using strict_outcome by blast
  show ?thesis
  proof (intro exI conjI)
    show "run f True tinit strict_many = Some finalS" by (rule six_runs_every_f)
    show "strict_many = map Corrupt (ids 2) @ rest" "distinct (ids 2)" "set (ids 2) = corr finalS"
      "\<forall>e \<in> set rest. \<not> corrupt_ev e" using r strict_facts(1) by simp_all
    show "execution.reach tinit (tstep f False) finalS" by (rule six_reach_every_f)
    show "corr finalS \<subseteq> {..<3*f+1}" "card (corr finalS) = f" using o by (simp_all add: outcome_def)
    show "0 < 3*f+1" "0 \<notin> corr finalS" "dec (ps finalS 0) = Some (5, True)" using o by (simp_all add: outcome_def)
    show "\<forall>j < 3*f+1. j \<notin> corr finalS \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits finalS)"
      using o by (simp add: outcome_def)
    show "{j. j < 3*f+1 \<and> (j \<in> corr finalS \<or> (\<exists>r. (j, r, Some False) \<in> precommits finalS))} = {..<3*f+1}"
      using o by (auto simp: outcome_def)
  qed
qed

theorem cb_round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "\<exists>es (st :: bool tstate). crun (3*f+1) (\<lambda>_. 1) f True tinit es = Some st
     \<and> (\<exists>Z rest. es = map CCorrupt Z @ rest \<and> distinct Z \<and> set Z = corr st \<and> (\<forall>e \<in> set rest. \<not> ccorrupt_ev e))
     \<and> execution.reach tinit (cstep (3*f+1) (\<lambda>_. 1) f False) st
     \<and> corr st \<subseteq> {..<3*f+1} \<and> card (corr st) = f
     \<and> (\<exists>i r. i < 3*f+1 \<and> i \<notin> corr st \<and> dec (ps st i) = Some (r, True))
     \<and> (\<forall>j < 3*f+1. j \<notin> corr st \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits st))
     \<and> {j. j < 3*f+1 \<and> (j \<in> corr st \<or> (\<exists>r. (j, r, Some False) \<in> precommits st))} = {..<3*f+1}"
proof -
  interpret copies f by unfold_locales (rule assms)
  obtain rest where r: "csix_many = map CCorrupt (ids 2) @ rest" "\<forall>e \<in> set rest. \<not> ccorrupt_ev e"
    using cb_from_start by blast
  have o: "outcome finalC" by (rule cb_outcome)
  show ?thesis
  proof (intro exI conjI)
    show "crun (3*f+1) (\<lambda>_. 1) f True tinit csix_many = Some finalC" by (rule csix_runs_general)
    show "csix_many = map CCorrupt (ids 2) @ rest" "distinct (ids 2)" "set (ids 2) = corr finalC"
      "\<forall>e \<in> set rest. \<not> ccorrupt_ev e" using r cb_facts(1) by simp_all
    show "execution.reach tinit (cstep (3*f+1) (\<lambda>_. 1) f False) finalC" by (rule csix_reach_general)
    show "corr finalC \<subseteq> {..<3*f+1}" "card (corr finalC) = f" using o by (simp_all add: outcome_def)
    show "0 < 3*f+1" "0 \<notin> corr finalC" "dec (ps finalC 0) = Some (5, True)" using o by (simp_all add: outcome_def)
    show "\<forall>j < 3*f+1. j \<notin> corr finalC \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits finalC)"
      using o by (simp add: outcome_def)
    show "{j. j < 3*f+1 \<and> (j \<in> corr finalC \<or> (\<exists>r. (j, r, Some False) \<in> precommits finalC))} = {..<3*f+1}"
      using o by (auto simp: outcome_def)
  qed
qed

theorem alg1_round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "\<exists>es (st :: bool astate).
       arun (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True) ainit es = Some st
     \<and> (\<exists>Z rest. es = map ACorrupt Z @ rest \<and> distinct Z \<and> set Z = a_corr st \<and> (\<forall>e \<in> set rest. \<not> acorrupt_ev e))
     \<and> execution.reach ainit (astep (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True)) st
     \<and> a_corr st \<subseteq> {..<3*f+1} \<and> card (a_corr st) = f
     \<and> (\<exists>i r. i < 3*f+1 \<and> i \<notin> a_corr st \<and> l_decision (a_procs st i) = Some (r, True))
     \<and> (\<forall>j < 3*f+1. j \<notin> a_corr st \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> a_pc st))
     \<and> {j. j < 3*f+1 \<and> (j \<in> a_corr st \<or> (\<exists>r. (j, r, Some False) \<in> a_pc st))} = {..<3*f+1}"
proof -
  interpret copies f by unfold_locales (rule assms)
  obtain rest where r: "ssix_many = map ACorrupt (ids 2) @ rest" "\<forall>e \<in> set rest. \<not> acorrupt_ev e"
    using ssix_many_from_start by blast
  have o: "outcome finalA" by (rule static_outcome)
  then have o': "card (a_corr static_final) = f" "0 \<notin> a_corr static_final"
    "l_decision (a_procs static_final 0) = Some (5, True)"
    "\<forall>j < 3*f+1. j \<notin> a_corr static_final \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> a_pc static_final)"
    by (simp_all add: outcome_def aabs_def absl_def)
  show ?thesis
  proof (intro exI conjI)
    show "arun (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True) ainit ssix_many = Some static_final"
      by (rule alg1_static_runs_general)
    show "ssix_many = map ACorrupt (ids 2) @ rest" "distinct (ids 2)" "set (ids 2) = a_corr static_final"
      "\<forall>e \<in> set rest. \<not> acorrupt_ev e" using r alg1_static_agrees(1) by simp_all
    show "execution.reach ainit (astep (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True)) static_final"
      by (rule alg1_static_reach)
    show "a_corr static_final \<subseteq> {..<3*f+1}" using o by (simp add: outcome_def aabs_def)
    show "card (a_corr static_final) = f" "0 < 3*f+1" "0 \<notin> a_corr static_final"
      "l_decision (a_procs static_final 0) = Some (5, True)"
      "\<forall>j < 3*f+1. j \<notin> a_corr static_final \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> a_pc static_final)"
      using o' by simp_all
    show "{j. j < 3*f+1 \<and> (j \<in> a_corr static_final \<or> (\<exists>r. (j, r, Some False) \<in> a_pc static_final))} = {..<3*f+1}"
      using o'(4) by auto
  qed
qed

theorem alg1_adaptive_round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "\<exists>es (st :: bool astate).
       arun (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True) ainit es = Some st
     \<and> execution.reach ainit (astep (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True)) st
     \<and> a_corr st \<subseteq> {..<3*f+1} \<and> card (a_corr st) = f
     \<and> (\<exists>i r. i < 3*f+1 \<and> i \<notin> a_corr st \<and> l_decision (a_procs st i) = Some (r, True))
     \<and> (\<forall>j < 3*f+1. j \<notin> a_corr st \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> a_pc st))
     \<and> {j. j < 3*f+1 \<and> (j \<in> a_corr st \<or> (\<exists>r. (j, r, Some False) \<in> a_pc st))} = {..<3*f+1}"
proof -
  interpret copies f by unfold_locales (rule assms)
  have o: "outcome finalT" by (rule adaptive_outcome)
  then have o': "card (a_corr many_final) = f" "0 \<notin> a_corr many_final"
    "l_decision (a_procs many_final 0) = Some (5, True)"
    "\<forall>j < 3*f+1. j \<notin> a_corr many_final \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> a_pc many_final)"
    by (simp_all add: outcome_def aabs_def absl_def)
  show ?thesis
  proof (intro exI conjI)
    show "arun (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True) ainit asix_many = Some many_final"
      by (rule alg1_adaptive_runs_general)
    show "execution.reach ainit (astep (3*f+1) (\<lambda>_. 1) f (\<lambda>r. r mod (3*f+1)) (\<lambda>_. True)) many_final"
      by (rule alg1_adaptive_reach)
    show "a_corr many_final \<subseteq> {..<3*f+1}" using o by (simp add: outcome_def aabs_def)
    show "card (a_corr many_final) = f" "0 < 3*f+1" "0 \<notin> a_corr many_final"
      "l_decision (a_procs many_final 0) = Some (5, True)"
      "\<forall>j < 3*f+1. j \<notin> a_corr many_final \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> a_pc many_final)"
      using o' by simp_all
    show "{j. j < 3*f+1 \<and> (j \<in> a_corr many_final \<or> (\<exists>r. (j, r, Some False) \<in> a_pc many_final))} = {..<3*f+1}"
      using o'(4) by auto
  qed
qed

end
