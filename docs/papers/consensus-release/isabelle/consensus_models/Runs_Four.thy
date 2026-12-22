theory Runs_Four
  imports Runs_General
begin

section \<open>Kernel evaluation in six pieces, retaining each boundary state\<close>

lemma count4:
  "weight 4 ones S = (if 0 \<in> S then 1 else 0) + (if 1 \<in> S then 1 else 0) +
       (if 2 \<in> S then 1 else 0) + (if 3 \<in> S then 1 else 0)"
proof -
  have q: "\<And>p::nat. p < 4 \<longleftrightarrow> p=0 \<or> p=1 \<or> p=2 \<or> p=3" by presburger
  have e: "{p \<in> S. p < 4} = (if 0 \<in> S then {0} else {}) \<union>
       (if 1 \<in> S then {1} else {}) \<union> (if 2 \<in> S then {2} else {}) \<union> (if 3 \<in> S then {3} else {})"
    unfolding q
    apply (auto split: if_splits)
    subgoal for x by (cases x; auto)
    done
  show ?thesis unfolding weight_unit e by (simp split: if_splits)
qed

lemma any_ins:
  "p \<in> senders (insert (q,r,x) M) t \<longleftrightarrow> (p=q \<and> r=t) \<or> p \<in> senders M t"
  by (auto simp: senders_def)
lemma any_empty: "senders {} t = {}" by (simp add: senders_def)

lemmas calc4 = asix_rounds_def phase4_def commit4_def vote4_def proposal4_def
  see_pc_def see_pv_def pc4_def pv4_def proof_round_def ainit_def linit_def
  adefs qany_def qvotes_def quorum_def total_unit[simplified] count4[simplified] voters_def any_ins any_empty

lemma sort_upd: "i < (j::nat) \<Longrightarrow> (g(i:=x))(j:=y) = (g(j:=y))(i:=x)"
  by (rule ext; auto)
fun permitted :: "bool astate \<Rightarrow> bool aevent \<Rightarrow> bool" where
  "permitted s (ATimeoutPrecommit i r v) = (r < 5 \<and> r = l_round (a_procs s i))"
| "permitted s (ARule44 _) = False"
| "permitted s (ARule55 _ _ _) = False"
| "permitted s (AByzProposal i r v b) = (r < 6 \<and> rr4 r = i)"
| "permitted s _ = True"

fun check4 :: "bool astate \<Rightarrow> bool aevent list \<Rightarrow> bool astate option" where
  "check4 s [] = Some s"
| "check4 s (e#es) =
    (if permitted s e then (case astep 4 ones 1 rr4 all_valid s e of
       None \<Rightarrow> None | Some t \<Rightarrow> check4 t es) else None)"

lemma check4_app: "check4 s xs = Some t \<Longrightarrow> check4 t ys = Some u \<Longrightarrow> check4 s (xs@ys) = Some u"
  by (induction xs arbitrary: s; auto split: option.splits if_splits)
lemma check4_arun: "check4 s xs = Some t \<Longrightarrow> small_run s xs = Some t"
  by (induction xs arbitrary: s; auto split: option.splits if_splits)

definition start4 where "start4 = map (\<lambda>p. AStart p False) [0,1,2,3]"
definition part0 where "part0 = check4 ainit (start4 @ phase4 0)"
schematic_goal row0: "part0 = Some ?s"
  unfolding part0_def
  by (simp add: calc4 sort_upd start4_def; rule refl)

definition part1 where "part1 = check4 (the part0) (phase4 1)"
schematic_goal row1: "part1 = Some ?s"
  unfolding part1_def row0
  by (simp add: calc4 sort_upd start4_def; rule refl)

definition part2 where "part2 = check4 (the part1) (phase4 2)"
schematic_goal row2: "part2 = Some ?s"
  unfolding part2_def row1
  by (simp add: calc4 sort_upd start4_def; rule refl)

definition part3 where "part3 = check4 (the part2) (phase4 3)"
schematic_goal row3: "part3 = Some ?s"
  unfolding part3_def row2
  by (simp add: calc4 sort_upd start4_def; rule refl)

definition part4 where "part4 = check4 (the part3) (phase4 4)"
schematic_goal row4: "part4 = Some ?s"
  unfolding part4_def row3
  by (simp add: calc4 sort_upd start4_def; rule refl)

definition part5 where "part5 = check4 (the part4) (phase4 5)"
schematic_goal row5: "part5 = Some ?s"
  unfolding part5_def row4
  by (simp add: calc4 sort_upd start4_def; rule refl)

lemma check4_six: "check4 ainit asix_rounds = Some (the part5)"
proof -
  have eq: "asix_rounds = (start4 @ phase4 0) @ phase4 1 @ phase4 2 @ phase4 3 @ phase4 4 @ phase4 5"
    by (simp only: asix_rounds_def start4_def list.map concat.simps append_Nil2 append_assoc)
  show ?thesis unfolding eq
    apply (rule check4_app[where t="the part0"])
     apply (fold part0_def; simp only: row0 option.sel)
    apply (rule check4_app[where t="the part1"])
     apply (fold part1_def; simp only: row1 option.sel)
    apply (rule check4_app[where t="the part2"])
     apply (fold part2_def; simp only: row2 option.sel)
    apply (rule check4_app[where t="the part3"])
     apply (fold part3_def; simp only: row3 option.sel)
    apply (rule check4_app[where t="the part4"])
     apply (fold part4_def; simp only: row4 option.sel)
    by (fold part5_def; simp only: row5 option.sel)
qed

lemma asix_eq: "asix_final = the part5"
  unfolding asix_final_def by (simp only: check4_arun[OF check4_six] option.sel)
lemma asix_runs: "small_run ainit asix_rounds = Some asix_final"
  unfolding asix_eq by (rule check4_arun[OF check4_six])
lemma asix_reach: "execution.reach ainit (astep 4 ones 1 rr4 all_valid) asix_final"
  by (rule arun_reach[OF execution.reach_init asix_runs])

definition marks :: "nat set \<Rightarrow> (nat \<times> nat \<times> bool option) set \<Rightarrow> (nat \<times> nat) set" where
  "marks Z M = {(p,r). p \<notin> Z \<and> (p,r,Some False) \<in> M}"

lemma mark_simps:
  "marks Z {} = {}"
  "marks Z (insert (p,r,x) M) =
    (if p \<notin> Z \<and> x = Some False then insert (p,r) (marks Z M) else marks Z M)"
  by (auto simp: marks_def)

definition losing_pc :: "(nat \<times> nat) set" where
  "losing_pc = {(3,4),(1,2),(0,0)}"

definition losing_pv :: "(nat \<times> nat) set" where
  "losing_pv = {(1,4),(0,4),(1,2),(0,2),(1,0),(0,0)}"

definition history4 :: "bool tstate \<Rightarrow> bool" where
  "history4 s \<longleftrightarrow> corr s = {2} \<and> dec (ps s 0) = Some (5,True) \<and>
      marks {2} (precommits s) = losing_pc \<and> marks {2} (prevotes s) = losing_pv"


lemma asix_facts: "history4 (aabs asix_final)"
  by (simp add: history4_def asix_eq row5 aabs_def absl_def mark_simps losing_pc_def losing_pv_def numeral_2_eq_2)

lemma own4: "r < 6 \<Longrightarrow> (r,odd r,proof_round r) \<in> l_props (a_procs asix_final (rr4 r))"
proof -
  assume "r < 6"
  then have "r=0 \<or> r=1 \<or> r=2 \<or> r=3 \<or> r=4 \<or> r=5" by presburger
  then show ?thesis by (elim disjE; simp add: asix_eq row5 proof_round_def)
qed

lemma asix_length: "length asix_rounds = 299"
  by (simp add: calc4)

section \<open>The list with seat 2 corrupt from the start\<close>

lemmas calc4s = phase4s_def vote4s_def sstart4_def

definition spart0 where "spart0 = check4 ainit (sstart4 @ phase4s 0)"
schematic_goal srow0: "spart0 = Some ?s"
  unfolding spart0_def
  by (simp add: calc4 calc4s sort_upd; rule refl)

definition spart1 where "spart1 = check4 (the spart0) (phase4s 1)"
schematic_goal srow1: "spart1 = Some ?s"
  unfolding spart1_def srow0
  by (simp add: calc4 calc4s sort_upd; rule refl)

definition spart2 where "spart2 = check4 (the spart1) (phase4s 2)"
schematic_goal srow2: "spart2 = Some ?s"
  unfolding spart2_def srow1
  by (simp add: calc4 calc4s sort_upd; rule refl)

definition spart3 where "spart3 = check4 (the spart2) (phase4s 3)"
schematic_goal srow3: "spart3 = Some ?s"
  unfolding spart3_def srow2
  by (simp add: calc4 calc4s sort_upd; rule refl)

definition spart4 where "spart4 = check4 (the spart3) (phase4s 4)"
schematic_goal srow4: "spart4 = Some ?s"
  unfolding spart4_def srow3
  by (simp add: calc4 calc4s sort_upd; rule refl)

definition spart5 where "spart5 = check4 (the spart4) (phase4s 5)"
schematic_goal srow5: "spart5 = Some ?s"
  unfolding spart5_def srow4
  by (simp add: calc4 calc4s sort_upd; rule refl)

lemma check4_ssix: "check4 ainit ssix_rounds = Some (the spart5)"
proof -
  have eq: "ssix_rounds = (sstart4 @ phase4s 0) @ phase4s 1 @ phase4s 2 @ phase4s 3 @ phase4s 4 @ phase4s 5"
    by (simp only: ssix_rounds_def list.map concat.simps append_Nil2 append_assoc)
  show ?thesis unfolding eq
    apply (rule check4_app[where t="the spart0"])
     apply (fold spart0_def; simp only: srow0 option.sel)
    apply (rule check4_app[where t="the spart1"])
     apply (fold spart1_def; simp only: srow1 option.sel)
    apply (rule check4_app[where t="the spart2"])
     apply (fold spart2_def; simp only: srow2 option.sel)
    apply (rule check4_app[where t="the spart3"])
     apply (fold spart3_def; simp only: srow3 option.sel)
    apply (rule check4_app[where t="the spart4"])
     apply (fold spart4_def; simp only: srow4 option.sel)
    by (fold spart5_def; simp only: srow5 option.sel)
qed

lemma ssix_eq: "ssix_final = the spart5"
  unfolding ssix_final_def by (simp only: check4_arun[OF check4_ssix] option.sel)
lemma ssix_runs: "small_run ainit ssix_rounds = Some ssix_final"
  unfolding ssix_eq by (rule check4_arun[OF check4_ssix])
lemma ssix_reach: "execution.reach ainit (astep 4 ones 1 rr4 all_valid) ssix_final"
  by (rule arun_reach[OF execution.reach_init ssix_runs])

lemma ssix_facts: "history4 (aabs ssix_final)"
  by (simp add: history4_def ssix_eq srow5 aabs_def absl_def mark_simps losing_pc_def losing_pv_def numeral_2_eq_2)

text \<open>Every correct proposer has its own proposal in its log. The proposal of
  round 2 was sent by seat 2 while corrupt.\<close>

lemma own4s:
  "r < 6 \<Longrightarrow> r \<noteq> 2 \<Longrightarrow> rr4 r \<notin> a_corr ssix_final \<and> (r,odd r,proof_round r) \<in> l_props (a_procs ssix_final (rr4 r))"
  "2 \<in> a_corr ssix_final" "(2, 2, False, Some 0) \<in> a_props ssix_final"
proof -
  assume "r < 6" "r \<noteq> 2"
  then have "r=0 \<or> r=1 \<or> r=3 \<or> r=4 \<or> r=5" by presburger
  then show "rr4 r \<notin> a_corr ssix_final \<and> (r,odd r,proof_round r) \<in> l_props (a_procs ssix_final (rr4 r))"
    by (elim disjE; simp add: ssix_eq srow5 proof_round_def)
next
  show "2 \<in> a_corr ssix_final" "(2, 2, False, Some 0) \<in> a_props ssix_final"
    by (simp_all add: ssix_eq srow5)
qed

text \<open>The first event corrupts seat 2, and no later event corrupts anyone.\<close>

lemma ssix_from_start: "ssix_rounds = ACorrupt 2 # tl ssix_rounds \<and> (\<forall>e \<in> set (tl ssix_rounds). \<not> acorrupt_ev e)"
  by (simp add: ssix_rounds_def calc4 calc4s)

lemma ssix_length: "length ssix_rounds = 273"
  by (simp add: ssix_rounds_def calc4 calc4s)

end
