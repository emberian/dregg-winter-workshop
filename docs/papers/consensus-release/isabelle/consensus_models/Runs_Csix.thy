theory Runs_Csix
  imports Runs_Comet Runs_Four
begin

section \<open>The original CometBFT list with the last two seats exchanged\<close>

fun swap23 :: "nat \<Rightarrow> nat" where
  "swap23 i = (if i=2 then 3 else if i=3 then 2 else i)"

fun relabel :: "bool cevent \<Rightarrow> bool cevent" where
  "relabel (CPrevote i v) = CPrevote (swap23 i) v"
| "relabel (CPrevoteNil i) = CPrevoteNil (swap23 i)"
| "relabel (CUnlock i r x) = CUnlock (swap23 i) r x"
| "relabel (CPrecommit i v) = CPrecommit (swap23 i) v"
| "relabel (CPrecommitNil i) = CPrecommitNil (swap23 i)"
| "relabel (CDecide i r v) = CDecide (swap23 i) r v"
| "relabel (CNextRound i r) = CNextRound (swap23 i) r"
| "relabel (CCorrupt i) = CCorrupt (swap23 i)"
| "relabel (CByzPrevote i r x) = CByzPrevote (swap23 i) r x"
| "relabel (CByzPrecommit i r x) = CByzPrecommit (swap23 i) r x"
| "relabel (CPrecommitUnlock i x) = CPrecommitUnlock (swap23 i) x"

definition c4 where "c4 = map relabel csix_rounds"
definition cfinal4 where "cfinal4 = the (crun 4 ones 1 True tinit c4)"

schematic_goal c4_eval: "crun 4 ones 1 True tinit c4 = Some ?s"
  by (simp add: c4_def csix_rounds_def cnext_all_def tinit_def setp_def
       qany_def qvotes_def quorum_def total_unit[simplified] count4[simplified] voters_def
       any_ins any_empty sort_upd; rule refl)

lemma c4_runs: "crun 4 ones 1 True tinit c4 = Some cfinal4"
  by (simp only: cfinal4_def c4_eval option.sel)

lemma c4_facts:
  "corr cfinal4 = {2}" "dec (ps cfinal4 0) = Some (5,True)"
  "marks {2} (precommits cfinal4) = losing_pc"
  unfolding cfinal4_def c4_eval by (simp_all add: mark_simps losing_pc_def numeral_2_eq_2)

context copies
begin

fun cexpand :: "bool cevent \<Rightarrow> bool cevent list" where
  "cexpand (CPrevote i v) = concat (map (\<lambda>p. [CPrevote p v]) (ids i))"
| "cexpand (CPrevoteNil i) = concat (map (\<lambda>p. [CPrevoteNil p]) (ids i))"
| "cexpand (CUnlock i r x) = concat (map (\<lambda>p. [CUnlock p r x]) (ids i))"
| "cexpand (CPrecommit i v) = concat (map (\<lambda>p. [CPrecommit p v]) (ids i))"
| "cexpand (CPrecommitNil i) = concat (map (\<lambda>p. [CPrecommitNil p]) (ids i))"
| "cexpand (CDecide i r v) = concat (map (\<lambda>p. [CDecide p r v]) (ids i))"
| "cexpand (CNextRound i r) = concat (map (\<lambda>p. [CNextRound p r]) (ids i))"
| "cexpand (CCorrupt i) = concat (map (\<lambda>p. [CCorrupt p]) (ids i))"
| "cexpand (CByzPrevote i r x) = concat (map (\<lambda>p. [CByzPrevote p r x]) (ids i))"
| "cexpand (CByzPrecommit i r x) = concat (map (\<lambda>p. [CByzPrecommit p r x]) (ids i))"
| "cexpand (CPrecommitUnlock i x) = []"

fun supported :: "bool cevent \<Rightarrow> bool" where
  "supported (CPrecommitUnlock _ _) = False"
| "supported _ = True"

lemma cexpand_step:
  "supported e \<Longrightarrow> cstep 4 ones 1 True s e = Some t \<Longrightarrow> bigC (tcopy s) (cexpand e) = Some (tcopy t)"
  by (cases e; simp only: supported.simps cexpand.simps; blast intro: lift_CPrevote lift_CPrevoteNil lift_CUnlock lift_CPrecommit lift_CPrecommitNil lift_CDecide lift_CNextRound lift_CCorrupt lift_CByzPrevote lift_CByzPrecommit)

lemma cexpand_run:
  "list_all supported es \<Longrightarrow> crun 4 ones 1 True s es = Some t \<Longrightarrow>
    bigC (tcopy s) (concat (map cexpand es)) = Some (tcopy t)"
proof (induction es arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  then obtain m where h: "supported e" "cstep 4 ones 1 True s e = Some m"
     "list_all supported es" "crun 4 ones 1 True m es = Some t" by (auto split: option.splits)
  show ?case using crun_app[OF cexpand_step[OF h(1,2)] Cons.IH[OF h(3,4)]] by simp
qed

definition csix_many where "csix_many = concat (map cexpand c4)"
theorem csix_runs_general: "bigC tinit csix_many = Some (tcopy cfinal4)"
proof -
  have "list_all supported c4" by (simp add: c4_def csix_rounds_def cnext_all_def)
  then show ?thesis using cexpand_run[OF _ c4_runs] by (simp add: csix_many_def tcopy_init)
qed

end
end
