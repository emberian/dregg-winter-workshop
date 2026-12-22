theory Runs_Strict
  imports Runs_Csix
begin

section \<open>The original Tendermint list with the last two seats exchanged\<close>

fun strictW :: "nat \<Rightarrow> nat \<Rightarrow> bool tstate \<Rightarrow> bool event list \<Rightarrow> bool tstate option" where
  "strictW n f s [] = Some s"
| "strictW n f s (e#es) =
    (case wtstep n ones f True s e of None \<Rightarrow> None | Some t \<Rightarrow> strictW n f t es)"

lemma wrun_app: "strictW n f s xs = Some t \<Longrightarrow> strictW n f t ys = Some u \<Longrightarrow>
   strictW n f s (xs @ ys) = Some u"
  by (induction xs arbitrary: s; auto split: option.splits)

context copies
begin

abbreviation bigW where "bigW \<equiv> strictW N f"

lemma wbatch:
  assumes "F {} = s" "F (G i) = t"
    "\<And>p B. p \<in> G i \<Longrightarrow> B \<subseteq> G i \<Longrightarrow> p \<notin> B \<Longrightarrow> bigW (F B) (es p) = Some (F (insert p B))"
  shows "bigW s (concat (map es (ids i))) = Some t"
  by (rule batch[where F=F and D="G i", OF _ wrun_app _ _ assms]; simp)

lemma qv_spread: "qvotes 4 ones 1 M r x \<Longrightarrow> qvotes N ones f (spread B y (copies_of M)) r x"
  by (rule qvotes_mono[OF _ qv]; auto simp: spread_def)
lemma lift_WPrevote:
  "wtstep 4 ones 1 True s (Prevote i v b) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [Prevote p v b]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 1\<rparr>) (ps (tcopy s)),
      prevotes := spread B (rnd (ps s i),Some v) (prevotes (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm option.splits intro: lift_intros qv_spread[simplified]; blast intro: lift_intros qv_spread[simplified])

lemma lift_WPrevoteNil:
  "wtstep 4 ones 1 True s (PrevoteNil i) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [PrevoteNil p]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 1\<rparr>) (ps (tcopy s)),
      prevotes := spread B (rnd (ps s i),None) (prevotes (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WPrecommit:
  "wtstep 4 ones 1 True s (Precommit i v) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [Precommit p v]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps s i))\<rparr>) (ps (tcopy s)),
      precommits := spread B (rnd (ps s i),Some v) (precommits (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WPrecommitNil:
  "wtstep 4 ones 1 True s (PrecommitNil i) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [PrecommitNil p]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 2\<rparr>) (ps (tcopy s)),
      precommits := spread B (rnd (ps s i),None) (precommits (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WDecide:
  "wtstep 4 ones 1 True s (Decide i r v) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [Decide p r v]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>dec := Some (r,v)\<rparr>) (ps (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WNextRound:
  "wtstep 4 ones 1 True s (NextRound i r) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [NextRound p r]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>rnd := r, stp := 0\<rparr>) (ps (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WCorrupt:
  "wtstep 4 ones 1 True s (Corrupt i) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [Corrupt p]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>corr := B \<union> corr (tcopy s)\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WByzPrevote:
  "wtstep 4 ones 1 True s (ByzPrevote i r x) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [ByzPrevote p r x]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>prevotes := spread B (r,x) (prevotes (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_WByzPrecommit:
  "wtstep 4 ones 1 True s (ByzPrecommit i r x) = Some t \<Longrightarrow>
   bigW (tcopy s) (concat (map (\<lambda>p. [ByzPrecommit p r x]) (ids i))) = Some (tcopy t)"
  apply (rule wbatch[where F="\<lambda>B. (tcopy s)\<lparr>precommits := spread B (r,x) (precommits (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

end

fun wlabel :: "bool event \<Rightarrow> bool event" where
  "wlabel (Prevote i v b) = Prevote (swap23 i) v b"
| "wlabel (PrevoteNil i) = PrevoteNil (swap23 i)"
| "wlabel (Precommit i v) = Precommit (swap23 i) v"
| "wlabel (PrecommitNil i) = PrecommitNil (swap23 i)"
| "wlabel (Decide i r v) = Decide (swap23 i) r v"
| "wlabel (NextRound i r) = NextRound (swap23 i) r"
| "wlabel (Corrupt i) = Corrupt (swap23 i)"
| "wlabel (ByzPrevote i r x) = ByzPrevote (swap23 i) r x"
| "wlabel (ByzPrecommit i r x) = ByzPrecommit (swap23 i) r x"

definition w4 where "w4 = map wlabel six_rounds"
definition wfinal4 where "wfinal4 = the (strictW 4 1 tinit w4)"

schematic_goal w4_eval: "strictW 4 1 tinit w4 = Some ?s"
  by (simp add: w4_def six_rounds_def next_all_def tinit_def setp_def
       qany_def qvotes_def quorum_def total_unit[simplified] count4[simplified] voters_def
       any_ins any_empty sort_upd; rule refl)

lemma w4_runs: "strictW 4 1 tinit w4 = Some wfinal4"
  by (simp only: wfinal4_def w4_eval option.sel)

lemma w4_facts:
  "corr wfinal4 = {2}" "dec (ps wfinal4 0) = Some (5,True)"
  "marks {2} (precommits wfinal4) = losing_pc"
  unfolding wfinal4_def w4_eval by (simp_all add: mark_simps losing_pc_def numeral_2_eq_2)

context copies
begin

fun wexpand :: "bool event \<Rightarrow> bool event list" where
  "wexpand (Prevote i v b) = concat (map (\<lambda>p. [Prevote p v b]) (ids i))"
| "wexpand (PrevoteNil i) = concat (map (\<lambda>p. [PrevoteNil p]) (ids i))"
| "wexpand (Precommit i v) = concat (map (\<lambda>p. [Precommit p v]) (ids i))"
| "wexpand (PrecommitNil i) = concat (map (\<lambda>p. [PrecommitNil p]) (ids i))"
| "wexpand (Decide i r v) = concat (map (\<lambda>p. [Decide p r v]) (ids i))"
| "wexpand (NextRound i r) = concat (map (\<lambda>p. [NextRound p r]) (ids i))"
| "wexpand (Corrupt i) = concat (map (\<lambda>p. [Corrupt p]) (ids i))"
| "wexpand (ByzPrevote i r x) = concat (map (\<lambda>p. [ByzPrevote p r x]) (ids i))"
| "wexpand (ByzPrecommit i r x) = concat (map (\<lambda>p. [ByzPrecommit p r x]) (ids i))"

lemma wexpand_step:
  "wtstep 4 ones 1 True s e = Some t \<Longrightarrow> bigW (tcopy s) (wexpand e) = Some (tcopy t)"
  by (cases e; simp only: wexpand.simps; blast intro: lift_WPrevote lift_WPrevoteNil lift_WPrecommit lift_WPrecommitNil lift_WDecide lift_WNextRound lift_WCorrupt lift_WByzPrevote lift_WByzPrecommit)

lemma wexpand_run:
  "strictW 4 1 s es = Some t \<Longrightarrow>
    bigW (tcopy s) (concat (map wexpand es)) = Some (tcopy t)"
proof (induction es arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  then obtain m where h: "wtstep 4 ones 1 True s e = Some m"
     "strictW 4 1 m es = Some t" by (auto split: option.splits)
  show ?case using wrun_app[OF wexpand_step[OF h(1)] Cons.IH[OF h(2)]] by simp
qed

definition strict_many where "strict_many = concat (map wexpand w4)"
theorem strict_runs_general: "bigW tinit strict_many = Some (tcopy wfinal4)"
  using wexpand_run[OF w4_runs] by (simp add: strict_many_def tcopy_init)

end
end
