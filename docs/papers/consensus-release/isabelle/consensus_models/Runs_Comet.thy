theory Runs_Comet
  imports Runs_Lift
begin

section \<open>Replicating strict CometBFT steps\<close>

context copies
begin

definition tcopy :: "bool tstate \<Rightarrow> bool tstate" where
  "tcopy s = \<lparr>ps = (\<lambda>p. if p < N then ps s (seat p) else ps tinit p),
     prevotes = copies_of (prevotes s), precommits = copies_of (precommits s),
     corr = copyset (corr s)\<rparr>"

lemma tcopy_init: "tcopy tinit = tinit"
  by (simp add: tcopy_def tinit_def cong: if_cong)

lemma corrupt_bound:
  assumes "B \<subseteq> G i" "p \<in> G i" "i < 4" "i \<notin> S" "weight 4 ones (insert i S) \<le> 1"
  shows "weight N ones (insert p (B \<union> copyset S)) \<le> f"
proof -
  have eq: "{q \<in> insert i S. q < 4} = insert i {q \<in> S. q < 4}" using assms(3) by auto
  have "card {q \<in> S. q < 4} = 0" using assms(4,5) unfolding weight_unit eq by simp
  then have a: "{q \<in> S. q < 4} = {}" by simp
  have "copyset S = {}" using a seat_lt unfolding copyset_def by blast
  then have "insert p (B \<union> copyset S) \<subseteq> G i" using assms by auto
  then have "card {q \<in> insert p (B \<union> copyset S). q < N} \<le> card (G i)"
    by (intro card_mono; auto)
  then show ?thesis using sizeG[OF assms(3)] positive unfolding weight_unit by (auto split: if_splits)
qed
lemma qa_spread: "qany 4 ones 1 M r \<Longrightarrow> qany N ones f (spread B x (copies_of M)) r"
  unfolding qany_def apply (erule quorum_mono[OF quorum_copies])
  by (auto simp: senders_def spread_def)

lemmas lift_intros = qv[simplified] qa[simplified] qa_spread[simplified] corrupt_bound[simplified]

lemma lift_CPrevote:
  "cstep 4 ones 1 True s (CPrevote i v) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CPrevote p v]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 1\<rparr>) (ps (tcopy s)),
      prevotes := spread B (rnd (ps s i),Some v) (prevotes (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CPrevoteNil:
  "cstep 4 ones 1 True s (CPrevoteNil i) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CPrevoteNil p]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 1\<rparr>) (ps (tcopy s)),
      prevotes := spread B (rnd (ps s i),None) (prevotes (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CUnlock:
  "cstep 4 ones 1 True s (CUnlock i r x) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CUnlock p r x]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>lockedV := None, lockedR := None\<rparr>) (ps (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CPrecommit:
  "cstep 4 ones 1 True s (CPrecommit i v) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CPrecommit p v]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps s i))\<rparr>) (ps (tcopy s)),
      precommits := spread B (rnd (ps s i),Some v) (precommits (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CPrecommitNil:
  "cstep 4 ones 1 True s (CPrecommitNil i) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CPrecommitNil p]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>stp := 2\<rparr>) (ps (tcopy s)),
      precommits := spread B (rnd (ps s i),None) (precommits (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CDecide:
  "cstep 4 ones 1 True s (CDecide i r v) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CDecide p r v]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>dec := Some (r,v)\<rparr>) (ps (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CNextRound:
  "cstep 4 ones 1 True s (CNextRound i r) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CNextRound p r]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>ps := paint B (\<lambda>_. (ps s i)\<lparr>rnd := r, stp := 0\<rparr>) (ps (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CCorrupt:
  "cstep 4 ones 1 True s (CCorrupt i) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CCorrupt p]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>corr := B \<union> corr (tcopy s)\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CByzPrevote:
  "cstep 4 ones 1 True s (CByzPrevote i r x) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CByzPrevote p r x]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>prevotes := spread B (r,x) (prevotes (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

lemma lift_CByzPrecommit:
  "cstep 4 ones 1 True s (CByzPrecommit i r x) = Some t \<Longrightarrow>
   bigC (tcopy s) (concat (map (\<lambda>p. [CByzPrecommit p r x]) (ids i))) = Some (tcopy t)"
  apply (rule cbatch[where F="\<lambda>B. (tcopy s)\<lparr>precommits := spread B (r,x) (precommits (tcopy s))\<rparr>"])
    apply simp
   apply (auto simp: tcopy_def setp_def paint_def fun_eq_iff split: if_splits)[1]
  by (auto simp: tcopy_def setp_def split: if_split_asm intro: lift_intros; blast intro: lift_intros)

end
end
