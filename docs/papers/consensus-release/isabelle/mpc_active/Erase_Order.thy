theory Erase_Order
  imports Main
begin

text \<open>
  The ordering that \<open>Adaptive_Core\<close> and \<open>Attempts\<close> need, from a synchrony bound.

  The simulation argument needs: every honest party has erased before any honest share of the
  public vector is visible to anyone. In the models the opening is one atomic step. A rule for
  one party at a time (erase when you see the check round final, then post) does not give this
  ordering; the second lemma is a schedule that follows that rule and breaks it. The
  simulation in the protocol crate has the ordering only because it erases all honest parties
  in one step.

  The assumption stated here: the check round is final at time T; every honest party has
  erased by T + \<Delta> (it sees finality within the synchrony bound \<Delta> and erases at once); no
  honest party's share is visible before T + \<Delta> has passed (it posts only \<Delta> after finality).
  Time is a natural number. A party corrupted at time t gives up its whole pre-opening state
  iff t is before its erasure; a share posted at time s is visible from s on.
\<close>

locale erase_timing =
  fixes T :: nat
    and \<Delta> :: nat
    and H :: "'p set"
    and erased :: "'p \<Rightarrow> nat"
    and posted :: "'p \<Rightarrow> nat"
  assumes erase_by: "p \<in> H \<Longrightarrow> erased p \<le> T + \<Delta>"
    and post_after: "p \<in> H \<Longrightarrow> T + \<Delta> < posted p"
begin

definition visible :: "nat \<Rightarrow> bool" where
  "visible t \<longleftrightarrow> (\<exists>q\<in>H. posted q \<le> t)"

definition full_state :: "'p \<Rightarrow> nat \<Rightarrow> bool" where
  "full_state p t \<longleftrightarrow> t < erased p"

theorem erased_before_any_share:
  assumes "p \<in> H" "q \<in> H"
  shows "erased p < posted q"
  using erase_by[OF assms(1)] post_after[OF assms(2)] by simp

text \<open>Once any honest share is visible, corrupting an honest party yields its kept share only.
  So the time T + \<Delta> is the atomic opening of the models: corruptions up to it see views,
  corruptions after it see kept shares, and no share is visible before it.\<close>

theorem no_full_state_once_visible:
  assumes "p \<in> H" "visible t"
  shows "\<not> full_state p t"
proof -
  from assms(2) obtain q where q: "q \<in> H" "posted q \<le> t" unfolding visible_def by blast
  have "erased p < posted q" using assms(1) q(1) by (rule erased_before_any_share)
  then show ?thesis using q(2) by (simp add: full_state_def)
qed

theorem nothing_visible_before_cut: "visible t \<Longrightarrow> T + \<Delta> < t"
proof -
  assume "visible t"
  then obtain q where q: "q \<in> H" "posted q \<le> t" unfolding visible_def by blast
  then show ?thesis using post_after[OF q(1)] by simp
qed

end

text \<open>Erasing when one sees finality and posting afterwards, each party on its own clock, is not
  enough: both parties below erase after T and post after erasing, yet at time T + 1 the
  share of the first is visible while the second still holds its whole state.\<close>

lemma per_party_rule_insufficient:
  "\<exists>(erased :: bool \<Rightarrow> nat) posted. (\<forall>p. T \<le> erased p \<and> erased p < posted p)
      \<and> (\<exists>p q t. posted q \<le> t \<and> t < erased p)"
proof -
  define e :: "bool \<Rightarrow> nat" where "e p = (if p then T else T + 2)" for p
  define po :: "bool \<Rightarrow> nat" where "po p = (if p then T + 1 else T + 3)" for p
  have a: "\<forall>p. T \<le> e p \<and> e p < po p" by (simp add: e_def po_def)
  have b: "po True \<le> T + 1 \<and> T + 1 < e False" by (simp add: e_def po_def)
  show ?thesis by (rule exI[where x=e], rule exI[where x=po]) (use a b in blast)
qed

text \<open>An instance: finality at 10, bound 3, everybody erases at 12 and posts at 14.\<close>

interpretation erase_example: erase_timing 10 3 "UNIV :: bool set" "\<lambda>_. 12" "\<lambda>_. 14"
  by unfold_locales simp_all

end
