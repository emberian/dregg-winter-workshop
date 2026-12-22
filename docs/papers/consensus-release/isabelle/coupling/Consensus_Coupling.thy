theory Consensus_Coupling
  imports Main
begin

text \<open>
  The release theorem of session Threshold_MLKEM_Release assumes that at most d shares of the
  challenge slot are ever opened. This theory derives that bound from a release rule over an
  abstract BFT execution model.

  The model is a transition system driven entirely by the adversary: every event (a message
  delivery, a timeout, a Byzantine message, a corruption) is chosen by it, and a step is either
  enabled or not. There is no clock and no bound on message delay, so every schedule an
  adversary can produce before or after GST is a path of the system. Only safety properties
  are assumed.
\<close>

section \<open>Executions\<close>

locale execution =
  fixes init :: 'st
    and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
begin

inductive reach :: "'st \<Rightarrow> bool" where
  reach_init: "reach init"
| reach_step: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> reach st'"

inductive later :: "'st \<Rightarrow> 'st \<Rightarrow> bool" where
  later_refl: "later st st"
| later_step: "\<lbrakk> later st st'; step st' e = Some st'' \<rbrakk> \<Longrightarrow> later st st''"

lemma reach_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> reach st'"
  by (induction rule: later.induct) (auto intro: reach_step)

end

section \<open>BFT model: 3f+1 parties, at most f corrupted, agreement\<close>

text \<open>
  \<open>corrupted st\<close> is the set of parties corrupted so far (corruption is adaptive: it is an event).
  \<open>decided st i\<close> is the set of slots party i has decided while honest; a slot is whatever the
  protocol decides on (an outcome at a height, or a round and a block at a height).
  \<open>conflict\<close> says when two slots cannot both be decided (same height, different outcome).
  \<open>agreement\<close> is the safety property: no two conflicting decisions, counting every decision
  that was taken by a party that was honest when it took it.
\<close>

locale bft = execution init step
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes f :: nat
    and corrupted :: "'st \<Rightarrow> nat set"
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict :: "'slot \<Rightarrow> 'slot \<Rightarrow> bool"
  assumes corrupted_bound: "reach st \<Longrightarrow> corrupted st \<subseteq> {..<3 * f + 1} \<and> card (corrupted st) \<le> f"
    and corrupted_mono: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and decided_stable: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> decided st i \<subseteq> decided st' i"
    and agreement: "\<lbrakk> reach st; s \<in> decided st i; s' \<in> decided st j \<rbrakk> \<Longrightarrow> \<not> conflict s s'"
begin

abbreviation n :: nat where "n \<equiv> 3 * f + 1"

lemma decided_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> decided st i \<subseteq> decided st' i"
proof (induction rule: later.induct)
  case (later_step st st' e st'')
  then show ?case using decided_stable[of st' e st'' i] reach_later[of st st'] by blast
qed simp

lemma corrupted_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
proof (induction rule: later.induct)
  case (later_step st st' e st'')
  then show ?case using corrupted_mono[of st' e st''] reach_later[of st st'] by blast
qed simp

lemma finite_corrupted: "reach st \<Longrightarrow> finite (corrupted st)"
  using corrupted_bound[of st] by (auto intro: finite_subset)

end

section \<open>Release rules\<close>

text \<open>\<open>shared st\<close> is the set of pairs (j, s) such that party j, while honest, has sent its
  share of slot s. \<open>exposed st s\<close> is the set of parties whose share of s the adversary holds.\<close>

locale bft_release = bft init step f corrupted decided conflict
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and f corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set" and conflict +
  fixes shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
  assumes shared_mono: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> shared st \<subseteq> shared st'"
begin

definition exposed :: "'st \<Rightarrow> 'slot \<Rightarrow> nat set" where
  "exposed st s = {j. j < n \<and> (j \<in> corrupted st \<or> (j, s) \<in> shared st)}"

definition honest_shares :: "'st \<Rightarrow> 'slot \<Rightarrow> nat set" where
  "honest_shares st s = {j. j < n \<and> j \<notin> corrupted st \<and> (j, s) \<in> shared st}"

lemma exposed_split: "exposed st s = (corrupted st \<inter> {..<n}) \<union> honest_shares st s"
  by (auto simp add: exposed_def honest_shares_def)

lemma card_exposed_le:
  assumes "reach st"
  shows "card (exposed st s) \<le> f + card (honest_shares st s)"
proof -
  have fin: "finite (corrupted st \<inter> {..<n})" "finite (honest_shares st s)"
    by (auto simp add: honest_shares_def)
  have "card (exposed st s) \<le> card (corrupted st \<inter> {..<n}) + card (honest_shares st s)"
    unfolding exposed_split by (rule card_Un_le)
  moreover have "card (corrupted st \<inter> {..<n}) \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF assms] in auto)
  ultimately show ?thesis using corrupted_bound[OF assms] by linarith
qed

text \<open>What the adversary holds only grows: corruption is permanent and a sent share stays sent.\<close>

lemma shared_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> shared st \<subseteq> shared st'"
proof (induction rule: later.induct)
  case (later_step st st' e st'')
  then show ?case using shared_mono[of st' e st''] reach_later[of st st'] by blast
qed simp

lemma exposed_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> exposed st s \<subseteq> exposed st' s"
  using corrupted_later[of st st'] shared_later[of st st'] by (auto simp add: exposed_def)

lemma finite_exposed: "finite (exposed st s)"
  by (simp add: exposed_def)

end

subsection \<open>Rule (a): release only after local decision\<close>

locale release_after_decision = bft_release +
  assumes rule_a: "\<lbrakk> reach st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> s \<in> decided st j"
begin

text \<open>While no party has decided s, no honest share of s exists, so the adversary holds at
  most its own f shares. No consensus property is used.\<close>

theorem undecided_sealed:
  assumes "reach st" "\<forall>j. s \<notin> decided st j"
  shows "honest_shares st s = {}" and "card (exposed st s) \<le> f"
proof -
  show e: "honest_shares st s = {}"
    using assms rule_a[OF assms(1)] by (auto simp add: honest_shares_def)
  show "card (exposed st s) \<le> f"
    using card_exposed_le[OF assms(1), of s] e by simp
qed

text \<open>Once a conflicting slot has been decided by a party that was honest at the time, s is
  never decided, and no honest share of s is ever released, in every later state. This is
  where agreement is used.\<close>

theorem conflicting_decision_seals:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'" "later st st'"
  shows "\<forall>j. s \<notin> decided st' j" and "honest_shares st' s = {}" and "card (exposed st' s) \<le> f"
proof -
  have r: "reach st'" using assms(4,1) by (rule reach_later)
  have d: "s' \<in> decided st' i" using decided_later[OF assms(4,1), of i] assms(2) by blast
  show u: "\<forall>j. s \<notin> decided st' j" using agreement[OF r _ d] assms(3) by blast
  show "honest_shares st' s = {}" "card (exposed st' s) \<le> f"
    using undecided_sealed[OF r u] by simp_all
qed

end

subsection \<open>Rule (b): the share rides on a locked vote, bound to the decision unit\<close>

text \<open>
  \<open>lvoted st\<close> is the set of pairs (j, s) such that party j, while honest, has cast its locked
  vote for the binding s (a Tendermint precommit for a round and a block; a HotStuff-2 second
  vote; an Aptos order vote). The locking property: when more than f parties that are honest in
  st have cast a locked vote for s, no conflicting slot has been decided. The rule lets an
  honest party send its share of s with its locked vote for s, or after deciding s (slow path).
\<close>

locale release_on_locked_vote = bft_release init step f corrupted decided conflict shared
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and f corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set" and conflict shared +
  fixes lvoted :: "'st \<Rightarrow> (nat \<times> 'slot) set"
  assumes locking: "\<lbrakk> reach st; f < card {j. j < n \<and> j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}; s' \<in> decided st i \<rbrakk>
      \<Longrightarrow> \<not> conflict s s'"
    and rule_b: "\<lbrakk> reach st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> (j, s) \<in> lvoted st \<or> s \<in> decided st j"
begin

text \<open>If a slot conflicting with s has been decided, at most f honest parties have released
  their share of s, so the adversary holds at most 2f shares of s: below a threshold of 2f+1.\<close>

theorem locked_vote_exposure:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'"
  shows "card (honest_shares st s) \<le> f" and "card (exposed st s) \<le> 2 * f"
proof -
  let ?L = "{j. j < n \<and> j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}"
  have nd: "s \<notin> decided st j" for j using agreement[OF assms(1) _ assms(2)] assms(3) by blast
  have sub: "honest_shares st s \<subseteq> ?L"
    using rule_b[OF assms(1)] nd by (auto simp add: honest_shares_def)
  have "card ?L \<le> f" using locking[OF assms(1) _ assms(2), of s] assms(3) by (meson not_le)
  moreover have "card (honest_shares st s) \<le> card ?L" by (rule card_mono) (use sub in auto)
  ultimately show h: "card (honest_shares st s) \<le> f" by linarith
  show "card (exposed st s) \<le> 2 * f" using card_exposed_le[OF assms(1), of s] h by linarith
qed

text \<open>The same in every later state: decisions are stable.\<close>

corollary locked_vote_exposure_later:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'" "later st st'"
  shows "card (honest_shares st' s) \<le> f" and "card (exposed st' s) \<le> 2 * f"
proof -
  have r: "reach st'" using assms(4,1) by (rule reach_later)
  have d: "s' \<in> decided st' i" using decided_later[OF assms(4,1), of i] assms(2) by blast
  show "card (honest_shares st' s) \<le> f" "card (exposed st' s) \<le> 2 * f"
    using locked_vote_exposure[OF r d assms(3)] by simp_all
qed

text \<open>
  Read the other way: once the adversary holds 2f+1 shares of a binding s, no slot that
  conflicts with s is decided, in that state or in any later one. The locking property is
  about one state and counts the parties honest in that state; it does not say this by itself,
  because parties that cast a locked vote for s may be corrupted afterwards. The statement
  holds because the set of exposed shares only grows, so the count of \<open>locked_vote_exposure\<close>
  applies again in every later state: of 2f+1 exposed shares at most f are those of parties
  corrupted by then, whenever "then" is.
\<close>

theorem exposed_binding_cannot_lose:
  assumes "reach st" "2 * f < card (exposed st s)" "later st st'" "s' \<in> decided st' i"
  shows "\<not> conflict s s'"
proof
  assume c: "conflict s s'"
  have r: "reach st'" using assms(3,1) by (rule reach_later)
  have "card (exposed st s) \<le> card (exposed st' s)"
    by (rule card_mono) (rule finite_exposed, rule exposed_later[OF assms(3,1)])
  moreover have "card (exposed st' s) \<le> 2 * f" using r assms(4) c by (rule locked_vote_exposure(2))
  ultimately show False using assms(2) by linarith
qed

end

end
