theory Weighted
  imports Consensus_Coupling.Consensus_Coupling
begin

text \<open>
  The locales of \<open>Consensus_Coupling\<close> fix n = 3f+1 parties of equal weight. Here the same
  statements are proved for parties 0..n-1 with voting power \<open>wt p\<close>, a bound F on the
  corrupted power with 3F below the total, and quorums of power at least total - F. With unit
  weights this is any n \<ge> 3f+1 with quorums of n - f parties; with F the largest value allowed
  it is "more than two thirds of the total power" (\<open>quorum_two_thirds\<close>).

  The parameters are indexed by the slot, so that a chain whose validator set changes from
  height to height is one instance (\<open>heights\<close> below).
\<close>

section \<open>Weighted quorums\<close>

definition weight :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat set \<Rightarrow> nat" where
  "weight n wt S = sum wt (Set.filter (\<lambda>p. p < n) S)"

definition total :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "total n wt = sum wt {..<n}"

definition quorum :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> bool" where
  "quorum n wt F S \<longleftrightarrow> total n wt \<le> weight n wt S + F"

lemma total_code [code]: "total n wt = sum_list (map wt [0..<n])"
  by (simp add: total_def interv_sum_list_conv_sum_set_nat lessThan_atLeast0)

lemma weight_alt: "weight n wt S = sum wt {p \<in> S. p < n}"
proof -
  have "Set.filter (\<lambda>p. p < n) S = {p \<in> S. p < n}" by auto
  then show ?thesis by (simp add: weight_def)
qed

lemma weight_restrict: "weight n wt {p \<in> S. p < n} = weight n wt S"
  by (simp add: weight_alt)

lemma weight_mono: "S \<subseteq> T \<Longrightarrow> weight n wt S \<le> weight n wt T"
  unfolding weight_alt by (rule sum_mono2) auto

lemma weight_Un_le: "weight n wt (S \<union> T) \<le> weight n wt S + weight n wt T"
proof -
  have "{p \<in> S \<union> T. p < n} = {p \<in> S. p < n} \<union> {p \<in> T. p < n}" by auto
  then show ?thesis unfolding weight_alt by (simp add: sum_Un_nat)
qed

lemma weight_disjoint:
  assumes "\<And>p. p < n \<Longrightarrow> p \<in> S \<Longrightarrow> p \<notin> T"
  shows "weight n wt (S \<union> T) = weight n wt S + weight n wt T"
proof -
  have "{p \<in> S \<union> T. p < n} = {p \<in> S. p < n} \<union> {p \<in> T. p < n}" by auto
  moreover have "{p \<in> S. p < n} \<inter> {p \<in> T. p < n} = {}" using assms by auto
  ultimately show ?thesis unfolding weight_alt by (simp add: sum.union_disjoint)
qed

lemma weight_UNIV: "weight n wt UNIV = total n wt"
proof -
  have "{p \<in> UNIV. p < n} = {..<n}" by auto
  then show ?thesis by (simp add: weight_alt total_def)
qed

lemma weight_le_total: "weight n wt S \<le> total n wt"
  using weight_mono[of S UNIV n wt] by (simp add: weight_UNIV)

lemma weight_pos_ex: "0 < weight n wt S \<Longrightarrow> \<exists>p<n. p \<in> S"
proof (rule ccontr)
  assume a: "0 < weight n wt S" "\<not> (\<exists>p<n. p \<in> S)"
  then have e: "{p \<in> S. p < n} = {}" by auto
  show False using a(1) unfolding weight_alt e by simp
qed

lemma weight_minus: "weight n wt S \<le> weight n wt (S - C) + weight n wt C"
proof -
  have "weight n wt S \<le> weight n wt ((S - C) \<union> C)" by (rule weight_mono) auto
  also have "\<dots> \<le> weight n wt (S - C) + weight n wt C" by (rule weight_Un_le)
  finally show ?thesis .
qed

text \<open>A quorum meets every set of power above F.\<close>

lemma quorum_meets_heavy:
  assumes "quorum n wt F Q" "F < weight n wt L"
  shows "\<exists>p<n. p \<in> Q \<and> p \<in> L"
proof (rule ccontr)
  assume "\<not> (\<exists>p<n. p \<in> Q \<and> p \<in> L)"
  then have "weight n wt (Q \<union> L) = weight n wt Q + weight n wt L" by (intro weight_disjoint) auto
  then show False using weight_le_total[of n wt "Q \<union> L"] assms unfolding quorum_def by linarith
qed

text \<open>A quorum without the corrupted parties still has power above F.\<close>

lemma quorum_minus:
  assumes "3 * F < total n wt" "quorum n wt F Q" "weight n wt C \<le> F"
  shows "F < weight n wt (Q - C)"
  using weight_minus[of n wt Q C] assms unfolding quorum_def by linarith

lemma quorum_mono: "quorum n wt F Q \<Longrightarrow> Q \<subseteq> Q' \<Longrightarrow> quorum n wt F Q'"
  unfolding quorum_def using weight_mono[of Q Q' n wt] by linarith

lemma two_quorums:
  assumes "3 * F < total n wt" "quorum n wt F Q" "quorum n wt F Q'" "weight n wt C \<le> F"
  shows "\<exists>p<n. p \<in> Q \<and> p \<in> Q' \<and> p \<notin> C"
  using quorum_meets_heavy[OF assms(2) quorum_minus[OF assms(1,3,4)]] by auto

text \<open>Unit weights, and the two-thirds form.\<close>

lemma weight_unit: "weight n (\<lambda>_. 1) S = card {p \<in> S. p < n}"
  by (simp add: weight_alt)

lemma total_unit: "total n (\<lambda>_. 1) = n"
  by (simp add: total_def)

lemma quorum_unit: "quorum (3 * f + 1) (\<lambda>_. 1) f S \<longleftrightarrow> 2 * f + 1 \<le> card {p \<in> S. p < 3 * f + 1}"
  unfolding quorum_def weight_unit total_unit by linarith

lemma quorum_n_minus_f: "quorum n (\<lambda>_. 1) f S \<longleftrightarrow> n - f \<le> card {p \<in> S. p < n}"
  unfolding quorum_def weight_unit total_unit by linarith

lemma quorum_two_thirds:
  assumes "0 < total n wt"
  shows "quorum n wt ((total n wt - 1) div 3) S \<longleftrightarrow> 2 * total n wt < 3 * weight n wt S"
proof -
  define k where "k = (total n wt - 1) div 3"
  have "3 * k \<le> total n wt - 1" "total n wt - 1 < 3 * k + 3" unfolding k_def by presburger+
  then show ?thesis unfolding quorum_def k_def[symmetric] using assms by linarith
qed

lemma two_thirds_bound: "0 < total n wt \<Longrightarrow> 3 * ((total n wt - 1) div 3) < total n wt"
  by presburger

section \<open>BFT model with voting power\<close>

locale wbft = execution init step
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes n :: "'slot \<Rightarrow> nat"
    and wt :: "'slot \<Rightarrow> nat \<Rightarrow> nat"
    and F :: "'slot \<Rightarrow> nat"
    and corrupted :: "'st \<Rightarrow> nat set"
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict :: "'slot \<Rightarrow> 'slot \<Rightarrow> bool"
  assumes three_F: "3 * F s < total (n s) (wt s)"
    and corrupted_bound: "reach st \<Longrightarrow> weight (n s) (wt s) (corrupted st) \<le> F s"
    and corrupted_mono: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and decided_stable: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> decided st i \<subseteq> decided st' i"
    and agreement: "\<lbrakk> reach st; s \<in> decided st i; s' \<in> decided st j \<rbrakk> \<Longrightarrow> \<not> conflict s s'"
begin

abbreviation wgt :: "'slot \<Rightarrow> nat set \<Rightarrow> nat" where "wgt s \<equiv> weight (n s) (wt s)"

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

text \<open>A reconstruction threshold T with 2F < T \<le> total - F exists, and the parties that are
  not corrupted reach it.\<close>

lemma threshold_window: "2 * F s < total (n s) (wt s) - F s"
  using three_F[of s] by linarith

lemma honest_weight: "reach st \<Longrightarrow> total (n s) (wt s) - F s \<le> wgt s (- corrupted st)"
  using weight_minus[of "n s" "wt s" UNIV "corrupted st"] corrupted_bound[of st s]
  by (simp add: weight_UNIV Compl_eq_Diff_UNIV)

end

locale wbft_release = wbft init step n wt F corrupted decided conflict
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and n wt F corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set" and conflict +
  fixes shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
  assumes shared_mono: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> shared st \<subseteq> shared st'"
begin

definition exposed :: "'st \<Rightarrow> 'slot \<Rightarrow> nat set" where
  "exposed st s = {j. j < n s \<and> (j \<in> corrupted st \<or> (j, s) \<in> shared st)}"

definition honest_shares :: "'st \<Rightarrow> 'slot \<Rightarrow> nat set" where
  "honest_shares st s = {j. j < n s \<and> j \<notin> corrupted st \<and> (j, s) \<in> shared st}"

text \<open>The power of the shares the adversary holds: its own, at most F, and the honest ones.\<close>

lemma weight_exposed_le:
  assumes "reach st"
  shows "wgt s (exposed st s) \<le> F s + wgt s (honest_shares st s)"
proof -
  have "exposed st s \<subseteq> corrupted st \<union> honest_shares st s"
    by (auto simp add: exposed_def honest_shares_def)
  then have "wgt s (exposed st s) \<le> wgt s (corrupted st \<union> honest_shares st s)" by (rule weight_mono)
  also have "\<dots> \<le> wgt s (corrupted st) + wgt s (honest_shares st s)" by (rule weight_Un_le)
  finally show ?thesis using corrupted_bound[OF assms, of s] by linarith
qed

lemma shared_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> shared st \<subseteq> shared st'"
proof (induction rule: later.induct)
  case (later_step st st' e st'')
  then show ?case using shared_mono[of st' e st''] reach_later[of st st'] by blast
qed simp

lemma exposed_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> exposed st s \<subseteq> exposed st' s"
  using corrupted_later[of st st'] shared_later[of st st'] by (auto simp add: exposed_def)

end

subsection \<open>Rule (a)\<close>

locale wrelease_after_decision = wbft_release +
  assumes rule_a: "\<lbrakk> reach st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> s \<in> decided st j"
begin

theorem undecided_sealed:
  assumes "reach st" "\<forall>j. s \<notin> decided st j"
  shows "honest_shares st s = {}" and "wgt s (exposed st s) \<le> F s"
proof -
  show e: "honest_shares st s = {}"
    using assms rule_a[OF assms(1)] by (auto simp add: honest_shares_def)
  show "wgt s (exposed st s) \<le> F s"
    using weight_exposed_le[OF assms(1), of s] e by (simp add: weight_alt)
qed

theorem conflicting_decision_seals:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'" "later st st'"
  shows "\<forall>j. s \<notin> decided st' j" and "honest_shares st' s = {}" and "wgt s (exposed st' s) \<le> F s"
proof -
  have r: "reach st'" using assms(4,1) by (rule reach_later)
  have d: "s' \<in> decided st' i" using decided_later[OF assms(4,1), of i] assms(2) by blast
  show u: "\<forall>j. s \<notin> decided st' j" using agreement[OF r _ d] assms(3) by blast
  show "honest_shares st' s = {}" "wgt s (exposed st' s) \<le> F s"
    using undecided_sealed[OF r u] by simp_all
qed

end

subsection \<open>Rule (b)\<close>

text \<open>The locking property, by power: when the parties that are honest in st and have cast a
  locked vote for s have power above F, no conflicting slot has been decided.\<close>

locale wrelease_on_locked_vote = wbft_release init step n wt F corrupted decided conflict shared
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and n wt F corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set" and conflict shared +
  fixes lvoted :: "'st \<Rightarrow> (nat \<times> 'slot) set"
  assumes locking: "\<lbrakk> reach st; F s < wgt s {j. j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}; s' \<in> decided st i \<rbrakk>
      \<Longrightarrow> \<not> conflict s s'"
    and rule_b: "\<lbrakk> reach st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> (j, s) \<in> lvoted st \<or> s \<in> decided st j"
begin

text \<open>If a slot conflicting with s has been decided, the honest shares of s that are out have
  power at most F and the adversary holds power at most 2F of s: below every threshold above 2F,
  and such a threshold is within reach of the honest parties (\<open>threshold_window\<close>).\<close>

theorem locked_vote_exposure:
  assumes "reach st" "s' \<in> decided st i" "conflict s s'"
  shows "wgt s (honest_shares st s) \<le> F s" and "wgt s (exposed st s) \<le> 2 * F s"
proof -
  let ?L = "{j. j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}"
  have nd: "s \<notin> decided st j" for j using agreement[OF assms(1) _ assms(2)] assms(3) by blast
  have sub: "honest_shares st s \<subseteq> ?L"
    using rule_b[OF assms(1)] nd by (auto simp add: honest_shares_def)
  have "wgt s ?L \<le> F s" using locking[OF assms(1) _ assms(2), of s] assms(3) by (meson not_le)
  moreover have "wgt s (honest_shares st s) \<le> wgt s ?L" using sub by (rule weight_mono)
  ultimately show h: "wgt s (honest_shares st s) \<le> F s" by linarith
  show "wgt s (exposed st s) \<le> 2 * F s" using weight_exposed_le[OF assms(1), of s] h by linarith
qed

theorem exposed_binding_cannot_lose:
  assumes "reach st" "2 * F s < wgt s (exposed st s)" "later st st'" "s' \<in> decided st' i"
  shows "\<not> conflict s s'"
proof
  assume c: "conflict s s'"
  have r: "reach st'" using assms(3,1) by (rule reach_later)
  have "wgt s (exposed st s) \<le> wgt s (exposed st' s)"
    by (rule weight_mono) (rule exposed_later[OF assms(3,1)])
  moreover have "wgt s (exposed st' s) \<le> 2 * F s" using r assms(4) c by (rule locked_vote_exposure(2))
  ultimately show False using assms(2) by linarith
qed

end

section \<open>The unit-weight locales are the case n = 3f+1, wt = 1, F = f\<close>

sublocale bft \<subseteq> w: wbft init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f" corrupted decided conflict
proof (unfold_locales, goal_cases)
  case (1 s) show ?case unfolding total_unit by simp
next
  case (2 st s)
  have "card {p \<in> corrupted st. p < 3 * f + 1} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 2] in auto)
  then show ?case using corrupted_bound[OF 2] unfolding weight_unit by linarith
next
  case 3 then show ?case by (rule corrupted_mono)
next
  case 4 then show ?case by (rule decided_stable)
next
  case 5 then show ?case by (rule agreement)
qed

sublocale bft_release \<subseteq> w: wbft_release init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f" corrupted decided conflict shared
  by unfold_locales (rule shared_mono)

sublocale release_after_decision \<subseteq> w: wrelease_after_decision init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f"
    corrupted decided conflict shared
  by unfold_locales (rule rule_a)

sublocale release_on_locked_vote \<subseteq> w: wrelease_on_locked_vote init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f"
    corrupted decided conflict shared lvoted
proof (unfold_locales, goal_cases)
  case (1 st s s' i)
  have eq: "weight (3 * f + 1) (\<lambda>_. 1) {j. j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}
      = card {j. j < 3 * f + 1 \<and> j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}"
    unfolding weight_unit by (rule arg_cong[where f = card]) auto
  show ?case using locking[OF 1(1) _ 1(3), of s] 1(2) unfolding eq by blast
next
  case 2 then show ?case by (rule rule_b)
qed

text \<open>Conversely an instance of the weighted locales at unit weight and n = 3f+1, whose
  corrupted parties are among the n, is an instance of the locales of \<open>Consensus_Coupling\<close>,
  which the cryptographic theories consume.\<close>

lemma unit_bft:
  assumes "wbft init step (\<lambda>_. 3 * f + 1) (\<lambda>_ _. 1) (\<lambda>_. f) corrupted decided conflict"
    and sub: "\<And>st. execution.reach init step st \<Longrightarrow> corrupted st \<subseteq> {..<3 * f + 1}"
  shows "bft init step f corrupted decided conflict"
proof -
  interpret w: wbft init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f" corrupted decided conflict by (rule assms(1))
  show ?thesis
  proof (unfold_locales, goal_cases)
    case (1 st)
    have "{p \<in> corrupted st. p < 3 * f + 1} = corrupted st" using sub[OF 1] by auto
    then show ?case using w.corrupted_bound[OF 1] sub[OF 1] unfolding weight_unit by simp
  next
    case 2 then show ?case by (rule w.corrupted_mono)
  next
    case 3 then show ?case by (rule w.decided_stable)
  next
    case 4 then show ?case by (rule w.agreement)
  qed
qed

lemma unit_release_after_decision:
  assumes "wrelease_after_decision init step (\<lambda>_. 3 * f + 1) (\<lambda>_ _. 1) (\<lambda>_. f) corrupted decided conflict shared"
    and sub: "\<And>st. execution.reach init step st \<Longrightarrow> corrupted st \<subseteq> {..<3 * f + 1}"
  shows "release_after_decision init step f corrupted decided conflict shared"
proof -
  interpret w: wrelease_after_decision init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f" corrupted decided conflict shared
    by (rule assms(1))
  interpret bft init step f corrupted decided conflict by (rule unit_bft[OF w.wbft_axioms sub])
  show ?thesis
    by unfold_locales (rule w.shared_mono, assumption+, rule w.rule_a)
qed

lemma unit_release_on_locked_vote:
  assumes "wrelease_on_locked_vote init step (\<lambda>_. 3 * f + 1) (\<lambda>_ _. 1) (\<lambda>_. f) corrupted decided conflict shared lvoted"
    and sub: "\<And>st. execution.reach init step st \<Longrightarrow> corrupted st \<subseteq> {..<3 * f + 1}"
  shows "release_on_locked_vote init step f corrupted decided conflict shared lvoted"
proof -
  interpret w: wrelease_on_locked_vote init step "\<lambda>_. 3 * f + 1" "\<lambda>_ _. 1" "\<lambda>_. f" corrupted decided conflict shared lvoted
    by (rule assms(1))
  interpret bft init step f corrupted decided conflict by (rule unit_bft[OF w.wbft_axioms sub])
  show ?thesis
  proof (unfold_locales, goal_cases)
    case 1 then show ?case by (rule w.shared_mono)
  next
    case (2 st s s' i)
    have eq: "weight (3 * f + 1) (\<lambda>_. 1) {j. j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}
        = card {j. j < 3 * f + 1 \<and> j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}"
      unfolding weight_unit by (rule arg_cong[where f = card]) auto
    show ?case using w.locking[OF 2(1) _ 2(3), of s] 2(2) unfolding eq by blast
  next
    case 3 then show ?case by (rule w.rule_b)
  qed
qed

section \<open>Many heights\<close>

text \<open>
  A chain runs one consensus instance per height. The instances share nothing but the parties:
  a message names its height, and a process that moves to the next height resets its state
  (lines 52-54 of Algorithm 1). So the chain is the product of the instances, and here it is
  taken with every interleaving: an event names its height and steps that instance alone. The
  validator set, the weights and the bound may differ from height to height.

  What carries across heights is corruption. The adversary of the product is the union of the
  parties corrupted at any height, and that union must stay within the bound of every height.
  A slot of the product is a pair (height, slot); slots of different heights never conflict.
\<close>

locale heights =
  fixes inits :: "nat \<Rightarrow> 'st"
    and steps :: "nat \<Rightarrow> 'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and n :: "nat \<Rightarrow> nat"
    and wt :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and F :: "nat \<Rightarrow> nat"
    and corrupted :: "'st \<Rightarrow> nat set"
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict :: "'slot \<Rightarrow> 'slot \<Rightarrow> bool"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
  assumes inst: "wbft_release (inits h) (steps h) (\<lambda>_. n h) (\<lambda>_. wt h) (\<lambda>_. F h) corrupted decided conflict shared"
    and init_clean: "corrupted (inits h) = {}"
begin

definition allc :: "(nat \<Rightarrow> 'st) \<Rightarrow> nat set" where
  "allc st = (\<Union>h. corrupted (st h))"

definition hstep :: "(nat \<Rightarrow> 'st) \<Rightarrow> nat \<times> 'ev \<Rightarrow> (nat \<Rightarrow> 'st) option" where
  "hstep st he = (case steps (fst he) (st (fst he)) (snd he) of
       None \<Rightarrow> None
     | Some s' \<Rightarrow> if \<forall>k. weight (n k) (wt k) (allc (st(fst he := s'))) \<le> F k
                  then Some (st(fst he := s')) else None)"

definition hdecided :: "(nat \<Rightarrow> 'st) \<Rightarrow> nat \<Rightarrow> (nat \<times> 'slot) set" where
  "hdecided st i = {(h, s). s \<in> decided (st h) i}"

definition hconflict :: "nat \<times> 'slot \<Rightarrow> nat \<times> 'slot \<Rightarrow> bool" where
  "hconflict a b \<longleftrightarrow> fst a = fst b \<and> conflict (snd a) (snd b)"

definition hshared :: "(nat \<Rightarrow> 'st) \<Rightarrow> (nat \<times> nat \<times> 'slot) set" where
  "hshared st = {(j, h, s). (j, s) \<in> shared (st h)}"

abbreviation hreach :: "(nat \<Rightarrow> 'st) \<Rightarrow> bool" where "hreach \<equiv> execution.reach inits hstep"

lemma hstepE:
  assumes "hstep st (k, e) = Some st'"
  obtains s' where "steps k (st k) e = Some s'" "st' = st(k := s')"
    "\<And>j. weight (n j) (wt j) (allc st') \<le> F j"
  using assms unfolding hstep_def by (auto split: option.split_asm if_split_asm)

text \<open>Every height of a reachable state of the chain is a reachable state of its instance.\<close>

lemma comp_reach: "hreach st \<Longrightarrow> execution.reach (inits h) (steps h) (st h)"
proof (erule execution.reach.induct)
  show "execution.reach (inits h) (steps h) (inits h)" by (rule execution.reach_init)
next
  fix st he st'
  assume IH: "execution.reach (inits h) (steps h) (st h)" and st: "hstep st he = Some st'"
  obtain k e where he: "he = (k, e)" by (cases he)
  from st[unfolded he] obtain s' where s: "steps k (st k) e = Some s'" "st' = st(k := s')"
    by (rule hstepE)
  show "execution.reach (inits h) (steps h) (st' h)"
  proof (cases "k = h")
    case True
    then show ?thesis using IH s by (auto intro: execution.reach_step)
  next
    case False
    then show ?thesis using IH s by simp
  qed
qed

text \<open>A step at one height leaves every other height as it was: nothing sent, decided or
  released at height k changes what is out for a slot of another height.\<close>

lemma other_height_frame: "hstep st (k, e) = Some st' \<Longrightarrow> k \<noteq> h \<Longrightarrow> st' h = st h"
  by (erule hstepE) simp

lemma allc_bound: "hreach st \<Longrightarrow> weight (n k) (wt k) (allc st) \<le> F k"
proof (erule execution.reach.induct)
  show "weight (n k) (wt k) (allc inits) \<le> F k" by (simp add: allc_def init_clean weight_alt)
next
  fix st he st'
  assume st: "hstep st he = Some st'"
  obtain j e where he: "he = (j, e)" by (cases he)
  from st[unfolded he] show "weight (n k) (wt k) (allc st') \<le> F k" by (rule hstepE) blast
qed

end

sublocale heights \<subseteq> chain: wbft_release inits hstep "\<lambda>s. n (fst s)" "\<lambda>s. wt (fst s)" "\<lambda>s. F (fst s)"
    allc hdecided hconflict hshared
proof (unfold_locales, goal_cases)
  case (1 s)
  interpret c: wbft_release "inits (fst s)" "steps (fst s)" "\<lambda>_. n (fst s)" "\<lambda>_. wt (fst s)" "\<lambda>_. F (fst s)"
    corrupted decided conflict shared by (rule inst)
  show ?case by (rule c.three_F)
next
  case (2 st s)
  then show ?case by (rule allc_bound)
next
  case (3 st he st')
  obtain k e where he: "he = (k, e)" by (cases he)
  interpret c: wbft_release "inits k" "steps k" "\<lambda>_. n k" "\<lambda>_. wt k" "\<lambda>_. F k" corrupted decided conflict shared
    by (rule inst)
  from 3(2)[unfolded he] obtain s' where s: "steps k (st k) e = Some s'" "st' = st(k := s')" by (rule hstepE)
  have sub: "corrupted (st k) \<subseteq> corrupted s'" using c.corrupted_mono[OF comp_reach[OF 3(1)] s(1)] .
  show ?case
  proof
    fix x assume "x \<in> allc st"
    then obtain h where h: "x \<in> corrupted (st h)" by (auto simp add: allc_def)
    have "x \<in> corrupted (st' h)" using h sub unfolding s(2) by (cases "h = k") auto
    then show "x \<in> allc st'" by (auto simp add: allc_def)
  qed
next
  case (4 st he st' i)
  obtain k e where he: "he = (k, e)" by (cases he)
  interpret c: wbft_release "inits k" "steps k" "\<lambda>_. n k" "\<lambda>_. wt k" "\<lambda>_. F k" corrupted decided conflict shared
    by (rule inst)
  from 4(2)[unfolded he] obtain s' where s: "steps k (st k) e = Some s'" "st' = st(k := s')" by (rule hstepE)
  have "decided (st k) i \<subseteq> decided s' i" using c.decided_stable[OF comp_reach[OF 4(1)] s(1)] .
  then show ?case unfolding hdecided_def s(2) by auto
next
  case (5 st s i s' j)
  interpret c: wbft_release "inits (fst s)" "steps (fst s)" "\<lambda>_. n (fst s)" "\<lambda>_. wt (fst s)" "\<lambda>_. F (fst s)"
    corrupted decided conflict shared by (rule inst)
  show ?case
  proof
    assume "hconflict s s'"
    then have "fst s' = fst s" "conflict (snd s) (snd s')" by (simp_all add: hconflict_def)
    moreover have "snd s \<in> decided (st (fst s)) i" "snd s' \<in> decided (st (fst s')) j"
      using 5(2,3) by (auto simp add: hdecided_def)
    ultimately show False using c.agreement[OF comp_reach[OF 5(1)], of "snd s" i "snd s'" j] by simp
  qed
next
  case (6 st he st')
  obtain k e where he: "he = (k, e)" by (cases he)
  interpret c: wbft_release "inits k" "steps k" "\<lambda>_. n k" "\<lambda>_. wt k" "\<lambda>_. F k" corrupted decided conflict shared
    by (rule inst)
  from 6(2)[unfolded he] obtain s' where s: "steps k (st k) e = Some s'" "st' = st(k := s')" by (rule hstepE)
  have "shared (st k) \<subseteq> shared s'" using c.shared_mono[OF comp_reach[OF 6(1)] s(1)] .
  then show ?case unfolding hshared_def s(2) by auto
qed

context heights
begin

text \<open>The shares of a slot of height h that the adversary holds: those of the parties it has
  corrupted at any height, and those released at height h. A step at another height adds to
  them only by corrupting.\<close>

lemma exposed_height:
  "chain.exposed st (h, s) = {j. j < n h \<and> (j \<in> allc st \<or> (j, s) \<in> shared (st h))}"
  by (simp add: chain.exposed_def hshared_def)

theorem share_of_another_height_does_not_help:
  assumes "hstep st (k, e) = Some st'" "k \<noteq> h"
  shows "chain.exposed st' (h, s) - allc st' \<subseteq> chain.exposed st (h, s)"
  using other_height_frame[OF assms] by (auto simp add: exposed_height)

end

text \<open>Rule (a) at every height is rule (a) for the chain.\<close>

locale heights_a = heights +
  assumes rule_a_h: "\<lbrakk> execution.reach (inits h) (steps h) st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> s \<in> decided st j"

sublocale heights_a \<subseteq> chain: wrelease_after_decision inits hstep "\<lambda>s. n (fst s)" "\<lambda>s. wt (fst s)" "\<lambda>s. F (fst s)"
    allc hdecided hconflict hshared
proof (unfold_locales, goal_cases)
  case (1 st j s)
  obtain h x where s: "s = (h, x)" by (cases s)
  have "(j, x) \<in> shared (st h)" using 1(2) by (simp add: hshared_def s)
  from rule_a_h[OF comp_reach[OF 1(1)] this] show ?case by (simp add: hdecided_def s)
qed

text \<open>Rule (b) at every height is rule (b) for the chain. The locking property of a height
  counts the parties not corrupted at that height, which include those not corrupted anywhere.\<close>

locale heights_b = heights inits steps n wt F corrupted decided conflict shared
  for inits :: "nat \<Rightarrow> 'st" and steps :: "nat \<Rightarrow> 'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and n wt F corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set" and conflict shared +
  fixes lvoted :: "'st \<Rightarrow> (nat \<times> 'slot) set"
  assumes locking_h: "\<lbrakk> execution.reach (inits h) (steps h) st;
        F h < weight (n h) (wt h) {j. j \<notin> corrupted st \<and> (j, s) \<in> lvoted st}; s' \<in> decided st i \<rbrakk>
      \<Longrightarrow> \<not> conflict s s'"
    and rule_b_h: "\<lbrakk> execution.reach (inits h) (steps h) st; (j, s) \<in> shared st \<rbrakk> \<Longrightarrow> (j, s) \<in> lvoted st \<or> s \<in> decided st j"
begin

definition hlvoted :: "(nat \<Rightarrow> 'st) \<Rightarrow> (nat \<times> nat \<times> 'slot) set" where
  "hlvoted st = {(j, h, s). (j, s) \<in> lvoted (st h)}"

end

sublocale heights_b \<subseteq> chain: wrelease_on_locked_vote inits hstep "\<lambda>s. n (fst s)" "\<lambda>s. wt (fst s)" "\<lambda>s. F (fst s)"
    allc hdecided hconflict hshared hlvoted
proof (unfold_locales, goal_cases)
  case (1 st s s' i)
  obtain h x where s: "s = (h, x)" by (cases s)
  have "{j. j \<notin> allc st \<and> (j, s) \<in> hlvoted st} \<subseteq> {j. j \<notin> corrupted (st h) \<and> (j, x) \<in> lvoted (st h)}"
    by (auto simp add: allc_def hlvoted_def s)
  then have "weight (n h) (wt h) {j. j \<notin> allc st \<and> (j, s) \<in> hlvoted st}
      \<le> weight (n h) (wt h) {j. j \<notin> corrupted (st h) \<and> (j, x) \<in> lvoted (st h)}" by (rule weight_mono)
  then have L: "F h < weight (n h) (wt h) {j. j \<notin> corrupted (st h) \<and> (j, x) \<in> lvoted (st h)}"
    using 1(2) by (simp add: s)
  show ?case
  proof
    assume "hconflict s s'"
    then have c: "fst s' = h" "conflict x (snd s')" by (simp_all add: hconflict_def s)
    have d: "snd s' \<in> decided (st h) i" using 1(3) c(1) by (auto simp add: hdecided_def)
    from locking_h[OF comp_reach[OF 1(1)] L d] c(2) show False by simp
  qed
next
  case (2 st j s)
  obtain h x where s: "s = (h, x)" by (cases s)
  have "(j, x) \<in> shared (st h)" using 2(2) by (simp add: hshared_def s)
  from rule_b_h[OF comp_reach[OF 2(1)] this] show ?case by (simp add: hdecided_def hlvoted_def s)
qed

end
