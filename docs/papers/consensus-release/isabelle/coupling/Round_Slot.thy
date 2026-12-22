theory Round_Slot
  imports Round_Key
begin

text \<open>
  What the round-key layer needs from the consensus when the key belongs to a value and not to
  a round: a sender names the slot (height, outcome), and a validator's one share of that key
  goes into every layer it sends for that outcome, in whatever round.

  \<open>kn f x r\<close>: the seats whose seed of round r the adversary holds in state x (the corrupted
  seats, and the seats that sent a non-nil precommit of round r while honest). \<open>crossed f v x\<close>:
  some round in which an honest validator sent a layer for v has 2f+1 such seats, so that
  layer's sealing key can be computed. \<open>lost v x\<close>: some party has decided a value other than
  v.

  The two exclude each other in every reachable state, and both are stable. So in an
  execution in which a party ever decides another value, no layer for v is ever opened; and
  once a layer for v has been opened, no other value is ever decided.
\<close>

definition kn :: "nat \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> nat \<Rightarrow> nat set" where
  "kn f x r = {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)}"

definition crossed :: "nat \<Rightarrow> 'v \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> bool" where
  "crossed f v x \<longleftrightarrow> (\<exists>i r. (i, r, v) \<in> snd x \<and> 2 * f + 1 \<le> card (kn f x r))"

definition lost :: "'v \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> bool" where
  "lost v x \<longleftrightarrow> (\<exists>q r w. dec (ps (fst x) q) = Some (r, w) \<and> w \<noteq> v)"

lemma finite_kn [simp]: "finite (kn f x r)" by (simp add: kn_def)

lemma kn_step:
  assumes "hstep f x e = Some y"
  shows "kn f x r \<subseteq> kn f y r"
  using hstep_mono(1,2)[OF assms] by (auto simp add: kn_def seed_out_def)

lemma crossed_step:
  assumes "hstep f x e = Some y" "crossed f v x"
  shows "crossed f v y"
proof -
  from assms(2) obtain i r where ir: "(i, r, v) \<in> snd x" "2 * f + 1 \<le> card (kn f x r)"
    by (auto simp add: crossed_def)
  have "card (kn f x r) \<le> card (kn f y r)" by (rule card_mono) (simp_all add: kn_step[OF assms(1)])
  moreover have "(i, r, v) \<in> snd y" using hstep_mono(2)[OF assms(1)] ir(1) by blast
  ultimately show ?thesis using ir(2) unfolding crossed_def by (intro exI[of _ i] exI[of _ r]) simp
qed

lemma lost_step:
  assumes "hstep f x e = Some y" "lost v x"
  shows "lost v y"
  using assms(2) hstep_mono(3)[OF assms(1)] unfolding lost_def by blast

text \<open>A value that has lost has no opened layer.\<close>

theorem lost_not_crossed:
  assumes "execution.reach hinit (hstep f) x" "lost v x"
  shows "\<not> crossed f v x"
proof
  assume "crossed f v x"
  then obtain i r where ir: "(i, r, v) \<in> snd x" "2 * f + 1 \<le> card (kn f x r)"
    by (auto simp add: crossed_def)
  from assms(2) obtain q r' w where d: "dec (ps (fst x) q) = Some (r', w)" "w \<noteq> v"
    by (auto simp add: lost_def)
  have "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<le> 2 * f"
    by (rule losing_layers_sealed(2)[OF assms(1) d(1) ir(1)]) (use d(2) in simp)
  then show False using ir(2) by (simp add: kn_def)
qed

text \<open>The shares of a lost value that are out without any layer: those of the corrupted
  parties. No party has decided the value, so none has released its share after a decision.\<close>

theorem lost_slot_exposure:
  assumes "execution.reach hinit (hstep f) x" "lost v x"
  shows "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> (\<exists>r. dec (ps (fst x) j) = Some (r, v)))} \<le> f"
proof -
  have r: "execution.reach tinit (tstep f False) (fst x)" using hreach_inv[OF assms(1)] by simp
  from assms(2) obtain q r' w where d: "dec (ps (fst x) q) = Some (r', w)" "w \<noteq> v"
    by (auto simp add: lost_def)
  have none: "dec (ps (fst x) j) \<noteq> Some (r'', v)" for j r''
    using tm_agreement[OF r _ d(1), of j r'' v] d(2) by auto
  have I: "corr (fst x) \<subseteq> {..<3 * f + 1}" "card (corr (fst x)) \<le> f"
    using reach_Inv[OF r] by (simp_all add: Inv_def inv_corr_def)
  have "{j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> (\<exists>r. dec (ps (fst x) j) = Some (r, v)))} \<subseteq> corr (fst x)"
    using none by auto
  then have "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> (\<exists>r. dec (ps (fst x) j) = Some (r, v)))} \<le> card (corr (fst x))"
    by (rule card_mono[rotated]) (rule finite_subset[OF I(1)], simp)
  then show ?thesis using I(2) by linarith
qed

text \<open>Read the other way: once a layer for v can be opened, no other value is decided, in that
  state or later.\<close>

corollary crossed_never_lost:
  assumes "execution.reach hinit (hstep f) x" "crossed f v x"
    and "execution.later (hstep f) x y"
  shows "\<not> lost v y"
proof -
  have ry: "execution.reach hinit (hstep f) y" using assms(3,1) by (rule execution.reach_later)
  have "crossed f v x \<longrightarrow> crossed f v y"
    by (rule execution.later.induct[OF assms(3)]) (auto intro: crossed_step)
  then have "crossed f v y" using assms(2) by blast
  then show ?thesis using lost_not_crossed[OF ry] by blast
qed

end
