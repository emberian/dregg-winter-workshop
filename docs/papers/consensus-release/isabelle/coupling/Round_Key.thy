theory Round_Key
  imports Tendermint_Model
begin

text \<open>
  The per-round key layer of pqtr-tske (src/roundkey.rs, src/bft.rs) as an instance of rule (b).

  Each validator commits ahead of time to one seed per (height, round). An honest validator
  puts its seed of round r into its non-nil precommit of round r, and nowhere else; with the
  same precommit it sends its layer: its slot shares sealed under a sealing key whose sharing
  at threshold 2f+1 gives seat j the share derived from seat j's seed of round r. So a seed of
  round r is a share toward every dealer's layer of round r, whatever value that layer is for.
  The binding to the value comes from the vote rule only: honest non-nil precommits of one round
  are for one value.

  The model is the Tendermint model of theory \<open>Tendermint_Model\<close>, with the history of the
  precommits that were sent by a party while it was honest (a party corrupted later keeps
  them in the history). A slot is a layer (dealer i, round r, value v).
\<close>

section \<open>Honest non-nil precommits of one round agree\<close>

theorem honest_precommits_agree:
  assumes "execution.reach tinit (tstep f False) st"
    and "i < 3 * f + 1" "i \<notin> corr st" "(i, r, Some v) \<in> precommits st"
    and "j < 3 * f + 1" "j \<notin> corr st" "(j, r, Some w) \<in> precommits st"
  shows "v = w"
proof -
  have I: "Inv f st" using assms(1) by (rule reach_Inv)
  have "polka f (prevotes st) r v" "polka f (prevotes st) r w"
    using I assms(2-7) by (auto simp add: Inv_def inv_pcpolka_def)
  then show ?thesis using no_two_polkas[OF I] by blast
qed

section \<open>The history of honest precommits\<close>

text \<open>\<open>hpc st e\<close>: the non-nil precommit that event e makes a party send while honest.\<close>

definition hpc :: "'v tstate \<Rightarrow> 'v event \<Rightarrow> (nat \<times> nat \<times> 'v) set" where
  "hpc st e = (case e of Precommit p v \<Rightarrow> {(p, rnd (ps st p), v)} | _ \<Rightarrow> {})"

definition hinit :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set" where
  "hinit = (tinit, {})"

definition hstep :: "nat \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> 'v event
    \<Rightarrow> ('v tstate \<times> (nat \<times> nat \<times> 'v) set) option" where
  "hstep f x e = map_option (\<lambda>st'. (st', snd x \<union> hpc (fst x) e)) (tstep f False (fst x) e)"

lemma hstep_Some:
  "hstep f x e = Some y \<longleftrightarrow> tstep f False (fst x) e = Some (fst y) \<and> snd y = snd x \<union> hpc (fst x) e"
  by (cases y) (auto simp add: hstep_def)

lemma step_prevotes: "tstep f b st e = Some st' \<Longrightarrow> prevotes st \<subseteq> prevotes st'"
  by (cases e; auto simp add: setp_def split: if_split_asm)

lemma polka_mono:
  assumes "polka f M r v" "M \<subseteq> M'" "finite M'"
  shows "polka f M' r v"
proof -
  have "card (voters M r (Some v)) \<le> card (voters M' r (Some v))"
    by (rule card_mono) (use assms(2,3) finite_voters in \<open>auto simp add: voters_def\<close>)
  then show ?thesis using assms(1) by (simp add: polka_def)
qed

text \<open>A non-nil precommit that is new after a step and whose sender is honest after the step
  was made by that step's \<open>Precommit\<close> event.\<close>

lemma new_honest_precommit:
  assumes "tstep f False st e = Some st'" "(p, r, Some v) \<in> precommits st'" "(p, r, Some v) \<notin> precommits st"
    and "p \<notin> corr st'"
  shows "(p, r, v) \<in> hpc st e \<and> polka f (prevotes st) r v \<and> prevotes st' = prevotes st"
  using assms by (cases e; auto simp add: hpc_def setp_def split: if_split_asm)

lemma hpc_step:
  assumes "tstep f False st e = Some st'" "(p, r, v) \<in> hpc st e"
  shows "(p, r, Some v) \<in> precommits st' \<and> polka f (prevotes st') r v"
  using assms by (cases e; auto simp add: hpc_def setp_def split: if_split_asm)

definition HI :: "nat \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> bool" where
  "HI f x \<longleftrightarrow> (\<forall>p r v. (p, r, v) \<in> snd x \<longrightarrow> (p, r, Some v) \<in> precommits (fst x) \<and> polka f (prevotes (fst x)) r v)
     \<and> (\<forall>p r v. p < 3 * f + 1 \<and> p \<notin> corr (fst x) \<and> (p, r, Some v) \<in> precommits (fst x) \<longrightarrow> (p, r, v) \<in> snd x)"

lemma hreach_inv:
  assumes "execution.reach hinit (hstep f) x"
  shows "execution.reach tinit (tstep f False) (fst x) \<and> HI f x"
proof (rule execution.reach.induct[OF assms])
  have "execution.reach tinit (tstep f False) tinit" by (rule execution.reach_init)
  moreover have "HI f (tinit, {})" by (simp add: HI_def tinit_def)
  ultimately show "execution.reach tinit (tstep f False) (fst hinit) \<and> HI f hinit" by (simp add: hinit_def)
next
  fix x e y
  assume "execution.reach hinit (hstep f) x"
    and IH: "execution.reach tinit (tstep f False) (fst x) \<and> HI f x"
    and st: "hstep f x e = Some y"
  from st have s: "tstep f False (fst x) e = Some (fst y)" and h: "snd y = snd x \<union> hpc (fst x) e"
    by (simp_all add: hstep_Some)
  have r: "execution.reach tinit (tstep f False) (fst y)"
    using IH s by (blast intro: execution.reach_step)
  have I': "Inv f (fst y)" using r by (rule reach_Inv)
  have fin: "finite (prevotes (fst y))" using I' by (simp add: Inv_def inv_msgs_def)
  have pv: "prevotes (fst x) \<subseteq> prevotes (fst y)" using s by (rule step_prevotes)
  have pc: "precommits (fst x) \<subseteq> precommits (fst y)" using step_mono(2)[OF s] .
  have cr: "corr (fst x) \<subseteq> corr (fst y)" using step_mono(1)[OF s] .
  have hpc_ok: "(p, r, Some v) \<in> precommits (fst y) \<and> polka f (prevotes (fst y)) r v" if "(p, r, v) \<in> hpc (fst x) e" for p r v
    by (rule hpc_step[OF s that])
  have part1: "(p, r, Some v) \<in> precommits (fst y) \<and> polka f (prevotes (fst y)) r v" if "(p, r, v) \<in> snd y" for p r v
  proof (cases "(p, r, v) \<in> snd x")
    case True
    then have "(p, r, Some v) \<in> precommits (fst x)" "polka f (prevotes (fst x)) r v"
      using IH by (auto simp add: HI_def)
    then show ?thesis using pc polka_mono[OF _ pv fin] by blast
  next
    case False
    then show ?thesis using that h hpc_ok by blast
  qed
  have part2: "(p, r, v) \<in> snd y" if "p < 3 * f + 1" "p \<notin> corr (fst y)" "(p, r, Some v) \<in> precommits (fst y)" for p r v
  proof (cases "(p, r, Some v) \<in> precommits (fst x)")
    case True
    have pc0: "p \<notin> corr (fst x)" using cr that(2) by blast
    have "(p, r, v) \<in> snd x" using IH that(1) pc0 True unfolding HI_def by blast
    then show ?thesis using h by blast
  next
    case False
    then show ?thesis using new_honest_precommit[OF s that(3) False that(2)] h by blast
  qed
  show "execution.reach tinit (tstep f False) (fst y) \<and> HI f y" using r part1 part2 by (simp add: HI_def)
qed

lemma hreach_of_reach:
  assumes "execution.reach tinit (tstep f False) st"
  shows "\<exists>H. execution.reach hinit (hstep f) (st, H)"
proof (rule execution.reach.induct[OF assms])
  have "execution.reach hinit (hstep f) hinit" by (rule execution.reach_init)
  then show "\<exists>H. execution.reach hinit (hstep f) (tinit, H)" by (auto simp add: hinit_def)
next
  fix st e st'
  assume "execution.reach tinit (tstep f False) st"
    and IH: "\<exists>H. execution.reach hinit (hstep f) (st, H)"
    and step: "tstep f False st e = Some st'"
  from IH obtain H where "execution.reach hinit (hstep f) (st, H)" by blast
  moreover have "hstep f (st, H) e = Some (st', H \<union> hpc st e)" using step by (simp add: hstep_Some)
  ultimately show "\<exists>H. execution.reach hinit (hstep f) (st', H)" by (blast intro: execution.reach_step)
qed

text \<open>Two precommits sent while honest in one round are for one value, also when one sender
  has been corrupted since.\<close>

lemma history_agrees:
  assumes "execution.reach hinit (hstep f) x" "(p, r, v) \<in> snd x" "(q, r, w) \<in> snd x"
  shows "v = w"
proof -
  have r: "execution.reach tinit (tstep f False) (fst x)" and H: "HI f x" using hreach_inv[OF assms(1)] by simp_all
  have "polka f (prevotes (fst x)) r v" "polka f (prevotes (fst x)) r w" using H assms(2,3) by (auto simp add: HI_def)
  then show ?thesis using no_two_polkas[OF reach_Inv[OF r]] by blast
qed

section \<open>The instance of rule (b)\<close>

text \<open>
  \<open>seed_out x j r\<close>: seat j has released its seed of round r while honest, i.e. it has sent a
  non-nil precommit of round r while honest. \<open>rk_shared x\<close>: the pairs (j, (i, r, v)) such that
  seat j's share of dealer i's layer for (r, v) is public through j's seed of round r, for every
  layer that an honest dealer has sent. Nothing in it refers to the value that j voted for.
  \<open>rk_lvoted x\<close>: j's locked vote is for the layer's round and value.
\<close>

definition seed_out :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "seed_out x j r \<longleftrightarrow> (\<exists>v'. (j, r, v') \<in> snd x)"

definition rk_shared :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> (nat \<times> nat \<times> nat \<times> 'v) set" where
  "rk_shared x = {(j, (i, r, v)). seed_out x j r \<and> (i, r, v) \<in> snd x}"

definition rk_lvoted :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> (nat \<times> nat \<times> nat \<times> 'v) set" where
  "rk_lvoted x = {(j, (i, r, v)). (j, r, v) \<in> snd x \<and> (i, r, v) \<in> snd x}"

definition rk_decided :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> 'v) set" where
  "rk_decided x p = {(i, r, v). dec (ps (fst x) p) = Some (r, v)}"

definition rk_conflict :: "nat \<times> nat \<times> 'v \<Rightarrow> nat \<times> nat \<times> 'v \<Rightarrow> bool" where
  "rk_conflict s s' \<longleftrightarrow> snd (snd s) \<noteq> snd (snd s')"

text \<open>The seed exposure is exactly the locked votes, for every layer that exists: because the
  seed is released only with a non-nil precommit and those agree within a round.\<close>

theorem seed_exposure_is_locked_vote:
  assumes "execution.reach hinit (hstep f) x"
  shows "rk_shared x = rk_lvoted x"
proof (intro set_eqI iffI)
  fix z assume "z \<in> rk_shared x"
  then obtain j i r v v' where z: "z = (j, (i, r, v))" "(j, r, v') \<in> snd x" "(i, r, v) \<in> snd x"
    by (auto simp add: rk_shared_def seed_out_def)
  have "v' = v" using history_agrees[OF assms z(2) z(3)] .
  then show "z \<in> rk_lvoted x" using z by (simp add: rk_lvoted_def)
next
  fix z assume "z \<in> rk_lvoted x"
  then show "z \<in> rk_shared x" by (auto simp add: rk_lvoted_def rk_shared_def seed_out_def)
qed

lemma hstep_mono:
  assumes "hstep f x e = Some y"
  shows "corr (fst x) \<subseteq> corr (fst y)" "snd x \<subseteq> snd y" "dec (ps (fst x) i) = Some a \<Longrightarrow> dec (ps (fst y) i) = Some a"
  using assms step_mono[of f False "fst x" e "fst y"] by (auto simp add: hstep_Some)

theorem round_key_rule_b:
  "release_on_locked_vote hinit (hstep f) f (\<lambda>x. corr (fst x)) rk_decided rk_conflict rk_shared rk_lvoted"
proof (unfold_locales, goal_cases)
  case (1 x)
  have "Inv f (fst x)" using hreach_inv[OF 1] reach_Inv by blast
  then show ?case by (simp add: Inv_def inv_corr_def)
next
  case (2 x e y)
  then show ?case using hstep_mono(1) by blast
next
  case (3 x e y i)
  then show ?case using hstep_mono(3)[OF 3(2)] by (auto simp add: rk_decided_def)
next
  case (4 x s i s' j)
  then obtain d r v d' r' v' where s: "s = (d, r, v)" "s' = (d', r', v')"
    "dec (ps (fst x) i) = Some (r, v)" "dec (ps (fst x) j) = Some (r', v')"
    by (auto simp add: rk_decided_def)
  have "v = v'" using tm_agreement[OF conjunct1[OF hreach_inv[OF 4(1)]] s(3,4)] .
  then show ?case using s by (simp add: rk_conflict_def)
next
  case (5 x e y)
  then show ?case using hstep_mono(2)[OF 5(2)] by (auto simp add: rk_shared_def seed_out_def)
next
  case (6 x s s' i)
  obtain d r v where s: "s = (d, r, v)" by (cases s)
  obtain d' r' w where s': "s' \<in> rk_decided x i" "s' = (d', r', w)" "dec (ps (fst x) i) = Some (r', w)"
    using 6(3) by (cases s') (auto simp add: rk_decided_def)
  have r: "execution.reach tinit (tstep f False) (fst x)" and H: "HI f x" using hreach_inv[OF 6(1)] by simp_all
  have sub: "{j. j < 3 * f + 1 \<and> j \<notin> corr (fst x) \<and> (j, s) \<in> rk_lvoted x}
      \<subseteq> {p. p < 3 * f + 1 \<and> p \<notin> corr (fst x) \<and> (p, r, Some v) \<in> precommits (fst x)}"
    using H by (auto simp add: s rk_lvoted_def HI_def)
  have "card {j. j < 3 * f + 1 \<and> j \<notin> corr (fst x) \<and> (j, s) \<in> rk_lvoted x}
      \<le> card {p. p < 3 * f + 1 \<and> p \<notin> corr (fst x) \<and> (p, r, Some v) \<in> precommits (fst x)}"
    by (rule card_mono[OF finite_subset[of _ "{..<3 * f + 1}"] sub]) auto
  then have "f < card {p. p < 3 * f + 1 \<and> p \<notin> corr (fst x) \<and> (p, r, Some v) \<in> precommits (fst x)}"
    using 6(2) by linarith
  then have "w = v" using tm_locking[OF r _ s'(3)] by blast
  then show ?case using s s'(2) by (simp add: rk_conflict_def)
next
  case (7 x j s)
  then show ?case using seed_exposure_is_locked_vote[OF 7(1)] by blast
qed

context
  fixes f :: nat
begin

interpretation rk: release_on_locked_vote hinit "hstep f" f "\<lambda>x. corr (fst x)" rk_decided rk_conflict rk_shared rk_lvoted
  by (rule round_key_rule_b)

text \<open>
  The consequence. Once an honest party has decided w (in any round), for every round r and
  every layer that an honest dealer sent in round r for a value v other than w: at most f
  parties that are still honest have released their seed of round r, and the seats whose share
  of that layer the adversary can compute (the corrupted ones and those whose seed of round r is
  out) number at most 2f. The layer's sealing key is shared at threshold 2f+1. The same holds in
  every later state.
\<close>

theorem losing_layers_sealed:
  assumes "execution.reach hinit (hstep f) x" "dec (ps (fst x) q) = Some (r', w)"
    and "(i, r, v) \<in> snd x" "v \<noteq> w"
  shows "card {j. j < 3 * f + 1 \<and> j \<notin> corr (fst x) \<and> seed_out x j r} \<le> f"
    and "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<le> 2 * f"
proof -
  have d: "(i, r', w) \<in> rk_decided x q" using assms(2) by (simp add: rk_decided_def)
  have c: "rk_conflict (i, r, v) (i, r', w)" using assms(4) by (simp add: rk_conflict_def)
  have hs: "rk.honest_shares x (i, r, v) = {j. j < 3 * f + 1 \<and> j \<notin> corr (fst x) \<and> seed_out x j r}"
    using assms(3) by (auto simp add: rk.honest_shares_def rk_shared_def)
  have ex: "rk.exposed x (i, r, v) = {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)}"
    using assms(3) by (auto simp add: rk.exposed_def rk_shared_def)
  show "card {j. j < 3 * f + 1 \<and> j \<notin> corr (fst x) \<and> seed_out x j r} \<le> f"
    using rk.locked_vote_exposure(1)[OF assms(1) d c] unfolding hs .
  show "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<le> 2 * f"
    using rk.locked_vote_exposure(2)[OF assms(1) d c] unfolding ex .
qed

text \<open>
  The same count in every earlier state. The layer game of theory \<open>Round_Layer\<close> lets its
  adversary open seats one by one and refuses an opening that would bring the known seats of
  the layer to the threshold 2f+1. In an execution in which the layer's value loses, that
  refusal never happens: in every state x from which a state with a decision of another value
  is reached, the corrupted seats and the seats whose seed of the round is out number at most
  2f. The known seats of the layer are among them (the dealer's own seat too: its seed is in
  its layer).

  This counts seats. A dealer also holds, until it decides, every seat's pad for its own keys
  of the height (the code destroys them at decision, \<open>RoundBook::erase_height\<close>). Corrupting
  the dealer before its decision therefore opens its own layers of the height; their payload
  is the dealer's own shares, which the corruption gives anyway. The secrecy statement is for
  layers whose dealer is honest until it has decided.
\<close>

theorem losing_layer_below_threshold:
  assumes "execution.reach hinit (hstep f) x" "rk.later x y"
    and "dec (ps (fst y) q) = Some (r', w)" "(i, r, v) \<in> snd x" "v \<noteq> w"
  shows "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<le> 2 * f"
proof -
  have ry: "execution.reach hinit (hstep f) y" using assms(2,1) by (rule rk.reach_later)
  have sub: "corr (fst x) \<subseteq> corr (fst y)" by (rule rk.corrupted_later[OF assms(2,1)])
  have hist: "snd x \<subseteq> snd y" using assms(2)
  proof (induction rule: rk.later.induct)
    case (later_refl st)
    show ?case by simp
  next
    case (later_step st st' e st'')
    then show ?case using hstep_mono(2)[of f st' e st''] by blast
  qed
  have iy: "(i, r, v) \<in> snd y" using hist assms(4) by blast
  have "{j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<subseteq> {j. j < 3 * f + 1 \<and> (j \<in> corr (fst y) \<or> seed_out y j r)}"
    using sub hist by (auto simp add: seed_out_def)
  then have "card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst x) \<or> seed_out x j r)} \<le> card {j. j < 3 * f + 1 \<and> (j \<in> corr (fst y) \<or> seed_out y j r)}"
    by (rule card_mono[rotated]) simp
  also have "\<dots> \<le> 2 * f" by (rule losing_layers_sealed(2)[OF ry assms(3) iy assms(5)])
  finally show ?thesis .
qed

end

section \<open>A seed per height instead of per round\<close>

text \<open>
  If the seed ignored the round (one seed per height), every non-nil precommit of any round
  would release the seat's share of every layer of the height. In the six-round execution of
  theory \<open>Tendermint_Model\<close> (f = 1) an honest party decides w = True while an honest layer for
  u = False exists (party 0's, round 0), and the seats whose share of that layer is then out are
  all four: the threshold 2f+1 = 3 is passed. This is the code's test
  \<open>six_rounds_open_the_losing_slot_when_the_seed_ignores_the_round\<close>.
\<close>

theorem height_seed_exposes_losing_layer:
  "\<exists>x :: bool tstate \<times> (nat \<times> nat \<times> bool) set. execution.reach hinit (hstep 1) x
     \<and> card (corr (fst x)) = 1
     \<and> (\<exists>q r. q < 4 \<and> q \<notin> corr (fst x) \<and> dec (ps (fst x) q) = Some (r, True))
     \<and> (0, 0, False) \<in> snd x
     \<and> {j. j < 4 \<and> (j \<in> corr (fst x) \<or> (\<exists>r v. (j, r, v) \<in> snd x))} = {..<4}"
proof -
  obtain H where hr: "execution.reach hinit (hstep 1) (six_final, H)"
    using hreach_of_reach[OF six_reach] by blast
  have HI: "HI 1 (six_final, H)" using hreach_inv[OF hr] by simp
  have in_H: "(p, r, v) \<in> H" if "p < 3" "(p, r, Some v) \<in> precommits six_final" for p r v
    using HI that by (auto simp add: HI_def six_facts(1))
  have h0: "(0, 0, False) \<in> H" and h1: "(1, 2, False) \<in> H" and h2: "(2, 4, False) \<in> H"
    using in_H six_facts(3-5) by auto
  have all: "{j. j < 4 \<and> (j \<in> corr six_final \<or> (\<exists>r v. (j, r, v) \<in> H))} = {..<4}"
  proof (intro set_eqI iffI)
    fix j assume "j \<in> {..<4::nat}"
    then have "j = 0 \<or> j = 1 \<or> j = 2 \<or> j = 3" by auto
    then show "j \<in> {j. j < 4 \<and> (j \<in> corr six_final \<or> (\<exists>r v. (j, r, v) \<in> H))}"
      using h0 h1 h2 by (auto simp add: six_facts(1))
  qed auto
  have dq: "\<exists>q r. q < 4 \<and> q \<notin> corr six_final \<and> dec (ps six_final q) = Some (r, True)"
    by (intro exI[of _ 0] exI[of _ 5]) (simp add: six_facts(1,2))
  have c1: "card (corr six_final) = 1" by (simp add: six_facts(1))
  show ?thesis
    by (rule exI[of _ "(six_final, H)"]) (simp only: fst_conv snd_conv hr c1 dq h0 all simp_thms)
qed

end
