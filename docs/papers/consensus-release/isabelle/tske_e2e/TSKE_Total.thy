theory TSKE_Total
  imports TSKE_Compose.TSKE_Compose_2f TSKE_CCA.TSKE_CCA_Release
begin

text \<open>
  The composed generation-and-release theorem of \<open>Composed_Keygen\<close> joined with the
  Fujisaki-Okamoto bound of \<open>FO_Transform\<close>, for any session of \<open>composed_release\<close>.

  \<open>Composed_Keygen.composed_is_ideal\<close> says that the composed game is the release game run by
  \<open>sim \<sigma> (wrap \<P>)\<close>. That adversary has no output when the first stage corrupted a set the
  consensus model does not allow. The Fujisaki-Okamoto theorem needs an adversary that ends
  with probability 1 and bounds on its queries. Here:

  \<^item> \<open>wrap_tot\<close> answers False where \<open>wrap\<close> has no output; the probability of True is the same
    (\<open>composed_true_total\<close>).
  \<^item> \<open>sim \<sigma> (wrap_tot \<P>)\<close> ends with probability 1 when every second stage of \<open>\<P>\<close> does
    (\<open>sim_plossless\<close>, \<open>wrap_tot_plossless\<close>).
  \<^item> It makes as many decapsulation queries as \<open>\<P>\<close>, of each kind (\<open>sim_count\<close>,
    \<open>wrap_tot_count\<close>).
  \<^item> \<open>fo_composed\<close>: the composed game with the Fujisaki-Okamoto KEM over a random function G
    that the second stage queries, bounded by the IND-CCA advantage in the random-oracle model
    and then by \<open>fo_correct.fo_cca\<close>.
\<close>

section \<open>Decapsulation queries, counted by a property of the ciphertext\<close>

definition rdecq :: "('c \<Rightarrow> bool) \<Rightarrow> ('slot, 'c) rquery \<Rightarrow> bool" where
  "rdecq P q \<longleftrightarrow> (\<exists>s c. q = QDecaps s c \<and> P c)"

definition pdecq :: "('c \<Rightarrow> bool) \<Rightarrow> ('ev, 'slot, 'c) pquery \<Rightarrow> bool" where
  "pdecq P q \<longleftrightarrow> (\<exists>s c. q = PDecaps s c \<and> P c)"

lemma rdecq_simps [simp]:
  "rdecq P (QDecaps s c) = P c" "\<not> rdecq P (QEk s)" "\<not> rdecq P (QCorrupt j)" "\<not> rdecq P (QShare j s)"
  "\<not> rdecq P (QVote j s)" "\<not> rdecq P (QRelease s)" "\<not> rdecq P (QChallenge s)"
  by (simp_all add: rdecq_def)

lemma pdecq_simps [simp]:
  "pdecq P (PDecaps s c) = P c" "\<not> pdecq P (PEk s)" "\<not> pdecq P (PStep e)" "\<not> pdecq P (PShare j s)"
  "\<not> pdecq P (PRelease s)" "\<not> pdecq P (PChallenge s)"
  by (simp_all add: pdecq_def)

section \<open>The pieces of the simulator end, and add no decapsulation query\<close>

lemma plossless_ask_all:
  assumes "\<And>T. plossless_gpv \<I>_full (k T)"
  shows "plossless_gpv \<I>_full (ask_all qs T k)"
  by (induction qs arbitrary: T) (auto simp add: assms)

lemma plossless_corrupt_all:
  assumes "plossless_gpv \<I>_full g"
  shows "plossless_gpv \<I>_full (corrupt_all js g)"
  by (induction js) (auto simp add: assms)

lemma ibb_ask_all:
  assumes "\<And>q. q \<in> set qs \<Longrightarrow> \<not> P q" and "\<And>T. interaction_bounded_by P (k T) m"
  shows "interaction_bounded_by P (ask_all qs T k) m"
  using assms(1) by (induction qs arbitrary: T) (simp_all add: assms(2))

lemma ibb_corrupt_all:
  assumes "\<And>j. \<not> P (QCorrupt j)" and "interaction_bounded_by P g m"
  shows "interaction_bounded_by P (corrupt_all js g) m"
  by (induction js) (simp_all add: assms)

lemma cv_plossless: "plossless_gpv \<I>_full (cv f u q)"
  by (simp add: cv_def)

lemma inline_cv_count:
  assumes "interaction_bounded_by' (rdecq P) X m"
  shows "interaction_bounded_by (rdecq P) (inline (cv f) X st) (enat m)"
  by (rule interaction_bounded_by_inline_if[OF assms]) (simp add: cv_def)

context coupled_release
begin

lemma conv_plossless: "plossless_gpv \<I>_full (conv chk \<sigma> q)"
  by (cases q) auto

lemma conv_count: "interaction_bounded_by (rdecq P) (conv chk \<sigma> q) (if pdecq P q then 1 else 0)"
  by (cases q) auto

lemma couple_from_plossless:
  assumes "plossless_gpv \<I>_full \<A>"
  shows "plossless_gpv \<I>_full (couple_from chk st0 \<A>)"
proof -
  have "plossless_gpv \<I>_full (inline (conv chk) \<A> (st0, None))"
    using assms by (rule plossless_inline) (simp_all add: conv_plossless)
  then show ?thesis by (auto simp add: couple_from_def split_def intro!: pgen_lossless_gpv_bindI)
qed

lemma couple_from_count:
  assumes "interaction_bounded_by' (pdecq P) \<A> m"
  shows "interaction_bounded_by' (rdecq P) (couple_from chk st0 \<A>) m"
  unfolding couple_from_def split_def
  by (auto intro!: ibb_bind_Done interaction_bounded_by_inline_if[OF assms] conv_count)

end

section \<open>The simulator of \<open>Attempts\<close>\<close>

context attempt_game
begin

lemma ashq_shares: "q \<in> set (ashq C) \<Longrightarrow> \<exists>j s. q = QShare j s"
  by (auto simp add: ashq_def)

lemma sim3_plossless:
  assumes "plossless_gpv \<I>_full (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs))"
  shows "plossless_gpv \<I>_full (sim3 \<A> \<iota> eks rss xs g)"
proof -
  have "plossless_gpv \<I>_full (inline (cv (simf \<iota> eks rss g)) (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) ())"
    using assms by (rule plossless_inline) (simp_all add: cv_plossless)
  then show ?thesis by (auto simp add: sim3_def split_def intro!: pgen_lossless_gpv_bindI)
qed

lemma sim2_plossless:
  assumes A: "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<A> \<iota> vs ops)" and ok: "\<And>r. ok r"
  shows "plossless_gpv \<I>_full (sim2 \<sigma> \<A> eks rss xs)"
  unfolding sim2_def Let_def
  by (simp add: oksim_def ok plossless_corrupt_all plossless_ask_all sim3_plossless A)

text \<open>The simulator around a second stage that ends with probability 1 ends with
  probability 1, when no attempt is rejected (\<open>ok\<close> holds of every run, as it does for the
  sessions of \<open>adaptive_keygen\<close>).\<close>

theorem sim_plossless:
  assumes A: "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<A> \<iota> vs ops)" and ok: "\<And>r. ok r"
    and mu: "lossless_spmf \<mu>" and aux: "lossless_spmf aux"
  shows "plossless_gpv \<I>_full (sim \<sigma> \<A>)"
proof -
  have L: "lossless_spmf (pair_spmf (iid M (iid (Suc \<kappa>) \<mu>)) (iid M aux))"
    by (lossless add: lossless_iid mu aux)
  show ?thesis
    unfolding sim_def
    by (rule plossless_ask_all, intro pgen_lossless_gpv_bindI sim2_plossless A ok)
       (simp only: pgen_lossless_gpv_lift_spmf L simp_thms)
qed

lemma sim3_count:
  assumes "interaction_bounded_by' (rdecq P) (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) m"
  shows "interaction_bounded_by' (rdecq P) (sim3 \<A> \<iota> eks rss xs g) m"
  unfolding sim3_def split_def by (auto intro!: ibb_bind_Done inline_cv_count assms)

lemma sim2_count:
  assumes "\<And>\<iota> vs ops. interaction_bounded_by' (rdecq P) (\<A> \<iota> vs ops) m"
  shows "interaction_bounded_by' (rdecq P) (sim2 \<sigma> \<A> eks rss xs) m"
  unfolding sim2_def Let_def
  by (auto intro!: ibb_corrupt_all ibb_ask_all sim3_count assms dest!: ashq_shares)

text \<open>The simulator makes the decapsulation queries of the second stage and no other.\<close>

theorem sim_count:
  assumes "\<And>\<iota> vs ops. interaction_bounded_by' (rdecq P) (\<A> \<iota> vs ops) m"
  shows "interaction_bounded_by' (rdecq P) (sim \<sigma> \<A>) m"
  unfolding sim_def by (rule ibb_ask_all) (auto intro!: sim2_count assms)

end

section \<open>The wrapper that answers False where the consensus cannot start\<close>

context composed_release
begin

definition wrap_tot :: "('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2" where
  "wrap_tot \<P> = (\<lambda>\<iota> vs ops. case cstart (fst \<iota>) of
       Some st0 \<Rightarrow> cp.couple_from True st0 (\<P> \<iota> vs ops) | None \<Rightarrow> Done False)"

lemma body2_wrap_tot:
  "spmf (body2 b (wrap \<P>) \<iota> vs ops K' okb) True = spmf (body2 b (wrap_tot \<P>) \<iota> vs ops K' okb) True"
  by (cases okb; cases "cstart (fst \<iota>)") (simp_all add: body2_def wrap_def wrap_tot_def)

lemma real_game_wrap_tot:
  "spmf (real_game b \<sigma> (wrap \<P>)) True = spmf (real_game b \<sigma> (wrap_tot \<P>)) True"
  unfolding real_game_def body_def Let_def by (rule spmf_bind_pointwise) (rule body2_wrap_tot)

text \<open>The composed game answers True with the probability with which the release game does,
  run by the simulator around the total wrapper.\<close>

theorem composed_true_total:
  "spmf (comp_game True b \<sigma> \<P>) True = spmf (release_game b (sim \<sigma> (wrap_tot \<P>))) True"
proof -
  have "spmf (comp_game True b \<sigma> \<P>) True = spmf (real_game b \<sigma> (wrap \<P>)) True"
    by (simp only: comp_game_is_real_game)
  also have "\<dots> = spmf (real_game b \<sigma> (wrap_tot \<P>)) True" by (rule real_game_wrap_tot)
  also have "\<dots> = spmf (release_game b (sim \<sigma> (wrap_tot \<P>))) True" by (simp only: attempts_real_is_ideal)
  finally show ?thesis .
qed

lemma wrap_tot_plossless:
  assumes "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<P> \<iota> vs ops)"
  shows "plossless_gpv \<I>_full (wrap_tot \<P> \<iota> vs ops)"
  by (cases "cstart (fst \<iota>)") (simp_all add: wrap_tot_def cp.couple_from_plossless assms)

lemma wrap_tot_count:
  assumes "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq P) (\<P> \<iota> vs ops) m"
  shows "interaction_bounded_by' (rdecq P) (wrap_tot \<P> \<iota> vs ops) m"
  by (cases "cstart (fst \<iota>)") (simp_all add: wrap_tot_def cp.couple_from_count assms)

end

section \<open>The composed game with a Fujisaki-Okamoto KEM over a random function\<close>

text \<open>
  A session of \<open>composed_release\<close> whose key generation is the key generation of a
  Fujisaki-Okamoto scheme. The session's assumptions do not mention the KEM, so the locale
  states them with a placeholder. For every function G the composed game is played with the KEM
  \<open>encaps2 G\<close>, \<open>decaps2 G\<close> of \<open>TSKE_CCA_Release\<close>: the Fujisaki-Okamoto KEM over G with one more
  kind of ciphertext, \<open>Inr x\<close>, whose decapsulation is G x. The second stage reaches G through
  those decapsulation queries. \<open>rom_comp2_game\<close> draws G as a random function first.

  The first stage is a function of the views, as in \<open>Attempts\<close>: it has no access to G.

  \<open>ok_all\<close>: no attempt is rejected (the simulator then never stops). \<open>lossless_aux\<close>: the
  simulator's own randomness is a distribution.
\<close>

locale fo_composed =
  S: fo_scheme keygen enc dec dg kgen cgen +
  P0: composed_release keygen
    "no_encaps :: 'pk \<Rightarrow> (('c + 'dg \<times> 'msg) \<times> ('key + 'key \<times> 'coins)) spmf"
    "no_decaps :: 'pk \<Rightarrow> 'sk \<Rightarrow> 'c + 'dg \<times> 'msg \<Rightarrow> ('key + 'key \<times> 'coins) option"
    "no_key :: ('key + 'key \<times> 'coins) spmf"
    n d share slot_list pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa> cinit cstep corrupted shared fresh cstart
  for keygen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'msg::finite \<Rightarrow> 'coins \<Rightarrow> 'c"
    and dec :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'msg"
    and dg :: "'pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and cgen :: "'coins pmf"
    and n d :: nat
    and share :: "'sk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and pgen :: "'pub spmf"
    and pub :: "'pk \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'pk \<times> 'sk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'pk \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted :: "'st \<Rightarrow> nat set"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and fresh :: "'st \<Rightarrow> 'slot \<Rightarrow> bool"
    and cstart :: "nat set \<Rightarrow> 'st option" +
  assumes ok_all: "ok r"
    and lossless_aux: "lossless_spmf aux"

sublocale fo_composed \<subseteq> R: fo_release keygen enc dec dg kgen cgen n d share slot_list
  by unfold_locales
     (rule P0.distinct_slots P0.slots_nonempty P0.lossless_keygen P0.lossless_share P0.finite_shares
      | erule (2) P0.shares_uniform)+

context fo_composed
begin

text \<open>The IND-CCA adversary: the simulator around the total wrapper, its hash queries turned
  back from decapsulation queries (\<open>unH\<close>), inside the reduction of the release theorem
  (\<open>rel_red\<close>). It does not depend on G.\<close>

definition comp_red where
  "comp_red \<sigma> \<P> = R.rel_red (R.unH (P0.sim \<sigma> (P0.wrap_tot \<P>)))"

context
  fixes G :: "'dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins"
begin

interpretation P2: composed_release keygen "R.encaps2 G" "R.decaps2 G" R.kgen2 n d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa> cinit cstep corrupted shared fresh cstart
  by unfold_locales
     (rule P0.distinct_slots P0.slots_nonempty P0.lossless_keygen P0.lossless_share P0.finite_shares P0.lossless_mu P0.C0_ok
      | erule (2) P0.shares_uniform | erule P0.view_res | (rule P0.tr_local, blast) | erule (2) P0.pre_open_ok
      | erule (1) P0.co_corrupted_mono | erule (1) P0.co_shared_mono | erule P0.co_corrupt_le | erule (1) P0.co_exposure
      | erule (3) P0.cstart_ok)+

definition comp2G where "comp2G chk b \<sigma> \<P> = P2.comp_game chk b \<sigma> \<P>"

lemma comp2G_total:
  "spmf (comp2G True b \<sigma> \<P>) True = spmf (R.rel2G G b (P0.sim \<sigma> (P0.wrap_tot \<P>))) True"
proof -
  have "spmf (P2.comp_game True b \<sigma> \<P>) True = spmf (P2.release_game b (P2.sim \<sigma> (P2.wrap_tot \<P>))) True"
    by (rule P2.composed_true_total)
  then show ?thesis by (simp add: comp2G_def R.rel2G_def)
qed

end

text \<open>\<open>rom_comp2_game\<close>: G is drawn as a random function; then the composed game of
  \<open>Composed_Keygen\<close> (key generation with adaptive corruptions and re-runs, the opening, the
  consensus with release) with the Fujisaki-Okamoto KEM over G, the second stage reaching G
  through decapsulation queries on \<open>Inr x\<close>.\<close>

definition rom_comp2_game where
  "rom_comp2_game chk b \<sigma> \<P> = rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. comp2G G chk b \<sigma> \<P>)"

definition rom_comp2_adv where
  "rom_comp2_adv chk \<sigma> \<P> = \<bar>spmf (rom_comp2_game chk True \<sigma> \<P>) True - spmf (rom_comp2_game chk False \<sigma> \<P>) True\<bar>"

lemma rom_comp2_true:
  "spmf (rom_comp2_game True b \<sigma> \<P>) True = spmf (R.rom_release2_game b (P0.sim \<sigma> (P0.wrap_tot \<P>))) True"
  unfolding rom_comp2_game_def R.rom_release2_game_def by (rule spmf_bind_pointwise) (rule comp2G_total)

text \<open>The composed game in the random-oracle model against IND-CCA in the random-oracle
  model.\<close>

theorem rom_comp2_secure:
  "rom_comp2_adv True \<sigma> \<P> \<le> length slot_list * S.rom_cca_adv (comp_red \<sigma> \<P>)"
  using R.rom_release2_secure[of "P0.sim \<sigma> (P0.wrap_tot \<P>)"]
  by (simp add: rom_comp2_adv_def rom_comp2_true comp_red_def)

text \<open>The IND-CCA adversary ends with probability 1 when every second stage does.\<close>

theorem comp_red_plossless:
  assumes "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<P> \<iota> vs ops)"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (comp_red \<sigma> \<P> ek)"
  unfolding comp_red_def
  by (intro R.rel_red_plossless R.unH_plossless P0.sim_plossless P0.wrap_tot_plossless assms ok_all P0.lossless_mu lossless_aux)

text \<open>Its hash queries are at most the decapsulation queries of the second stage, of both
  kinds (a hash query, or a decapsulation, for which the reduction may ask the hash once).\<close>

theorem comp_red_hash:
  assumes "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq (\<lambda>_. True)) (\<P> \<iota> vs ops) m"
  shows "interaction_bounded_by' is_hash (comp_red \<sigma> \<P> ek) m"
proof -
  have e: "(\<lambda>q. \<exists>s c. q = QDecaps s c) = rdecq (\<lambda>_. True)" by (simp add: fun_eq_iff rdecq_def)
  have "interaction_bounded_by' (rdecq (\<lambda>_. True)) (P0.sim \<sigma> (P0.wrap_tot \<P>)) m"
    by (intro P0.sim_count P0.wrap_tot_count assms)
  then have "interaction_bounded_by' (\<lambda>q. \<exists>s c. q = QDecaps s c) (P0.sim \<sigma> (P0.wrap_tot \<P>)) m"
    by (simp only: e)
  then show ?thesis unfolding comp_red_def by (intro R.rel_red_hash R.unH_hash)
qed

text \<open>Its decapsulation queries are at most the proper decapsulation queries of the second
  stage.\<close>

theorem comp_red_dec:
  assumes "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq isl) (\<P> \<iota> vs ops) m"
  shows "interaction_bounded_by' is_dec (comp_red \<sigma> \<P> ek) m"
proof -
  have e: "(\<lambda>q. \<exists>s c. q = QDecaps s (Inl c)) = rdecq isl" by (auto simp add: fun_eq_iff rdecq_def isl_def)
  have "interaction_bounded_by' (rdecq isl) (P0.sim \<sigma> (P0.wrap_tot \<P>)) m"
    by (intro P0.sim_count P0.wrap_tot_count assms)
  then have "interaction_bounded_by' (\<lambda>q. \<exists>s c. q = QDecaps s (Inl c)) (P0.sim \<sigma> (P0.wrap_tot \<P>)) m"
    by (simp only: e)
  then show ?thesis unfolding comp_red_def by (intro R.rel_red_dec R.unH_dec)
qed

text \<open>
  With the correctness and spread of the encryption (\<open>fo_correct\<close>): the composed game in the
  random-oracle model against IND-CPA of the encryption. qD bounds the second stage's proper
  decapsulation queries and qG its hash and decapsulation queries together.
\<close>

theorem rom_comp2_cpa:
  assumes fc: "fo_correct keygen enc dec cgen good \<delta> \<gamma> \<epsilon>k"
    and ll: "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<P> \<iota> vs ops)"
    and qG: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq (\<lambda>_. True)) (\<P> \<iota> vs ops) qG"
    and qD: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq isl) (\<P> \<iota> vs ops) qD"
  shows "rom_comp2_adv True \<sigma> \<P> \<le> length slot_list * (2 * S.cpa_adv (S.fo_reduction (comp_red \<sigma> \<P>))
      + 2 * real qG / real CARD('msg) + 2 * real qG * \<delta> + 2 * \<epsilon>k + 2 * real qD * \<gamma>)"
proof -
  interpret F: fo_correct keygen enc dec dg kgen cgen good \<delta> \<gamma> \<epsilon>k by (rule fc)
  have "S.rom_cca_adv (comp_red \<sigma> \<P>) \<le> 2 * S.cpa_adv (S.fo_reduction (comp_red \<sigma> \<P>))
      + 2 * real qG / real CARD('msg) + 2 * real qG * \<delta> + 2 * \<epsilon>k + 2 * real qD * \<gamma>"
    by (rule F.fo_cca) (rule comp_red_plossless[OF ll] comp_red_hash[OF qG] comp_red_dec[OF qD])+
  then have "length slot_list * S.rom_cca_adv (comp_red \<sigma> \<P>) \<le> length slot_list * (2 * S.cpa_adv (S.fo_reduction (comp_red \<sigma> \<P>))
      + 2 * real qG / real CARD('msg) + 2 * real qG * \<delta> + 2 * \<epsilon>k + 2 * real qD * \<gamma>)"
    by (rule mult_left_mono) simp
  then show ?thesis using rom_comp2_secure[of \<sigma> \<P>] by linarith
qed

end

text \<open>Where freshness is stable no consensus step is ever refused, and the statements hold for
  the game without the check.\<close>

context fo_composed
begin

lemma comp2G_unchecked:
  assumes stable: "\<And>st s e st'. \<lbrakk> P0.reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
  shows "comp2G G False b \<sigma> \<P> = comp2G G True b \<sigma> \<P>"
proof -
  interpret P2S: composed_release_stable keygen "R.encaps2 G" "R.decaps2 G" R.kgen2 n d share slot_list
      pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa> cinit cstep corrupted shared fresh cstart
    by unfold_locales
       (rule P0.distinct_slots P0.slots_nonempty P0.lossless_keygen P0.lossless_share P0.finite_shares P0.lossless_mu P0.C0_ok
        | erule (2) P0.shares_uniform | erule P0.view_res | (rule P0.tr_local, blast) | erule (2) P0.pre_open_ok
        | erule (1) P0.co_corrupted_mono | erule (1) P0.co_shared_mono | erule P0.co_corrupt_le | erule (1) P0.co_exposure
        | erule (3) P0.cstart_ok | erule (2) stable)+
  show ?thesis unfolding comp2G_def by (rule P2S.comp_unchecked_game)
qed

lemma rom_comp2_unchecked:
  assumes stable: "\<And>st s e st'. \<lbrakk> P0.reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
  shows "rom_comp2_game False b \<sigma> \<P> = rom_comp2_game True b \<sigma> \<P>"
  by (simp add: rom_comp2_game_def comp2G_unchecked[OF stable])

theorem rom_comp2_secure_unchecked:
  assumes stable: "\<And>st s e st'. \<lbrakk> P0.reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
  shows "rom_comp2_adv False \<sigma> \<P> \<le> length slot_list * S.rom_cca_adv (comp_red \<sigma> \<P>)"
  using rom_comp2_secure[of \<sigma> \<P>] by (simp add: rom_comp2_adv_def rom_comp2_unchecked[OF stable])

theorem rom_comp2_cpa_unchecked:
  assumes stable: "\<And>st s e st'. \<lbrakk> P0.reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
    and fc: "fo_correct keygen enc dec cgen good \<delta> \<gamma> \<epsilon>k"
    and ll: "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<P> \<iota> vs ops)"
    and qG: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq (\<lambda>_. True)) (\<P> \<iota> vs ops) qG"
    and qD: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq isl) (\<P> \<iota> vs ops) qD"
  shows "rom_comp2_adv False \<sigma> \<P> \<le> length slot_list * (2 * S.cpa_adv (S.fo_reduction (comp_red \<sigma> \<P>))
      + 2 * real qG / real CARD('msg) + 2 * real qG * \<delta> + 2 * \<epsilon>k + 2 * real qD * \<gamma>)"
  using rom_comp2_cpa[where \<P>=\<P> and \<sigma>=\<sigma> and qG=qG and qD=qD, OF fc ll qG qD]
  by (simp add: rom_comp2_adv_def rom_comp2_unchecked[OF stable])

end

end
