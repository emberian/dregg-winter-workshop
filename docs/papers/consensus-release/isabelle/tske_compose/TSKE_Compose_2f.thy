theory TSKE_Compose_2f
  imports TSKE_Compose
begin

text \<open>
  The statements of \<open>TSKE_Compose\<close> with a fixed set of at most f further seats that follow the
  protocol and hand everything they hold to the adversary: their rows during generation, their
  shares afterwards. The sharing degree is 2f. The adversary corrupts up to f seats adaptively
  (the bound of the consensus model) and reads those f seats in addition, so it holds up to 2f
  shares of every slot at any time.

  In the first stage the adversary reads a curious seat by a corruption move, as it reads any
  seat (the generation allows 2f of them). The consensus then starts in the state in which the
  seats corrupted in the first stage, less the curious ones, are corrupted. If these are more
  than f, the game has no output.
\<close>

definition tm_start_cur :: "nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> 'v tstate option" where
  "tm_start_cur f cur C = (if C \<subseteq> {..<3 * f + 1} \<and> card (C - cur) \<le> f
     then Some (tinit\<lparr>tstate.corr := C - cur\<rparr>) else None)"

lemma tm_start_cur_ok:
  assumes "tm_start_cur f cur C = Some st0"
  shows "execution.reach tinit (tstep f False) (st0 :: 'v tstate) \<and> C \<subseteq> tstate.corr st0 \<union> cur"
proof -
  from assms have C: "C \<subseteq> {..<3 * f + 1}" "card (C - cur) \<le> f" and st0: "st0 = tinit\<lparr>tstate.corr := C - cur\<rparr>"
    by (auto simp add: tm_start_cur_def split: if_split_asm)
  have sub: "C - cur \<subseteq> {..<3 * f + 1}" using C(1) by auto
  have fin: "finite (C - cur)" using sub by (rule finite_subset) simp
  show ?thesis using reach_corrupt_set[OF fin sub C(2)] st0 by auto
qed

lemma curious_count:
  assumes fin: "finite E" and le: "card E \<le> f" and cf: "finite cur" and cl: "card cur \<le> f"
    and sub: "X \<subseteq> E \<union> cur"
  shows "card X \<le> 2 * f"
proof -
  have "card X \<le> card (E \<union> cur)" by (rule card_mono) (use fin cf sub in auto)
  also have "\<dots> \<le> card E + card cur" by (rule card_Un_le)
  finally show ?thesis using le cl by linarith
qed

locale tske_curious =
  tske_tendermint pgen kgen enc pub_of that_of Ls LT encaps decaps kem_key_gen f "2 * f" pts slot_list \<kappa>
  for pgen :: "'pub spmf"
    and kgen :: "('b::finite \<Rightarrow> 'f::{field,finite}) spmf"
    and enc :: "'pub \<Rightarrow> ('u::finite \<Rightarrow> 'f) \<Rightarrow> 'ek"
    and pub_of :: "'ek \<Rightarrow> 'pub"
    and that_of :: "'ek \<Rightarrow> ('u \<Rightarrow> 'f)"
    and Ls :: "('b \<Rightarrow> 'f) \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
    and LT :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'f)"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and pts :: "'f list"
    and slot_list :: "'val list"
    and \<kappa> :: nat +
  fixes curious :: "nat set"
  assumes curious_le: "card curious \<le> f" and curious_fin: "finite curious"

sublocale tske_curious \<subseteq> c2: composed_release tske_keygen encaps decaps kem_key_gen "3 * f + 1" "2 * f"
    "shamir_share pts (2 * f)" slot_list pgen pub_of tmu tview tres "\<lambda>_. True" tkp tssh topn taux tsopn ttr "{}" \<kappa>
    tinit "tstep f False" "\<lambda>st. tstate.corr st \<union> curious" "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    "\<lambda>st s. \<forall>j. s \<notin> {v. \<exists>r. dec (ps st j) = Some (r, v)}" "tm_start_cur f curious"
proof (intro composed_release.intro aa.att.attempt_keygen_axioms composed_release_axioms.intro, goal_cases)
  interpret rad: release_after_decision tinit "tstep f False" f tstate.corr
      "\<lambda>st i. {v :: 'val. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)" "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    by (rule tm_release_after_decision)
  {
    case (1 st e st') then show ?case using rad.corrupted_mono[of st e st'] by blast
  next
    case (2 st e st') then show ?case by (rule rad.shared_mono)
  next
    case (3 st)
    show ?case
      by (rule curious_count[OF rad.finite_corrupted[OF 3] conjunct2[OF rad.corrupted_bound[OF 3]] curious_fin curious_le]) auto
  next
    case (4 st s)
    have ex: "card (rad.exposed st s) \<le> f" using rad.undecided_sealed(2)[of st s] 4 by simp
    show ?case
      by (rule curious_count[OF rad.finite_exposed ex curious_fin curious_le]) (auto simp add: rad.exposed_def)
  next
    case (5 C st0)
    then show ?case using tm_start_cur_ok[of f curious C st0] by simp
  }
qed

sublocale tske_curious \<subseteq> c2o: composed_release_stable tske_keygen encaps decaps kem_key_gen "3 * f + 1" "2 * f"
    "shamir_share pts (2 * f)" slot_list pgen pub_of tmu tview tres "\<lambda>_. True" tkp tssh topn taux tsopn ttr "{}" \<kappa>
    tinit "tstep f False" "\<lambda>st. tstate.corr st \<union> curious" "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    "\<lambda>st s. \<exists>i s'. s' \<in> {v. \<exists>r. dec (ps st i) = Some (r, v)} \<and> s \<noteq> s'" "tm_start_cur f curious"
proof (intro composed_release_stable.intro composed_release.intro aa.att.attempt_keygen_axioms composed_release_axioms.intro
      composed_release_stable_axioms.intro, goal_cases)
  interpret rad: release_after_decision tinit "tstep f False" f tstate.corr
      "\<lambda>st i. {v :: 'val. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)" "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    by (rule tm_release_after_decision)
  {
    case (1 st e st') then show ?case using rad.corrupted_mono[of st e st'] by blast
  next
    case (2 st e st') then show ?case by (rule rad.shared_mono)
  next
    case (3 st)
    show ?case
      by (rule curious_count[OF rad.finite_corrupted[OF 3] conjunct2[OF rad.corrupted_bound[OF 3]] curious_fin curious_le]) auto
  next
    case (4 st s)
    then obtain i s' where d: "s' \<in> {v. \<exists>r. dec (ps st i) = Some (r, v)}" "s \<noteq> s'" by blast
    have u: "\<forall>j. s \<notin> {v. \<exists>r. dec (ps st j) = Some (r, v)}" using rad.agreement[OF 4(1) _ d(1)] d(2) by blast
    have ex: "card (rad.exposed st s) \<le> f" by (rule rad.undecided_sealed(2)[OF 4(1) u])
    show ?case
      by (rule curious_count[OF rad.finite_exposed ex curious_fin curious_le]) (auto simp add: rad.exposed_def)
  next
    case (5 C st0)
    then show ?case using tm_start_cur_ok[of f curious C st0] by simp
  next
    case (6 st s e st')
    then show ?case using rad.decided_stable[of st e st'] by blast
  }
qed

context tske_curious
begin

text \<open>
  Generation and release with up to 2f readers. The game is the release game with the ideal
  generation run by the simulator; a slot key stays sealed while its value is undecided, and
  once a different value is decided.
\<close>

theorem tske_2f_generation_release_is_ideal:
  "c2.comp_game True b \<sigma> \<P> = release_game b (aa.att.sim \<sigma> (c2.wrap \<P>))"
  by (rule c2.composed_is_ideal)

theorem tske_2f_sealed_while_undecided:
  "c2.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (aa.att.sim \<sigma> (c2.wrap \<P>)))"
  by (rule c2.composed_secure)

theorem tske_2f_sealed_once_decided_otherwise:
  "c2o.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (aa.att.sim \<sigma> (c2o.wrap \<P>)))"
  by (rule c2o.composed_secure_unchecked)

end

text \<open>An instance is in \<open>TSKE_Compose_Shape\<close>.\<close>

end
