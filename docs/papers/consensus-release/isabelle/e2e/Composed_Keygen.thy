theory Composed_Keygen
  imports MPC_Active.Full_Wire Coupled_Shared_Z
begin

text \<open>
  Key generation composed with the consensus coupling.

  \<open>Attempts\<close> proves that the protocol game of a key-generation session (adaptive corruptions,
  aborts, erasure at the opening) equals the release game with the ideal key generation, run by
  a simulator. Its second stage is an arbitrary adversary of the release game.
  \<open>Coupled_Release\<close> proves that the protocol game of a consensus execution is the release game
  run by a wrapper. Here the wrapper is the second stage. The result is one game: the
  adversary corrupts and aborts during key generation, all sessions open, and then the
  adversary drives the consensus on the keys that the sessions produced, reading exactly the
  shares the consensus state entitles it to. The parties corrupted during key generation are
  corrupted in the consensus from its first state.

  What is new in the proof is small: the coupling theorem from an arbitrary reachable
  consensus state with a set of parties already corrupted (\<open>prot_exec_from\<close>), instead of the
  initial state with nobody corrupted.
\<close>

section \<open>The coupling from a reachable state with parties already corrupted\<close>

context coupled_release
begin

definition couple_from :: "bool \<Rightarrow> 'st \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv
    \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "couple_from chk st0 \<A> = do { (b', _) \<leftarrow> inline (conv chk) \<A> (st0, None); Done b' }"

lemma Xrel_start:
  assumes "reach st0" "C \<subseteq> {j. j < n \<and> j \<in> corrupted st0}"
  shows "Xrel ((st0, None), (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty)) (st0, {}, None)"
  using assms by (simp add: Xrel_def rinit_def)

text \<open>The protocol oracle started in the reachable consensus state \<open>st0\<close> is the release oracle,
  started with the set C corrupted, run by the wrapper started in \<open>st0\<close>, for every key table.\<close>

lemma prot_exec_from:
  assumes "reach st0" "C \<subseteq> {j. j < n \<and> j \<in> corrupted st0}"
  shows "map_spmf fst (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None))
       = map_spmf fst (exec_gpv (game_oracle b None False K) (couple_from True st0 \<A>) (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty))"
proof -
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> Xrel s1' s2')
      (exec_gpv (LeftO b K) \<A> ((st0, None), (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty)))
      (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None))"
    by (rule exec_gpv_oracle_bisim'[where X=Xrel, OF Xrel_start[OF assms]]) (rule coupled_step)
  have eq: "map_spmf (\<lambda>x. fst x) (exec_gpv (LeftO b K) \<A> ((st0, None), (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty)))
      = map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None))"
  proof -
    have "rel_spmf (=) (map_spmf (\<lambda>x. fst x) (exec_gpv (LeftO b K) \<A> ((st0, None), (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty))))
        (map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None)))"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF bisim]) auto
    then show ?thesis by (simp add: spmf_rel_eq)
  qed
  have "map_spmf (\<lambda>x. fst x) (exec_gpv (game_oracle b None False K) (couple_from True st0 \<A>) (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty))
      = map_spmf (\<lambda>x. fst x) (exec_gpv (LeftO b K) \<A> ((st0, None), (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty)))"
    unfolding couple_from_def LeftO_def
    by (simp add: exec_gpv_bind exec_gpv_inline map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  then show ?thesis using eq by simp
qed

end

context coupled_release_stable
begin

text \<open>From a reachable state, with stable freshness, the unchecked oracle never differs from
  the checked one.\<close>

lemma prot_exec_unchecked_from:
  assumes "reach st0"
  shows "map_spmf fst (exec_gpv (prot_oracle False b K) \<A> (st0, {}, None))
       = map_spmf fst (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None))"
proof -
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> (s1' = s2' \<and> Pinv s1'))
      (exec_gpv (prot_oracle False b K) \<A> (st0, {}, None)) (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None))"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s1 s2. s1 = s2 \<and> Pinv s1"])
    show "(st0, {}, None) = (st0, {}, None) \<and> Pinv (st0, {}, None)" using assms by (simp add: Pinv_def)
  next
    fix s1 s2 :: "('g, 'f, 'c) pstate" and q
    assume a: "s1 = s2 \<and> Pinv s1"
    from a have e: "s1 = s2" by (rule conjunct1)
    from a have P1: "Pinv s1" by (rule conjunct2)
    have P: "Pinv s2" unfolding e[symmetric] by (rule P1)
    show "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> s1' = s2' \<and> Pinv s1') (prot_oracle False b K s1 q) (prot_oracle True b K s2 q)"
      unfolding e oracle_free[OF P] by (rule rel_spmf_reflI) (auto dest: Pinv_step[OF P])
  qed
  have "rel_spmf (=) (map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle False b K) \<A> (st0, {}, None)))
      (map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (st0, {}, None)))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF bisim]) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

end

section \<open>The composed game\<close>

text \<open>
  \<open>composed_release\<close>: a key-generation session in the sense of \<open>attempt_keygen\<close>, a consensus
  execution with the four coupling facts of \<open>coupled_release\<close>, and \<open>cstart\<close>, which gives the
  consensus state in which the parties corrupted during key generation are corrupted.
  \<open>cstart C = None\<close> means that the set C is outside what the consensus model allows (more
  corruptions than its bound); the game then stops with no output. The assumption
  \<open>cstart_ok\<close> says that a state \<open>cstart\<close> returns is reachable and has C corrupted.
\<close>

type_synonym ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2 =
  "aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'o list \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv"

locale composed_release =
  attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa> + execution cinit cstep
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes corrupted :: "'st \<Rightarrow> nat set"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and fresh :: "'st \<Rightarrow> 'slot \<Rightarrow> bool"
    and cstart :: "nat set \<Rightarrow> 'st option"
  assumes co_corrupted_mono: "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and co_shared_mono: "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> shared st \<subseteq> shared st'"
    and co_corrupt_le: "reach st \<Longrightarrow> card {j. j < n \<and> j \<in> corrupted st} \<le> d"
    and co_exposure: "\<lbrakk> reach st; fresh st s \<rbrakk> \<Longrightarrow> card {j. j < n \<and> (j \<in> corrupted st \<or> (j, s) \<in> shared st)} \<le> d"
    and cstart_ok: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d; cstart C = Some st0 \<rbrakk> \<Longrightarrow> reach st0 \<and> C \<subseteq> corrupted st0"

sublocale composed_release \<subseteq> cp: coupled_release keygen encaps decaps kem_key_gen n d share slot_list
    cinit cstep corrupted shared fresh
  by unfold_locales
     (erule (1) co_corrupted_mono | erule (1) co_shared_mono | erule co_corrupt_le | erule (1) co_exposure)+

context composed_release
begin

text \<open>
  The second stage of the composed game. If every slot's current attempt is \<open>ok\<close> and the set
  corrupted during key generation is one the consensus allows, the adversary (which has seen
  the views and now sees the openings) plays the protocol game of \<open>Coupled_Release\<close> on the
  key table the sessions produced, from the consensus state \<open>cstart\<close> gives.
\<close>

definition comp_body2 :: "bool \<Rightarrow> bool \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2 \<Rightarrow> aidx
    \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'o list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "comp_body2 chk b \<P> \<iota> vs ops K' okb = (if okb then
      (case cstart (fst \<iota>) of
         Some st0 \<Rightarrow> map_spmf fst (exec_gpv (cp.prot_oracle chk b K') (\<P> \<iota> vs ops) (st0, {}, None))
       | None \<Rightarrow> return_pmf None)
    else return_pmf None)"

text \<open>
  The composed game. Stage 1 is that of \<open>Attempts.real_game\<close>, verbatim: one session per slot
  with up to \<open>\<kappa> + 1\<close> attempts, and the strategy \<open>\<sigma>\<close> corrupts parties and aborts attempts, each
  move a function of what it has seen. Stage 2 is the protocol game.
\<close>

definition comp_game :: "bool \<Rightarrow> bool \<Rightarrow> (('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2 \<Rightarrow> bool spmf" where
  "comp_game chk b \<sigma> \<P> = do {
     zs \<leftarrow> iid M att;
     let \<iota> = corr \<sigma> zs;
     comp_body2 chk b \<P> \<iota> (pview \<iota> zs) (opns_of (pposts \<iota> zs)) (K_of (pposts \<iota> zs))
       (list_all (\<lambda>p. p \<noteq> None) (pposts \<iota> zs)) }"

definition comp_adv :: "bool \<Rightarrow> (('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2 \<Rightarrow> real" where
  "comp_adv chk \<sigma> \<P> = \<bar>spmf (comp_game chk True \<sigma> \<P>) True - spmf (comp_game chk False \<sigma> \<P>) True\<bar>"

text \<open>The protocol adversary as a second stage of \<open>Attempts.real_game\<close>.\<close>

definition wrap :: "('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2" where
  "wrap \<P> = (\<lambda>\<iota> vs ops. case cstart (fst \<iota>) of
       Some st0 \<Rightarrow> cp.couple_from True st0 (\<P> \<iota> vs ops) | None \<Rightarrow> Fail)"

lemma corr_asets: "corr \<sigma> zs \<in> asets n d M \<kappa> C0"
  unfolding corr_def by (rule arun_asets) (rule aidx0_asets)

lemma comp_body2_wrap:
  assumes "\<iota> \<in> asets n d M \<kappa> C0"
  shows "comp_body2 True b \<P> \<iota> vs ops K' okb = body2 b (wrap \<P>) \<iota> vs ops K' okb"
proof (cases okb)
  case False
  then show ?thesis by (simp add: comp_body2_def body2_def)
next
  case True
  from assms have C: "C0 \<subseteq> fst \<iota>" "fst \<iota> \<subseteq> {..<n}" "card (fst \<iota>) \<le> d" by (auto simp add: asets_def)
  show ?thesis
  proof (cases "cstart (fst \<iota>)")
    case None
    then show ?thesis using True by (simp add: comp_body2_def body2_def wrap_def)
  next
    case (Some st0)
    have r: "reach st0" and sub: "fst \<iota> \<subseteq> corrupted st0" using cstart_ok[OF C Some] by auto
    have sub': "fst \<iota> \<subseteq> {j. j < n \<and> j \<in> corrupted st0}" using sub C(2) by auto
    show ?thesis using True Some by (simp add: comp_body2_def body2_def wrap_def cp.prot_exec_from[OF r sub'])
  qed
qed

text \<open>The composed game is the key-generation game of \<open>Attempts\<close> whose second stage is the
  wrapped protocol adversary.\<close>

theorem comp_game_is_real_game: "comp_game True b \<sigma> \<P> = real_game b \<sigma> (wrap \<P>)"
  unfolding comp_game_def real_game_def body_def Let_def
  by (rule bind_spmf_cong[OF refl]) (rule comp_body2_wrap[OF corr_asets])

text \<open>
  The composed theorem. The game in which the adversary corrupts and aborts during key
  generation and then runs the consensus on the generated keys equals the release game with
  the ideal key generation, run by the simulator of \<open>Attempts\<close> around the wrapper of
  \<open>Coupled_Release\<close>.
\<close>

theorem composed_is_ideal: "comp_game True b \<sigma> \<P> = release_game b (sim \<sigma> (wrap \<P>))"
  by (simp add: comp_game_is_real_game attempts_real_is_ideal)

theorem composed_secure:
  "comp_adv True \<sigma> \<P> \<le> M * cca_adv (release_reduction (sim \<sigma> (wrap \<P>)))"
  using attempts_secure[of \<sigma> "wrap \<P>"] by (simp add: comp_adv_def real_adv_def comp_game_is_real_game)

end

locale composed_release_stable = composed_release +
  assumes co_fresh_stable: "\<lbrakk> reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
begin

lemma comp_body2_unchecked:
  assumes "\<iota> \<in> asets n d M \<kappa> C0"
  shows "comp_body2 False b \<P> \<iota> vs ops K' okb = comp_body2 True b \<P> \<iota> vs ops K' okb"
proof -
  interpret s: coupled_release_stable keygen encaps decaps kem_key_gen n d share slot_list
      cinit cstep corrupted shared fresh
    by unfold_locales (erule (2) co_fresh_stable)
  from assms have C: "C0 \<subseteq> fst \<iota>" "fst \<iota> \<subseteq> {..<n}" "card (fst \<iota>) \<le> d" by (auto simp add: asets_def)
  show ?thesis
  proof (cases "cstart (fst \<iota>)")
    case None
    then show ?thesis by (simp add: comp_body2_def)
  next
    case (Some st0)
    have r: "reach st0" using cstart_ok[OF C Some] by auto
    show ?thesis using Some by (simp add: comp_body2_def s.prot_exec_unchecked_from[OF r])
  qed
qed

theorem comp_unchecked_game: "comp_game False b \<sigma> \<P> = comp_game True b \<sigma> \<P>"
  unfolding comp_game_def Let_def
  by (rule bind_spmf_cong[OF refl]) (rule comp_body2_unchecked[OF corr_asets])

theorem composed_secure_unchecked:
  "comp_adv False \<sigma> \<P> \<le> M * cca_adv (release_reduction (sim \<sigma> (wrap \<P>)))"
  using composed_secure[of \<sigma> \<P>] unfolding comp_adv_def comp_unchecked_game .

end

section \<open>The Tendermint model after key generation\<close>

text \<open>The Tendermint state in which exactly the parties of C are corrupted and nothing else has
  happened. It is reachable from the initial state by |C| corruption events when C is a set of
  at most f parties.\<close>

definition tm_start :: "nat \<Rightarrow> nat set \<Rightarrow> 'v tstate option" where
  "tm_start f C = (if C \<subseteq> {..<3 * f + 1} \<and> card C \<le> f then Some (tinit\<lparr>tstate.corr := C\<rparr>) else None)"

lemma reach_corrupt_set:
  assumes "finite C" "C \<subseteq> {..<3 * f + 1}" "card C \<le> f"
  shows "execution.reach tinit (tstep f False) ((tinit :: 'v tstate)\<lparr>tstate.corr := C\<rparr>)"
  using assms
proof (induction C rule: finite_induct)
  case empty
  have "(tinit :: 'v tstate)\<lparr>tstate.corr := {}\<rparr> = tinit" by (simp add: tinit_def)
  then show ?case by (simp add: execution.reach_init)
next
  case (insert p C)
  have c: "card C < f" using insert.hyps insert.prems(2) by simp
  have r: "execution.reach tinit (tstep f False) ((tinit :: 'v tstate)\<lparr>tstate.corr := C\<rparr>)"
    using insert.IH insert.prems c by simp
  have "tstep f False ((tinit :: 'v tstate)\<lparr>tstate.corr := C\<rparr>) (Corrupt p) = Some (tinit\<lparr>tstate.corr := insert p C\<rparr>)"
    using insert.hyps(2) insert.prems(1) c by simp
  with r show ?case by (rule execution.reach_step)
qed

lemma tm_start_ok:
  assumes "tm_start f C = Some st0"
  shows "execution.reach tinit (tstep f False) (st0 :: 'v tstate) \<and> C \<subseteq> tstate.corr st0"
proof -
  from assms have C: "C \<subseteq> {..<3 * f + 1}" "card C \<le> f" and st0: "st0 = tinit\<lparr>tstate.corr := C\<rparr>"
    by (auto simp add: tm_start_def split: if_split_asm)
  have "finite C" using C(1) by (rule finite_subset) simp
  then show ?thesis using reach_corrupt_set[of C f] C st0 by simp
qed

text \<open>
  A key-generation session for n = 3f + 1 parties, sharing degree d with f \<le> d, followed by the
  Tendermint model with rule (a): a slot is a value, and a party sends its share of the key of
  v only after it has decided v.
\<close>

locale tendermint_attempts =
  attempt_keygen keygen encaps decaps kem_key_gen "3 * f + 1" d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa>
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'val list"
    and pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat +
  assumes ta_f_le_d: "f \<le> d"

sublocale tendermint_attempts \<subseteq> und: composed_release keygen encaps decaps kem_key_gen "3 * f + 1" d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa>
    tinit "tstep f False" tstate.corr "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    "\<lambda>st s. \<forall>j. s \<notin> {v. \<exists>r. dec (ps st j) = Some (r, v)}" "tm_start f"
proof (intro composed_release.intro attempt_keygen_axioms composed_release_axioms.intro, goal_cases)
  interpret rad: release_after_decision tinit "tstep f False" f tstate.corr
      "\<lambda>st i. {v :: 'val. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)" "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    by (rule tm_release_after_decision)
  {
    case (1 st e st') then show ?case by (rule rad.corrupted_mono)
  next
    case (2 st e st') then show ?case by (rule rad.shared_mono)
  next
    case (3 st)
    have "card {j. j < 3 * f + 1 \<and> j \<in> tstate.corr st} \<le> card (tstate.corr st)"
      by (rule card_mono) (use rad.finite_corrupted[OF 3] in auto)
    then show ?case using rad.corrupted_bound[OF 3] ta_f_le_d by linarith
  next
    case (4 st s)
    then show ?case using rad.undecided_sealed(2)[of st s] ta_f_le_d by (simp add: rad.exposed_def)
  next
    case (5 C st0)
    then show ?case using tm_start_ok[of f C st0] by simp
  }
qed

sublocale tendermint_attempts \<subseteq> oth: composed_release_stable keygen encaps decaps kem_key_gen "3 * f + 1" d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa>
    tinit "tstep f False" tstate.corr "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    "\<lambda>st s. \<exists>i s'. s' \<in> {v. \<exists>r. dec (ps st i) = Some (r, v)} \<and> s \<noteq> s'" "tm_start f"
proof (intro composed_release_stable.intro composed_release.intro attempt_keygen_axioms composed_release_axioms.intro
      composed_release_stable_axioms.intro, goal_cases)
  interpret rad: release_after_decision tinit "tstep f False" f tstate.corr
      "\<lambda>st i. {v :: 'val. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)" "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
    by (rule tm_release_after_decision)
  {
    case (1 st e st') then show ?case by (rule rad.corrupted_mono)
  next
    case (2 st e st') then show ?case by (rule rad.shared_mono)
  next
    case (3 st)
    have "card {j. j < 3 * f + 1 \<and> j \<in> tstate.corr st} \<le> card (tstate.corr st)"
      by (rule card_mono) (use rad.finite_corrupted[OF 3] in auto)
    then show ?case using rad.corrupted_bound[OF 3] ta_f_le_d by linarith
  next
    case (4 st s)
    then obtain i s' where d: "s' \<in> {v. \<exists>r. dec (ps st i) = Some (r, v)}" "s \<noteq> s'" by blast
    have u: "\<forall>j. s \<notin> {v. \<exists>r. dec (ps st j) = Some (r, v)}" using rad.agreement[OF 4(1) _ d(1)] d(2) by blast
    show ?case using rad.undecided_sealed(2)[OF 4(1) u] ta_f_le_d by (simp add: rad.exposed_def)
  next
    case (5 C st0)
    then show ?case using tm_start_ok[of f C st0] by simp
  next
    case (6 st s e st')
    then show ?case using rad.decided_stable[of st e st'] by blast
  }
qed

section \<open>The core session with its full pre-opening state, then Tendermint\<close>

text \<open>
  The session of \<open>Core_Protocol\<close> (bit candidates and the rows of the shared randomness r),
  with the pre-opening view of \<open>Full_State\<close> and the aborts of \<open>Attempts\<close> (locale \<open>core_full\<close>),
  for n = 3f + 1 parties and f \<le> d. The secret part of a key is the secret vector joined with
  r; the decapsulation function is a parameter (\<open>Composed_Shared_Z\<close> takes the one that reads z
  off r).
\<close>

locale tendermint_core =
  core_full rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen "3 * f + 1" d slot_list \<kappa> kty
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m + 'w::finite \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'val list"
    and \<kappa> :: nat
    and kty :: "'kk::finite itself" +
  assumes tc_f_le_d: "f \<le> d"

sublocale tendermint_core \<subseteq> tk: tendermint_attempts bits_keygen encaps decaps kem_key_gen f d
    "shamir_share (gf_points (3 * f + 1)) d" slot_list
    rho_gen rho_of "fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf" fviewz fresz "\<lambda>_. True"
    "\<lambda>\<pi> r'. ckpz \<pi> (fst r')" "\<lambda>\<pi> r'. csshz \<pi> (fst r')" "\<lambda>\<pi> r'. copnz \<pi> (fst r')" caux
    "\<lambda>C r'. csopnz C (fst r')" ctrz "{}" \<kappa>
  by (intro tendermint_attempts.intro fs.ext.attempt_keygen_axioms tendermint_attempts_axioms.intro tc_f_le_d)

context tendermint_core
begin

text \<open>
  The composed statements for the core session and the Tendermint model.

  Sealed while undecided: the challenge is for a value that no party has decided, and the game
  refuses a consensus step in which a party decides it. Sealed once decided otherwise: the
  challenge is for a value such that a different value has been decided, and no step is
  refused. In both, the advantage is at most the number of values times the IND-CCA advantage,
  against the KEM whose keys are \<open>key_of\<close> of a seed and fair bits, of an explicit adversary.
\<close>

theorem core_tendermint_is_ideal:
  "tk.und.comp_game True b \<sigma> \<P> = release_game b (fs.ext.sim \<sigma> (tk.und.wrap \<P>))"
  by (rule tk.und.composed_is_ideal)

theorem core_tendermint_sealed_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
  by (rule tk.und.composed_secure)

theorem core_tendermint_sealed_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
  by (rule tk.oth.composed_secure_unchecked)

text \<open>With d = f, the degree the modelled protocol produces, no corruption set that key
  generation allows is outside the consensus model: the game never stops for that reason.\<close>

lemma tm_start_total:
  assumes "d = f" "C \<subseteq> {..<3 * f + 1}" "card C \<le> d"
  shows "tm_start f C = Some ((tinit :: 'val tstate)\<lparr>tstate.corr := C\<rparr>)"
  using assms by (simp add: tm_start_def)

end

text \<open>An instance: f = 1 (four parties), d = 1, two values, the toy core session with
  challenges in F^2 and two attempts per slot.\<close>

global_interpretation toy_tm_core: tendermint_core "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 1 1 "[False, True]" 1 "TYPE(bool)"
proof
  show "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v False)" "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v True)"
    "vlinear (\<lambda>s :: unit \<Rightarrow> gf3329. s)"
    by (simp_all add: vlinear_def)
  show "surj (\<lambda>v :: bool \<Rightarrow> gf3329. (\<lambda>_ :: unit. v False, \<lambda>_ :: unit. v True))"
    by (rule surjI[where f="\<lambda>st. \<lambda>b. if b then snd st () else fst st ()"]) (auto simp add: fun_eq_iff)
qed (auto simp add: UNIV_bool)

end
