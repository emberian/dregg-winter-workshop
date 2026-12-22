theory Coupled_ROM
  imports Coupled_Release Threshold_MLKEM_Release.ROM_Release
begin

text \<open>
  End to end. The protocol game of \<open>Coupled_Release\<close>, with the keys of all slots produced by
  the MPC's bit generation (the adversary is given every opened square), and with the
  implicit-rejection value of every slot derived by a random oracle that the adversary can
  query. The bound is in terms of the IND-CCA advantage against the KEM with standard key
  generation (a short seed expanded into \<open>\<rho>\<close> and the bits, and a uniform z), the two
  pseudorandomness terms of the seed expansion, and the two key-recovery terms.

  Scope, unchanged from \<open>Coupled_Release\<close>: key generation is an ideal functionality. The game
  lets the adversary corrupt adaptively; the MPC in the code is analysed only for static
  corruption in a synchronous model, and nothing here says it realizes this functionality.
  \<open>mk\<close>, encapsulation and decapsulation are abstract functions; the oracle is independent of
  them (see the text of \<open>ROM_Release\<close>).
\<close>

section \<open>The protocol game with a random oracle\<close>

locale coupled_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp n d slot_list + execution cinit cstep
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes corrupted :: "'st \<Rightarrow> nat set"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and fresh :: "'st \<Rightarrow> 'slot \<Rightarrow> bool"
  assumes cr_corrupted_mono: "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and cr_shared_mono: "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> shared st \<subseteq> shared st'"
    and cr_corrupt_le: "reach st \<Longrightarrow> card {j. j < n \<and> j \<in> corrupted st} \<le> d"
    and cr_exposure: "\<lbrakk> reach st; fresh st s \<rbrakk> \<Longrightarrow> card {j. j < n \<and> (j \<in> corrupted st \<or> (j, s) \<in> shared st)} \<le> d"
begin

context
  fixes h :: "'ek \<times> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z"
begin

interpretation D: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h (ek, s))" kem_key_gen n d slot_list
  by unfold_locales (rule rom_axs)+

interpretation C: coupled_release D.bits_keygen encaps "\<lambda>ek s. decaps_z ek s (h (ek, s))" kem_key_gen n d
    "shamir_share (gf_points n) d" slot_list cinit cstep corrupted shared fresh
  by unfold_locales
     (erule (1) cr_corrupted_mono | erule (1) cr_shared_mono | erule cr_corrupt_le | erule (1) cr_exposure)+

text \<open>The protocol oracle with z = h (ek, vector), and the wrapper's callee (which does not
  depend on h).\<close>

definition protO where "protO = C.prot_oracle"
definition cconv where "cconv = C.conv"

definition protH :: "bool \<Rightarrow> bool \<Rightarrow> (gf3329 list list \<Rightarrow>
    (bool, ('ev, 'slot, 'c) pquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv) \<Rightarrow> bool spmf" where
  "protH chk b \<A> = squares \<bind> (\<lambda>sqs. C.prot_game chk b (with_h h (\<A> sqs)))"

text \<open>The wrapper as an oracle algorithm: protocol queries are converted as before, hash queries
  are handed through.\<close>

definition couple_rom where
  "couple_rom chk \<A> = (\<lambda>sqs. inline (pass (cconv chk)) (\<A> sqs) (cinit, None) \<bind> (\<lambda>(b', _). Done b'))"

lemma protH_alt:
  "protH chk b \<A> = pool \<bind> (\<lambda>(sqs, K). exec_gpv (plus_oracle (protO chk b K) (hO h)) (\<A> sqs) (cinit, {}, None)
       \<bind> (\<lambda>(b', _). return_spmf b'))"
  by (simp add: protH_def C.prot_game_def exec_with_h pool_def D.mpc_pool_exact squares_def protO_def
        pair_spmf_alt_def bind_spmf_assoc split_def)

lemma couple_step:
  "exec_gpv Q (C.couple chk (with_h h X)) s
   = exec_gpv Q (with_h h (inline (pass (cconv chk)) X (cinit, None) \<bind> (\<lambda>(b', _). Done b'))) s"
  by (simp add: C.couple_def cconv_def exec_gpv_bind exec_inline_with_h exec_with_h split_def)

lemma protH_leakH: "protH True b \<A> = leakH h b (couple_rom True \<A>)"
  by (simp add: protH_def C.prot_game_is_release_game leakH_def D.leak_game_release squares_def
        D.release_game_def D.guessed_game_def couple_step couple_rom_def)

end

text \<open>
  \<open>rom_prot_game\<close>: a random function h is drawn; the MPC produces the pool; the adversary is
  given the squares and plays the protocol game (it schedules the consensus, corrupts, reads
  the shares the protocol state entitles it to, gets dk of other slots, decapsulates, and
  challenges a fresh slot), where every decapsulation uses z = h (ek, vector); it may query h at
  any time.
\<close>

definition rom_prot_game :: "bool \<Rightarrow> bool \<Rightarrow> (gf3329 list list \<Rightarrow>
    (bool, ('ev, 'slot, 'c) pquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv) \<Rightarrow> bool spmf" where
  "rom_prot_game chk b \<A> = do {
     h \<leftarrow> rand_fun zp Map.empty;
     (sqs, K) \<leftarrow> pool;
     (b', _) \<leftarrow> exec_gpv (plus_oracle (protO h chk b K) (hO h)) (\<A> sqs) (cinit, {}, None);
     return_spmf b' }"

definition rom_prot_adv :: "bool \<Rightarrow> (gf3329 list list \<Rightarrow>
    (bool, ('ev, 'slot, 'c) pquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv) \<Rightarrow> real" where
  "rom_prot_adv chk \<A> = \<bar>spmf (rom_prot_game chk True \<A>) True - spmf (rom_prot_game chk False \<A>) True\<bar>"

lemma rom_prot_game_h: "rom_prot_game chk b \<A> = rand_fun zp Map.empty \<bind> (\<lambda>h. protH h chk b \<A>)"
  by (simp add: rom_prot_game_def protH_alt)

text \<open>The protocol game in the random-oracle model is the release game in the random-oracle
  model run by the wrapper.\<close>

theorem rom_prot_game_is_leak_game:
  "rom_prot_game True b \<A> = rom_leak_game b (couple_rom True \<A>)"
  by (simp add: rom_prot_game_h rom_leak_game_h protH_leakH)

text \<open>\<open>prot_red \<A>\<close> is the oracle reduction for a protocol adversary: the reduction of
  \<open>ROM_Release\<close> run on the wrapped adversary.\<close>

abbreviation prot_red where "prot_red \<A> \<equiv> rom_red (couple_rom True \<A>)"

theorem coupled_rom_secure:
  "rom_prot_adv True \<A> \<le> length slot_list * rom_bound seed_gen expand (prot_red \<A>)"
  using rom_leak_secure_seeded[of "couple_rom True \<A>" seed_gen expand]
  by (simp add: rom_prot_adv_def rom_leak_adv_def rom_prot_game_is_leak_game)

end

section \<open>When freshness is stable, no step is ever refused\<close>

locale coupled_rom_stable = coupled_rom +
  assumes cr_fresh_stable: "\<lbrakk> reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
begin

lemma protH_unchecked: "protH h False b \<A> = protH h True b \<A>"
proof -
  interpret D: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  interpret C: coupled_release_stable D.bits_keygen encaps "\<lambda>ek s. decaps_z ek s (h (ek, s))" kem_key_gen n d
      "shamir_share (gf_points n) d" slot_list cinit cstep corrupted shared fresh
    by unfold_locales
       (erule (1) cr_corrupted_mono | erule (1) cr_shared_mono | erule cr_corrupt_le | erule (1) cr_exposure
        | erule (2) cr_fresh_stable)+
  show ?thesis by (simp add: protH_def C.unchecked_game)
qed

theorem rom_unchecked_game: "rom_prot_game False b \<A> = rom_prot_game True b \<A>"
  by (simp add: rom_prot_game_h protH_unchecked)

theorem coupled_rom_secure_unchecked:
  "rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (prot_red \<A>)"
  using coupled_rom_secure[of \<A> seed_gen expand] unfolding rom_prot_adv_def rom_unchecked_game .

end

section \<open>Rule (a) and a BFT consensus\<close>

locale release_after_decision_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" d slot_list +
  release_after_decision cinit cstep f corrupted decided conflict shared
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and f d :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared +
  assumes rad_f_le_d: "f \<le> d"

sublocale release_after_decision_rom \<subseteq> undecided: coupled_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp
  "3 * f + 1" d slot_list cinit cstep corrupted shared "\<lambda>st s. \<forall>j. s \<notin> decided st j"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] rad_f_le_d by linarith
next
  case (4 st s)
  then show ?case using undecided_sealed(2)[of st s] rad_f_le_d by (simp add: exposed_def)
qed

sublocale release_after_decision_rom \<subseteq> otherwise: coupled_rom_stable rho_gen key_of nbits encaps decaps_z kem_key_gen zp
  "3 * f + 1" d slot_list cinit cstep corrupted shared "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] rad_f_le_d by linarith
next
  case (4 st s)
  then obtain i s' where "s' \<in> decided st i" "conflict s s'" by blast
  then show ?case using conflicting_decision_seals(3)[OF 4(1) _ _ later_refl, of s' i s] rad_f_le_d by (simp add: exposed_def)
next
  case (5 st s e st')
  then show ?case using decided_stable[of st e st'] by blast
qed

section \<open>The Tendermint model\<close>

text \<open>
  n = 3f + 1 parties run the Tendermint model of \<open>Tendermint_Model\<close> (the adversary chooses
  every event; at most f corruptions, adaptive). A slot is a value. A party sends its share of
  the key of v only after it has decided v (rule a). The sharing has degree d with f \<le> d.
\<close>

locale tendermint_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" d slot_list
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and f d :: nat
    and slot_list :: "'v list" +
  assumes tm_f_le_d: "f \<le> d"

sublocale tendermint_rom \<subseteq> tm: release_after_decision_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp f d slot_list
  tinit "tstep f False" corr "\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
  by (intro release_after_decision_rom.intro rom_release_axioms tm_release_after_decision
      release_after_decision_rom_axioms.intro tm_f_le_d)

context tendermint_rom
begin

text \<open>
  Sealed while undecided. The challenge is for a value that no party has decided; the game
  refuses a consensus step in which a party decides it, and nothing else.
\<close>

theorem tendermint_sealed_while_undecided:
  "tm.undecided.rom_prot_adv True \<A> \<le> length slot_list * rom_bound seed_gen expand (tm.undecided.prot_red \<A>)"
  by (rule tm.undecided.coupled_rom_secure)

text \<open>
  Sealed once decided otherwise. The challenge is for a value v such that some party has
  decided a different value; from then on no step is refused.
\<close>

theorem tendermint_sealed_once_decided_otherwise:
  "tm.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (tm.otherwise.prot_red \<A>)"
  by (rule tm.otherwise.coupled_rom_secure_unchecked)

end

text \<open>An instance: f = 1 (four parties), d = 1, two values, the toy KEM of \<open>GF3329\<close> with a
  one-bit oracle value.\<close>

global_interpretation toy_tm: tendermint_rom "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV"
  "pmf_of_set (UNIV :: bool set)" 1 1 "[False, True]"
  by unfold_locales simp_all

end
