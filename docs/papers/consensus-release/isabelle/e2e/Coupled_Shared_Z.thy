theory Coupled_Shared_Z
  imports Consensus_Coupling.Coupled_Release Shared_Z
begin

text \<open>
  End to end in the standard model. The protocol game of \<open>Coupled_Release\<close> with the keys of
  all slots produced by the ideal key generation of \<open>MLKEM_Keygen\<close> (the adversary is given
  every opened square), for the KEM whose shared secret is (\<open>\<hat>s\<close>, r) and whose
  implicit-rejection value is z = G r. The bound is the number of slots times (IND-CCA
  advantage against the KEM with seeded key generation and uniform z + two seed-expansion
  terms + two pseudorandom-generator terms for G). No random oracle is used, so there is no
  key-recovery term, and no term for runs that do not end: every step is an equality of games
  or a difference of two games run by one distinguisher.

  Scope, unchanged: key generation is ideal here (theory \<open>Composed_Keygen\<close> replaces it by the
  modelled session); \<open>mk\<close>, encapsulation and decapsulation are abstract functions.
\<close>

section \<open>The protocol game with keys from the MPC's bits, standard model\<close>

locale coupled_mpc =
  mpc_release rho_gen key_of nbits encaps decaps kem_key_gen n d slot_list + execution cinit cstep
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes corrupted :: "'st \<Rightarrow> nat set"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and fresh :: "'st \<Rightarrow> 'slot \<Rightarrow> bool"
  assumes cm_corrupted_mono: "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and cm_shared_mono: "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> shared st \<subseteq> shared st'"
    and cm_corrupt_le: "reach st \<Longrightarrow> card {j. j < n \<and> j \<in> corrupted st} \<le> d"
    and cm_exposure: "\<lbrakk> reach st; fresh st s \<rbrakk> \<Longrightarrow> card {j. j < n \<and> (j \<in> corrupted st \<or> (j, s) \<in> shared st)} \<le> d"

sublocale coupled_mpc \<subseteq> cp: coupled_release bits_keygen encaps decaps kem_key_gen n d
    "shamir_share (gf_points n) d" slot_list cinit cstep corrupted shared fresh
  by unfold_locales
     (erule (1) cm_corrupted_mono | erule (1) cm_shared_mono | erule cm_corrupt_le | erule (1) cm_exposure)+

context coupled_mpc
begin

text \<open>
  \<open>leak_prot_game\<close>: the MPC produces the pool; the adversary is given the squares and plays the
  protocol game of \<open>Coupled_Release\<close> on the pool's keys (it schedules the consensus, corrupts,
  reads the shares the protocol state entitles it to, gets dk of other slots, decapsulates, and
  challenges a fresh slot).
\<close>

definition leak_prot_game :: "bool \<Rightarrow> bool \<Rightarrow> (gf3329 list list \<Rightarrow>
    (bool, ('ev, 'slot, 'c) pquery, ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer) gpv) \<Rightarrow> bool spmf" where
  "leak_prot_game chk b \<A> = do {
     (sqs, K) \<leftarrow> mpc_pool;
     (b', _) \<leftarrow> exec_gpv (cp.prot_oracle chk b K) (\<A> sqs) (cinit, {}, None);
     return_spmf b' }"

definition leak_prot_adv :: "bool \<Rightarrow> (gf3329 list list \<Rightarrow>
    (bool, ('ev, 'slot, 'c) pquery, ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer) gpv) \<Rightarrow> real" where
  "leak_prot_adv chk \<A> = \<bar>spmf (leak_prot_game chk True \<A>) True - spmf (leak_prot_game chk False \<A>) True\<bar>"

text \<open>The wrapper of \<open>Coupled_Release\<close>, applied for every list of squares.\<close>

definition couple_sq where "couple_sq chk \<A> = (\<lambda>sqs. cp.couple chk (\<A> sqs))"

lemma leak_prot_game_alt:
  "leak_prot_game chk b \<A> = iid (length slot_list) sq_gen \<bind> (\<lambda>sqs. cp.prot_game chk b (\<A> sqs))"
  by (simp add: leak_prot_game_def mpc_pool_exact cp.prot_game_def pair_spmf_alt_def bind_spmf_assoc)

theorem leak_prot_game_is_leak_game:
  "leak_prot_game True b \<A> = leak_game b (couple_sq True \<A>)"
  by (simp add: leak_prot_game_alt cp.prot_game_is_release_game leak_game_release couple_sq_def)

text \<open>\<open>prot_red \<A>\<close> is the IND-CCA adversary for a protocol adversary: the reduction of
  \<open>MLKEM_Keygen\<close> run on the wrapped adversary.\<close>

abbreviation prot_red where "prot_red \<A> \<equiv> leak_reduction (couple_sq True \<A>)"

theorem coupled_mpc_secure:
  "leak_prot_adv True \<A> \<le> length slot_list * cca_adv (prot_red \<A>)"
  using mpc_release_secure[of "couple_sq True \<A>"]
  by (simp add: leak_prot_adv_def leak_adv_def leak_prot_game_is_leak_game)

end

locale coupled_mpc_stable = coupled_mpc +
  assumes cm_fresh_stable: "\<lbrakk> reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
begin

theorem leak_unchecked_game: "leak_prot_game False b \<A> = leak_prot_game True b \<A>"
proof -
  interpret s: coupled_release_stable bits_keygen encaps decaps kem_key_gen n d
      "shamir_share (gf_points n) d" slot_list cinit cstep corrupted shared fresh
    by unfold_locales (erule (2) cm_fresh_stable)
  show ?thesis by (simp add: leak_prot_game_alt s.unchecked_game)
qed

theorem coupled_mpc_secure_unchecked:
  "leak_prot_adv False \<A> \<le> length slot_list * cca_adv (prot_red \<A>)"
  using coupled_mpc_secure[of \<A>] unfolding leak_prot_adv_def leak_unchecked_game .

end

section \<open>Rule (a) and a BFT consensus\<close>

locale release_after_decision_mpc =
  mpc_release rho_gen key_of nbits encaps decaps kem_key_gen "3 * f + 1" d slot_list +
  release_after_decision cinit cstep f corrupted decided conflict shared
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared +
  assumes ram_f_le_d: "f \<le> d"

sublocale release_after_decision_mpc \<subseteq> undecided: coupled_mpc rho_gen key_of nbits encaps decaps kem_key_gen
  "3 * f + 1" d slot_list cinit cstep corrupted shared "\<lambda>st s. \<forall>j. s \<notin> decided st j"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] ram_f_le_d by linarith
next
  case (4 st s)
  then show ?case using undecided_sealed(2)[of st s] ram_f_le_d by (simp add: exposed_def)
qed

sublocale release_after_decision_mpc \<subseteq> otherwise: coupled_mpc_stable rho_gen key_of nbits encaps decaps kem_key_gen
  "3 * f + 1" d slot_list cinit cstep corrupted shared "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] ram_f_le_d by linarith
next
  case (4 st s)
  then obtain i s' where "s' \<in> decided st i" "conflict s s'" by blast
  then show ?case using conflicting_decision_seals(3)[OF 4(1) _ _ later_refl, of s' i s] ram_f_le_d by (simp add: exposed_def)
next
  case (5 st s e st')
  then show ?case using decided_stable[of st e st'] by blast
qed

section \<open>The Tendermint model with the shared vector (\<open>\<hat>s\<close>, r)\<close>

text \<open>
  n = 3f + 1 parties run the Tendermint model of \<open>Tendermint_Model\<close> (the adversary chooses
  every event; at most f corruptions, adaptive). A slot is a value. A party sends its share of
  the key of v, that is, of \<open>\<hat>s\<close> and of r, only after it has decided v (rule a). The sharing has
  degree d with f \<le> d. Decapsulation uses z = G r.
\<close>

locale tendermint_shared_z =
  shared_z_release rho_gen key_of nbits encaps decaps_z G kem_key_gen "3 * f + 1" d slot_list keys0 rgen zgen
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite + 'w::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and G :: "('w \<Rightarrow> gf3329) \<Rightarrow> 'z"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'v list"
    and keys0 :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf"
    and rgen :: "('w \<Rightarrow> gf3329) spmf"
    and zgen :: "'z spmf" +
  assumes tsz_f_le_d: "f \<le> d"

sublocale tendermint_shared_z \<subseteq> tm: release_after_decision_mpc rho_gen key_of nbits encaps "dec_shared decaps_z G"
  kem_key_gen f d slot_list
  tinit "tstep f False" corr "\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
  by (intro release_after_decision_mpc.intro mpc_release_axioms tm_release_after_decision
      release_after_decision_mpc_axioms.intro tsz_f_le_d)

context tendermint_shared_z
begin

text \<open>
  Sealed while undecided. The challenge is for a value that no party has decided; the game
  refuses a consensus step in which a party decides it, and nothing else.
\<close>

theorem tendermint_sealed_while_undecided_std:
  "tm.undecided.leak_prot_adv True \<A> \<le> length slot_list * sz_bound (tm.undecided.prot_red \<A>)"
proof -
  have "tm.undecided.leak_prot_adv True \<A> \<le> length slot_list * cca_adv (tm.undecided.prot_red \<A>)"
    by (rule tm.undecided.coupled_mpc_secure)
  also have "\<dots> \<le> length slot_list * sz_bound (tm.undecided.prot_red \<A>)"
    by (rule mult_left_mono[OF shared_z_cca]) simp
  finally show ?thesis .
qed

text \<open>
  Sealed once decided otherwise. The challenge is for a value v such that some party has
  decided a different value; from then on no step is refused.
\<close>

theorem tendermint_sealed_once_decided_otherwise_std:
  "tm.otherwise.leak_prot_adv False \<A> \<le> length slot_list * sz_bound (tm.otherwise.prot_red \<A>)"
proof -
  have "tm.otherwise.leak_prot_adv False \<A> \<le> length slot_list * cca_adv (tm.otherwise.prot_red \<A>)"
    by (rule tm.otherwise.coupled_mpc_secure_unchecked)
  also have "\<dots> \<le> length slot_list * sz_bound (tm.otherwise.prot_red \<A>)"
    by (rule mult_left_mono[OF shared_z_cca]) simp
  finally show ?thesis .
qed

end

text \<open>The same with r an independent uniform vector (\<open>mpc_shared_z\<close>), against seeded key
  generation, for an arbitrary map G.\<close>

locale tendermint_mpc_shared_z =
  mpc_shared_z rho_gen key_of0 nbits0 encaps decaps_z G kem_key_gen zgen "3 * f + 1" d slot_list
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and G :: "('w::finite \<Rightarrow> gf3329) \<Rightarrow> 'z"
    and kem_key_gen :: "'k spmf"
    and zgen :: "'z spmf"
    and f d :: nat
    and slot_list :: "'v list" +
  assumes tmsz_f_le_d: "f \<le> d"

sublocale tendermint_mpc_shared_z \<subseteq> tsz: tendermint_shared_z "pair_spmf rho_gen rgen" key_of nbits0 encaps decaps_z G kem_key_gen
  f d slot_list keys0 rgen zgen
  by (intro tendermint_shared_z.intro sz.shared_z_release_axioms tendermint_shared_z_axioms.intro tmsz_f_le_d)

context tendermint_mpc_shared_z
begin

theorem tendermint_sealed_while_undecided_seeded:
  "tsz.tm.undecided.leak_prot_adv True \<A>
   \<le> length slot_list * std_bound seed_gen expand (tsz.tm.undecided.prot_red \<A>)"
proof -
  have "tsz.tm.undecided.leak_prot_adv True \<A> \<le> length slot_list * sz.sz_bound (tsz.tm.undecided.prot_red \<A>)"
    by (rule tsz.tendermint_sealed_while_undecided_std)
  also have "\<dots> \<le> length slot_list * std_bound seed_gen expand (tsz.tm.undecided.prot_red \<A>)"
    by (rule mult_left_mono[OF sz_bound_std]) simp
  finally show ?thesis .
qed

theorem tendermint_sealed_once_decided_otherwise_seeded:
  "tsz.tm.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * std_bound seed_gen expand (tsz.tm.otherwise.prot_red \<A>)"
proof -
  have "tsz.tm.otherwise.leak_prot_adv False \<A> \<le> length slot_list * sz.sz_bound (tsz.tm.otherwise.prot_red \<A>)"
    by (rule tsz.tendermint_sealed_once_decided_otherwise_std)
  also have "\<dots> \<le> length slot_list * std_bound seed_gen expand (tsz.tm.otherwise.prot_red \<A>)"
    by (rule mult_left_mono[OF sz_bound_std]) simp
  finally show ?thesis .
qed

end

section \<open>The code's z: the integer of r\<close>

text \<open>
  The two Tendermint statements for the implementation's key: r is a uniform vector of field
  elements shared like \<open>\<hat>s\<close>, and z is r read as an integer modulo \<open>2^256\<close> (\<open>z_of wl\<close>). The
  right-hand side is the number of values times (IND-CCA advantage against the KEM with seeded
  key generation and uniform z + the two seed-expansion terms + twice the distance of z from
  uniform, \<open>z_eps\<close>). No random oracle and no assumption about a generator.
\<close>

locale tendermint_mpc_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" d slot_list
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'v list" +
  assumes tmiz_f_le_d: "f \<le> d"

sublocale tendermint_mpc_int_z \<subseteq> tmz: tendermint_mpc_shared_z rho_gen key_of0 nbits0 encaps decaps_z "z_of wl" kem_key_gen
  "spmf_of_set {..<2 ^ 256}" f d slot_list
  by (intro tendermint_mpc_shared_z.intro mpc_shared_z_axioms tendermint_mpc_shared_z_axioms.intro tmiz_f_le_d)

context tendermint_mpc_int_z
begin

theorem tendermint_sealed_while_undecided_int_z:
  "tmz.tsz.tm.undecided.leak_prot_adv True \<A>
   \<le> length slot_list * int_bound seed_gen expand (tmz.tsz.tm.undecided.prot_red \<A>)"
proof -
  have "tmz.tsz.tm.undecided.leak_prot_adv True \<A>
      \<le> length slot_list * std_bound seed_gen expand (tmz.tsz.tm.undecided.prot_red \<A>)"
    by (rule tmz.tendermint_sealed_while_undecided_seeded)
  also have "\<dots> \<le> length slot_list * int_bound seed_gen expand (tmz.tsz.tm.undecided.prot_red \<A>)"
    by (rule mult_left_mono[OF std_bound_int]) simp
  finally show ?thesis .
qed

theorem tendermint_sealed_once_decided_otherwise_int_z:
  "tmz.tsz.tm.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (tmz.tsz.tm.otherwise.prot_red \<A>)"
proof -
  have "tmz.tsz.tm.otherwise.leak_prot_adv False \<A>
      \<le> length slot_list * std_bound seed_gen expand (tmz.tsz.tm.otherwise.prot_red \<A>)"
    by (rule tmz.tendermint_sealed_once_decided_otherwise_seeded)
  also have "\<dots> \<le> length slot_list * int_bound seed_gen expand (tmz.tsz.tm.otherwise.prot_red \<A>)"
    by (rule mult_left_mono[OF std_bound_int]) simp
  finally show ?thesis .
qed

end

text \<open>Instances: f = 1 (four parties), d = 1, two values, the toy KEM. \<open>toy_tm_sz\<close>: one field
  element r and a boolean z. \<open>toy_tm_iz\<close>: r of 34 field elements and z their integer modulo
  \<open>2^256\<close>, as in the code.\<close>

global_interpretation toy_tm_sz: tendermint_mpc_shared_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "\<lambda>r :: unit \<Rightarrow> gf3329. gf_bit (r ())"
  "spmf_of_set UNIV" coin_spmf 1 1 "[False, True]"
  by unfold_locales simp_all

global_interpretation toy_tm_iz: tendermint_mpc_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 1 "[False, True]"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

end
