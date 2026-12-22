theory Int_Z_Models
  imports Release_E2E.Coupled_Shared_Z Consensus_Models.Tendermint_Alg1
begin

text \<open>
  The end-to-end bounds for the key as the code has it, with no random oracle, for both release
  rules and for every consensus model of the development.

  The key: the shared vector is (\<open>\<hat>s\<close>, r) with r a uniform vector of field elements, a share is
  a share of both, and decapsulation uses z = the integer of r modulo \<open>2^256\<close> (\<open>z_of wl\<close>;
  \<open>release::z_from_shared\<close> in pqtr-mpc). Key generation is the ideal one of \<open>mpc_int_z\<close>.
  The right-hand side is, in every theorem below, the number of slots times \<open>int_bound\<close>:
  the IND-CCA advantage of an explicit adversary against the KEM with seeded key generation and
  uniform z, the two seed-expansion terms, and twice the distance \<open>z_eps\<close> of z from uniform.

  \<^item> \<open>release_after_decision_int_z\<close>: rule (a) (a party sends its share of a slot after it has
    decided the slot) over any consensus that meets \<open>release_after_decision\<close>; sharing of
    degree d with f \<le> d.
  \<^item> \<open>release_on_locked_vote_int_z\<close>: rule (b) (the share rides on the locked vote) over any
    consensus that meets \<open>release_on_locked_vote\<close>; the sharing of (\<open>\<hat>s\<close>, r) has degree 2f.
    As in \<open>Coupled_ROM\<close> there is one statement, "sealed once decided otherwise", and no
    step of the consensus is refused.
  \<^item> The instances: the model of \<open>Tendermint_Model\<close> (\<open>tstep\<close>), CometBFT's state machine with
    its unlock rule (\<open>cstep\<close>), and Algorithm 1 line by line (\<open>astep\<close>), each with n = 3f+1
    parties of unit weight, as the release game has one share per party.

  \<open>Coupled_Shared_Z\<close> has rule (a) at \<open>tstep\<close>; \<open>tendermint_mpc_int_z\<close> is shown below to be the
  instance of the general locale, and its two theorems are restated from it.
  \<open>Consensus_Models_ROM\<close> and \<open>Coupled_ROM\<close> state the same six combinations in the
  random-oracle model for a key whose z is a hash of (ek, \<open>\<hat>s\<close>).
\<close>

section \<open>The single-key step, in one inequality\<close>

context mpc_int_z
begin

lemma cca_int_bound: "sz.cca_adv \<B> \<le> int_bound seed_gen expand \<B>"
proof -
  have "sz.cca_adv \<B> \<le> sz.sz_bound \<B>" by (rule sz.shared_z_cca)
  also have "\<dots> \<le> std_bound seed_gen expand \<B>" by (rule sz_bound_std)
  also have "\<dots> \<le> int_bound seed_gen expand \<B>" by (rule std_bound_int)
  finally show ?thesis .
qed

end

section \<open>Rule (a) over any consensus\<close>

locale release_after_decision_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" d slot_list +
  release_after_decision init step f corrupted decided conflict shared
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'slot list"
    and init :: 'st
    and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared +
  assumes radz_f_le_d: "f \<le> d"

sublocale release_after_decision_int_z \<subseteq> ra: release_after_decision_mpc "pair_spmf rho_gen rgen" key_of nbits0 encaps
  "dec_shared decaps_z (z_of wl)" kem_key_gen f d slot_list init step corrupted decided conflict shared
  by (intro release_after_decision_mpc.intro sz.mpc_release_axioms release_after_decision_axioms
      release_after_decision_mpc_axioms.intro radz_f_le_d)

context release_after_decision_int_z
begin

text \<open>
  Sealed while undecided: the challenge is for a slot that no party has decided, and the game
  refuses a consensus step in which a party decides it, and nothing else.
\<close>

theorem sealed_while_undecided_int_z:
  "ra.undecided.leak_prot_adv True \<A>
   \<le> length slot_list * int_bound seed_gen expand (ra.undecided.prot_red \<A>)"
proof -
  have "ra.undecided.leak_prot_adv True \<A> \<le> length slot_list * sz.cca_adv (ra.undecided.prot_red \<A>)"
    by (rule ra.undecided.coupled_mpc_secure)
  also have "\<dots> \<le> length slot_list * int_bound seed_gen expand (ra.undecided.prot_red \<A>)"
    by (rule mult_left_mono[OF cca_int_bound]) simp
  finally show ?thesis .
qed

text \<open>
  Sealed once decided otherwise: the challenge is for a slot such that some party has decided
  a conflicting slot; no step is refused.
\<close>

theorem sealed_once_decided_otherwise_int_z:
  "ra.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (ra.otherwise.prot_red \<A>)"
proof -
  have "ra.otherwise.leak_prot_adv False \<A> \<le> length slot_list * sz.cca_adv (ra.otherwise.prot_red \<A>)"
    by (rule ra.otherwise.coupled_mpc_secure_unchecked)
  also have "\<dots> \<le> length slot_list * int_bound seed_gen expand (ra.otherwise.prot_red \<A>)"
    by (rule mult_left_mono[OF cca_int_bound]) simp
  finally show ?thesis .
qed

end

section \<open>Rule (b) over any consensus\<close>

text \<open>
  The standard-model counterpart of \<open>release_on_locked_vote_rom\<close>: keys from the bits of the
  ideal key generation (the adversary is given every opened square), a sharing of degree 2f
  among 3f+1 parties, the share of a binding released with the locked vote for it. By
  \<open>locked_vote_exposure\<close> the adversary holds at most 2f shares of a binding once a conflicting
  binding is decided, and that condition is stable, so the game with no step refused is the
  release game (\<open>coupled_mpc_stable\<close>).
\<close>

locale release_on_locked_vote_mpc =
  mpc_release rho_gen key_of nbits encaps decaps kem_key_gen "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote init step f corrupted decided conflict shared lvoted
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and slot_list :: "'slot list"
    and init :: 'st
    and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared
    and lvoted

sublocale release_on_locked_vote_mpc \<subseteq> otherwise: coupled_mpc_stable rho_gen key_of nbits encaps decaps kem_key_gen
  "3 * f + 1" "2 * f" slot_list init step corrupted shared "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] by linarith
next
  case (4 st s)
  then obtain i s' where "s' \<in> decided st i" "conflict s s'" by blast
  then show ?case using locked_vote_exposure(2)[OF 4(1), of s' i s] by (simp add: exposed_def)
next
  case (5 st s e st')
  then show ?case using decided_stable[of st e st'] by blast
qed

text \<open>The same with the shared vector (\<open>\<hat>s\<close>, r) and z the integer of r.\<close>

locale release_on_locked_vote_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote init step f corrupted decided conflict shared lvoted
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and slot_list :: "'slot list"
    and init :: 'st
    and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared
    and lvoted

sublocale release_on_locked_vote_int_z \<subseteq> rl: release_on_locked_vote_mpc "pair_spmf rho_gen rgen" key_of nbits0 encaps
  "dec_shared decaps_z (z_of wl)" kem_key_gen f slot_list init step corrupted decided conflict shared lvoted
  by (intro release_on_locked_vote_mpc.intro sz.mpc_release_axioms release_on_locked_vote_axioms)

context release_on_locked_vote_int_z
begin

text \<open>
  Sealed once decided otherwise, rule (b). The challenge is for a binding such that some party
  has decided a conflicting one; no step is refused. The adversary has read every share of
  (\<open>\<hat>s\<close>, r) that left with a locked vote, before any decision.
\<close>

theorem locked_vote_sealed_once_decided_otherwise_int_z:
  "rl.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (rl.otherwise.prot_red \<A>)"
proof -
  have "rl.otherwise.leak_prot_adv False \<A> \<le> length slot_list * sz.cca_adv (rl.otherwise.prot_red \<A>)"
    by (rule rl.otherwise.coupled_mpc_secure_unchecked)
  also have "\<dots> \<le> length slot_list * int_bound seed_gen expand (rl.otherwise.prot_red \<A>)"
    by (rule mult_left_mono[OF cca_int_bound]) simp
  finally show ?thesis .
qed

end

section \<open>The Tendermint model\<close>

text \<open>Rule (a): \<open>tendermint_mpc_int_z\<close> of \<open>Coupled_Shared_Z\<close> is the instance at \<open>tstep\<close>.\<close>

sublocale tendermint_mpc_int_z \<subseteq> tg: release_after_decision_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen f d slot_list
  tinit "tstep f False" corr "\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
  by (intro release_after_decision_int_z.intro mpc_int_z_axioms tm_release_after_decision
      release_after_decision_int_z_axioms.intro tmiz_f_le_d)

text \<open>
  Rule (b). A slot is a binding (round, value) of the one height. Two bindings conflict when
  their values differ. A party sends its share of the key of (r, v), that is, of \<open>\<hat>s\<close> and of
  the randomness behind z, with its precommit of v in round r. The sharing has degree 2f.
\<close>

locale tendermint_locked_vote_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" "2 * f" slot_list
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and slot_list :: "(nat \<times> 'v) list"

sublocale tendermint_locked_vote_int_z \<subseteq> tm: release_on_locked_vote_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen f slot_list
  tinit "tstep f False" corr "\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  by (intro release_on_locked_vote_int_z.intro mpc_int_z_axioms tm_release_on_locked_vote)

context tendermint_locked_vote_int_z
begin

theorem tendermint_locked_vote_sealed_once_decided_otherwise_int_z:
  "tm.rl.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (tm.rl.otherwise.prot_red \<A>)"
  by (rule tm.locked_vote_sealed_once_decided_otherwise_int_z)

end

section \<open>CometBFT's lock rule\<close>

locale cometbft_int_z =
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
  assumes cbz_f_le_d: "f \<le> d"

sublocale cometbft_int_z \<subseteq> cb: release_after_decision_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen f d slot_list
  tinit "cstep (3 * f + 1) (\<lambda>_. 1) f False" corr "\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
  by (intro release_after_decision_int_z.intro mpc_int_z_axioms cbu_release_after_decision
      release_after_decision_int_z_axioms.intro cbz_f_le_d)

context cometbft_int_z
begin

text \<open>Rule (a) under CometBFT's lock rule (with its unlock on a later polka for nil), for the
  code's key: sealed while undecided, and sealed once a different value is decided.\<close>

theorem cometbft_sealed_while_undecided_int_z:
  "cb.ra.undecided.leak_prot_adv True \<A>
   \<le> length slot_list * int_bound seed_gen expand (cb.ra.undecided.prot_red \<A>)"
  by (rule cb.sealed_while_undecided_int_z)

theorem cometbft_sealed_once_decided_otherwise_int_z:
  "cb.ra.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (cb.ra.otherwise.prot_red \<A>)"
  by (rule cb.sealed_once_decided_otherwise_int_z)

end

locale cometbft_locked_vote_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" "2 * f" slot_list
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and slot_list :: "(nat \<times> 'v) list"

sublocale cometbft_locked_vote_int_z \<subseteq> cb: release_on_locked_vote_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen f slot_list
  tinit "cstep (3 * f + 1) (\<lambda>_. 1) f False" corr "\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  by (intro release_on_locked_vote_int_z.intro mpc_int_z_axioms cbu_release_on_locked_vote)

context cometbft_locked_vote_int_z
begin

text \<open>Rule (b) under CometBFT's lock rule, for the code's key: the share of the binding (r, v)
  rides on the precommit of v in round r, the sharing has degree 2f, and the binding is sealed
  once a different value is decided.\<close>

theorem cometbft_locked_vote_sealed_once_decided_otherwise_int_z:
  "cb.rl.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (cb.rl.otherwise.prot_red \<A>)"
  by (rule cb.locked_vote_sealed_once_decided_otherwise_int_z)

end

section \<open>Algorithm 1, line by line\<close>

locale alg1_int_z =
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
  fixes proposer :: "nat \<Rightarrow> nat" and valid :: "'v \<Rightarrow> bool"
  assumes a1z_f_le_d: "f \<le> d"

sublocale alg1_int_z \<subseteq> a1: release_after_decision_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen f d slot_list
  ainit "astep (3 * f + 1) (\<lambda>_. 1) f proposer valid" a_corr
  "\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)}"
  by (intro release_after_decision_int_z.intro mpc_int_z_axioms a1u_release_after_decision
      release_after_decision_int_z_axioms.intro a1z_f_le_d)

context alg1_int_z
begin

theorem alg1_sealed_while_undecided_int_z:
  "a1.ra.undecided.leak_prot_adv True \<A>
   \<le> length slot_list * int_bound seed_gen expand (a1.ra.undecided.prot_red \<A>)"
  by (rule a1.sealed_while_undecided_int_z)

theorem alg1_sealed_once_decided_otherwise_int_z:
  "a1.ra.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (a1.ra.otherwise.prot_red \<A>)"
  by (rule a1.sealed_once_decided_otherwise_int_z)

end

locale alg1_locked_vote_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" "2 * f" slot_list
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and slot_list :: "(nat \<times> 'v) list" +
  fixes proposer :: "nat \<Rightarrow> nat" and valid :: "'v \<Rightarrow> bool"

sublocale alg1_locked_vote_int_z \<subseteq> a1: release_on_locked_vote_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen f slot_list
  ainit "astep (3 * f + 1) (\<lambda>_. 1) f proposer valid" a_corr
  "\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st}"
  by (intro release_on_locked_vote_int_z.intro mpc_int_z_axioms a1u_release_on_locked_vote)

context alg1_locked_vote_int_z
begin

theorem alg1_locked_vote_sealed_once_decided_otherwise_int_z:
  "a1.rl.otherwise.leak_prot_adv False \<A>
   \<le> length slot_list * int_bound seed_gen expand (a1.rl.otherwise.prot_red \<A>)"
  by (rule a1.locked_vote_sealed_once_decided_otherwise_int_z)

end

section \<open>Instances\<close>

text \<open>
  f = 1 (four parties), the toy KEM of \<open>GF3329\<close>, r of 34 field elements (the code's count) and
  z their integer modulo \<open>2^256\<close>; degree 1 with two values for rule (a), degree 2 with the
  bindings (round 0, value) for rule (b). For Algorithm 1 the proposer of round r is party
  r mod 4 and every value is valid. With 34 elements the distance term is below \<open>2^-148\<close>
  (\<open>toy_iz34_eps\<close> of \<open>Shared_Z\<close>).
\<close>

interpretation toy_tm_locked_iz: tendermint_locked_vote_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 "[(0, False), (0, True)]"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

interpretation toy_cb_iz: cometbft_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 1 "[False, True]"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

interpretation toy_cb_locked_iz: cometbft_locked_vote_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 "[(0, False), (0, True)]"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

interpretation toy_a1_iz: alg1_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 1 "[False, True]" "\<lambda>r. r mod 4" "\<lambda>_. True"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

interpretation toy_a1_locked_iz: alg1_locked_vote_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 "[(0, False), (0, True)]" "\<lambda>r. r mod 4" "\<lambda>_. True"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

text \<open>The two general locales have the instances above through the sublocale declarations:
  \<open>release_after_decision_int_z\<close> at \<open>tstep\<close> (\<open>toy_tm_iz\<close> of \<open>Coupled_Shared_Z\<close>), \<open>cstep\<close> and
  \<open>astep\<close>; \<open>release_on_locked_vote_int_z\<close> and \<open>release_on_locked_vote_mpc\<close> at the same three.
  The general theorems at the toy parameters, with the count of slots as a number. The key side
  of the three rule (b) instances is one instance of \<open>mpc_int_z\<close>, so its constants carry the
  prefix of the first, \<open>toy_tm_locked_iz\<close>; likewise \<open>toy_cb_iz\<close> and \<open>toy_a1_iz\<close> share the key side of
  \<open>toy_tm_iz\<close>.\<close>

lemma toy_tm_iz_rule_a_general:
  "toy_tm_iz.tmz.tsz.tm.undecided.leak_prot_adv True \<A>
   \<le> 2 * toy_tm_iz.int_bound seed_gen expand (toy_tm_iz.tmz.tsz.tm.undecided.prot_red \<A>)"
  using toy_tm_iz.tg.sealed_while_undecided_int_z[of \<A> seed_gen expand] by simp

lemma toy_cb_locked_iz_rule_b:
  "toy_cb_locked_iz.cb.rl.otherwise.leak_prot_adv False \<A>
   \<le> 2 * toy_tm_locked_iz.int_bound seed_gen expand (toy_cb_locked_iz.cb.rl.otherwise.prot_red \<A>)"
  using toy_cb_locked_iz.cometbft_locked_vote_sealed_once_decided_otherwise_int_z[of \<A> seed_gen expand] by simp

lemma toy_a1_locked_iz_rule_b:
  "toy_a1_locked_iz.a1.rl.otherwise.leak_prot_adv False \<A>
   \<le> 2 * toy_tm_locked_iz.int_bound seed_gen expand (toy_a1_locked_iz.a1.rl.otherwise.prot_red \<A>)"
  using toy_a1_locked_iz.alg1_locked_vote_sealed_once_decided_otherwise_int_z[of \<A> seed_gen expand] by simp

end
