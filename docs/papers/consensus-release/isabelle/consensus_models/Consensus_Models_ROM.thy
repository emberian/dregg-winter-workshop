theory Consensus_Models_ROM
  imports Consensus_Coupling.Coupled_ROM Tendermint_Alg1
begin

text \<open>
  The end-to-end bounds of \<open>Coupled_ROM\<close> for two more consensus systems in place of the model of
  \<open>Tendermint_Model\<close>: the state machine CometBFT runs in its branches up to v0.38 (theory
  \<open>CometBFT_Model\<close>, with its unlock rule), and Algorithm 1 line by line (theory
  \<open>Tendermint_Alg1\<close>, with received-message logs, proposals, timeouts and the upon rules). n = 3f+1
  parties of unit weight, as the release game has one share per party.
\<close>

section \<open>CometBFT's lock rule\<close>

locale cometbft_rom =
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
  assumes cb_f_le_d: "f \<le> d"

sublocale cometbft_rom \<subseteq> cb: release_after_decision_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp f d slot_list
  tinit "cstep (3 * f + 1) (\<lambda>_. 1) f False" corr "\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)}"
  by (intro release_after_decision_rom.intro rom_release_axioms cbu_release_after_decision
      release_after_decision_rom_axioms.intro cb_f_le_d)

context cometbft_rom
begin

text \<open>Rule (a) under CometBFT's lock rule: sealed while undecided, and sealed once a different
  value is decided.\<close>

theorem cometbft_sealed_while_undecided:
  "cb.undecided.rom_prot_adv True \<A> \<le> length slot_list * rom_bound seed_gen expand (cb.undecided.prot_red \<A>)"
  by (rule cb.undecided.coupled_rom_secure)

theorem cometbft_sealed_once_decided_otherwise:
  "cb.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (cb.otherwise.prot_red \<A>)"
  by (rule cb.otherwise.coupled_rom_secure_unchecked)

end

locale cometbft_locked_vote_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" "2 * f" slot_list
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and f :: nat
    and slot_list :: "(nat \<times> 'v) list"

sublocale cometbft_locked_vote_rom \<subseteq> cb: release_on_locked_vote_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp f slot_list
  tinit "cstep (3 * f + 1) (\<lambda>_. 1) f False" corr "\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  by (intro release_on_locked_vote_rom.intro rom_release_axioms cbu_release_on_locked_vote)

context cometbft_locked_vote_rom
begin

text \<open>Rule (b) under CometBFT's lock rule: the share of the binding (r, v) rides on the
  precommit of v in round r, the sharing has degree 2f, and the binding is sealed once a
  different value is decided.\<close>

theorem cometbft_locked_vote_sealed_once_decided_otherwise:
  "cb.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (cb.otherwise.prot_red \<A>)"
  by (rule cb.otherwise.coupled_rom_secure_unchecked)

end

section \<open>Algorithm 1, line by line\<close>

locale alg1_rom =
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
  fixes proposer :: "nat \<Rightarrow> nat" and valid :: "'v \<Rightarrow> bool"
  assumes a1_f_le_d: "f \<le> d"

sublocale alg1_rom \<subseteq> a1: release_after_decision_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp f d slot_list
  ainit "astep (3 * f + 1) (\<lambda>_. 1) f proposer valid" a_corr
  "\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}" "(\<noteq>)"
  "\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)}"
  by (intro release_after_decision_rom.intro rom_release_axioms a1u_release_after_decision
      release_after_decision_rom_axioms.intro a1_f_le_d)

context alg1_rom
begin

theorem alg1_sealed_while_undecided:
  "a1.undecided.rom_prot_adv True \<A> \<le> length slot_list * rom_bound seed_gen expand (a1.undecided.prot_red \<A>)"
  by (rule a1.undecided.coupled_rom_secure)

theorem alg1_sealed_once_decided_otherwise:
  "a1.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (a1.otherwise.prot_red \<A>)"
  by (rule a1.otherwise.coupled_rom_secure_unchecked)

end

locale alg1_locked_vote_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" "2 * f" slot_list
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and f :: nat
    and slot_list :: "(nat \<times> 'v) list" +
  fixes proposer :: "nat \<Rightarrow> nat" and valid :: "'v \<Rightarrow> bool"

sublocale alg1_locked_vote_rom \<subseteq> a1: release_on_locked_vote_rom rho_gen key_of nbits encaps decaps_z kem_key_gen zp f slot_list
  ainit "astep (3 * f + 1) (\<lambda>_. 1) f proposer valid" a_corr
  "\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st}"
  by (intro release_on_locked_vote_rom.intro rom_release_axioms a1u_release_on_locked_vote)

context alg1_locked_vote_rom
begin

theorem alg1_locked_vote_sealed_once_decided_otherwise:
  "a1.otherwise.rom_prot_adv False \<A> \<le> length slot_list * rom_bound seed_gen expand (a1.otherwise.prot_red \<A>)"
  by (rule a1.otherwise.coupled_rom_secure_unchecked)

end

section \<open>Instances\<close>

text \<open>f = 1 (four parties), the toy KEM of \<open>GF3329\<close> with a one-bit oracle value; degree 1 with
  two values for rule (a), degree 2 with the bindings (round 0, value) for rule (b).\<close>

interpretation toy_cb: cometbft_rom "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV"
  "pmf_of_set (UNIV :: bool set)" 1 1 "[False, True]"
  by unfold_locales simp_all

interpretation toy_cb_locked: cometbft_locked_vote_rom "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV"
  "pmf_of_set (UNIV :: bool set)" 1 "[(0, False), (0, True)]"
  by unfold_locales simp_all

interpretation toy_a1: alg1_rom "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV"
  "pmf_of_set (UNIV :: bool set)" 1 1 "[False, True]" "\<lambda>r. r mod 4" "\<lambda>_. True"
  by unfold_locales simp_all

interpretation toy_a1_locked: alg1_locked_vote_rom "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV"
  "pmf_of_set (UNIV :: bool set)" 1 "[(0, False), (0, True)]" "\<lambda>r. r mod 4" "\<lambda>_. True"
  by unfold_locales simp_all

end
