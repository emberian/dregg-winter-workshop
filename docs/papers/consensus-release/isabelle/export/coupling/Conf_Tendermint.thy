theory Conf_Tendermint
  imports
    "Consensus_Coupling.Round_Key"
    "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  The Tendermint transition system of @{theory Consensus_Coupling.Tendermint_Model} and its
  extension by the history of honest precommits in @{theory Consensus_Coupling.Round_Key}, for
  the test driver. Values are integers (the driver numbers block identifiers). A state is the
  pair that @{const hstep} steps: the model state and the history. Every entry point below is a
  model constant applied to converted arguments.
\<close>

type_synonym cstate = "integer tstate \<times> (nat \<times> nat \<times> integer) set"

definition conf_tm_init :: cstate where
  "conf_tm_init = hinit"

text \<open>Events, one constructor each.\<close>

definition conf_ev_prevote :: "integer \<Rightarrow> integer \<Rightarrow> integer option \<Rightarrow> integer event" where
  "conf_ev_prevote p v vr = Prevote (nat_of_integer p) v (map_option nat_of_integer vr)"
definition conf_ev_prevote_nil :: "integer \<Rightarrow> integer event" where
  "conf_ev_prevote_nil p = PrevoteNil (nat_of_integer p)"
definition conf_ev_precommit :: "integer \<Rightarrow> integer \<Rightarrow> integer event" where
  "conf_ev_precommit p v = Precommit (nat_of_integer p) v"
definition conf_ev_precommit_nil :: "integer \<Rightarrow> integer event" where
  "conf_ev_precommit_nil p = PrecommitNil (nat_of_integer p)"
definition conf_ev_decide :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer event" where
  "conf_ev_decide p r v = Decide (nat_of_integer p) (nat_of_integer r) v"
definition conf_ev_next_round :: "integer \<Rightarrow> integer \<Rightarrow> integer event" where
  "conf_ev_next_round p r = NextRound (nat_of_integer p) (nat_of_integer r)"
definition conf_ev_corrupt :: "integer \<Rightarrow> integer event" where
  "conf_ev_corrupt p = Corrupt (nat_of_integer p)"
definition conf_ev_byz_prevote :: "integer \<Rightarrow> integer \<Rightarrow> integer option \<Rightarrow> integer event" where
  "conf_ev_byz_prevote p r v = ByzPrevote (nat_of_integer p) (nat_of_integer r) v"
definition conf_ev_byz_precommit :: "integer \<Rightarrow> integer \<Rightarrow> integer option \<Rightarrow> integer event" where
  "conf_ev_byz_precommit p r v = ByzPrecommit (nat_of_integer p) (nat_of_integer r) v"

text \<open>One step. With \<open>strict\<close> the step must also be a step under the strict guards; by
  \<open>strict_step\<close> the two then lead to the same state, which the second component checks.\<close>

definition conf_tm_step :: "integer \<Rightarrow> bool \<Rightarrow> cstate \<Rightarrow> integer event \<Rightarrow> cstate option" where
  "conf_tm_step f strict x e =
     (if strict \<and> tstep (nat_of_integer f) True (fst x) e = None then None
      else hstep (nat_of_integer f) x e)"

lemma conf_tm_step_strict:
  "conf_tm_step f True x e = Some y \<Longrightarrow> tstep (nat_of_integer f) True (fst x) e = Some (fst y)"
  by (cases "tstep (nat_of_integer f) True (fst x) e")
     (auto simp add: conf_tm_step_def hstep_Some dest: strict_step split: if_split_asm)

lemma conf_tm_step_loose:
  "conf_tm_step f b x e = Some y \<Longrightarrow> hstep (nat_of_integer f) x e = Some y"
  by (simp add: conf_tm_step_def split: if_split_asm)

text \<open>What the test reads of a state.\<close>

definition conf_tm_pstate ::
  "cstate \<Rightarrow> integer \<Rightarrow> integer \<times> integer \<times> integer option \<times> integer option \<times> (integer \<times> integer) option" where
  "conf_tm_pstate x p = (let s = ps (fst x) (nat_of_integer p) in
     (integer_of_nat (rnd s), integer_of_nat (stp s), lockedV s, map_option integer_of_nat (lockedR s),
      map_option (\<lambda>(r, v). (integer_of_nat r, v)) (dec s)))"

definition conf_tm_corrupted :: "cstate \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_tm_corrupted x p \<longleftrightarrow> nat_of_integer p \<in> corr (fst x)"

definition conf_tm_prevoters :: "cstate \<Rightarrow> integer \<Rightarrow> integer option \<Rightarrow> integer" where
  "conf_tm_prevoters x r v = integer_of_nat (card (voters (prevotes (fst x)) (nat_of_integer r) v))"

definition conf_tm_precommitters :: "cstate \<Rightarrow> integer \<Rightarrow> integer option \<Rightarrow> integer" where
  "conf_tm_precommitters x r v = integer_of_nat (card (voters (precommits (fst x)) (nat_of_integer r) v))"

definition conf_tm_polka :: "integer \<Rightarrow> cstate \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_tm_polka f x r v \<longleftrightarrow> polka (nat_of_integer f) (prevotes (fst x)) (nat_of_integer r) v"

text \<open>The round-key reading of the history (@{theory Consensus_Coupling.Round_Key}): whether
  seat j has released its seed of round r, and membership in the two relations that
  \<open>seed_exposure_is_locked_vote\<close> proves equal on reachable states.\<close>

lemma seed_out_code [code]: "seed_out x j r \<longleftrightarrow> (\<exists>(j', r', v') \<in> snd x. j' = j \<and> r' = r)"
  by (auto simp add: seed_out_def)

definition conf_rk_seed_out :: "cstate \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_rk_seed_out x j r \<longleftrightarrow> seed_out x (nat_of_integer j) (nat_of_integer r)"

definition conf_rk_shared :: "cstate \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_rk_shared x j i r v \<longleftrightarrow> (nat_of_integer j, (nat_of_integer i, nat_of_integer r, v)) \<in> rk_shared x"

definition conf_rk_lvoted :: "cstate \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_rk_lvoted x j i r v \<longleftrightarrow> (nat_of_integer j, (nat_of_integer i, nat_of_integer r, v)) \<in> rk_lvoted x"

lemma rk_shared_code [code_unfold]:
  "(j, (i, r, v)) \<in> rk_shared x \<longleftrightarrow> seed_out x j r \<and> (i, r, v) \<in> snd x"
  by (simp add: rk_shared_def)

lemma rk_lvoted_code [code_unfold]:
  "(j, (i, r, v)) \<in> rk_lvoted x \<longleftrightarrow> (j, r, v) \<in> snd x \<and> (i, r, v) \<in> snd x"
  by (simp add: rk_lvoted_def)

definition conf_rk_decided :: "cstate \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_rk_decided x p i r v \<longleftrightarrow> (nat_of_integer i, nat_of_integer r, v) \<in> rk_decided x (nat_of_integer p)"

lemma rk_decided_code [code_unfold]:
  "(i, r, v) \<in> rk_decided x p \<longleftrightarrow> dec (ps (fst x) p) = Some (r, v)"
  by (simp add: rk_decided_def)

text \<open>
  The shares of a layer that the adversary holds: @{const bft_release.exposed} in the instance
  that \<open>round_key_rule_b\<close> proves to be a rule (b) system (corrupted seats, and seats whose
  seed of the layer's round is out). The layer of dealer i for (r, v) opens with 2f+1 of them.
\<close>

lemma rk_bft_release:
  "bft_release hinit (hstep f) f (\<lambda>x. corr (fst x)) rk_decided rk_conflict (rk_shared :: cstate \<Rightarrow> _)"
  using round_key_rule_b[of f] by (rule release_on_locked_vote.axioms(1))

lemma rk_exposed_code:
  "bft_release.exposed f (\<lambda>x. corr (fst x)) rk_shared (x :: cstate) (i, r, v)
     = Set.filter (\<lambda>j. j \<in> corr (fst x) \<or> (seed_out x j r \<and> (i, r, v) \<in> snd x)) {..<3 * f + 1}"
  by (auto simp add: bft_release.exposed_def[OF rk_bft_release] rk_shared_def)

definition conf_rk_exposed :: "integer \<Rightarrow> cstate \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_rk_exposed f x i r v = integer_of_nat (card
     (bft_release.exposed (nat_of_integer f) (\<lambda>x. corr (fst x)) rk_shared x (nat_of_integer i, nat_of_integer r, v)))"

declare conf_rk_exposed_def [unfolded rk_exposed_code, code]

text \<open>
  A commit certificate. The model has no certificate object: a party decides v of round r when
  the precommits sent so far hold 2f+1 senders for (r, v) (the \<open>Decide\<close> clause of @{const tstep}).
  The entry point asks @{const tstep} itself, in the state whose precommits are the given votes
  and nothing else has happened, whether party 0 may decide.
\<close>

definition cert_state :: "(integer \<times> integer \<times> integer) list \<Rightarrow> integer tstate" where
  "cert_state M = tinit\<lparr>precommits := set (map (\<lambda>(p, r, v). (nat_of_integer p, nat_of_integer r, Some v)) M)\<rparr>"

definition conf_cert_decides :: "integer \<Rightarrow> (integer \<times> integer \<times> integer) list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_cert_decides f M r v =
     (case tstep (nat_of_integer f) False (cert_state M) (Decide 0 (nat_of_integer r) v) of
        None \<Rightarrow> False | Some _ \<Rightarrow> True)"

lemma conf_cert_decides_quorum:
  "conf_cert_decides f M r v \<longleftrightarrow>
     2 * nat_of_integer f + 1 \<le> card (voters (precommits (cert_state M)) (nat_of_integer r) (Some v))"
  by (simp add: conf_cert_decides_def cert_state_def tinit_def)

text \<open>The fixed execution of the model theory, for the driver to replay against the code.\<close>

definition conf_six_rounds :: "integer event list" where
  "conf_six_rounds = map (map_event (\<lambda>b. if b then 1 else 0)) six_rounds"

export_code
  conf_tm_init conf_tm_step conf_tm_pstate conf_tm_corrupted conf_tm_prevoters conf_tm_precommitters
  conf_tm_polka conf_ev_prevote conf_ev_prevote_nil conf_ev_precommit conf_ev_precommit_nil
  conf_ev_decide conf_ev_next_round conf_ev_corrupt conf_ev_byz_prevote conf_ev_byz_precommit
  conf_rk_seed_out conf_rk_shared conf_rk_lvoted conf_rk_decided conf_six_rounds conf_cert_decides conf_rk_exposed
  in SML module_name Conf_Coupling file_prefix conf_coupling

end
