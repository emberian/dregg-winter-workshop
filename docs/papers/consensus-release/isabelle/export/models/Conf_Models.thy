theory Conf_Models
  imports
    "Consensus_Models.Tendermint_Alg1"
    "HOL-Library.Code_Target_Numeral"
    "HOL-Library.Product_Lexorder"
    "HOL-Library.Option_ord"
begin

text \<open>
  Three step functions of one height of Tendermint, for the test driver of pqtr-bft's
  \<open>Machine\<close>:

  \<^item> @{const astep}, Algorithm 1 line by line, with each process's variables, log, timers and
    first-time records (@{theory Consensus_Models.Tendermint_Alg1});
  \<^item> @{const wtstep}, the weighted model whose guards also admit CometBFT v1
    (@{theory Consensus_Models.Tendermint_Weighted});
  \<^item> @{const cstep}, CometBFT up to v0.38 with its unlocks (@{theory Consensus_Models.CometBFT_Model}).

  Values are integers (the driver numbers the code's block identifiers). The parameters are
  given as finite tables: the voting powers \<open>ws\<close> (so n is their number and a seat outside
  them has power 0), the proposer of each round \<open>pr\<close> (a round outside the table has none,
  that is the proposer n, which is no process), and the invalid values \<open>bad\<close>. Every entry
  point is a model constant applied to these.
\<close>

definition conf_wt :: "integer list \<Rightarrow> nat \<Rightarrow> nat" where
  "conf_wt ws p = (if p < length ws then nat_of_integer (ws ! p) else 0)"

definition conf_proposer :: "integer list \<Rightarrow> integer list \<Rightarrow> nat \<Rightarrow> nat" where
  "conf_proposer ws pr r = (if r < length pr then nat_of_integer (pr ! r) else length ws)"

definition conf_valid :: "integer list \<Rightarrow> integer \<Rightarrow> bool" where
  "conf_valid bad v \<longleftrightarrow> v \<notin> set bad"

abbreviation (input) nat_opt :: "integer option \<Rightarrow> nat option" where
  "nat_opt \<equiv> map_option nat_of_integer"

abbreviation (input) int_opt :: "nat option \<Rightarrow> integer option" where
  "int_opt \<equiv> map_option integer_of_nat"

section \<open>Algorithm 1\<close>

definition conf_a_init :: "integer astate" where
  "conf_a_init = ainit"

definition conf_a_step ::
  "integer list \<Rightarrow> integer \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer astate \<Rightarrow> integer aevent \<Rightarrow> integer astate option" where
  "conf_a_step ws f pr bad =
     astep (length ws) (conf_wt ws) (nat_of_integer f) (conf_proposer ws pr) (conf_valid bad)"

text \<open>Events, one constructor each, in the order of @{type aevent}.\<close>

definition "conf_ae_start p v = AStart (nat_of_integer p) (v :: integer)"
definition "conf_ae_dprop p q r v vr =
  ADeliverProposal (nat_of_integer p) (nat_of_integer q) (nat_of_integer r) (v :: integer) (nat_opt vr)"
definition "conf_ae_dpv p q r (x :: integer option) =
  ADeliverPrevote (nat_of_integer p) (nat_of_integer q) (nat_of_integer r) x"
definition "conf_ae_dpc p q r (x :: integer option) =
  ADeliverPrecommit (nat_of_integer p) (nat_of_integer q) (nat_of_integer r) x"
definition "conf_ae_r22 p v = ARule22 (nat_of_integer p) (v :: integer)"
definition "conf_ae_r28 p v vr = ARule28 (nat_of_integer p) (v :: integer) (nat_of_integer vr)"
definition "conf_ae_r34 p = (ARule34 (nat_of_integer p) :: integer aevent)"
definition "conf_ae_r36 p v vr = ARule36 (nat_of_integer p) (v :: integer) (nat_opt vr)"
definition "conf_ae_r44 p = (ARule44 (nat_of_integer p) :: integer aevent)"
definition "conf_ae_r47 p = (ARule47 (nat_of_integer p) :: integer aevent)"
definition "conf_ae_r49 p r v vr = ARule49 (nat_of_integer p) (nat_of_integer r) (v :: integer) (nat_opt vr)"
definition "conf_ae_r55 p r gv = ARule55 (nat_of_integer p) (nat_of_integer r) (gv :: integer)"
definition "conf_ae_to_propose p r = (ATimeoutPropose (nat_of_integer p) (nat_of_integer r) :: integer aevent)"
definition "conf_ae_to_prevote p r = (ATimeoutPrevote (nat_of_integer p) (nat_of_integer r) :: integer aevent)"
definition "conf_ae_to_precommit p r gv = ATimeoutPrecommit (nat_of_integer p) (nat_of_integer r) (gv :: integer)"
definition "conf_ae_corrupt p = (ACorrupt (nat_of_integer p) :: integer aevent)"
definition "conf_ae_byz_prop p r v vr = AByzProposal (nat_of_integer p) (nat_of_integer r) (v :: integer) (nat_opt vr)"
definition "conf_ae_byz_pv p r (x :: integer option) = AByzPrevote (nat_of_integer p) (nat_of_integer r) x"
definition "conf_ae_byz_pc p r (x :: integer option) = AByzPrecommit (nat_of_integer p) (nat_of_integer r) x"

text \<open>What the test reads of a process: its variables (lines 1-9 and the started flag), and its
  log, timers and first-time records as sorted lists.\<close>

definition conf_a_vars ::
  "integer astate \<Rightarrow> integer \<Rightarrow> bool \<times> integer \<times> integer \<times> integer option \<times> integer option
     \<times> integer option \<times> integer option \<times> (integer \<times> integer) option" where
  "conf_a_vars st p = (let l = a_procs st (nat_of_integer p) in
     (l_started l, integer_of_nat (l_round l), integer_of_nat (l_step l),
      l_lockedV l, int_opt (l_lockedR l), l_validV l, int_opt (l_validR l),
      map_option (\<lambda>(r, v). (integer_of_nat r, v)) (l_decision l)))"

definition conf_a_props :: "integer astate \<Rightarrow> integer \<Rightarrow> (integer \<times> integer \<times> integer option) list" where
  "conf_a_props st p = map (\<lambda>(r, v, vr). (integer_of_nat r, v, int_opt vr))
     (sorted_list_of_set (l_props (a_procs st (nat_of_integer p))))"

definition conf_votes :: "(nat \<times> nat \<times> integer option) set \<Rightarrow> (integer \<times> integer \<times> integer option) list" where
  "conf_votes M = map (\<lambda>(q, r, x). (integer_of_nat q, integer_of_nat r, x)) (sorted_list_of_set M)"

definition "conf_a_pv st p = conf_votes (l_pv (a_procs st (nat_of_integer p)))"
definition "conf_a_pc st p = conf_votes (l_pc (a_procs st (nat_of_integer p)))"

definition conf_pairs :: "(nat \<times> nat) set \<Rightarrow> (integer \<times> integer) list" where
  "conf_pairs S = map (\<lambda>(a, b). (integer_of_nat a, integer_of_nat b)) (sorted_list_of_set S)"

definition "conf_a_timers st p = conf_pairs (l_timers (a_procs st (nat_of_integer p)))"
definition "conf_a_once st p = conf_pairs (l_once (a_procs st (nat_of_integer p)))"

definition "conf_a_corrupted (st :: integer astate) p \<longleftrightarrow> nat_of_integer p \<in> a_corr st"

section \<open>The weighted model and the CometBFT model\<close>

definition conf_t_init :: "integer tstate" where
  "conf_t_init = tinit"

definition conf_w_step :: "integer list \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> integer tstate \<Rightarrow> integer event \<Rightarrow> integer tstate option" where
  "conf_w_step ws f strict = wtstep (length ws) (conf_wt ws) (nat_of_integer f) strict"

definition conf_c_step :: "integer list \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> integer tstate \<Rightarrow> integer cevent \<Rightarrow> integer tstate option" where
  "conf_c_step ws f strict = cstep (length ws) (conf_wt ws) (nat_of_integer f) strict"

definition "conf_we_prevote p (v :: integer) vr = Prevote (nat_of_integer p) v (nat_opt vr)"
definition "conf_we_prevote_nil p = (PrevoteNil (nat_of_integer p) :: integer event)"
definition "conf_we_precommit p (v :: integer) = Precommit (nat_of_integer p) v"
definition "conf_we_precommit_nil p = (PrecommitNil (nat_of_integer p) :: integer event)"
definition "conf_we_decide p r (v :: integer) = Decide (nat_of_integer p) (nat_of_integer r) v"
definition "conf_we_next_round p r = (NextRound (nat_of_integer p) (nat_of_integer r) :: integer event)"
definition "conf_we_corrupt p = (Corrupt (nat_of_integer p) :: integer event)"
definition "conf_we_byz_prevote p r (x :: integer option) = ByzPrevote (nat_of_integer p) (nat_of_integer r) x"
definition "conf_we_byz_precommit p r (x :: integer option) = ByzPrecommit (nat_of_integer p) (nat_of_integer r) x"

definition "conf_ce_prevote p (v :: integer) = CPrevote (nat_of_integer p) v"
definition "conf_ce_prevote_nil p = (CPrevoteNil (nat_of_integer p) :: integer cevent)"
definition "conf_ce_unlock p vr (x :: integer option) = CUnlock (nat_of_integer p) (nat_of_integer vr) x"
definition "conf_ce_precommit p (v :: integer) = CPrecommit (nat_of_integer p) v"
definition "conf_ce_precommit_unlock p (x :: integer option) = CPrecommitUnlock (nat_of_integer p) x"
definition "conf_ce_precommit_nil p = (CPrecommitNil (nat_of_integer p) :: integer cevent)"
definition "conf_ce_decide p r (v :: integer) = CDecide (nat_of_integer p) (nat_of_integer r) v"
definition "conf_ce_next_round p r = (CNextRound (nat_of_integer p) (nat_of_integer r) :: integer cevent)"
definition "conf_ce_corrupt p = (CCorrupt (nat_of_integer p) :: integer cevent)"
definition "conf_ce_byz_prevote p r (x :: integer option) = CByzPrevote (nat_of_integer p) (nat_of_integer r) x"
definition "conf_ce_byz_precommit p r (x :: integer option) = CByzPrecommit (nat_of_integer p) (nat_of_integer r) x"

definition conf_t_vars ::
  "integer tstate \<Rightarrow> integer \<Rightarrow> integer \<times> integer \<times> integer option \<times> integer option \<times> (integer \<times> integer) option" where
  "conf_t_vars st p = (let s = ps st (nat_of_integer p) in
     (integer_of_nat (rnd s), integer_of_nat (stp s), lockedV s, int_opt (lockedR s),
      map_option (\<lambda>(r, v). (integer_of_nat r, v)) (dec s)))"

definition "conf_t_corrupted (st :: integer tstate) p \<longleftrightarrow> nat_of_integer p \<in> corr st"

text \<open>The abstraction of @{theory Consensus_Models.Tendermint_Alg1}, so that a run of Algorithm 1
  can be read in the weighted model's terms too.\<close>

definition conf_a_abs :: "integer astate \<Rightarrow> integer tstate" where
  "conf_a_abs = aabs"

export_code
  conf_a_init conf_a_step
  conf_ae_start conf_ae_dprop conf_ae_dpv conf_ae_dpc conf_ae_r22 conf_ae_r28 conf_ae_r34 conf_ae_r36
  conf_ae_r44 conf_ae_r47 conf_ae_r49 conf_ae_r55 conf_ae_to_propose conf_ae_to_prevote
  conf_ae_to_precommit conf_ae_corrupt conf_ae_byz_prop conf_ae_byz_pv conf_ae_byz_pc
  conf_a_vars conf_a_props conf_a_pv conf_a_pc conf_a_timers conf_a_once conf_a_corrupted
  conf_t_init conf_w_step conf_c_step
  conf_we_prevote conf_we_prevote_nil conf_we_precommit conf_we_precommit_nil conf_we_decide
  conf_we_next_round conf_we_corrupt conf_we_byz_prevote conf_we_byz_precommit
  conf_ce_prevote conf_ce_prevote_nil conf_ce_unlock conf_ce_precommit conf_ce_precommit_unlock
  conf_ce_precommit_nil conf_ce_decide conf_ce_next_round conf_ce_corrupt conf_ce_byz_prevote
  conf_ce_byz_precommit
  conf_t_vars conf_t_corrupted conf_a_abs
  in SML module_name Conf_Models file_prefix conf_models

end
