theory Tendermint_Alg1
  imports Tendermint_Weighted
begin

text \<open>
  Algorithm 1 of Buchman, Kwon and Milosevic (arXiv 1807.04938), line by line, for one height.

  Each process has the variables of lines 1-9, a log of the messages it has received, the set
  of its scheduled timeouts and a record of the rules that have fired "for the first time". The
  network is the set of messages sent; a broadcast adds to it, and a delivery event copies one
  sent message into one process's log, at any time and in any order, or never. A timeout event
  runs a scheduled OnTimeout function, at any time after it was scheduled. Each \<open>upon\<close> rule is one
  event, enabled exactly when the rule's condition holds of the process's own variables and
  log. \<open>proposer\<close> maps a round to a process, \<open>valid\<close> is the validity predicate, and the value
  returned by getValue() is a parameter of the events that call StartRound. The identifier
  id(v) of a value is the value.

  Line 52-54 (move to the next height, reset, StartRound(0)) is the end of this height for the
  process: once its decision is set it takes no further step here. Theory \<open>Weighted\<close> composes
  heights.

  Corrupted processes send any proposal, prevote and precommit; an honest process accepts a
  proposal for round r only from proposer r. Corruption is adaptive, within power F.

  The parameters are those of \<open>Tendermint_Weighted\<close>: n processes with voting power \<open>wt\<close>, and
  "2f+1" is power at least total - F, "f+1" is power above F.

  The section "Simulation" maps every event to an event of the abstract model \<open>wtstep\<close> of
  \<open>Tendermint_Weighted\<close> or to no event, so agreement and the locking property hold of this
  system. The layering (a received log below the sent set; guards that only ask for messages to
  be present) is that of the refinement AsyncToByzantine in the TLA+ and Lean development
  hvanz/consensus-proofs.
\<close>

record 'v lstate =
  l_started :: bool
  l_round :: nat
  l_step :: nat                                  \<comment> \<open>0 propose, 1 prevote, 2 precommit\<close>
  l_lockedV :: "'v option"
  l_lockedR :: "nat option"
  l_validV :: "'v option"
  l_validR :: "nat option"
  l_decision :: "(nat \<times> 'v) option"              \<comment> \<open>the decision and the round of its precommits\<close>
  l_props :: "(nat \<times> 'v \<times> nat option) set"       \<comment> \<open>received proposals: round, value, valid round\<close>
  l_pv :: "(nat \<times> nat \<times> 'v option) set"          \<comment> \<open>received prevotes: sender, round, value or nil\<close>
  l_pc :: "(nat \<times> nat \<times> 'v option) set"
  l_timers :: "(nat \<times> nat) set"                  \<comment> \<open>scheduled timeouts: 0 propose, 1 prevote, 2 precommit; round\<close>
  l_once :: "(nat \<times> nat) set"                    \<comment> \<open>rules of lines 34, 36, 47 that have fired, by round\<close>

record 'v astate =
  a_procs :: "nat \<Rightarrow> 'v lstate"
  a_props :: "(nat \<times> nat \<times> 'v \<times> nat option) set"  \<comment> \<open>sent proposals: sender, round, value, valid round\<close>
  a_pv :: "(nat \<times> nat \<times> 'v option) set"
  a_pc :: "(nat \<times> nat \<times> 'v option) set"
  a_corr :: "nat set"

datatype 'v aevent =
    AStart nat 'v                              \<comment> \<open>line 10\<close>
  | ADeliverProposal nat nat nat 'v "nat option"   \<comment> \<open>to, from, round, value, valid round\<close>
  | ADeliverPrevote nat nat nat "'v option"        \<comment> \<open>to, from, round, value\<close>
  | ADeliverPrecommit nat nat nat "'v option"
  | ARule22 nat 'v                             \<comment> \<open>lines 22-27\<close>
  | ARule28 nat 'v nat                         \<comment> \<open>lines 28-33\<close>
  | ARule34 nat                                \<comment> \<open>lines 34-35\<close>
  | ARule36 nat 'v "nat option"                \<comment> \<open>lines 36-43\<close>
  | ARule44 nat                                \<comment> \<open>lines 44-46\<close>
  | ARule47 nat                                \<comment> \<open>lines 47-48\<close>
  | ARule49 nat nat 'v "nat option"            \<comment> \<open>lines 49-54\<close>
  | ARule55 nat nat 'v                         \<comment> \<open>lines 55-56\<close>
  | ATimeoutPropose nat nat                    \<comment> \<open>lines 57-60\<close>
  | ATimeoutPrevote nat nat                    \<comment> \<open>lines 61-64\<close>
  | ATimeoutPrecommit nat nat 'v               \<comment> \<open>lines 65-67\<close>
  | ACorrupt nat
  | AByzProposal nat nat 'v "nat option"
  | AByzPrevote nat nat "'v option"
  | AByzPrecommit nat nat "'v option"

definition linit :: "'v lstate" where
  "linit = \<lparr>l_started = False, l_round = 0, l_step = 0, l_lockedV = None, l_lockedR = None,
     l_validV = None, l_validR = None, l_decision = None, l_props = {}, l_pv = {}, l_pc = {},
     l_timers = {}, l_once = {}\<rparr>"

definition ainit :: "'v astate" where
  "ainit = \<lparr>a_procs = (\<lambda>_. linit), a_props = {}, a_pv = {}, a_pc = {}, a_corr = {}\<rparr>"

definition setl :: "'v astate \<Rightarrow> nat \<Rightarrow> 'v lstate \<Rightarrow> 'v astate" where
  "setl st p l = st\<lparr>a_procs := (a_procs st)(p := l)\<rparr>"

definition send_pv :: "'v astate \<Rightarrow> nat \<Rightarrow> 'v option \<Rightarrow> 'v astate" where
  "send_pv st p x = st\<lparr>a_pv := insert (p, l_round (a_procs st p), x) (a_pv st)\<rparr>"

definition send_pc :: "'v astate \<Rightarrow> nat \<Rightarrow> 'v option \<Rightarrow> 'v astate" where
  "send_pc st p x = st\<lparr>a_pc := insert (p, l_round (a_procs st p), x) (a_pc st)\<rparr>"

text \<open>Lines 11-21, with l the state of p before the call and gv the value of getValue().\<close>

definition start_round :: "(nat \<Rightarrow> nat) \<Rightarrow> 'v astate \<Rightarrow> nat \<Rightarrow> 'v lstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> 'v astate" where
  "start_round proposer st p l r gv =
     (if proposer r = p
      then (setl st p (l\<lparr>l_round := r, l_step := 0\<rparr>))
             \<lparr>a_props := insert (p, r, (case l_validV l of None \<Rightarrow> gv | Some v \<Rightarrow> v), l_validR l) (a_props st)\<rparr>
      else setl st p (l\<lparr>l_round := r, l_step := 0, l_timers := insert (0, r) (l_timers l)\<rparr>))"

text \<open>A process that is honest, has started and has not left the height.\<close>

definition act :: "nat \<Rightarrow> 'v astate \<Rightarrow> nat \<Rightarrow> bool" where
  "act n st p \<longleftrightarrow> p < n \<and> p \<notin> a_corr st \<and> l_started (a_procs st p) \<and> l_decision (a_procs st p) = None"

text \<open>The senders of the messages of round r in a log, of any type (line 55).\<close>

definition ahead :: "(nat \<Rightarrow> nat) \<Rightarrow> 'v lstate \<Rightarrow> nat \<Rightarrow> nat set" where
  "ahead proposer l r = senders (l_pv l) r \<union> senders (l_pc l) r \<union> (if r \<in> fst ` l_props l then {proposer r} else {})"

fun astep :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'v astate \<Rightarrow> 'v aevent \<Rightarrow> 'v astate option" where
  "astep n wt F proposer valid st (AStart p gv) =
    (if p < n \<and> p \<notin> a_corr st \<and> \<not> l_started (a_procs st p)
     then Some (start_round proposer st p ((a_procs st p)\<lparr>l_started := True\<rparr>) 0 gv)
     else None)"
| "astep n wt F proposer valid st (ADeliverProposal p q r v vr) =
    (if p < n \<and> p \<notin> a_corr st \<and> (q, r, v, vr) \<in> a_props st \<and> q = proposer r
     then Some (setl st p ((a_procs st p)\<lparr>l_props := insert (r, v, vr) (l_props (a_procs st p))\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ADeliverPrevote p q r x) =
    (if p < n \<and> p \<notin> a_corr st \<and> (q, r, x) \<in> a_pv st
     then Some (setl st p ((a_procs st p)\<lparr>l_pv := insert (q, r, x) (l_pv (a_procs st p))\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ADeliverPrecommit p q r x) =
    (if p < n \<and> p \<notin> a_corr st \<and> (q, r, x) \<in> a_pc st
     then Some (setl st p ((a_procs st p)\<lparr>l_pc := insert (q, r, x) (l_pc (a_procs st p))\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ARule22 p v) =
    (if act n st p \<and> (l_round (a_procs st p), v, None) \<in> l_props (a_procs st p) \<and> l_step (a_procs st p) = 0
     then Some (send_pv (setl st p ((a_procs st p)\<lparr>l_step := 1\<rparr>)) p
            (if valid v \<and> (l_lockedR (a_procs st p) = None \<or> l_lockedV (a_procs st p) = Some v) then Some v else None))
     else None)"
| "astep n wt F proposer valid st (ARule28 p v vr) =
    (if act n st p \<and> (l_round (a_procs st p), v, Some vr) \<in> l_props (a_procs st p)
        \<and> qvotes n wt F (l_pv (a_procs st p)) vr (Some v)
        \<and> l_step (a_procs st p) = 0 \<and> vr < l_round (a_procs st p)
     then Some (send_pv (setl st p ((a_procs st p)\<lparr>l_step := 1\<rparr>)) p
            (if valid v \<and> ((case l_lockedR (a_procs st p) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> vr)
                            \<or> l_lockedV (a_procs st p) = Some v) then Some v else None))
     else None)"
| "astep n wt F proposer valid st (ARule34 p) =
    (if act n st p \<and> qany n wt F (l_pv (a_procs st p)) (l_round (a_procs st p)) \<and> l_step (a_procs st p) = 1
        \<and> (34, l_round (a_procs st p)) \<notin> l_once (a_procs st p)
     then Some (setl st p ((a_procs st p)\<lparr>l_timers := insert (1, l_round (a_procs st p)) (l_timers (a_procs st p)),
                                          l_once := insert (34, l_round (a_procs st p)) (l_once (a_procs st p))\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ARule36 p v vr) =
    (if act n st p \<and> (l_round (a_procs st p), v, vr) \<in> l_props (a_procs st p)
        \<and> qvotes n wt F (l_pv (a_procs st p)) (l_round (a_procs st p)) (Some v)
        \<and> valid v \<and> 1 \<le> l_step (a_procs st p) \<and> (36, l_round (a_procs st p)) \<notin> l_once (a_procs st p)
     then Some (if l_step (a_procs st p) = 1
          then send_pc (setl st p ((a_procs st p)\<lparr>l_step := 2, l_lockedV := Some v, l_lockedR := Some (l_round (a_procs st p)),
                  l_validV := Some v, l_validR := Some (l_round (a_procs st p)),
                  l_once := insert (36, l_round (a_procs st p)) (l_once (a_procs st p))\<rparr>)) p (Some v)
          else setl st p ((a_procs st p)\<lparr>l_validV := Some v, l_validR := Some (l_round (a_procs st p)),
                  l_once := insert (36, l_round (a_procs st p)) (l_once (a_procs st p))\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ARule44 p) =
    (if act n st p \<and> qvotes n wt F (l_pv (a_procs st p)) (l_round (a_procs st p)) None \<and> l_step (a_procs st p) = 1
     then Some (send_pc (setl st p ((a_procs st p)\<lparr>l_step := 2\<rparr>)) p None)
     else None)"
| "astep n wt F proposer valid st (ARule47 p) =
    (if act n st p \<and> qany n wt F (l_pc (a_procs st p)) (l_round (a_procs st p))
        \<and> (47, l_round (a_procs st p)) \<notin> l_once (a_procs st p)
     then Some (setl st p ((a_procs st p)\<lparr>l_timers := insert (2, l_round (a_procs st p)) (l_timers (a_procs st p)),
                                          l_once := insert (47, l_round (a_procs st p)) (l_once (a_procs st p))\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ARule49 p r v vr) =
    (if act n st p \<and> (r, v, vr) \<in> l_props (a_procs st p) \<and> qvotes n wt F (l_pc (a_procs st p)) r (Some v)
     then Some (if valid v then setl st p ((a_procs st p)\<lparr>l_decision := Some (r, v)\<rparr>) else st)
     else None)"
| "astep n wt F proposer valid st (ARule55 p r gv) =
    (if act n st p \<and> l_round (a_procs st p) < r \<and> F < weight n wt (ahead proposer (a_procs st p) r)
     then Some (start_round proposer st p (a_procs st p) r gv)
     else None)"
| "astep n wt F proposer valid st (ATimeoutPropose p r) =
    (if act n st p \<and> (0, r) \<in> l_timers (a_procs st p)
     then Some (if r = l_round (a_procs st p) \<and> l_step (a_procs st p) = 0
          then send_pv (setl st p ((a_procs st p)\<lparr>l_step := 1, l_timers := l_timers (a_procs st p) - {(0, r)}\<rparr>)) p None
          else setl st p ((a_procs st p)\<lparr>l_timers := l_timers (a_procs st p) - {(0, r)}\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ATimeoutPrevote p r) =
    (if act n st p \<and> (1, r) \<in> l_timers (a_procs st p)
     then Some (if r = l_round (a_procs st p) \<and> l_step (a_procs st p) = 1
          then send_pc (setl st p ((a_procs st p)\<lparr>l_step := 2, l_timers := l_timers (a_procs st p) - {(1, r)}\<rparr>)) p None
          else setl st p ((a_procs st p)\<lparr>l_timers := l_timers (a_procs st p) - {(1, r)}\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ATimeoutPrecommit p r gv) =
    (if act n st p \<and> (2, r) \<in> l_timers (a_procs st p)
     then Some (if r = l_round (a_procs st p)
          then start_round proposer st p ((a_procs st p)\<lparr>l_timers := l_timers (a_procs st p) - {(2, r)}\<rparr>) (r + 1) gv
          else setl st p ((a_procs st p)\<lparr>l_timers := l_timers (a_procs st p) - {(2, r)}\<rparr>))
     else None)"
| "astep n wt F proposer valid st (ACorrupt p) =
    (if p < n \<and> p \<notin> a_corr st \<and> weight n wt (insert p (a_corr st)) \<le> F
     then Some (st\<lparr>a_corr := insert p (a_corr st)\<rparr>)
     else None)"
| "astep n wt F proposer valid st (AByzProposal p r v vr) =
    (if p < n \<and> p \<in> a_corr st then Some (st\<lparr>a_props := insert (p, r, v, vr) (a_props st)\<rparr>) else None)"
| "astep n wt F proposer valid st (AByzPrevote p r x) =
    (if p < n \<and> p \<in> a_corr st then Some (st\<lparr>a_pv := insert (p, r, x) (a_pv st)\<rparr>) else None)"
| "astep n wt F proposer valid st (AByzPrecommit p r x) =
    (if p < n \<and> p \<in> a_corr st then Some (st\<lparr>a_pc := insert (p, r, x) (a_pc st)\<rparr>) else None)"

section \<open>Simulation\<close>

text \<open>The abstract state of a state: the round, step, lock and decision of every process, the
  sent prevotes and precommits, and the corrupted set. Proposals, the valid pair, the logs,
  the timers and the first-time records are forgotten.\<close>

definition absl :: "'v lstate \<Rightarrow> 'v pstate" where
  "absl l = \<lparr>rnd = l_round l, stp = l_step l, lockedV = l_lockedV l, lockedR = l_lockedR l, dec = l_decision l\<rparr>"

definition aabs :: "'v astate \<Rightarrow> 'v tstate" where
  "aabs st = \<lparr>ps = (\<lambda>p. absl (a_procs st p)), prevotes = a_pv st, precommits = a_pc st, corr = a_corr st\<rparr>"

text \<open>The abstract event of an event, if it has one.\<close>

fun amap :: "('v \<Rightarrow> bool) \<Rightarrow> 'v astate \<Rightarrow> 'v aevent \<Rightarrow> 'v event option" where
  "amap valid st (ARule22 p v) =
     Some (if valid v \<and> (l_lockedR (a_procs st p) = None \<or> l_lockedV (a_procs st p) = Some v)
           then Prevote p v None else PrevoteNil p)"
| "amap valid st (ARule28 p v vr) =
     Some (if valid v \<and> ((case l_lockedR (a_procs st p) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> vr)
                          \<or> l_lockedV (a_procs st p) = Some v)
           then Prevote p v (Some vr) else PrevoteNil p)"
| "amap valid st (ARule36 p v vr) = (if l_step (a_procs st p) = 1 then Some (Precommit p v) else None)"
| "amap valid st (ARule44 p) = Some (PrecommitNil p)"
| "amap valid st (ARule49 p r v vr) = (if valid v then Some (Decide p r v) else None)"
| "amap valid st (ARule55 p r gv) = Some (NextRound p r)"
| "amap valid st (ATimeoutPropose p r) =
     (if r = l_round (a_procs st p) \<and> l_step (a_procs st p) = 0 then Some (PrevoteNil p) else None)"
| "amap valid st (ATimeoutPrevote p r) =
     (if r = l_round (a_procs st p) \<and> l_step (a_procs st p) = 1 then Some (PrecommitNil p) else None)"
| "amap valid st (ATimeoutPrecommit p r gv) =
     (if r = l_round (a_procs st p) then Some (NextRound p (r + 1)) else None)"
| "amap valid st (ACorrupt p) = Some (Corrupt p)"
| "amap valid st (AByzPrevote p r x) = Some (ByzPrevote p r x)"
| "amap valid st (AByzPrecommit p r x) = Some (ByzPrecommit p r x)"
| "amap valid st _ = None"

text \<open>A process has received only messages that were sent, and a process that has not started
  is in round 0 and in the propose step.\<close>

definition RI :: "'v astate \<Rightarrow> bool" where
  "RI st \<longleftrightarrow> (\<forall>p. l_pv (a_procs st p) \<subseteq> a_pv st \<and> l_pc (a_procs st p) \<subseteq> a_pc st
     \<and> (\<not> l_started (a_procs st p) \<longrightarrow> l_round (a_procs st p) = 0 \<and> l_step (a_procs st p) = 0))"

lemmas adefs = setl_def send_pv_def send_pc_def start_round_def act_def

lemma astep_sent:
  assumes "astep n wt F proposer valid st e = Some st'"
  shows "a_pv st \<subseteq> a_pv st'" "a_pc st \<subseteq> a_pc st'"
  using assms by (cases e; auto simp add: adefs split: if_split_asm)+

lemma astep_rcvd:
  assumes "astep n wt F proposer valid st e = Some st'"
  shows "l_pv (a_procs st' q) \<subseteq> l_pv (a_procs st q) \<union> a_pv st" "l_pc (a_procs st' q) \<subseteq> l_pc (a_procs st q) \<union> a_pc st"
  using assms by (cases e; auto simp add: adefs split: if_split_asm)+

lemma astep_unstarted:
  assumes "astep n wt F proposer valid st e = Some st'" "\<not> l_started (a_procs st' q)"
  shows "\<not> l_started (a_procs st q)" "l_round (a_procs st' q) = l_round (a_procs st q)"
    "l_step (a_procs st' q) = l_step (a_procs st q)"
  using assms by (cases e; auto simp add: adefs split: if_split_asm)+

lemma RI_init: "RI ainit"
  by (simp add: RI_def ainit_def linit_def)

lemma RI_step:
  assumes "RI st" "astep n wt F proposer valid st e = Some st'"
  shows "RI st'"
  unfolding RI_def
proof (intro allI conjI)
  fix p
  show "l_pv (a_procs st' p) \<subseteq> a_pv st'"
    using astep_rcvd(1)[OF assms(2), of p] astep_sent(1)[OF assms(2)] assms(1) unfolding RI_def by blast
  show "l_pc (a_procs st' p) \<subseteq> a_pc st'"
    using astep_rcvd(2)[OF assms(2), of p] astep_sent(2)[OF assms(2)] assms(1) unfolding RI_def by blast
  show "\<not> l_started (a_procs st' p) \<longrightarrow> l_round (a_procs st' p) = 0 \<and> l_step (a_procs st' p) = 0"
    using astep_unstarted[OF assms(2), of p] assms(1) unfolding RI_def by auto
qed

lemma rcvd_quorum:
  assumes "RI st"
  shows "qvotes n wt F (l_pv (a_procs st p)) r x \<Longrightarrow> qvotes n wt F (a_pv st) r x"
    and "qvotes n wt F (l_pc (a_procs st p)) r x \<Longrightarrow> qvotes n wt F (a_pc st) r x"
  using assms qvotes_mono[of "l_pv (a_procs st p)" "a_pv st"] qvotes_mono[of "l_pc (a_procs st p)" "a_pc st"]
  unfolding RI_def by blast+

lemmas absdefs = aabs_def absl_def setp_def fun_eq_iff

text \<open>Every step of Algorithm 1 is a step of the abstract model on the abstract states, or
  leaves the abstract state as it is.\<close>

theorem astep_simulates:
  assumes R: "RI st" and s: "astep n wt F proposer valid st e = Some st'"
  shows "case amap valid st e of
           None \<Rightarrow> aabs st' = aabs st
         | Some e' \<Rightarrow> wtstep n wt F False (aabs st) e' = Some (aabs st')"
proof -
  note q = rcvd_quorum[OF R, of n wt F]
  show ?thesis
  proof (cases e)
    case (AStart p gv)
    have "\<not> l_started (a_procs st p) \<Longrightarrow> l_round (a_procs st p) = 0 \<and> l_step (a_procs st p) = 0"
      using R by (simp add: RI_def)
    then show ?thesis using AStart s by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ARule22 p v)
    then show ?thesis using s by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ARule28 p v vr)
    then show ?thesis using s q(1)[of p vr "Some v"]
      by (auto simp add: adefs absdefs split: if_split_asm option.splits)
  next
    case (ARule36 p v vr)
    then show ?thesis using s q(1)[of p "l_round (a_procs st p)" "Some v"]
      by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ARule44 p)
    then show ?thesis using s by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ARule49 p r v vr)
    then show ?thesis using s q(2)[of p r "Some v"]
      by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ARule55 p r gv)
    then show ?thesis using s by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ATimeoutPropose p r)
    then show ?thesis using s by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ATimeoutPrevote p r)
    then show ?thesis using s by (auto simp add: adefs absdefs split: if_split_asm)
  next
    case (ATimeoutPrecommit p r gv)
    then show ?thesis using s by (auto simp add: adefs absdefs split: if_split_asm)
  qed (use s in \<open>auto simp add: adefs absdefs split: if_split_asm\<close>)
qed

corollary astep_abs:
  assumes "RI st" "astep n wt F proposer valid st e = Some st'"
  shows "aabs st' = aabs st \<or> (\<exists>e'. wtstep n wt F False (aabs st) e' = Some (aabs st'))"
  using astep_simulates[OF assms] by (cases "amap valid st e") auto

section \<open>Agreement and locking for Algorithm 1\<close>

locale alg1 = cmt n wt F for n wt F +
  fixes proposer :: "nat \<Rightarrow> nat" and valid :: "'v \<Rightarrow> bool"
begin

abbreviation areach :: "'v astate \<Rightarrow> bool" where
  "areach \<equiv> execution.reach ainit (astep n wt F proposer valid)"

lemma aabs_init: "aabs (ainit :: 'v astate) = tinit"
  by (simp add: aabs_def absl_def ainit_def linit_def tinit_def)

lemma areach_abs: "areach st \<Longrightarrow> wreach (aabs st) \<and> RI st"
proof (erule execution.reach.induct)
  show "wreach (aabs (ainit :: 'v astate)) \<and> RI (ainit :: 'v astate)"
    using execution.reach_init[of tinit "wtstep n wt F False"] by (simp add: aabs_init RI_init)
next
  fix st e st'
  assume IH: "wreach (aabs st) \<and> RI st" and s: "astep n wt F proposer valid st e = Some st'"
  then have r: "wreach (aabs st)" and R: "RI st" by simp_all
  from astep_abs[OF R s] have "wreach (aabs st')"
    using r by (auto intro: execution.reach_step)
  then show "wreach (aabs st') \<and> RI st'" using RI_step[OF R s] by simp
qed

lemma aabs_proj [simp]:
  "dec (ps (aabs st) p) = l_decision (a_procs st p)" "precommits (aabs st) = a_pc st" "corr (aabs st) = a_corr st"
  by (simp_all add: aabs_def absl_def)

text \<open>Agreement of Algorithm 1, over every decision taken by a process while it was honest.\<close>

theorem alg1_agreement:
  assumes "areach st" "l_decision (a_procs st p) = Some (r, v)" "l_decision (a_procs st q) = Some (r', w)"
  shows "v = w"
  using wt_agreement[of "aabs st" p r v q r' w] areach_abs[OF assms(1)] assms(2,3) by simp

text \<open>The locking property of Algorithm 1, state-local: when the processes that are honest in a
  state and have sent a precommit for (r, v) have power above F, every decision in that state
  is for v.\<close>

theorem alg1_locking:
  assumes "areach st" "F < weight n wt {p. p \<notin> a_corr st \<and> (p, r, Some v) \<in> a_pc st}"
    and "l_decision (a_procs st q) = Some (r', w)"
  shows "w = v"
  using wt_locking[of "aabs st" r v q r' w] areach_abs[OF assms(1)] assms(2,3) by simp

lemma astep_mono:
  assumes "areach st" "astep n wt F proposer valid st e = Some st'"
  shows "a_corr st \<subseteq> a_corr st'" "a_pc st \<subseteq> a_pc st'"
    "l_decision (a_procs st i) = Some x \<Longrightarrow> l_decision (a_procs st' i) = Some x"
proof -
  have R: "RI st" using areach_abs[OF assms(1)] by simp
  from astep_abs[OF R assms(2)]
  have "corr (aabs st) \<subseteq> corr (aabs st') \<and> precommits (aabs st) \<subseteq> precommits (aabs st')
      \<and> (dec (ps (aabs st) i) = Some x \<longrightarrow> dec (ps (aabs st') i) = Some x)"
    using wsh_corr wsh_pcs wsh_dec by (metis order_refl)
  then show "a_corr st \<subseteq> a_corr st'" "a_pc st \<subseteq> a_pc st'"
    "l_decision (a_procs st i) = Some x \<Longrightarrow> l_decision (a_procs st' i) = Some x" by simp_all
qed

lemma areach_corr: "areach st \<Longrightarrow> a_corr st \<subseteq> {..<n} \<and> weight n wt (a_corr st) \<le> F"
  using wreach_corr[of "aabs st"] areach_abs[of st] by simp

text \<open>Algorithm 1 is an instance of both release rules.\<close>

lemma alg1_release_after_decision:
  "wrelease_after_decision ainit (astep n wt F proposer valid) (\<lambda>_. n) (\<lambda>_. wt) (\<lambda>_. F) a_corr
     (\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)})"
proof (unfold_locales, goal_cases)
  case 1 show ?case by (rule three_F)
next
  case (2 st) then show ?case using areach_corr by blast
next
  case (3 st e st') then show ?case using astep_mono(1) by blast
next
  case (4 st e st' i) then show ?case using astep_mono(3)[of st e st' i] by auto
next
  case (5 st s i s' j) then show ?case using alg1_agreement[of st i _ s j _ s'] by auto
next
  case (6 st e st') then show ?case using astep_mono(3)[of st e st'] by auto
next
  case (7 st j s) then show ?case by auto
qed

lemma alg1_release_on_locked_vote:
  "wrelease_on_locked_vote ainit (astep n wt F proposer valid) (\<lambda>_. n) (\<lambda>_. wt) (\<lambda>_. F) a_corr
     (\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})"
proof (unfold_locales, goal_cases)
  case 1 show ?case by (rule three_F)
next
  case (2 st) then show ?case using areach_corr by blast
next
  case (3 st e st') then show ?case using astep_mono(1) by blast
next
  case (4 st e st' i) then show ?case using astep_mono(3)[of st e st' i] by auto
next
  case (5 st s i s' j)
  then show ?case using alg1_agreement[of st i "fst s" "snd s" j "fst s'" "snd s'"] by auto
next
  case (6 st e st') then show ?case using astep_mono(2)[of st e st'] by auto
next
  case (7 st s s' i)
  obtain r v where s: "s = (r, v)" by (cases s)
  obtain r' w where s': "s' = (r', w)" by (cases s')
  show ?case using alg1_locking[of st r v i r' w] 7 unfolding s s' by auto
next
  case (8 st j s) then show ?case by auto
qed

end

section \<open>n = 3f+1 processes of unit weight\<close>

interpretation a1u: alg1 "3 * f + 1" "\<lambda>_. 1" f proposer valid for f :: nat and proposer and valid :: "'v \<Rightarrow> bool"
  by unfold_locales (unfold total_unit, simp)

lemma a1u_release_after_decision:
  "release_after_decision ainit (astep (3 * f + 1) (\<lambda>_. 1) f proposer valid) f a_corr
     (\<lambda>st i. {v. \<exists>r. l_decision (a_procs st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. l_decision (a_procs st j) = Some (r, v)})"
  by (rule unit_release_after_decision[OF a1u.alg1_release_after_decision]) (use a1u.areach_corr in blast)

lemma a1u_release_on_locked_vote:
  "release_on_locked_vote ainit (astep (3 * f + 1) (\<lambda>_. 1) f proposer valid) f a_corr
     (\<lambda>st i. {(r, v). l_decision (a_procs st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> a_pc st})"
  by (rule unit_release_on_locked_vote[OF a1u.alg1_release_on_locked_vote]) (use a1u.areach_corr in blast)

section \<open>A run: the model decides\<close>

text \<open>Four processes, round-robin proposers, every value valid. Process 0 proposes True in
  round 0; processes 0, 1, 2 receive the proposal, prevote it, receive the three prevotes, lock
  and precommit; process 0 receives the three precommits and decides. Process 3 takes no step.\<close>

fun arun :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'v astate \<Rightarrow> 'v aevent list \<Rightarrow> 'v astate option" where
  "arun n wt F pr va st [] = Some st"
| "arun n wt F pr va st (e # es) = (case astep n wt F pr va st e of None \<Rightarrow> None | Some st' \<Rightarrow> arun n wt F pr va st' es)"

lemma arun_reach:
  "\<lbrakk> execution.reach ainit (astep n wt F pr va) st; arun n wt F pr va st es = Some st' \<rbrakk>
    \<Longrightarrow> execution.reach ainit (astep n wt F pr va) st'"
proof (induction es arbitrary: st)
  case (Cons e es)
  then obtain st1 where s1: "astep n wt F pr va st e = Some st1" and r: "arun n wt F pr va st1 es = Some st'"
    by (auto split: option.split_asm)
  then show ?case using Cons.IH[OF _ r] Cons.prems(1) by (blast intro: execution.reach_step)
qed simp

definition good_round :: "bool aevent list" where
  "good_round = map (\<lambda>p. AStart p True) [0, 1, 2]
     @ map (\<lambda>p. ADeliverProposal p 0 0 True None) [0, 1, 2]
     @ map (\<lambda>p. ARule22 p True) [0, 1, 2]
     @ concat (map (\<lambda>p. map (\<lambda>q. ADeliverPrevote p q 0 (Some True)) [0, 1, 2]) [0, 1, 2])
     @ map (\<lambda>p. ARule36 p True None) [0, 1, 2]
     @ map (\<lambda>q. ADeliverPrecommit 0 q 0 (Some True)) [0, 1, 2]
     @ [ARule49 0 0 True None]"

definition good_final :: "bool astate" where
  "good_final = the (arun 4 (\<lambda>_. 1) 1 (\<lambda>r. r mod 4) (\<lambda>_. True) ainit good_round)"

lemma good_some: "\<not> Option.is_none (arun 4 (\<lambda>_. 1) 1 (\<lambda>r. r mod 4) (\<lambda>_. True) (ainit :: bool astate) good_round)"
  by code_simp

lemma good_decides: "l_decision (a_procs good_final 0) = Some (0, True)"
  by code_simp

theorem alg1_decides:
  "\<exists>st :: bool astate. execution.reach ainit (astep 4 (\<lambda>_. 1) 1 (\<lambda>r. r mod 4) (\<lambda>_. True)) st
     \<and> l_decision (a_procs st 0) = Some (0, True)"
proof -
  have "arun 4 (\<lambda>_. 1) 1 (\<lambda>r. r mod 4) (\<lambda>_. True) (ainit :: bool astate) good_round = Some good_final"
    unfolding good_final_def using good_some
    by (cases "arun 4 (\<lambda>_. 1) 1 (\<lambda>r. r mod 4) (\<lambda>_. True) (ainit :: bool astate) good_round") auto
  from arun_reach[OF execution.reach_init this] good_decides show ?thesis by blast
qed

text \<open>The step functions are executable as they stand.\<close>

export_code astep ainit amap aabs wtstep cstep tinit checking SML

end
