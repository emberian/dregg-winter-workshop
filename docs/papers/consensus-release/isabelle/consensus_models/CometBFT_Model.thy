theory CometBFT_Model
  imports Weighted Consensus_Coupling.Tendermint_Model
begin

hide_const (open) Tendermint_Model.n Tendermint_Model.hon Tendermint_Model.reach

text \<open>
  The consensus state machine that CometBFT runs (\<open>consensus/state.go\<close>, branches v0.34.x,
  v0.37.x, v0.38.x and main), for one height, as an adversary-driven transition system over parties
  0..n-1 with voting power \<open>wt\<close>, corrupted power at most F and 3F below the total.

  Its lock rule is not that of Algorithm 1 of arXiv 1807.04938 (theory \<open>Tendermint_Model\<close>):

  \<^item> \<open>defaultDoPrevote\<close>: a validator that holds a lock prevotes its locked block, whatever was
    proposed and also when nothing was. An unlocked validator prevotes the proposal block or
    nil. The proposal's POLRound is not consulted: it only delays entering the prevote step
    until the prevotes of that round have arrived (\<open>isProposalComplete\<close>), and the propose
    timeout enters the step anyway.
  \<^item> \<open>addVote\<close>: when a round vr with LockedRound < vr \<le> Round has +2/3 prevotes for nil or
    for a block other than the locked one, the validator drops its lock.
  \<^item> \<open>enterPrecommit\<close>: on +2/3 prevotes of the round for nil, or for a block the validator
    does not have, it drops its lock and precommits nil. On +2/3 prevotes for the locked block
    it precommits it and moves LockedRound to the round. On +2/3 prevotes for the proposal
    block it locks it and precommits it. Otherwise it precommits nil and keeps its lock.
  \<^item> \<open>enterPrecommit\<close> may run in the propose step, without a prevote of the round: after
    +2/3 precommits of the round have arrived (\<open>addVote\<close>, and the precommit timeout).

  The unlock inside \<open>enterPrecommit\<close> is the event \<open>CPrecommitUnlock\<close>. As in the code it does not
  compare the round with LockedRound; that the locked round is earlier is an invariant
  (\<open>cinv_lockpos\<close>). The branch v1.x of CometBFT has neither unlock and prevotes by lines 22-33 of
  Algorithm 1; it is covered by theory \<open>Tendermint_Weighted\<close>.

  State and message sets are those of \<open>Tendermint_Model\<close>; an unlocked party has
  \<open>lockedV = None\<close> and \<open>lockedR = None\<close>. Proposals are supplied by the environment as there:
  ProposalBlock is whatever the event names. With \<open>strict = False\<close> timeouts and round changes
  are unconstrained; safety is proved for that system. With \<open>strict = True\<close> a nil precommit
  needs +2/3 of any prevotes or precommits of the round (\<open>enterPrevoteWait\<close>,
  \<open>enterPrecommitWait\<close>), a precommit without a prevote needs +2/3 of any precommits of the
  round, and a round change is the precommit timeout of a party that has precommitted, or a
  skip to a round with +2/3 of any prevotes or precommits.
\<close>

datatype 'v cevent =
    CPrevote nat 'v                 \<comment> \<open>defaultDoPrevote: the locked block, or unlocked the proposal block\<close>
  | CPrevoteNil nat                 \<comment> \<open>defaultDoPrevote: unlocked, no acceptable proposal block\<close>
  | CUnlock nat nat "'v option"     \<comment> \<open>addVote / enterPrecommit: +2/3 prevotes of round vr for nil or another block\<close>
  | CPrecommit nat 'v               \<comment> \<open>enterPrecommit on +2/3 prevotes for v: lock or relock, precommit\<close>
  | CPrecommitUnlock nat "'v option" \<comment> \<open>enterPrecommit on +2/3 prevotes for nil or for a block it does not have: unlock, precommit nil\<close>
  | CPrecommitNil nat               \<comment> \<open>enterPrecommit without +2/3 prevotes for one thing\<close>
  | CDecide nat nat 'v              \<comment> \<open>enterCommit and finalizeCommit on +2/3 precommits of round r for v\<close>
  | CNextRound nat nat              \<comment> \<open>enterNewRound\<close>
  | CCorrupt nat
  | CByzPrevote nat nat "'v option"
  | CByzPrecommit nat nat "'v option"

definition qvotes :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> 'v option) set \<Rightarrow> nat \<Rightarrow> 'v option \<Rightarrow> bool" where
  "qvotes n wt F M r b \<longleftrightarrow> quorum n wt F (voters M r b)"

definition qany :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> 'v option) set \<Rightarrow> nat \<Rightarrow> bool" where
  "qany n wt F M r \<longleftrightarrow> quorum n wt F (senders M r)"

lemma qvotes_mono: "M \<subseteq> M' \<Longrightarrow> qvotes n wt F M r b \<Longrightarrow> qvotes n wt F M' r b"
  unfolding qvotes_def by (erule quorum_mono) (auto simp add: voters_def)

fun cstep :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> 'v tstate \<Rightarrow> 'v cevent \<Rightarrow> 'v tstate option" where
  "cstep n wt F strict st (CPrevote p v) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) = 0 \<and> (lockedV (ps st p) = None \<or> lockedV (ps st p) = Some v)
     then Some ((setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), Some v) (prevotes st)\<rparr>)
     else None)"
| "cstep n wt F strict st (CPrevoteNil p) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) = 0 \<and> lockedV (ps st p) = None
     then Some ((setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), None) (prevotes st)\<rparr>)
     else None)"
| "cstep n wt F strict st (CUnlock p vr b) =
    (if p < n \<and> p \<notin> corr st \<and> (case lockedR (ps st p) of None \<Rightarrow> False | Some lr \<Rightarrow> lr < vr)
        \<and> vr \<le> rnd (ps st p) \<and> qvotes n wt F (prevotes st) vr b \<and> b \<noteq> lockedV (ps st p)
     then Some (setp st p ((ps st p)\<lparr>lockedV := None, lockedR := None\<rparr>))
     else None)"
| "cstep n wt F strict st (CPrecommit p v) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) < 2 \<and> qvotes n wt F (prevotes st) (rnd (ps st p)) (Some v)
        \<and> (strict \<and> stp (ps st p) = 0 \<longrightarrow> qany n wt F (precommits st) (rnd (ps st p)))
     then Some ((setp st p ((ps st p)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps st p))\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), Some v) (precommits st)\<rparr>)
     else None)"
| "cstep n wt F strict st (CPrecommitUnlock p x) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) < 2 \<and> qvotes n wt F (prevotes st) (rnd (ps st p)) x
        \<and> x \<noteq> lockedV (ps st p)
        \<and> (strict \<and> stp (ps st p) = 0 \<longrightarrow> qany n wt F (precommits st) (rnd (ps st p)))
     then Some ((setp st p ((ps st p)\<lparr>stp := 2, lockedV := None, lockedR := None\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), None) (precommits st)\<rparr>)
     else None)"
| "cstep n wt F strict st (CPrecommitNil p) =
    (if p < n \<and> p \<notin> corr st \<and> stp (ps st p) < 2
        \<and> (strict \<longrightarrow> qany n wt F (precommits st) (rnd (ps st p))
              \<or> (stp (ps st p) = 1 \<and> qany n wt F (prevotes st) (rnd (ps st p))))
     then Some ((setp st p ((ps st p)\<lparr>stp := 2\<rparr>))\<lparr>precommits := insert (p, rnd (ps st p), None) (precommits st)\<rparr>)
     else None)"
| "cstep n wt F strict st (CDecide p r v) =
    (if p < n \<and> p \<notin> corr st \<and> dec (ps st p) = None \<and> qvotes n wt F (precommits st) r (Some v)
     then Some (setp st p ((ps st p)\<lparr>dec := Some (r, v)\<rparr>))
     else None)"
| "cstep n wt F strict st (CNextRound p r') =
    (if p < n \<and> p \<notin> corr st \<and> rnd (ps st p) < r'
        \<and> (strict \<longrightarrow> (r' = rnd (ps st p) + 1 \<and> stp (ps st p) = 2 \<and> qany n wt F (precommits st) (rnd (ps st p)))
              \<or> qany n wt F (prevotes st) r' \<or> qany n wt F (precommits st) r')
     then Some (setp st p ((ps st p)\<lparr>rnd := r', stp := 0\<rparr>))
     else None)"
| "cstep n wt F strict st (CCorrupt p) =
    (if p < n \<and> p \<notin> corr st \<and> weight n wt (insert p (corr st)) \<le> F
     then Some (st\<lparr>corr := insert p (corr st)\<rparr>)
     else None)"
| "cstep n wt F strict st (CByzPrevote p r v) =
    (if p < n \<and> p \<in> corr st then Some (st\<lparr>prevotes := insert (p, r, v) (prevotes st)\<rparr>) else None)"
| "cstep n wt F strict st (CByzPrecommit p r v) =
    (if p < n \<and> p \<in> corr st then Some (st\<lparr>precommits := insert (p, r, v) (precommits st)\<rparr>) else None)"

lemma cstrict_step: "cstep n wt F True st e = Some st' \<Longrightarrow> cstep n wt F False st e = Some st'"
  by (cases e) (auto split: if_split_asm)

section \<open>What a step can change\<close>

lemma cstep_shape:
  assumes "cstep n wt F b st e = Some st'"
  shows csh_corr: "corr st \<subseteq> corr st'"
    and csh_pvs: "prevotes st \<subseteq> prevotes st'"
    and csh_pcs: "precommits st \<subseteq> precommits st'"
    and csh_rnd: "rnd (ps st p) \<le> rnd (ps st' p)"
    and csh_stp: "rnd (ps st p) = rnd (ps st' p)
      \<Longrightarrow> stp (ps st p) \<le> stp (ps st' p) \<and> (stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2)"
    and csh_dec: "dec (ps st p) = Some x \<Longrightarrow> dec (ps st' p) = Some x"
    and csh_decnew: "dec (ps st' p) = Some (r, v)
      \<Longrightarrow> dec (ps st p) = Some (r, v) \<or> qvotes n wt F (precommits st) r (Some v)"
    and csh_corrnew: "corr st' \<subseteq> {..<n} \<union> corr st" "weight n wt (corr st) \<le> F \<Longrightarrow> weight n wt (corr st') \<le> F"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

lemma cstep_pv:
  assumes "cstep n wt F b st e = Some st'" "(p, r, x) \<in> prevotes st'" "(p, r, x) \<notin> prevotes st" "p \<notin> corr st"
  shows "p < n" "r = rnd (ps st p)" "stp (ps st p) = 0" "rnd (ps st' p) = r" "stp (ps st' p) = 1"
    "lockedV (ps st p) = None \<or> lockedV (ps st p) = x" "precommits st' = precommits st"
    "\<And>y. y \<in> prevotes st' \<Longrightarrow> y \<notin> prevotes st \<Longrightarrow> y = (p, r, x)"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

lemma cstep_pc:
  assumes "cstep n wt F b st e = Some st'" "(p, r, x) \<in> precommits st'" "(p, r, x) \<notin> precommits st" "p \<notin> corr st"
  shows "p < n" "r = rnd (ps st p)" "stp (ps st p) < 2" "rnd (ps st' p) = r" "stp (ps st' p) = 2"
    "prevotes st' = prevotes st"
    "\<And>v. x = Some v \<Longrightarrow> qvotes n wt F (prevotes st) r (Some v) \<and> lockedV (ps st' p) = Some v \<and> lockedR (ps st' p) = Some r"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

text \<open>The lock of a party changes in two ways only: by a precommit on +2/3 prevotes of its
  round, and by an unlock on +2/3 prevotes, of a round after the locked one, for something
  other than the locked block.\<close>

lemma cstep_lock:
  assumes "cstep n wt F b st e = Some st'"
    and "lockedV (ps st' p) \<noteq> lockedV (ps st p) \<or> lockedR (ps st' p) \<noteq> lockedR (ps st p)"
  shows "(\<exists>v. lockedV (ps st' p) = Some v \<and> lockedR (ps st' p) = Some (rnd (ps st p)) \<and> stp (ps st p) < 2
            \<and> rnd (ps st' p) = rnd (ps st p) \<and> stp (ps st' p) = 2
            \<and> qvotes n wt F (prevotes st) (rnd (ps st p)) (Some v))
       \<or> (lockedR (ps st' p) = None
            \<and> (\<exists>lr vr x. lockedR (ps st p) = Some lr \<and> lr < vr \<and> qvotes n wt F (prevotes st) vr x \<and> x \<noteq> lockedV (ps st p)))
       \<or> (lockedR (ps st' p) = None
            \<and> (\<exists>x. stp (ps st p) < 2 \<and> qvotes n wt F (prevotes st) (rnd (ps st p)) x \<and> x \<noteq> lockedV (ps st p)))"
proof (cases e)
  case (CUnlock q vr x)
  with assms have g: "q = p" "case lockedR (ps st p) of None \<Rightarrow> False | Some lr \<Rightarrow> lr < vr"
      "qvotes n wt F (prevotes st) vr x" "x \<noteq> lockedV (ps st p)" "lockedR (ps st' p) = None"
    by (auto simp add: setp_def split: if_split_asm)
  from g(2) obtain lr where "lockedR (ps st p) = Some lr" "lr < vr" by (cases "lockedR (ps st p)") auto
  then show ?thesis using g(3,4,5) by blast
next
  case (CPrecommit q v)
  with assms show ?thesis by (auto simp add: setp_def split: if_split_asm)
next
  case (CPrecommitUnlock q x)
  with assms show ?thesis by (auto simp add: setp_def split: if_split_asm)
qed (use assms in \<open>auto simp add: setp_def split: if_split_asm\<close>)

section \<open>Safety\<close>

locale cmt =
  fixes n :: nat and wt :: "nat \<Rightarrow> nat" and F :: nat
  assumes three_F: "3 * F < total n wt"
begin

abbreviation (input) hon :: "'v tstate \<Rightarrow> nat \<Rightarrow> bool" where "hon st p \<equiv> p < n \<and> p \<notin> corr st"
abbreviation creach :: "'v tstate \<Rightarrow> bool" where "creach \<equiv> execution.reach tinit (cstep n wt F False)"
abbreviation (input) qv :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v option \<Rightarrow> bool" where "qv st \<equiv> qvotes n wt F (prevotes st)"

text \<open>\<open>other st r v\<close>: some round after r has +2/3 prevotes for nil or for a block other than v.\<close>

definition other :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "other st r v \<longleftrightarrow> (\<exists>r' b. r < r' \<and> b \<noteq> Some v \<and> qv st r' b)"

text \<open>\<open>loyal st r v\<close>: the honest parties that have precommitted (r, v) or can still do so.\<close>

definition loyal :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> nat set" where
  "loyal st r v = {p. hon st p \<and> ((p, r, Some v) \<in> precommits st \<or> rnd (ps st p) < r
      \<or> (rnd (ps st p) = r \<and> stp (ps st p) < 2))}"

definition cinv_corr :: "'v tstate \<Rightarrow> bool" where
  "cinv_corr st \<longleftrightarrow> corr st \<subseteq> {..<n} \<and> weight n wt (corr st) \<le> F"
definition cinv_pv :: "'v tstate \<Rightarrow> bool" where
  "cinv_pv st \<longleftrightarrow> (\<forall>p r x. hon st p \<and> (p, r, x) \<in> prevotes st
     \<longrightarrow> r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> 1 \<le> stp (ps st p)))"
definition cinv_pc :: "'v tstate \<Rightarrow> bool" where
  "cinv_pc st \<longleftrightarrow> (\<forall>p r x. hon st p \<and> (p, r, x) \<in> precommits st
     \<longrightarrow> r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2))"
definition cinv_uniq :: "'v tstate \<Rightarrow> bool" where
  "cinv_uniq st \<longleftrightarrow> (\<forall>p r x y. hon st p \<and> (p, r, x) \<in> prevotes st \<and> (p, r, y) \<in> prevotes st \<longrightarrow> x = y)"
definition cinv_pcpolka :: "'v tstate \<Rightarrow> bool" where
  "cinv_pcpolka st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, Some v) \<in> precommits st \<longrightarrow> qv st r (Some v))"

text \<open>An honest party that precommitted (r, v) still holds a lock on v from round r or later,
  unless some later round has had +2/3 prevotes against v.\<close>
definition cinv_lock :: "'v tstate \<Rightarrow> bool" where
  "cinv_lock st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, Some v) \<in> precommits st
     \<longrightarrow> (\<exists>lr. lockedR (ps st p) = Some lr \<and> r \<le> lr \<and> lockedV (ps st p) = Some v) \<or> other st r v)"

text \<open>An honest party that precommitted (r, v) and later prevoted anything else did so after
  such a quorum.\<close>
definition cinv_switch :: "'v tstate \<Rightarrow> bool" where
  "cinv_switch st \<longleftrightarrow> (\<forall>p r r' v x. hon st p \<and> (p, r, Some v) \<in> precommits st \<and> (p, r', x) \<in> prevotes st
        \<and> r < r' \<and> x \<noteq> Some v \<longrightarrow> other st r v)"

text \<open>A lock was taken in an earlier round, or in this round with the precommit.\<close>
definition cinv_lockpos :: "'v tstate \<Rightarrow> bool" where
  "cinv_lockpos st \<longleftrightarrow> (\<forall>p lr. hon st p \<and> lockedR (ps st p) = Some lr
     \<longrightarrow> lr < rnd (ps st p) \<or> (lr = rnd (ps st p) \<and> stp (ps st p) = 2))"

definition cinv_dec :: "'v tstate \<Rightarrow> bool" where
  "cinv_dec st \<longleftrightarrow> (\<forall>p r v. dec (ps st p) = Some (r, v) \<longrightarrow> qvotes n wt F (precommits st) r (Some v))"

text \<open>The clause that carries the argument. Once a round after r has +2/3 prevotes against v,
  the parties that have precommitted (r, v) or still can have power at most F. The first such
  quorum cannot contain a party that had precommitted (r, v), because that party still held
  its lock on v when it prevoted; so the quorum lies outside the loyal set, and a quorum meets
  every set of power above F. Afterwards the loyal set only shrinks.\<close>
definition cinv_first :: "'v tstate \<Rightarrow> bool" where
  "cinv_first st \<longleftrightarrow> (\<forall>r v. other st r v \<longrightarrow> weight n wt (loyal st r v) \<le> F)"

definition CInv :: "'v tstate \<Rightarrow> bool" where
  "CInv st \<longleftrightarrow> cinv_corr st \<and> cinv_pv st \<and> cinv_pc st \<and> cinv_uniq st \<and> cinv_pcpolka st \<and> cinv_lock st
     \<and> cinv_lockpos st \<and> cinv_switch st \<and> cinv_dec st \<and> cinv_first st"

lemma no_quorum_init: "\<not> qv (tinit :: 'v tstate) r x"
proof
  assume "qv (tinit :: 'v tstate) r x"
  then have "quorum n wt F (voters ({} :: (nat \<times> nat \<times> 'v option) set) r x)" by (simp add: qvotes_def tinit_def)
  then show False using three_F by (simp add: quorum_def voters_def weight_alt)
qed

lemma CInv_init: "CInv (tinit :: 'v tstate)"
proof -
  have "\<not> other (tinit :: 'v tstate) r v" for r v
    using no_quorum_init by (auto simp add: other_def)
  then show ?thesis
    by (simp add: CInv_def tinit_def cinv_corr_def cinv_pv_def cinv_pc_def cinv_uniq_def cinv_pcpolka_def
        cinv_lock_def cinv_lockpos_def cinv_switch_def cinv_dec_def cinv_first_def weight_alt)
qed

end

text \<open>What the safety proofs use of a step, whatever the lock rule: votes are only added, an
  honest party adds a prevote of its round only in the propose step and a precommit of its round
  only before it has precommitted, a precommit for a block needs +2/3 prevotes for it and sets
  the lock, and a decision needs +2/3 precommits.\<close>

locale vstep = cmt n wt F for n wt F +
  fixes st st' :: "'v tstate"
  assumes sh_corr: "corr st \<subseteq> corr st'"
    and sh_pvs: "prevotes st \<subseteq> prevotes st'"
    and sh_pcs: "precommits st \<subseteq> precommits st'"
    and sh_rnd: "rnd (ps st p) \<le> rnd (ps st' p)"
    and sh_stp: "rnd (ps st p) = rnd (ps st' p)
      \<Longrightarrow> stp (ps st p) \<le> stp (ps st' p) \<and> (stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2)"
    and sh_decnew: "dec (ps st' p) = Some (r, v)
      \<Longrightarrow> dec (ps st p) = Some (r, v) \<or> qvotes n wt F (precommits st) r (Some v)"
    and sh_corrnew: "corr st' \<subseteq> {..<n} \<union> corr st" "weight n wt (corr st) \<le> F \<Longrightarrow> weight n wt (corr st') \<le> F"
    and sh_pv0: "\<lbrakk> (p, r, x) \<in> prevotes st'; (p, r, x) \<notin> prevotes st; p \<notin> corr st \<rbrakk>
      \<Longrightarrow> p < n \<and> r = rnd (ps st p) \<and> stp (ps st p) = 0 \<and> rnd (ps st' p) = r \<and> stp (ps st' p) = 1
          \<and> precommits st' = precommits st \<and> (\<forall>y. y \<in> prevotes st' \<longrightarrow> y \<notin> prevotes st \<longrightarrow> y = (p, r, x))"
    and sh_pc0: "\<lbrakk> (p, r, x) \<in> precommits st'; (p, r, x) \<notin> precommits st; p \<notin> corr st \<rbrakk>
      \<Longrightarrow> p < n \<and> r = rnd (ps st p) \<and> stp (ps st p) < 2 \<and> rnd (ps st' p) = r \<and> stp (ps st' p) = 2
          \<and> prevotes st' = prevotes st
          \<and> (\<forall>v. x = Some v \<longrightarrow> qvotes n wt F (prevotes st) r (Some v) \<and> lockedV (ps st' p) = Some v \<and> lockedR (ps st' p) = Some r)"
begin

lemma sh_pv:
  assumes "(p, r, x) \<in> prevotes st'" "(p, r, x) \<notin> prevotes st" "p \<notin> corr st"
  shows "p < n" "r = rnd (ps st p)" "stp (ps st p) = 0" "rnd (ps st' p) = r" "stp (ps st' p) = 1"
    "precommits st' = precommits st" "\<And>y. y \<in> prevotes st' \<Longrightarrow> y \<notin> prevotes st \<Longrightarrow> y = (p, r, x)"
  using sh_pv0[OF assms] by blast+

lemma sh_pc:
  assumes "(p, r, x) \<in> precommits st'" "(p, r, x) \<notin> precommits st" "p \<notin> corr st"
  shows "p < n" "r = rnd (ps st p)" "stp (ps st p) < 2" "rnd (ps st' p) = r" "stp (ps st' p) = 2"
    "prevotes st' = prevotes st"
    "\<And>v. x = Some v \<Longrightarrow> qvotes n wt F (prevotes st) r (Some v) \<and> lockedV (ps st' p) = Some v \<and> lockedR (ps st' p) = Some r"
  using sh_pc0[OF assms] by blast+

lemma qv_step: "qv st r x \<Longrightarrow> qv st' r x"
  using qvotes_mono[OF sh_pvs] .

lemma other_step: "other st r v \<Longrightarrow> other st' r v"
  unfolding other_def using qv_step by blast

lemma hon_step: "hon st' p \<Longrightarrow> hon st p"
  using sh_corr by blast

lemma step_corr: "cinv_corr st \<Longrightarrow> cinv_corr st'"
  unfolding cinv_corr_def using sh_corrnew by blast

lemma step_inv_pv:
  assumes "cinv_pv st"
  shows "cinv_pv st'"
  unfolding cinv_pv_def
proof (intro allI impI, elim conjE)
  fix p r x
  assume h: "p < n" "p \<notin> corr st'" and m: "(p, r, x) \<in> prevotes st'"
  have h0: "p \<notin> corr st" using hon_step h by blast
  show "r \<le> rnd (ps st' p) \<and> (r = rnd (ps st' p) \<longrightarrow> 1 \<le> stp (ps st' p))"
  proof (cases "(p, r, x) \<in> prevotes st")
    case True
    then have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> 1 \<le> stp (ps st p))"
      using assms h(1) h0 unfolding cinv_pv_def by blast
    then show ?thesis using sh_rnd[of p] sh_stp[of p] by auto
  next
    case False
    then show ?thesis using sh_pv(4,5)[OF m False h0] by simp
  qed
qed

lemma step_inv_pc:
  assumes "cinv_pc st"
  shows "cinv_pc st'"
  unfolding cinv_pc_def
proof (intro allI impI, elim conjE)
  fix p r x
  assume h: "p < n" "p \<notin> corr st'" and m: "(p, r, x) \<in> precommits st'"
  have h0: "p \<notin> corr st" using hon_step h by blast
  show "r \<le> rnd (ps st' p) \<and> (r = rnd (ps st' p) \<longrightarrow> stp (ps st' p) = 2)"
  proof (cases "(p, r, x) \<in> precommits st")
    case True
    then have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2)"
      using assms h(1) h0 unfolding cinv_pc_def by blast
    then show ?thesis using sh_rnd[of p] sh_stp[of p] by auto
  next
    case False
    then show ?thesis using sh_pc(4,5)[OF m False h0] by simp
  qed
qed

lemma step_inv_uniq:
  assumes "cinv_uniq st" "cinv_pv st"
  shows "cinv_uniq st'"
  unfolding cinv_uniq_def
proof (intro allI impI, elim conjE)
  fix p r x y
  assume h: "p < n" "p \<notin> corr st'" and m: "(p, r, x) \<in> prevotes st'" "(p, r, y) \<in> prevotes st'"
  have h0: "p \<notin> corr st" using hon_step h by blast
  have old: "r = rnd (ps st p) \<longrightarrow> 1 \<le> stp (ps st p)" if "(p, r, z) \<in> prevotes st" for z
    using assms(2) h(1) h0 that unfolding cinv_pv_def by blast
  consider (oo) "(p, r, x) \<in> prevotes st" "(p, r, y) \<in> prevotes st"
    | (no) "(p, r, x) \<notin> prevotes st" "(p, r, y) \<in> prevotes st"
    | (on) "(p, r, x) \<in> prevotes st" "(p, r, y) \<notin> prevotes st"
    | (nn) "(p, r, x) \<notin> prevotes st" "(p, r, y) \<notin> prevotes st" by blast
  then show "x = y"
  proof cases
    case oo then show ?thesis using assms(1) h(1) h0 unfolding cinv_uniq_def by blast
  next
    case no then show ?thesis using sh_pv(2,3)[OF m(1) no(1) h0] old[OF no(2)] by simp
  next
    case on then show ?thesis using sh_pv(2,3)[OF m(2) on(2) h0] old[OF on(1)] by simp
  next
    case nn then show ?thesis using sh_pv(7)[OF m(1) nn(1) h0 m(2) nn(2)] by simp
  qed
qed

lemma step_inv_pcpolka:
  assumes "cinv_pcpolka st"
  shows "cinv_pcpolka st'"
  unfolding cinv_pcpolka_def
proof (intro allI impI, elim conjE)
  fix p r v
  assume h: "p < n" "p \<notin> corr st'" and m: "(p, r, Some v) \<in> precommits st'"
  have h0: "p \<notin> corr st" using hon_step h by blast
  have "qv st r (Some v)"
  proof (cases "(p, r, Some v) \<in> precommits st")
    case True then show ?thesis using assms h(1) h0 unfolding cinv_pcpolka_def by blast
  next
    case False then show ?thesis using sh_pc(7)[OF m False h0] by blast
  qed
  then show "qv st' r (Some v)" by (rule qv_step)
qed

lemma step_inv_dec:
  assumes "cinv_dec st"
  shows "cinv_dec st'"
  unfolding cinv_dec_def
proof (intro allI impI)
  fix p r v
  assume "dec (ps st' p) = Some (r, v)"
  then have "qvotes n wt F (precommits st) r (Some v)"
    using sh_decnew[of p r v] assms unfolding cinv_dec_def by blast
  then show "qvotes n wt F (precommits st') r (Some v)" using qvotes_mono[OF sh_pcs] by blast
qed

lemma loyal_step: "loyal st' r v \<subseteq> loyal st r v"
proof
  fix p assume p: "p \<in> loyal st' r v"
  then have h: "p < n" "p \<notin> corr st'" and c: "(p, r, Some v) \<in> precommits st' \<or> rnd (ps st' p) < r
      \<or> (rnd (ps st' p) = r \<and> stp (ps st' p) < 2)" by (auto simp add: loyal_def)
  have h0: "p \<notin> corr st" using hon_step h by blast
  have "(p, r, Some v) \<in> precommits st \<or> rnd (ps st p) < r \<or> (rnd (ps st p) = r \<and> stp (ps st p) < 2)"
  proof (cases "(p, r, Some v) \<in> precommits st' \<and> (p, r, Some v) \<notin> precommits st")
    case True
    then show ?thesis using sh_pc(2,3)[OF _ _ h0, of r "Some v"] by auto
  next
    case False
    then show ?thesis using c sh_rnd[of p] sh_stp[of p] by (cases "rnd (ps st p) = rnd (ps st' p)") auto
  qed
  then show "p \<in> loyal st r v" using h(1) h0 by (simp add: loyal_def)
qed

end

context cmt
begin

context
  fixes st st' :: "'v tstate" and b :: bool and e :: "'v cevent"
  assumes s: "cstep n wt F b st e = Some st'"
begin

interpretation vstep n wt F st st'
proof (unfold_locales, goal_cases)
  case 1 show ?case by (rule csh_corr[OF s])
next
  case 2 show ?case by (rule csh_pvs[OF s])
next
  case 3 show ?case by (rule csh_pcs[OF s])
next
  case (4 p) show ?case by (rule csh_rnd[OF s])
next
  case (5 p) then show ?case by (rule csh_stp[OF s])
next
  case (6 p r v) then show ?case by (rule csh_decnew[OF s])
next
  case 7 show ?case by (rule csh_corrnew(1)[OF s])
next
  case 8 then show ?case by (rule csh_corrnew(2)[OF s])
next
  case (9 p r x) then show ?case using cstep_pv[OF s, of p r x] by blast
next
  case (10 p r x) then show ?case using cstep_pc[OF s, of p r x] by blast
qed

lemma cstep_inv_lockpos:
  assumes "cinv_lockpos st"
  shows "cinv_lockpos st'"
  unfolding cinv_lockpos_def
proof (intro allI impI, elim conjE)
  fix p lr
  assume h: "p < n" "p \<notin> corr st'" and l: "lockedR (ps st' p) = Some lr"
  have h0: "p \<notin> corr st" using hon_step h by blast
  show "lr < rnd (ps st' p) \<or> (lr = rnd (ps st' p) \<and> stp (ps st' p) = 2)"
  proof (cases "lockedV (ps st' p) \<noteq> lockedV (ps st p) \<or> lockedR (ps st' p) \<noteq> lockedR (ps st p)")
    case True
    from cstep_lock[OF s True] l show ?thesis by auto
  next
    case False
    then have "lr < rnd (ps st p) \<or> (lr = rnd (ps st p) \<and> stp (ps st p) = 2)"
      using assms h(1) h0 l unfolding cinv_lockpos_def by auto
    then show ?thesis using sh_rnd[of p] sh_stp[of p] by (cases "rnd (ps st p) = rnd (ps st' p)") auto
  qed
qed

lemma cstep_inv_lock:
  assumes "cinv_lock st" "cinv_pc st" "cinv_lockpos st"
  shows "cinv_lock st'"
  unfolding cinv_lock_def
proof (intro allI impI, elim conjE)
  fix p r v
  assume h: "p < n" "p \<notin> corr st'" and m: "(p, r, Some v) \<in> precommits st'"
  have h0: "p \<notin> corr st" using hon_step h by blast
  show "(\<exists>lr. lockedR (ps st' p) = Some lr \<and> r \<le> lr \<and> lockedV (ps st' p) = Some v) \<or> other st' r v"
  proof (cases "(p, r, Some v) \<in> precommits st")
    case False
    then show ?thesis using cstep_pc(7)[OF s m False h0] by blast
  next
    case True
    then consider (A) lr where "lockedR (ps st p) = Some lr" "r \<le> lr" "lockedV (ps st p) = Some v" | (B) "other st r v"
      using assms(1) h(1) h0 unfolding cinv_lock_def by blast
    then show ?thesis
    proof cases
      case B then show ?thesis using other_step by blast
    next
      case A
      show ?thesis
      proof (cases "lockedV (ps st' p) \<noteq> lockedV (ps st p) \<or> lockedR (ps st' p) \<noteq> lockedR (ps st p)")
        case False then show ?thesis using A by auto
      next
        case True
        from cstep_lock[OF s True] show ?thesis
        proof (elim disjE exE conjE)
          fix w
          assume w: "lockedV (ps st' p) = Some w" "lockedR (ps st' p) = Some (rnd (ps st p))" "stp (ps st p) < 2"
            "qv st (rnd (ps st p)) (Some w)"
          have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2)"
            using assms(2) h(1) h0 \<open>(p, r, Some v) \<in> precommits st\<close> unfolding cinv_pc_def by blast
          then have lt: "r < rnd (ps st p)" using w(3) by auto
          show ?thesis
          proof (cases "w = v")
            case True then show ?thesis using w(1,2) lt by auto
          next
            case False
            then have "other st r v" unfolding other_def using lt w(4) by blast
            then show ?thesis using other_step by blast
          qed
        next
          fix lr0 vr x
          assume u: "lockedR (ps st p) = Some lr0" "lr0 < vr" "qv st vr x" "x \<noteq> lockedV (ps st p)"
          have "r < vr" using u(1,2) A(1,2) by simp
          moreover have "x \<noteq> Some v" using u(4) A(3) by simp
          ultimately have "other st r v" unfolding other_def using u(3) by blast
          then show ?thesis using other_step by blast
        next
          fix x
          assume u: "stp (ps st p) < 2" "qv st (rnd (ps st p)) x" "x \<noteq> lockedV (ps st p)"
          have "lr < rnd (ps st p) \<or> (lr = rnd (ps st p) \<and> stp (ps st p) = 2)"
            using assms(3) h(1) h0 A(1) unfolding cinv_lockpos_def by blast
          then have "r < rnd (ps st p)" using u(1) A(2) by auto
          moreover have "x \<noteq> Some v" using u(3) A(3) by simp
          ultimately have "other st r v" unfolding other_def using u(2) by blast
          then show ?thesis using other_step by blast
        qed
      qed
    qed
  qed
qed

lemma cstep_inv_switch:
  assumes "cinv_switch st" "cinv_lock st" "cinv_pv st"
  shows "cinv_switch st'"
  unfolding cinv_switch_def
proof (intro allI impI, elim conjE)
  fix p r r' v x
  assume h: "p < n" "p \<notin> corr st'" and pc: "(p, r, Some v) \<in> precommits st'" and pv: "(p, r', x) \<in> prevotes st'"
    and lt: "r < r'" and ne: "x \<noteq> Some v"
  have h0: "p \<notin> corr st" using hon_step h by blast
  have "other st r v"
  proof (cases "(p, r', x) \<in> prevotes st")
    case False
    note g = cstep_pv[OF s pv False h0]
    have pc0: "(p, r, Some v) \<in> precommits st" using pc g(7) by simp
    from assms(2) h(1) h0 pc0 consider (A) "lockedV (ps st p) = Some v" | (B) "other st r v"
      unfolding cinv_lock_def by blast
    then show ?thesis
    proof cases
      case A then show ?thesis using g(6) ne by auto
    qed
  next
    case True
    show ?thesis
    proof (cases "(p, r, Some v) \<in> precommits st")
      case True
      then show ?thesis using assms(1) h(1) h0 \<open>(p, r', x) \<in> prevotes st\<close> lt ne unfolding cinv_switch_def by blast
    next
      case False
      have "r = rnd (ps st p)" using cstep_pc(2)[OF s pc False h0] .
      moreover have "r' \<le> rnd (ps st p)" using assms(3) h(1) h0 True unfolding cinv_pv_def by blast
      ultimately show ?thesis using lt by simp
    qed
  qed
  then show "other st' r v" by (rule other_step)
qed

lemma cstep_inv_first:
  assumes "cinv_first st" "cinv_lock st" "cinv_switch st" "cinv_pv st"
  shows "cinv_first st'"
  unfolding cinv_first_def
proof (intro allI impI)
  fix r v
  assume o': "other st' r v"
  show "weight n wt (loyal st' r v) \<le> F"
  proof (cases "other st r v")
    case True
    then have "weight n wt (loyal st r v) \<le> F" using assms(1) unfolding cinv_first_def by blast
    then show ?thesis using weight_mono[OF loyal_step, of n wt r v] by linarith
  next
    case False
    show ?thesis
    proof (rule ccontr)
      assume "\<not> weight n wt (loyal st' r v) \<le> F"
      then have heavy: "F < weight n wt (loyal st' r v)" by simp
      from o' obtain r' x where q: "r < r'" "x \<noteq> Some v" "qv st' r' x" unfolding other_def by blast
      from quorum_meets_heavy[OF q(3)[unfolded qvotes_def] heavy]
      obtain p where p: "p < n" "p \<in> voters (prevotes st') r' x" "p \<in> loyal st' r v" by blast
      then have h: "p \<notin> corr st'" and pv: "(p, r', x) \<in> prevotes st'"
        and c: "(p, r, Some v) \<in> precommits st' \<or> rnd (ps st' p) < r \<or> (rnd (ps st' p) = r \<and> stp (ps st' p) < 2)"
        by (auto simp add: loyal_def voters_def)
      have h0: "p \<notin> corr st" using hon_step p(1) h by blast
      have "r' \<le> rnd (ps st' p)"
      proof (cases "(p, r', x) \<in> prevotes st")
        case True
        then have "r' \<le> rnd (ps st p)" using assms(4) p(1) h0 unfolding cinv_pv_def by blast
        then show ?thesis using csh_rnd[OF s, of p] by linarith
      next
        case False
        then show ?thesis using cstep_pv(4)[OF s pv False h0] by simp
      qed
      then have pc: "(p, r, Some v) \<in> precommits st'" using c q(1) by auto
      show False
      proof (cases "(p, r', x) \<in> prevotes st")
        case False
        note g = cstep_pv[OF s pv False h0]
        have pc0: "(p, r, Some v) \<in> precommits st" using pc g(7) by simp
        from assms(2) p(1) h0 pc0 have "lockedV (ps st p) = Some v" using \<open>\<not> other st r v\<close>
          unfolding cinv_lock_def by blast
        then show False using g(6) q(2) by auto
      next
        case True
        show False
        proof (cases "(p, r, Some v) \<in> precommits st")
          case True
          then show False using assms(3) p(1) h0 \<open>(p, r', x) \<in> prevotes st\<close> q(1,2) \<open>\<not> other st r v\<close>
            unfolding cinv_switch_def by blast
        next
          case False
          have "r = rnd (ps st p)" using cstep_pc(2)[OF s pc False h0] .
          moreover have "r' \<le> rnd (ps st p)" using assms(4) p(1) h0 True unfolding cinv_pv_def by blast
          ultimately show False using q(1) by simp
        qed
      qed
    qed
  qed
qed

lemma CInv_step: "CInv st \<Longrightarrow> CInv st'"
  unfolding CInv_def
  using step_corr step_inv_pv step_inv_pc step_inv_uniq step_inv_pcpolka cstep_inv_lock cstep_inv_lockpos
    cstep_inv_switch step_inv_dec cstep_inv_first by blast

end

lemma creach_CInv: "creach st \<Longrightarrow> CInv st"
proof (erule execution.reach.induct)
  show "CInv tinit" by (rule CInv_init)
next
  fix st e st'
  assume "CInv st" "cstep n wt F False st e = Some st'"
  then show "CInv st'" using CInv_step by blast
qed

subsection \<open>No round has +2/3 prevotes for two different things, nil included\<close>

lemma one_polka':
  assumes "cinv_corr st" and u: "cinv_uniq st" and "qv st r x" "qv st r y"
  shows "x = y"
proof -
  have c: "weight n wt (corr st) \<le> F" using assms(1) by (simp add: cinv_corr_def)
  from two_quorums[OF three_F assms(3)[unfolded qvotes_def] assms(4)[unfolded qvotes_def] c]
  obtain p where "p < n" "(p, r, x) \<in> prevotes st" "(p, r, y) \<in> prevotes st" "p \<notin> corr st"
    by (auto simp add: voters_def)
  then show ?thesis using u unfolding cinv_uniq_def by blast
qed

lemma one_polka:
  assumes I: "CInv st" and "qv st r x" "qv st r y"
  shows "x = y"
  using one_polka'[OF _ _ assms(2,3)] I by (simp add: CInv_def)

subsection \<open>The locking lemma\<close>

definition lockers :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> nat set" where
  "lockers st r v = {p. p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"

text \<open>If the parties that are honest in st and have precommitted (r, v) have power above F,
  then every round after r with +2/3 prevotes for anything has them for v. The quorums against
  v that would let a locked validator unlock never form.\<close>

lemma lock_no_other:
  assumes I: "CInv st" and L: "F < weight n wt (lockers st r v)"
  shows "\<not> other st r v"
proof
  assume "other st r v"
  then have "weight n wt (loyal st r v) \<le> F" using I by (simp add: CInv_def cinv_first_def)
  moreover have "{p \<in> lockers st r v. p < n} \<subseteq> loyal st r v" by (auto simp add: lockers_def loyal_def)
  then have "weight n wt (lockers st r v) \<le> weight n wt (loyal st r v)"
    using weight_mono[of "{p \<in> lockers st r v. p < n}" "loyal st r v" n wt] by (simp add: weight_restrict)
  ultimately show False using L by linarith
qed

lemma quorum_lockers':
  assumes I: "cinv_corr st" and q: "qvotes n wt F (precommits st) r (Some v)"
  shows "F < weight n wt (lockers st r v)"
proof -
  have c: "weight n wt (corr st) \<le> F" using I by (simp add: cinv_corr_def)
  have "lockers st r v = voters (precommits st) r (Some v) - corr st" by (auto simp add: lockers_def voters_def)
  then show ?thesis using quorum_minus[OF three_F q[unfolded qvotes_def] c] by simp
qed

lemma quorum_lockers:
  assumes I: "CInv st" and q: "qvotes n wt F (precommits st) r (Some v)"
  shows "F < weight n wt (lockers st r v)"
  using quorum_lockers'[OF _ q] I by (simp add: CInv_def)

lemma lockers_polka':
  assumes I: "cinv_pcpolka st" and L: "F < weight n wt (lockers st r v)"
  shows "qv st r (Some v)"
proof -
  from L have "0 < weight n wt (lockers st r v)" by linarith
  then obtain p where "p < n" "p \<in> lockers st r v" using weight_pos_ex by blast
  then show ?thesis using I by (auto simp add: lockers_def cinv_pcpolka_def)
qed

lemma lockers_polka:
  assumes I: "CInv st" and L: "F < weight n wt (lockers st r v)"
  shows "qv st r (Some v)"
  using lockers_polka'[OF _ L] I by (simp add: CInv_def)

lemma lockers_agree:
  assumes I: "CInv st" and "F < weight n wt (lockers st r v)" "F < weight n wt (lockers st r' w)"
  shows "v = w"
proof -
  have ord: "v' = w'" if "F < weight n wt (lockers st a v')" "F < weight n wt (lockers st a' w')" "a \<le> a'"
    for a a' v' w'
  proof (cases "a = a'")
    case True
    have "Some v' = Some w'"
      using one_polka[OF I lockers_polka[OF I that(1)], of "Some w'"] lockers_polka[OF I that(2)] True by blast
    then show ?thesis by simp
  next
    case False
    then have "a < a'" using that(3) by simp
    show ?thesis
    proof (rule ccontr)
      assume "v' \<noteq> w'"
      then have "Some w' \<noteq> Some v'" by simp
      then have "other st a v'" unfolding other_def using \<open>a < a'\<close> lockers_polka[OF I that(2)] by blast
      then show False using lock_no_other[OF I that(1)] by simp
    qed
  qed
  show ?thesis
  proof (cases "r \<le> r'")
    case True then show ?thesis using ord[OF assms(2,3)] by simp
  next
    case False then show ?thesis using ord[OF assms(3,2)] by simp
  qed
qed

text \<open>Agreement, over every decision taken by a party while it was honest.\<close>

theorem cb_agreement:
  assumes "creach st" "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"
proof -
  have I: "CInv st" using assms(1) by (rule creach_CInv)
  then have d: "cinv_dec st" by (simp add: CInv_def)
  show ?thesis
    using lockers_agree[OF I quorum_lockers[OF I] quorum_lockers[OF I]] d assms(2,3) unfolding cinv_dec_def by blast
qed

text \<open>The locking property, in the state-local form that rule (b) needs, for CometBFT's lock
  rule: when the parties that are honest in a state and have precommitted (r, v) have power
  above F, every decision recorded in that state is for v.\<close>

theorem cb_locking:
  assumes "creach st" "F < weight n wt {p. p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"
proof -
  have I: "CInv st" using assms(1) by (rule creach_CInv)
  then have d: "cinv_dec st" by (simp add: CInv_def)
  have "F < weight n wt (lockers st r' w)" using quorum_lockers[OF I] d assms(3) unfolding cinv_dec_def by blast
  then show ?thesis using lockers_agree[OF I, of r' w r v] assms(2) by (simp add: lockers_def)
qed

text \<open>An honest precommit for a block still needs +2/3 prevotes for it in its round, and no
  round has two such quorums; so two honest precommits of one round name the same block.\<close>

theorem cb_honest_precommits_agree:
  assumes "creach st" "hon st p" "hon st q" "(p, r, Some v) \<in> precommits st" "(q, r, Some w) \<in> precommits st"
  shows "v = w"
proof -
  have I: "CInv st" using assms(1) by (rule creach_CInv)
  then have "qv st r (Some v)" "qv st r (Some w)" using assms(2-5) by (auto simp add: CInv_def cinv_pcpolka_def)
  then show ?thesis using one_polka[OF I] by blast
qed

subsection \<open>The model is an instance of both release rules\<close>

lemma creach_corr: "creach st \<Longrightarrow> corr st \<subseteq> {..<n} \<and> weight n wt (corr st) \<le> F"
  using creach_CInv[of st] by (simp add: CInv_def cinv_corr_def)

lemma cb_release_after_decision:
  "wrelease_after_decision tinit (cstep n wt F False) (\<lambda>_. n) (\<lambda>_. wt) (\<lambda>_. F) corr
     (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)})"
proof (unfold_locales, goal_cases)
  case 1 show ?case by (rule three_F)
next
  case (2 st) then show ?case using creach_corr by blast
next
  case (3 st e st') then show ?case using csh_corr by blast
next
  case (4 st e st' i) then show ?case using csh_dec[of n wt F False st e st' i] by auto
next
  case (5 st s i s' j) then show ?case using cb_agreement[of st i _ s j _ s'] by auto
next
  case (6 st e st') then show ?case using csh_dec[of n wt F False st e st'] by auto
next
  case (7 st j s) then show ?case by auto
qed

text \<open>Rule (b). Slots are bindings (round, value); a precommit for (r, v) carries the share of
  (r, v). Two bindings conflict when their values differ.\<close>

lemma cb_release_on_locked_vote:
  "wrelease_on_locked_vote tinit (cstep n wt F False) (\<lambda>_. n) (\<lambda>_. wt) (\<lambda>_. F) corr
     (\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})"
proof (unfold_locales, goal_cases)
  case 1 show ?case by (rule three_F)
next
  case (2 st) then show ?case using creach_corr by blast
next
  case (3 st e st') then show ?case using csh_corr by blast
next
  case (4 st e st' i) then show ?case using csh_dec[of n wt F False st e st' i] by auto
next
  case (5 st s i s' j)
  then show ?case using cb_agreement[of st i "fst s" "snd s" j "fst s'" "snd s'"] by auto
next
  case (6 st e st') then show ?case using csh_pcs[of n wt F False st e st'] by auto
next
  case (7 st s s' i)
  obtain r v where s: "s = (r, v)" by (cases s)
  obtain r' w where s': "s' = (r', w)" by (cases s')
  show ?case using cb_locking[of st r v i r' w] 7 unfolding s s' by auto
next
  case (8 st j s) then show ?case by auto
qed

end

section \<open>n = 3f+1 parties of unit weight: instances of the locales the cryptographic theories use\<close>

interpretation cbu: cmt "3 * f + 1" "\<lambda>_. 1" f for f :: nat
  by unfold_locales (unfold total_unit, simp)

lemma cbu_release_after_decision:
  "release_after_decision tinit (cstep (3 * f + 1) (\<lambda>_. 1) f False) f corr
     (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)})"
  by (rule unit_release_after_decision[OF cbu.cb_release_after_decision]) (use cbu.creach_corr in blast)

lemma cbu_release_on_locked_vote:
  "release_on_locked_vote tinit (cstep (3 * f + 1) (\<lambda>_. 1) f False) f corr
     (\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})"
  by (rule unit_release_on_locked_vote[OF cbu.cb_release_on_locked_vote]) (use cbu.creach_corr in blast)

text \<open>The same statements as \<open>tm_agreement\<close> and \<open>tm_locking\<close>, for CometBFT's rule.\<close>

theorem cbu_agreement:
  assumes "execution.reach tinit (cstep (3 * f + 1) (\<lambda>_. 1) f False) st"
    and "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"
  using assms by (rule cbu.cb_agreement)

theorem cbu_locking:
  assumes "execution.reach tinit (cstep (3 * f + 1) (\<lambda>_. 1) f False) st"
    and "f < card {p. p < 3 * f + 1 \<and> p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"
proof -
  have "weight (3 * f + 1) (\<lambda>_. 1) {p. p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}
      = card {p. p < 3 * f + 1 \<and> p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"
    unfolding weight_unit by (rule arg_cong[where f = card]) auto
  then show ?thesis using cbu.cb_locking[OF assms(1) _ assms(3), of r v] assms(2) by simp
qed

section \<open>The six-round execution under CometBFT's rule\<close>

text \<open>
  f = 1, parties 0, 1, 2 honest, party 3 Byzantine; values u = False and w = True. The schedule
  is that of \<open>six_rounds\<close> in \<open>Tendermint_Model\<close>, changed where CometBFT's rule differs: a locked
  party prevotes its locked block and not nil (party 0 in round 1, party 1 in round 3, party 2
  in round 5), and a locked party prevotes the other value only after it has dropped its lock
  on the +2/3 prevotes of an earlier round (party 0 unlocks in round 3 on the prevotes of round
  1, party 1 in round 5 on those of round 3). Every step runs under the strict guards.
\<close>

fun crun :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> 'v tstate \<Rightarrow> 'v cevent list \<Rightarrow> 'v tstate option" where
  "crun n wt F b st [] = Some st"
| "crun n wt F b st (e # es) = (case cstep n wt F b st e of None \<Rightarrow> None | Some st' \<Rightarrow> crun n wt F b st' es)"

lemma crun_reach:
  "\<lbrakk> execution.reach tinit (cstep n wt F False) st; crun n wt F b st es = Some st' \<rbrakk>
    \<Longrightarrow> execution.reach tinit (cstep n wt F False) st'"
proof (induction es arbitrary: st)
  case (Cons e es)
  then obtain st1 where s1: "cstep n wt F b st e = Some st1" and r: "crun n wt F b st1 es = Some st'"
    by (auto split: option.split_asm)
  have "cstep n wt F False st e = Some st1" using s1 by (cases b) (auto dest: cstrict_step)
  then show ?case using Cons.IH[OF _ r] Cons.prems(1) by (blast intro: execution.reach_step)
qed simp

definition cnext_all :: "nat \<Rightarrow> bool cevent list" where
  "cnext_all r = [CNextRound 0 (Suc r), CNextRound 1 (Suc r), CNextRound 2 (Suc r)]"

definition csix_rounds :: "bool cevent list" where
  "csix_rounds = [CCorrupt 3,
     \<comment> \<open>round 0: u; parties 0 and 1 prevote it, party 0 sees the +2/3 prevotes and locks u\<close>
     CPrevote 0 False, CPrevote 1 False, CPrevoteNil 2, CByzPrevote 3 0 (Some False),
     CPrecommit 0 False, CPrecommitNil 1, CPrecommitNil 2] @ cnext_all 0 @
    \<comment> \<open>round 1: w; party 0 prevotes its locked u, parties 1 and 2 prevote w, nobody sees the quorum in time\<close>
    [CPrevote 0 False, CPrevote 1 True, CPrevote 2 True, CByzPrevote 3 1 (Some True),
     CPrecommitNil 0, CPrecommitNil 1, CPrecommitNil 2] @ cnext_all 1 @
    \<comment> \<open>round 2: u; party 1 locks u\<close>
    [CPrevote 0 False, CPrevote 1 False, CPrevoteNil 2, CByzPrevote 3 2 (Some False),
     CPrecommitNil 0, CPrecommit 1 False, CPrecommitNil 2] @ cnext_all 2 @
    \<comment> \<open>round 3: w; party 0 now receives the prevotes of round 1, unlocks, and prevotes w; party 1 prevotes its locked u\<close>
    [CUnlock 0 1 (Some True), CPrevote 0 True, CPrevote 1 False, CPrevote 2 True, CByzPrevote 3 3 (Some True),
     CPrecommitNil 0, CPrecommitNil 1, CPrecommitNil 2] @ cnext_all 3 @
    \<comment> \<open>round 4: u; party 2 sees the prevotes and locks u\<close>
    [CPrevote 0 False, CPrevote 1 False, CPrevoteNil 2, CByzPrevote 3 4 (Some False),
     CPrecommitNil 0, CPrecommitNil 1, CPrecommit 2 False] @ cnext_all 4 @
    \<comment> \<open>round 5: w; party 1 receives the prevotes of round 3 and unlocks; parties 0 and 1 prevote and precommit w\<close>
    [CPrevote 0 True, CUnlock 1 3 (Some True), CPrevote 1 True, CPrevote 2 False, CByzPrevote 3 5 (Some True),
     CPrecommit 0 True, CPrecommit 1 True, CPrecommitNil 2, CByzPrecommit 3 5 (Some True),
     CDecide 0 5 True]"

definition csix_final :: "bool tstate" where
  "csix_final = the (crun 4 (\<lambda>_. 1) 1 True tinit csix_rounds)"

lemma csix_some: "\<not> Option.is_none (crun 4 (\<lambda>_. 1) 1 True (tinit :: bool tstate) csix_rounds)"
  by code_simp

lemma csix_runs: "crun 4 (\<lambda>_. 1) 1 True (tinit :: bool tstate) csix_rounds = Some csix_final"
  unfolding csix_final_def using csix_some by (cases "crun 4 (\<lambda>_. 1) 1 True (tinit :: bool tstate) csix_rounds") auto

lemma csix_facts:
  "corr csix_final = {3}"
  "dec (ps csix_final 0) = Some (5, True)"
  "(0, 0, Some False) \<in> precommits csix_final"
  "(1, 2, Some False) \<in> precommits csix_final"
  "(2, 4, Some False) \<in> precommits csix_final"
  "(0, 5, Some True) \<in> precommits csix_final"
  "(1, 5, Some True) \<in> precommits csix_final"
  by code_simp+

lemma csix_reach: "execution.reach tinit (cstep 4 (\<lambda>_. 1) 1 False) csix_final"
  using crun_reach[OF execution.reach_init csix_runs] .

text \<open>Under CometBFT's rule too: in a reachable state an honest party has decided w, and every
  honest party has sent a precommit for u in some round. A share bound to the value and not to
  the round is out for all n parties.\<close>

theorem cb_round_free_binding_exposes_all:
  "\<exists>st :: bool tstate. execution.reach tinit (cstep 4 (\<lambda>_. 1) 1 False) st
     \<and> card (corr st) = 1
     \<and> (\<exists>i r. i < 4 \<and> i \<notin> corr st \<and> dec (ps st i) = Some (r, True))
     \<and> {j. j < 4 \<and> (j \<in> corr st \<or> (\<exists>r. (j, r, Some False) \<in> precommits st))} = {..<4}"
proof (intro exI[of _ csix_final] conjI)
  show "execution.reach tinit (cstep 4 (\<lambda>_. 1) 1 False) csix_final" by (rule csix_reach)
  show "card (corr csix_final) = 1" by (simp add: csix_facts)
  show "\<exists>i r. i < 4 \<and> i \<notin> corr csix_final \<and> dec (ps csix_final i) = Some (r, True)"
    by (intro exI[of _ 0] exI[of _ 5]) (simp add: csix_facts)
  have each: "\<exists>r. (j, r, Some False) \<in> precommits csix_final" if "j < 3" for j :: nat
  proof -
    from that consider "j = 0" | "j = 1" | "j = 2" by linarith
    then show ?thesis using csix_facts(3-5) by cases blast+
  qed
  show "{j. j < 4 \<and> (j \<in> corr csix_final \<or> (\<exists>r. (j, r, Some False) \<in> precommits csix_final))} = {..<4}"
  proof (intro set_eqI iffI)
    fix j assume "j \<in> {..<4::nat}"
    then have "j < 3 \<or> j = 3" by auto
    then show "j \<in> {j. j < 4 \<and> (j \<in> corr csix_final \<or> (\<exists>r. (j, r, Some False) \<in> precommits csix_final))}"
      using each by (auto simp add: csix_facts)
  qed auto
qed

text \<open>The round-bound binding in the same execution: the adversary holds three shares of
  (round 5, w), and by the rule (b) locale no other value is decided from there on.\<close>

interpretation cbu_b: release_on_locked_vote tinit "cstep (3 * f + 1) (\<lambda>_. 1) f False" f corr
  "\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}" "\<lambda>s s'. snd s \<noteq> snd s'"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}"
  "\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st}" for f :: nat
  by (rule cbu_release_on_locked_vote)

corollary csix_w_cannot_lose:
  assumes "execution.later (cstep 4 (\<lambda>_. 1) 1 False) csix_final st'" "dec (ps st' q) = Some (r', w)"
  shows "w = True"
proof -
  have "{0, 1, 3} \<subseteq> cbu_b.exposed 1 csix_final (5, True)"
    using csix_facts by (auto simp add: cbu_b.exposed_def)
  then have "card {0, 1, 3 :: nat} \<le> card (cbu_b.exposed 1 csix_final (5, True))"
    by (intro card_mono cbu_b.finite_exposed)
  then have "2 * 1 < card (cbu_b.exposed 1 csix_final (5, True))" by simp
  from cbu_b.exposed_binding_cannot_lose[of 1 csix_final "(5, True)" st' "(r', w)" q, OF _ this]
  show ?thesis using csix_reach assms by auto
qed

end
