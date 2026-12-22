theory C1_Pool
  imports Consensus_Coupling.Consensus_Coupling C1_Quorum C1_Algebra
begin

text \<open>
  The per-pool state machine of C1 v2 (spec sections 5 to 8, as revised after the cold audit
  and after the referee's report on the secrecy proof), on top of any consensus with n
  validators of which at most f are corrupt, n \<ge> 3f + 1, that has agreement.

  A slot s is what consensus decides (an outcome at a height); it is also the identity of the
  key. Height h uses pool \<open>\<pi> h\<close>, and \<open>\<pi>\<close> is injective. The adversary schedules every event.

  \<^item> \<open>Deal p Q\<close>: the dealing session of pool p closes with qualified dealer set Q. A pool exists
    only with at least f+1 qualified dealers from its committee of 2f+1, and is dealt once.
  \<^item> \<open>Install i p\<close>: validator i holds its share of every qualified dealer of p.
  \<^item> \<open>Pre i s\<close>: validator i, honest, having decided s and holding the pool of its height unused
    (or locked to s, a retransmission), signs its syndrome share for s. The decision and the
    pool may arrive in either order.
  \<^item> \<open>Echo i s w S\<close>: validator i, honest, having decided s and verified a W-certificate for s
    (2f+1 signed syndrome shares, from the validators S) whose value is w, and not having echoed
    for the pool before, signs the digest of (pool, s, w) and records it. One echo per pool,
    ever: the record is written before the signature and is never changed. It need not hold
    the pool.
  \<^item> \<open>Rel i s w S E\<close>: validator i, honest, having decided s, holding a W-certificate for s of
    value w and signed echoes of the digest of (pool, s, w) from the validators E, at least
    \<open>eq\<close> of them, sends its release share computed under w and erases the pool.
  \<^item> \<open>ByzPre\<close>, \<open>ByzEcho\<close>, \<open>ByzRel\<close>: a corrupted validator signs anything.

  There is no event that erases or re-locks a pool: view changes and timeouts are consensus
  events and do not touch pools. There is no event that clears an echo record: the statement
  that a validator echoes once per pool is about a record that survives whatever the
  implementation survives.

  What the machine does not constrain. The value w of a certificate is not derived from
  shares here: \<open>Echo\<close> and \<open>Rel\<close> may name any w for a slot that has a certificate. So every
  theorem below holds whatever shares the validators hold, whatever certificates exist and
  whichever of them a validator is shown first. In particular the machine lets the scheduler
  choose which value gets the quorum; that it is the honest value is a statement about the
  dealings (\<open>C1_Quorum.certified_is_honest\<close>), not about this machine.

  \<open>hpre\<close>, \<open>hecho\<close>, \<open>hrel\<close> record what validators sent while honest; \<open>pre\<close>, \<open>echo\<close>, \<open>rel\<close>
  record every signed message in existence.
\<close>

section \<open>Consensus with n validators\<close>

text \<open>Locale \<open>bft\<close> of theory \<open>Consensus_Coupling\<close> has n = 3f + 1. The profiles of the code have
  n = 100, f = 33 and n = 2000, f = 666, so the pool machine is stated for any n \<ge> 3f + 1.\<close>

locale consensus = execution init step
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes n f :: nat
    and corrupted :: "'st \<Rightarrow> nat set"
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict :: "'slot \<Rightarrow> 'slot \<Rightarrow> bool"
  assumes size: "3 * f + 1 \<le> n"
    and corrupted_bound: "reach st \<Longrightarrow> corrupted st \<subseteq> {..<n} \<and> card (corrupted st) \<le> f"
    and corrupted_mono: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and decided_stable: "\<lbrakk> reach st; step st e = Some st' \<rbrakk> \<Longrightarrow> decided st i \<subseteq> decided st' i"
    and agreement: "\<lbrakk> reach st; s \<in> decided st i; s' \<in> decided st j \<rbrakk> \<Longrightarrow> \<not> conflict s s'"
begin

lemma decided_later: "later st st' \<Longrightarrow> reach st \<Longrightarrow> decided st i \<subseteq> decided st' i"
proof (induction rule: later.induct)
  case (later_refl st)
  show ?case by simp
next
  case (later_step st st' e st'')
  have "reach st'" by (rule reach_later[OF later_step.hyps(1) later_step.prems])
  from decided_stable[OF this later_step.hyps(2), of i] later_step.IH[OF later_step.prems]
  show ?case by blast
qed

lemma finite_corrupted: "reach st \<Longrightarrow> finite (corrupted st)"
  using corrupted_bound[of st] by (auto intro: finite_subset)

text \<open>A set of more than f validators has an honest member.\<close>

lemma honest_member:
  assumes r: "reach st" and c: "f < card A"
  shows "\<exists>k\<in>A. k \<notin> corrupted st"
proof (rule ccontr)
  assume "\<not> (\<exists>k\<in>A. k \<notin> corrupted st)"
  then have "A \<subseteq> corrupted st" by blast
  then have "card A \<le> card (corrupted st)" by (rule card_mono[OF finite_corrupted[OF r]])
  then show False using c corrupted_bound[OF r] by simp
qed

end

text \<open>Every model of \<open>bft\<close> is one, with n = 3f + 1.\<close>

lemma (in bft) bft_consensus: "consensus init step (3 * f + 1) f corrupted decided conflict"
proof (unfold_locales, goal_cases)
  case 1
  show ?case by simp
next
  case (2 st)
  then show ?case by (rule corrupted_bound)
next
  case (3 st e st')
  then show ?case by (rule corrupted_mono)
next
  case (4 st e st' i)
  then show ?case by (rule decided_stable)
next
  case (5 st s i s' j)
  then show ?case by (rule agreement)
qed

section \<open>The machine\<close>

datatype 's status = Absent | Unused | Locked 's | Consumed 's

record ('cst, 's, 'w, 'd) pstate =
  cst :: 'cst
  pools :: "nat set"
  qual :: "nat \<Rightarrow> nat set"
  status :: "nat \<Rightarrow> nat \<Rightarrow> 's status"
  echoed :: "nat \<Rightarrow> nat \<Rightarrow> 'd option"
  hpre :: "(nat \<times> nat \<times> 's) set"
  hecho :: "(nat \<times> nat \<times> 'd) set"
  hrel :: "(nat \<times> nat \<times> 's \<times> 'w) set"
  pre :: "(nat \<times> nat \<times> 's) set"
  echo :: "(nat \<times> nat \<times> 'd) set"
  rel :: "(nat \<times> nat \<times> 's \<times> 'w) set"

datatype ('ev, 's, 'w, 'd) pevent =
    Consensus 'ev
  | Deal nat "nat set"
  | Install nat nat
  | Pre nat 's
  | Echo nat 's 'w "nat set"
  | Rel nat 's 'w "nat set" "nat set"
  | ByzPre nat nat 's
  | ByzEcho nat nat 'd
  | ByzRel nat nat 's 'w

text \<open>
  \<open>dig p s w\<close> is what an echo signs: in the code the hash of (height, pool, identity, w). \<open>eq\<close> is
  the number of echoes a validator needs before it releases. The condition on it is the
  intersection condition and nothing else: two sets of \<open>eq\<close> validators share f + 1. The code
  has \<open>eq = n - f\<close> (lemma \<open>echo_quorum_n_minus_f\<close>).
\<close>

locale c1_pool = consensus init step n f corrupted decided conflict
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and n f corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 's set" and conflict +
  fixes hgt :: "'s \<Rightarrow> nat" and \<pi> :: "nat \<Rightarrow> nat" and committee :: "nat \<Rightarrow> nat set"
    and dig :: "nat \<Rightarrow> 's \<Rightarrow> 'w \<Rightarrow> 'd" and eq :: nat
  assumes conflict_iff: "conflict s s' \<longleftrightarrow> hgt s = hgt s' \<and> s \<noteq> s'"
    and \<pi>_inj: "inj \<pi>"
    and committee_sub: "committee p \<subseteq> {..<n}"
    and committee_card: "card (committee p) = 2 * f + 1"
    and echo_quorum: "n + f + 1 \<le> 2 * eq"
begin

text \<open>A W-certificate for slot s on pool p: 2f+1 validators with a signed syndrome share for
  (p, s). That the shares lie on one polynomial is the subject of theory \<open>C1_Quorum\<close>, and how
  the code tests it of theory \<open>C1_Decoder\<close>.\<close>

definition wcert :: "('st, 's, 'w, 'd) pstate \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> nat set \<Rightarrow> bool" where
  "wcert st p s S \<longleftrightarrow> S \<subseteq> {..<n} \<and> 2 * f + 1 \<le> card S \<and> (\<forall>j\<in>S. (j, p, s) \<in> pre st)"

text \<open>An echo quorum for the digest d on pool p: \<open>eq\<close> validators with a signed echo of d.\<close>

definition equorum :: "('st, 's, 'w, 'd) pstate \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> nat set \<Rightarrow> bool" where
  "equorum st p d E \<longleftrightarrow> E \<subseteq> {..<n} \<and> eq \<le> card E \<and> (\<forall>j\<in>E. (j, p, d) \<in> echo st)"

definition pinit :: "('st, 's, 'w, 'd) pstate" where
  "pinit = \<lparr>cst = init, pools = {}, qual = (\<lambda>_. {}), status = (\<lambda>_ _. Absent), echoed = (\<lambda>_ _. None),
            hpre = {}, hecho = {}, hrel = {}, pre = {}, echo = {}, rel = {}\<rparr>"

fun pstep :: "('st, 's, 'w, 'd) pstate \<Rightarrow> ('ev, 's, 'w, 'd) pevent \<Rightarrow> ('st, 's, 'w, 'd) pstate option" where
  "pstep st (Consensus e) = map_option (\<lambda>c. st\<lparr>cst := c\<rparr>) (step (cst st) e)"
| "pstep st (Deal p Q) =
    (if p \<notin> pools st \<and> Q \<subseteq> committee p \<and> f + 1 \<le> card Q
     then Some (st\<lparr>pools := insert p (pools st), qual := (qual st)(p := Q)\<rparr>) else None)"
| "pstep st (Install i p) =
    (if p \<in> pools st \<and> status st i p = Absent
     then Some (st\<lparr>status := (status st)(i := (status st i)(p := Unused))\<rparr>) else None)"
| "pstep st (Pre i s) =
    (if i < n \<and> i \<notin> corrupted (cst st) \<and> s \<in> decided (cst st) i
        \<and> (status st i (\<pi> (hgt s)) = Unused \<or> status st i (\<pi> (hgt s)) = Locked s)
     then Some (st\<lparr>status := (status st)(i := (status st i)(\<pi> (hgt s) := Locked s)),
                   hpre := insert (i, \<pi> (hgt s), s) (hpre st),
                   pre := insert (i, \<pi> (hgt s), s) (pre st)\<rparr>) else None)"
| "pstep st (Echo i s w S) =
    (if i < n \<and> i \<notin> corrupted (cst st) \<and> s \<in> decided (cst st) i \<and> wcert st (\<pi> (hgt s)) s S
        \<and> echoed st i (\<pi> (hgt s)) = None
     then Some (st\<lparr>echoed := (echoed st)(i := (echoed st i)(\<pi> (hgt s) := Some (dig (\<pi> (hgt s)) s w))),
                   hecho := insert (i, \<pi> (hgt s), dig (\<pi> (hgt s)) s w) (hecho st),
                   echo := insert (i, \<pi> (hgt s), dig (\<pi> (hgt s)) s w) (echo st)\<rparr>) else None)"
| "pstep st (Rel i s w S E) =
    (if i < n \<and> i \<notin> corrupted (cst st) \<and> s \<in> decided (cst st) i \<and> wcert st (\<pi> (hgt s)) s S
        \<and> equorum st (\<pi> (hgt s)) (dig (\<pi> (hgt s)) s w) E
        \<and> (status st i (\<pi> (hgt s)) = Unused \<or> status st i (\<pi> (hgt s)) = Locked s)
     then Some (st\<lparr>status := (status st)(i := (status st i)(\<pi> (hgt s) := Consumed s)),
                   hrel := insert (i, \<pi> (hgt s), s, w) (hrel st),
                   rel := insert (i, \<pi> (hgt s), s, w) (rel st)\<rparr>) else None)"
| "pstep st (ByzPre j p s) =
    (if j \<in> corrupted (cst st) then Some (st\<lparr>pre := insert (j, p, s) (pre st)\<rparr>) else None)"
| "pstep st (ByzEcho j p d) =
    (if j \<in> corrupted (cst st) then Some (st\<lparr>echo := insert (j, p, d) (echo st)\<rparr>) else None)"
| "pstep st (ByzRel j p s w) =
    (if j \<in> corrupted (cst st) then Some (st\<lparr>rel := insert (j, p, s, w) (rel st)\<rparr>) else None)"

sublocale sys: execution pinit pstep .

section \<open>The consensus component\<close>

lemma pstep_cst:
  "pstep st e = Some st' \<Longrightarrow> cst st' = cst st \<or> (\<exists>ev. step (cst st) ev = Some (cst st'))"
  by (cases e) (auto split: if_splits)

lemma reach_cst: "sys.reach st \<Longrightarrow> reach (cst st)"
proof (induction rule: sys.reach.induct)
  case reach_init
  show ?case by (simp add: pinit_def reach.intros(1))
next
  case (reach_step st e st')
  from pstep_cst[OF reach_step.hyps(2)] reach_step.IH show ?case
    by (auto intro: reach.intros(2))
qed

lemma later_cst: "sys.later st st' \<Longrightarrow> later (cst st) (cst st')"
proof (induction rule: sys.later.induct)
  case (later_refl st)
  show ?case by (rule later.intros(1))
next
  case (later_step st st' e st'')
  from pstep_cst[OF later_step.hyps(2)] later_step.IH show ?case
    by (auto intro: later.intros(2))
qed

lemma corrupted_step:
  assumes "sys.reach st" "pstep st e = Some st'" "j \<in> corrupted (cst st)"
  shows "j \<in> corrupted (cst st')"
proof -
  from pstep_cst[OF assms(2)] show ?thesis
  proof
    assume "cst st' = cst st" then show ?thesis using assms(3) by simp
  next
    assume "\<exists>ev. step (cst st) ev = Some (cst st')"
    then obtain ev where "step (cst st) ev = Some (cst st')" by blast
    from corrupted_mono[OF reach_cst[OF assms(1)] this] assms(3) show ?thesis by blast
  qed
qed

lemma decided_step:
  assumes "sys.reach st" "pstep st e = Some st'" "s \<in> decided (cst st) i"
  shows "s \<in> decided (cst st') i"
proof -
  from pstep_cst[OF assms(2)] show ?thesis
  proof
    assume "cst st' = cst st" then show ?thesis using assms(3) by simp
  next
    assume "\<exists>ev. step (cst st) ev = Some (cst st')"
    then obtain ev where "step (cst st) ev = Some (cst st')" by blast
    from decided_stable[OF reach_cst[OF assms(1)] this, of i] assms(3) show ?thesis by blast
  qed
qed

section \<open>Invariants\<close>

text \<open>One step.\<close>

lemma status_step:
  assumes "pstep st e = Some st'" "status st' i p = Locked s \<or> status st' i p = Consumed s"
  shows "(status st i p = Locked s \<or> status st i p = Consumed s) \<or> (p = \<pi> (hgt s) \<and> s \<in> decided (cst st) i)"
  using assms by (cases e) (auto split: if_splits)

lemma status_keeps:
  assumes "pstep st e = Some st'" "status st i p = Locked s \<or> status st i p = Consumed s"
  shows "status st' i p = Locked s \<or> status st' i p = Consumed s"
  using assms by (cases e) (auto split: if_splits)

lemma consumed_keeps:
  assumes "pstep st e = Some st'" "status st i p = Consumed s"
  shows "status st' i p = Consumed s"
  using assms by (cases e) (auto split: if_splits)

lemma hpre_new:
  assumes "pstep st e = Some st'" "(i, p, s) \<in> hpre st'" "(i, p, s) \<notin> hpre st"
  shows "i < n \<and> p = \<pi> (hgt s) \<and> status st' i p = Locked s"
  using assms by (cases e) (auto split: if_splits)

lemma hrel_new_status:
  assumes "pstep st e = Some st'" "(i, p, s, w) \<in> hrel st'" "(i, p, s, w) \<notin> hrel st"
  shows "i < n \<and> p = \<pi> (hgt s) \<and> status st' i p = Consumed s"
  using assms by (cases e) (auto split: if_splits)

lemma hpre_mono: "pstep st e = Some st' \<Longrightarrow> x \<in> hpre st \<Longrightarrow> x \<in> hpre st'"
  by (cases e) (auto split: if_splits)

lemma hrel_mono: "pstep st e = Some st' \<Longrightarrow> x \<in> hrel st \<Longrightarrow> x \<in> hrel st'"
  by (cases e) (auto split: if_splits)

lemma pre_new:
  assumes "pstep st e = Some st'" "(j, p, s) \<in> pre st'" "(j, p, s) \<notin> pre st"
  shows "(j, p, s) \<in> hpre st' \<or> j \<in> corrupted (cst st)"
  using assms by (cases e) (auto split: if_splits)

lemma rel_new:
  assumes "pstep st e = Some st'" "(j, p, s, w) \<in> rel st'" "(j, p, s, w) \<notin> rel st"
  shows "(j, p, s, w) \<in> hrel st' \<or> j \<in> corrupted (cst st)"
  using assms by (cases e) (auto split: if_splits)

lemma pools_step:
  assumes "pstep st e = Some st'" "p \<in> pools st'"
  shows "(p \<in> pools st \<and> qual st' p = qual st p) \<or> (qual st' p \<subseteq> committee p \<and> f + 1 \<le> card (qual st' p))"
  using assms by (cases e) (auto split: if_splits)

lemma pools_mono: "pstep st e = Some st' \<Longrightarrow> p \<in> pools st \<Longrightarrow> p \<in> pools st'"
  by (cases e) (auto split: if_splits)

lemma absent_step:
  assumes "pstep st e = Some st'" "status st' i p \<noteq> Absent"
  shows "status st i p \<noteq> Absent \<or> p \<in> pools st"
  using assms by (cases e) (auto split: if_splits)

text \<open>Along executions.\<close>

lemma status_inv:
  "sys.reach st \<Longrightarrow> status st i p = Locked s \<or> status st i p = Consumed s
     \<Longrightarrow> p = \<pi> (hgt s) \<and> s \<in> decided (cst st) i"
proof (induction arbitrary: i p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note dm = decided_step[OF reach_step.hyps(1,2)]
  from status_step[OF reach_step.hyps(2) reach_step.prems] show ?case
  proof
    assume "status st i p = Locked s \<or> status st i p = Consumed s"
    from reach_step.IH[OF this] dm show ?thesis by blast
  next
    assume "p = \<pi> (hgt s) \<and> s \<in> decided (cst st) i"
    then show ?thesis using dm by blast
  qed
qed

lemma hpre_inv:
  "sys.reach st \<Longrightarrow> (i, p, s) \<in> hpre st
     \<Longrightarrow> i < n \<and> p = \<pi> (hgt s) \<and> (status st i p = Locked s \<or> status st i p = Consumed s)"
proof (induction arbitrary: i p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(i, p, s) \<in> hpre st")
    case True
    from reach_step.IH[OF True] status_keeps[OF reach_step.hyps(2), of i p s] show ?thesis by blast
  next
    case False
    from hpre_new[OF reach_step.hyps(2) reach_step.prems False] show ?thesis by blast
  qed
qed

lemma hrel_inv:
  "sys.reach st \<Longrightarrow> (i, p, s, w) \<in> hrel st \<Longrightarrow> i < n \<and> p = \<pi> (hgt s) \<and> status st i p = Consumed s"
proof (induction arbitrary: i p s w rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(i, p, s, w) \<in> hrel st")
    case True
    from reach_step.IH[OF True] consumed_keeps[OF reach_step.hyps(2), of i p s] show ?thesis by blast
  next
    case False
    from hrel_new_status[OF reach_step.hyps(2) reach_step.prems False] show ?thesis by blast
  qed
qed

lemma pre_inv:
  "sys.reach st \<Longrightarrow> (j, p, s) \<in> pre st \<Longrightarrow> (j, p, s) \<in> hpre st \<or> j \<in> corrupted (cst st)"
proof (induction arbitrary: j p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note cm = corrupted_step[OF reach_step.hyps(1,2)]
  show ?case
  proof (cases "(j, p, s) \<in> pre st")
    case True
    from reach_step.IH[OF True] hpre_mono[OF reach_step.hyps(2)] cm show ?thesis by blast
  next
    case False
    from pre_new[OF reach_step.hyps(2) reach_step.prems False] cm show ?thesis by blast
  qed
qed

lemma rel_inv:
  "sys.reach st \<Longrightarrow> (j, p, s, w) \<in> rel st \<Longrightarrow> (j, p, s, w) \<in> hrel st \<or> j \<in> corrupted (cst st)"
proof (induction arbitrary: j p s w rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note cm = corrupted_step[OF reach_step.hyps(1,2)]
  show ?case
  proof (cases "(j, p, s, w) \<in> rel st")
    case True
    from reach_step.IH[OF True] hrel_mono[OF reach_step.hyps(2)] cm show ?thesis by blast
  next
    case False
    from rel_new[OF reach_step.hyps(2) reach_step.prems False] cm show ?thesis by blast
  qed
qed

lemma pre_mono: "pstep st e = Some st' \<Longrightarrow> x \<in> pre st \<Longrightarrow> x \<in> pre st'"
  by (cases e) (auto split: if_splits)

lemma wcert_mono: "pstep st e = Some st' \<Longrightarrow> wcert st p s S \<Longrightarrow> wcert st' p s S"
  using pre_mono[of st e st'] by (auto simp add: wcert_def)

lemma hrel_new:
  "pstep st e = Some st' \<Longrightarrow> (i, p, s, w) \<in> hrel st'
     \<Longrightarrow> (i, p, s, w) \<in> hrel st \<or> (\<exists>S. wcert st p s S)"
  by (cases e) (auto split: if_splits)

text \<open>A release share was sent only under a W-certificate, and the certificate stays valid.\<close>

lemma hrel_cert: "sys.reach st \<Longrightarrow> (i, p, s, w) \<in> hrel st \<Longrightarrow> \<exists>S. wcert st p s S"
proof (induction arbitrary: i p s w rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  from hrel_new[OF reach_step.hyps(2) reach_step.prems] reach_step.IH
  obtain S where "wcert st p s S" by blast
  then show ?case using wcert_mono[OF reach_step.hyps(2)] by blast
qed

lemma pool_inv:
  "sys.reach st \<Longrightarrow> p \<in> pools st \<Longrightarrow> qual st p \<subseteq> committee p \<and> f + 1 \<le> card (qual st p)"
proof (induction arbitrary: p rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  from pools_step[OF reach_step.hyps(2) reach_step.prems] show ?case
  proof
    assume a: "p \<in> pools st \<and> qual st' p = qual st p"
    then show ?thesis using reach_step.IH[of p] by simp
  next
    assume "qual st' p \<subseteq> committee p \<and> f + 1 \<le> card (qual st' p)"
    then show ?thesis .
  qed
qed

lemma status_pool: "sys.reach st \<Longrightarrow> status st i p \<noteq> Absent \<Longrightarrow> p \<in> pools st"
proof (induction arbitrary: i p rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  from absent_step[OF reach_step.hyps(2) reach_step.prems] reach_step.IH[of i p]
    pools_mono[OF reach_step.hyps(2), of p]
  show ?case by blast
qed

section \<open>Every pool has an honest qualified dealer (Lemma P)\<close>

text \<open>No timing assumption: whatever the schedule of the dealing session, a pool that exists
  has f+1 qualified dealers, and at most f validators are corrupt.\<close>

theorem honest_dealer_in_every_pool:
  assumes "sys.reach st" "p \<in> pools st"
  shows "\<exists>j \<in> qual st p. j \<notin> corrupted (cst st)"
proof (rule ccontr)
  assume "\<not> (\<exists>j \<in> qual st p. j \<notin> corrupted (cst st))"
  then have sub: "qual st p \<subseteq> corrupted (cst st)" by blast
  have r: "reach (cst st)" by (rule reach_cst[OF assms(1)])
  have "card (qual st p) \<le> card (corrupted (cst st))"
    by (rule card_mono[OF finite_corrupted[OF r] sub])
  then show False using pool_inv[OF assms] corrupted_bound[OF r] by auto
qed

text \<open>The corrupt committee members cannot prevent a pool: f+1 members are honest.\<close>

theorem committee_honest_quorum:
  assumes "sys.reach st"
  shows "f + 1 \<le> card (committee p - corrupted (cst st))"
proof -
  have r: "reach (cst st)" by (rule reach_cst[OF assms])
  have "card (committee p) - card (corrupted (cst st)) \<le> card (committee p - corrupted (cst st))"
    by (rule diff_card_le_card_Diff[OF finite_corrupted[OF r]])
  then show ?thesis using committee_card[of p] corrupted_bound[OF r] by auto
qed

section \<open>One identity per pool\<close>

text \<open>Locally, by the status of the pool alone: an honest validator signs a syndrome share for
  at most one slot per pool, and releases only for that slot. No consensus property is used.\<close>

theorem one_identity_per_validator:
  assumes "sys.reach st" "(i, p, s) \<in> hpre st" "(i, p, s') \<in> hpre st"
  shows "s = s'"
  using hpre_inv[OF assms(1,2)] hpre_inv[OF assms(1,3)] by auto

theorem pre_and_rel_same_identity:
  assumes "sys.reach st" "(i, p, s) \<in> hpre st" "(i, p, s', w) \<in> hrel st"
  shows "s = s'"
  using hpre_inv[OF assms(1,2)] hrel_inv[OF assms(1,3)] by auto

text \<open>Honest validators emit only for slots they have decided, on the pool of that height.\<close>

theorem honest_only_decided:
  assumes "sys.reach st" "(i, p, s) \<in> hpre st \<or> (i, p, s, w) \<in> hrel st"
  shows "s \<in> decided (cst st) i" and "p = \<pi> (hgt s)"
  using assms hpre_inv[OF assms(1), of i p s] hrel_inv[OF assms(1), of i p s w]
    status_inv[OF assms(1), of i p s] by auto

text \<open>Two W-certificates on one pool for different slots: the validators in both are all
  corrupt. When n = 3f + 1 there are at least f+1 of them.\<close>

theorem two_certificates_need_equivocators:
  assumes r: "sys.reach st" and c: "wcert st p s S" and c': "wcert st p s' S'" and ne: "s \<noteq> s'"
  shows "S \<inter> S' \<subseteq> corrupted (cst st)" and "n \<le> 3 * f + 1 \<Longrightarrow> f + 1 \<le> card (S \<inter> S')"
proof -
  show "S \<inter> S' \<subseteq> corrupted (cst st)"
  proof
    fix j assume j: "j \<in> S \<inter> S'"
    then have a: "(j, p, s) \<in> pre st" and b: "(j, p, s') \<in> pre st" using c c' by (auto simp add: wcert_def)
    show "j \<in> corrupted (cst st)"
    proof (rule ccontr)
      assume "j \<notin> corrupted (cst st)"
      then have "(j, p, s) \<in> hpre st" "(j, p, s') \<in> hpre st"
        using pre_inv[OF r a] pre_inv[OF r b] by auto
      then show False using one_identity_per_validator[OF r] ne by blast
    qed
  qed
  have a: "S \<subseteq> {..<n}" and b: "S' \<subseteq> {..<n}"
    and ca: "2 * f + 1 \<le> card S" and cb: "2 * f + 1 \<le> card S'"
    using c c' by (auto simp add: wcert_def)
  show "f + 1 \<le> card (S \<inter> S')" if "n \<le> 3 * f + 1" by (rule quorum_intersection[OF a b that ca cb])
qed

text \<open>A certificate has an honest signer, and that signer decided the slot.\<close>

lemma wcert_decided:
  assumes r: "sys.reach st" and c: "wcert st p s S"
  shows "\<exists>j. s \<in> decided (cst st) j \<and> p = \<pi> (hgt s)"
proof -
  have "f < card S" using c by (simp add: wcert_def)
  from honest_member[OF reach_cst[OF r] this] obtain j where j: "j \<in> S" "j \<notin> corrupted (cst st)" by blast
  have "(j, p, s) \<in> pre st" using c j(1) by (simp add: wcert_def)
  then have "(j, p, s) \<in> hpre st" using pre_inv[OF r] j(2) by blast
  from honest_only_decided[OF r, of j p s] this show ?thesis by blast
qed

text \<open>A pool has W-certificates for at most one slot, at every n, from agreement. (At n = 3f + 1
  the corruption bound alone gives it, by \<open>two_certificates_need_equivocators\<close>.)\<close>

theorem certificate_slot_unique:
  assumes r: "sys.reach st" and c: "wcert st p s S" and c': "wcert st p s' S'"
  shows "s = s'"
proof -
  from wcert_decided[OF r c] obtain j where j: "s \<in> decided (cst st) j" "p = \<pi> (hgt s)" by blast
  from wcert_decided[OF r c'] obtain j' where j': "s' \<in> decided (cst st) j'" "p = \<pi> (hgt s')" by blast
  have "hgt s = hgt s'" using injD[OF \<pi>_inj, of "hgt s" "hgt s'"] j(2) j'(2) by simp
  moreover have "\<not> conflict s s'" by (rule agreement[OF reach_cst[OF r] j(1) j'(1)])
  ultimately show ?thesis by (simp add: conflict_iff)
qed

text \<open>The one-release rule for slots: all release shares ever sent by honest validators on one
  pool are for one slot.\<close>

theorem one_release_per_pool:
  assumes r: "sys.reach st" and a: "(i, p, s, w) \<in> hrel st" and b: "(j, p, s', w') \<in> hrel st"
  shows "s = s'"
proof -
  from hrel_cert[OF r a] obtain S where S: "wcert st p s S" by blast
  from hrel_cert[OF r b] obtain S' where S': "wcert st p s' S'" by blast
  show ?thesis by (rule certificate_slot_unique[OF r S S'])
qed

text \<open>The same for syndrome shares, from agreement: all honest syndrome shares on one pool are
  for one slot, so the adversary sees one syndrome per pool.\<close>

theorem one_identity_per_pool:
  assumes r: "sys.reach st" and a: "(i, p, s) \<in> hpre st" and b: "(j, p, s') \<in> hpre st"
  shows "s = s'"
proof -
  have da: "s \<in> decided (cst st) i" "p = \<pi> (hgt s)" using honest_only_decided[OF r, of i p s] a by auto
  have db: "s' \<in> decided (cst st) j" "p = \<pi> (hgt s')" using honest_only_decided[OF r, of j p s'] b by auto
  have "hgt s = hgt s'" using injD[OF \<pi>_inj, of "hgt s" "hgt s'"] da(2) db(2) by simp
  moreover have "\<not> conflict s s'" by (rule agreement[OF reach_cst[OF r] da(1) db(1)])
  ultimately show ?thesis by (simp add: conflict_iff)
qed

section \<open>Nothing for a slot that is not decided\<close>

theorem undecided_sealed:
  assumes "sys.reach st" "\<forall>j. s \<notin> decided (cst st) j"
  shows "(i, p, s) \<notin> hpre st" and "(i, p, s, w) \<notin> hrel st"
  using honest_only_decided(1)[OF assms(1), of i p s w] assms(2) by auto

text \<open>Once some honest validator has decided a different outcome at the height of s, no honest
  validator ever signs a syndrome share or a release share for s. This is the situation of the
  challenge identity in game G-ID-CPA-R: Decide(h*, X) for X \<noteq> X* is allowed, Decide(h*, X*)
  never happens.\<close>

theorem conflicting_decision_seals:
  assumes r: "sys.reach st" and d: "s' \<in> decided (cst st) i" and c: "conflict s s'"
    and l: "sys.later st st'"
  shows "(j, p, s) \<notin> hpre st'" and "(j, p, s, w) \<notin> hrel st'"
proof -
  have r': "sys.reach st'" by (rule sys.reach_later[OF l r])
  have "s' \<in> decided (cst st') i"
    using decided_later[OF later_cst[OF l] reach_cst[OF r], of i] d by blast
  then have "\<forall>j. s \<notin> decided (cst st') j" using agreement[OF reach_cst[OF r']] c by blast
  then show "(j, p, s) \<notin> hpre st'" "(j, p, s, w) \<notin> hrel st'" using undecided_sealed[OF r'] by auto
qed

section \<open>A decided height finds its pool intact\<close>

text \<open>Whatever happened before (rounds, timeouts, a late decision certificate), the pool of a
  decided slot is never locked to, or consumed for, another slot. So \<open>Pre\<close> is enabled as soon as
  the validator holds both the decision and the pool.\<close>

theorem pool_intact:
  assumes r: "sys.reach st" and d: "s \<in> decided (cst st) i"
  shows "status st i (\<pi> (hgt s)) \<in> {Absent, Unused, Locked s, Consumed s}"
proof -
  have same: "s2 = s" if "status st i (\<pi> (hgt s)) = Locked s2 \<or> status st i (\<pi> (hgt s)) = Consumed s2" for s2
  proof -
    from status_inv[OF r that] have p: "\<pi> (hgt s) = \<pi> (hgt s2)" and d2: "s2 \<in> decided (cst st) i" by auto
    have "hgt s = hgt s2" using injD[OF \<pi>_inj, of "hgt s" "hgt s2"] p by simp
    moreover have "\<not> conflict s s2" by (rule agreement[OF reach_cst[OF r] d d2])
    ultimately show ?thesis by (simp add: conflict_iff)
  qed
  show ?thesis using same by (cases "status st i (\<pi> (hgt s))") auto
qed

theorem pre_enabled:
  assumes "sys.reach st" "s \<in> decided (cst st) i" "i < n" "i \<notin> corrupted (cst st)"
    and "status st i (\<pi> (hgt s)) \<noteq> Absent" "status st i (\<pi> (hgt s)) \<noteq> Consumed s"
  shows "pstep st (Pre i s) \<noteq> None"
  using pool_intact[OF assms(1,2)] assms(2-6) by auto

section \<open>The echo: one value per pool\<close>

text \<open>One step.\<close>

lemma echoed_keeps:
  assumes "pstep st e = Some st'" "echoed st i p = Some d"
  shows "echoed st' i p = Some d"
  using assms by (cases e) (auto split: if_splits)

lemma hecho_new:
  assumes "pstep st e = Some st'" "(i, p, d) \<in> hecho st'" "(i, p, d) \<notin> hecho st"
  shows "echoed st' i p = Some d"
  using assms by (cases e) (auto split: if_splits)

lemma hecho_mono: "pstep st e = Some st' \<Longrightarrow> x \<in> hecho st \<Longrightarrow> x \<in> hecho st'"
  by (cases e) (auto split: if_splits)

lemma echo_mono: "pstep st e = Some st' \<Longrightarrow> x \<in> echo st \<Longrightarrow> x \<in> echo st'"
  by (cases e) (auto split: if_splits)

lemma echo_new:
  assumes "pstep st e = Some st'" "(j, p, d) \<in> echo st'" "(j, p, d) \<notin> echo st"
  shows "(j, p, d) \<in> hecho st' \<or> j \<in> corrupted (cst st)"
  using assms by (cases e) (auto split: if_splits)

lemma hecho_new_decided:
  assumes "pstep st e = Some st'" "(i, p, d) \<in> hecho st'" "(i, p, d) \<notin> hecho st"
  shows "\<exists>s w. d = dig p s w \<and> p = \<pi> (hgt s) \<and> s \<in> decided (cst st) i"
proof (cases e)
  case (Echo j s w S)
  from assms(1) Echo have g: "s \<in> decided (cst st) j"
    and h: "hecho st' = insert (j, \<pi> (hgt s), dig (\<pi> (hgt s)) s w) (hecho st)"
    by (auto split: if_splits)
  from assms(2,3) h have "i = j" "p = \<pi> (hgt s)" "d = dig (\<pi> (hgt s)) s w" by auto
  then show ?thesis using g by blast
qed (use assms in \<open>auto split: if_splits\<close>)

lemma equorum_mono: "pstep st e = Some st' \<Longrightarrow> equorum st p d E \<Longrightarrow> equorum st' p d E"
  using echo_mono[of st e st'] by (auto simp add: equorum_def)

lemma hrel_new_quorum:
  "pstep st e = Some st' \<Longrightarrow> (i, p, s, w) \<in> hrel st'
     \<Longrightarrow> (i, p, s, w) \<in> hrel st \<or> (\<exists>E. equorum st p (dig p s w) E)"
  by (cases e) (auto split: if_splits)

text \<open>Along executions. An honest validator's echo is the one in its record, and the record of
  a pool is written once.\<close>

lemma hecho_inv: "sys.reach st \<Longrightarrow> (i, p, d) \<in> hecho st \<Longrightarrow> echoed st i p = Some d"
proof (induction arbitrary: i p d rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(i, p, d) \<in> hecho st")
    case True
    from echoed_keeps[OF reach_step.hyps(2) reach_step.IH[OF True]] show ?thesis .
  next
    case False
    from hecho_new[OF reach_step.hyps(2) reach_step.prems False] show ?thesis .
  qed
qed

lemma echo_inv:
  "sys.reach st \<Longrightarrow> (j, p, d) \<in> echo st \<Longrightarrow> (j, p, d) \<in> hecho st \<or> j \<in> corrupted (cst st)"
proof (induction arbitrary: j p d rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note cm = corrupted_step[OF reach_step.hyps(1,2)]
  show ?case
  proof (cases "(j, p, d) \<in> echo st")
    case True
    from reach_step.IH[OF True] hecho_mono[OF reach_step.hyps(2)] cm show ?thesis by blast
  next
    case False
    from echo_new[OF reach_step.hyps(2) reach_step.prems False] cm show ?thesis by blast
  qed
qed

text \<open>A release share was sent only under an echo quorum for its value, and the quorum stays.\<close>

lemma hrel_quorum: "sys.reach st \<Longrightarrow> (i, p, s, w) \<in> hrel st \<Longrightarrow> \<exists>E. equorum st p (dig p s w) E"
proof (induction arbitrary: i p s w rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  from hrel_new_quorum[OF reach_step.hyps(2) reach_step.prems] reach_step.IH
  obtain E where "equorum st p (dig p s w) E" by blast
  then show ?case using equorum_mono[OF reach_step.hyps(2)] by blast
qed

text \<open>An honest validator echoes only for a slot it has decided, on the pool of its height. So
  no honest validator echoes anything for the challenge identity of the game.\<close>

theorem honest_echo_decided:
  "sys.reach st \<Longrightarrow> (i, p, d) \<in> hecho st
     \<Longrightarrow> \<exists>s w. d = dig p s w \<and> p = \<pi> (hgt s) \<and> s \<in> decided (cst st) i"
proof (induction arbitrary: i p d rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note dm = decided_step[OF reach_step.hyps(1,2)]
  show ?case
  proof (cases "(i, p, d) \<in> hecho st")
    case True
    from reach_step.IH[OF True] dm show ?thesis by blast
  next
    case False
    from hecho_new_decided[OF reach_step.hyps(2) reach_step.prems False] dm show ?thesis by blast
  qed
qed

text \<open>One echo per pool: an honest validator's echoes on a pool are for one digest.\<close>

theorem one_echo_per_validator:
  assumes "sys.reach st" "(i, p, d) \<in> hecho st" "(i, p, d') \<in> hecho st"
  shows "d = d'"
  using hecho_inv[OF assms(1,2)] hecho_inv[OF assms(1,3)] by simp

text \<open>Two signed echoes of one validator for one pool with different digests convict it.\<close>

theorem double_echo_is_corrupt:
  assumes r: "sys.reach st" and a: "(j, p, d) \<in> echo st" and b: "(j, p, d') \<in> echo st" and ne: "d \<noteq> d'"
  shows "j \<in> corrupted (cst st)"
proof (rule ccontr)
  assume "j \<notin> corrupted (cst st)"
  then have "(j, p, d) \<in> hecho st" "(j, p, d') \<in> hecho st" using echo_inv[OF r a] echo_inv[OF r b] by auto
  then show False using one_echo_per_validator[OF r] ne by blast
qed

text \<open>Two echo quorums on one pool are for one digest: they share f + 1 validators, one of
  them is honest, and it echoed once. Nothing is assumed about the shares, the certificates or
  the order of delivery.\<close>

theorem quorum_digest_unique:
  assumes r: "sys.reach st" and E: "equorum st p d E" and E': "equorum st p d' E'"
  shows "d = d'"
proof -
  have sE: "E \<subseteq> {..<n}" and sE': "E' \<subseteq> {..<n}" and cE: "eq \<le> card E" and cE': "eq \<le> card E'"
    using E E' by (auto simp add: equorum_def)
  have "f + 1 \<le> card (E \<inter> E')"
    by (rule quorum_intersection_gen[OF sE sE' cE cE']) (use echo_quorum in simp)
  then have "f < card (E \<inter> E')" by simp
  from honest_member[OF reach_cst[OF r] this] obtain k where k: "k \<in> E \<inter> E'" "k \<notin> corrupted (cst st)" by blast
  have a: "(k, p, d) \<in> echo st" and b: "(k, p, d') \<in> echo st" using E E' k(1) by (auto simp add: equorum_def)
  have "(k, p, d) \<in> hecho st" "(k, p, d') \<in> hecho st" using echo_inv[OF r a] echo_inv[OF r b] k(2) by auto
  then show ?thesis by (rule one_echo_per_validator[OF r])
qed

text \<open>So all release shares ever sent by honest validators on one pool carry one digest.\<close>

theorem one_digest_per_pool:
  assumes r: "sys.reach st" and a: "(i, p, s, w) \<in> hrel st" and b: "(j, p, s', w') \<in> hrel st"
  shows "dig p s w = dig p s' w'"
proof -
  from hrel_quorum[OF r a] obtain E where E: "equorum st p (dig p s w) E" by blast
  from hrel_quorum[OF r b] obtain E' where E': "equorum st p (dig p s' w') E'" by blast
  show ?thesis by (rule quorum_digest_unique[OF r E E'])
qed

text \<open>
  Unique w. If the digest determines the value (no two values of one pool and slot with the
  same digest: collision resistance of the hash, a hypothesis here), all release shares ever
  sent by honest validators on one pool are for one slot and one w.
\<close>

theorem unique_w:
  assumes r: "sys.reach st"
    and cf: "\<And>s w w'. dig p s w = dig p s w' \<Longrightarrow> w = w'"
    and a: "(i, p, s, w) \<in> hrel st" and b: "(j, p, s', w') \<in> hrel st"
  shows "s = s'" and "w = w'"
proof -
  show s: "s = s'" by (rule one_release_per_pool[OF r a b])
  from one_digest_per_pool[OF r a b] s show "w = w'" by (auto intro: cf)
qed

text \<open>The quorum is reachable: when every honest validator has echoed one digest, they are a
  quorum, provided \<open>eq \<le> n - f\<close>. (Whether they all echo one digest is a question about the
  dealings.)\<close>

lemma honest_quorum:
  assumes r: "sys.reach st" and le: "eq \<le> n - f"
    and all: "\<And>i. i < n \<Longrightarrow> i \<notin> corrupted (cst st) \<Longrightarrow> (i, p, d) \<in> echo st"
  shows "equorum st p d ({..<n} - corrupted (cst st))"
proof -
  have rc: "reach (cst st)" by (rule reach_cst[OF r])
  have eq': "card ({..<n} - corrupted (cst st)) = n - card ({..<n} \<inter> corrupted (cst st))"
    using card_Diff_subset_Int[of "{..<n}" "corrupted (cst st)"] by simp
  have "card ({..<n} \<inter> corrupted (cst st)) \<le> card (corrupted (cst st))"
    by (rule card_mono[OF finite_corrupted[OF rc]]) simp
  then have le': "card ({..<n} \<inter> corrupted (cst st)) \<le> f" using corrupted_bound[OF rc] by linarith
  have "n - f \<le> card ({..<n} - corrupted (cst st))" unfolding eq' by (rule diff_le_mono2[OF le'])
  then show ?thesis using le all by (auto simp add: equorum_def)
qed

lemma echo_quorum_n_minus_f: "n + f + 1 \<le> 2 * (n - f)"
  using size by simp

section \<open>One high part per pool: the level the algebra needs\<close>

text \<open>
  A release share of validator i on pool p under w is \<open>mask i p + sh i * c0 w\<close>, where
  \<open>sh i\<close> is its share of the trapdoor, \<open>mask i p\<close> its share of the pool's mask and
  \<open>c0 w = Decomp0 (t - w)\<close>. Nothing is assumed about \<open>sh\<close> and \<open>mask\<close>: they need not be
  shares of anything.

  \<open>C1_Algebra.two_releases_give_trapdoor\<close> recovers the trapdoor from two releases of one
  pool's masks whose high parts c0 and c0' differ by a unit. Its hypothesis is never met by
  release shares of honest validators: on one pool they all have the same high part.
\<close>

theorem honest_release_shares_one_high_part:
  fixes c0 :: "'w \<Rightarrow> 'r::comm_ring_1" and sh :: "nat \<Rightarrow> 'r" and mask :: "nat \<Rightarrow> nat \<Rightarrow> 'r"
  assumes r: "sys.reach st" and cf: "\<And>s w w'. dig p s w = dig p s w' \<Longrightarrow> w = w'"
  shows "\<exists>c. \<forall>i s w. (i, p, s, w) \<in> hrel st \<longrightarrow> mask i p + sh i * c0 w = mask i p + sh i * c"
proof (cases "\<exists>i s w. (i, p, s, w) \<in> hrel st")
  case True
  then obtain i0 s0 w0 where a: "(i0, p, s0, w0) \<in> hrel st" by blast
  have "w = w0" if "(i, p, s, w) \<in> hrel st" for i s w by (rule unique_w(2)[OF r cf that a])
  then show ?thesis by (intro exI[of _ "c0 w0"]) auto
next
  case False
  then show ?thesis by blast
qed

theorem two_releases_unreachable:
  fixes c0 :: "'w \<Rightarrow> 'r::comm_ring_1"
  assumes r: "sys.reach st" and cf: "\<And>s w w'. dig p s w = dig p s w' \<Longrightarrow> w = w'"
    and a: "(i, p, s, w) \<in> hrel st" and b: "(j, p, s', w') \<in> hrel st"
  shows "(c0 w - c0 w') * e \<noteq> 1"
  using unique_w(2)[OF r cf a b] by simp

end

end
