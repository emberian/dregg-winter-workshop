theory C1_Pool
  imports Consensus_Coupling.Consensus_Coupling C1_Quorum
begin

text \<open>
  The per-pool state machine of C1 v2 (spec sections 5 to 8, as revised after the cold audit),
  on top of any consensus that satisfies locale \<open>bft\<close> of theory \<open>Consensus_Coupling\<close>.

  A slot s is what consensus decides (an outcome at a height); it is also the identity of the
  key. Height h uses pool \<open>\<pi> h\<close>, and \<open>\<pi>\<close> is injective. The adversary schedules every event.

  \<^item> \<open>Deal p Q\<close>: the dealing session of pool p closes with qualified dealer set Q. A pool exists
    only with at least f+1 qualified dealers from its committee of 2f+1, and is dealt once.
  \<^item> \<open>Install i p\<close>: validator i holds its share of every qualified dealer of p.
  \<^item> \<open>Pre i s\<close>: validator i, honest, having decided s and holding the pool of its height unused
    (or locked to s, a retransmission), signs its syndrome share for s. The decision and the
    pool may arrive in either order.
  \<^item> \<open>Rel i s S\<close>: validator i, honest, having decided s, given 2f+1 signed syndrome shares for s
    from the validators S, sends its release share and erases the pool.
  \<^item> \<open>ByzPre\<close>, \<open>ByzRel\<close>: a corrupted validator signs anything.

  There is no event that erases or re-locks a pool: view changes and timeouts are consensus
  events and do not touch pools.

  \<open>hpre\<close> and \<open>hrel\<close> record what validators sent while honest; \<open>pre\<close> and \<open>rel\<close> record every
  signed message in existence.
\<close>

datatype 's status = Absent | Unused | Locked 's | Consumed 's

record ('cst, 's) pstate =
  cst :: 'cst
  pools :: "nat set"
  qual :: "nat \<Rightarrow> nat set"
  status :: "nat \<Rightarrow> nat \<Rightarrow> 's status"
  hpre :: "(nat \<times> nat \<times> 's) set"
  hrel :: "(nat \<times> nat \<times> 's) set"
  pre :: "(nat \<times> nat \<times> 's) set"
  rel :: "(nat \<times> nat \<times> 's) set"

datatype ('ev, 's) pevent =
    Consensus 'ev
  | Deal nat "nat set"
  | Install nat nat
  | Pre nat 's
  | Rel nat 's "nat set"
  | ByzPre nat nat 's
  | ByzRel nat nat 's

locale c1_pool = bft init step f corrupted decided conflict
  for init :: 'st and step :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" and f corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 's set" and conflict +
  fixes hgt :: "'s \<Rightarrow> nat" and \<pi> :: "nat \<Rightarrow> nat" and committee :: "nat \<Rightarrow> nat set"
  assumes conflict_iff: "conflict s s' \<longleftrightarrow> hgt s = hgt s' \<and> s \<noteq> s'"
    and \<pi>_inj: "inj \<pi>"
    and committee_sub: "committee p \<subseteq> {..<3 * f + 1}"
    and committee_card: "card (committee p) = 2 * f + 1"
begin

text \<open>A W-certificate for slot s on pool p: 2f+1 validators with a signed syndrome share for
  (p, s). That the shares lie on one polynomial is the subject of theory \<open>C1_Quorum\<close>.\<close>

definition wcert :: "('st, 's) pstate \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> nat set \<Rightarrow> bool" where
  "wcert st p s S \<longleftrightarrow> S \<subseteq> {..<n} \<and> 2 * f + 1 \<le> card S \<and> (\<forall>j\<in>S. (j, p, s) \<in> pre st)"

definition pinit :: "('st, 's) pstate" where
  "pinit = \<lparr>cst = init, pools = {}, qual = (\<lambda>_. {}), status = (\<lambda>_ _. Absent),
            hpre = {}, hrel = {}, pre = {}, rel = {}\<rparr>"

fun pstep :: "('st, 's) pstate \<Rightarrow> ('ev, 's) pevent \<Rightarrow> ('st, 's) pstate option" where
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
| "pstep st (Rel i s S) =
    (if i < n \<and> i \<notin> corrupted (cst st) \<and> s \<in> decided (cst st) i \<and> wcert st (\<pi> (hgt s)) s S
        \<and> (status st i (\<pi> (hgt s)) = Unused \<or> status st i (\<pi> (hgt s)) = Locked s)
     then Some (st\<lparr>status := (status st)(i := (status st i)(\<pi> (hgt s) := Consumed s)),
                   hrel := insert (i, \<pi> (hgt s), s) (hrel st),
                   rel := insert (i, \<pi> (hgt s), s) (rel st)\<rparr>) else None)"
| "pstep st (ByzPre j p s) =
    (if j \<in> corrupted (cst st) then Some (st\<lparr>pre := insert (j, p, s) (pre st)\<rparr>) else None)"
| "pstep st (ByzRel j p s) =
    (if j \<in> corrupted (cst st) then Some (st\<lparr>rel := insert (j, p, s) (rel st)\<rparr>) else None)"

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

lemma status_inv:
  "sys.reach st \<Longrightarrow> status st i p = Locked s \<or> status st i p = Consumed s
     \<Longrightarrow> p = \<pi> (hgt s) \<and> s \<in> decided (cst st) i"
proof (induction arbitrary: i p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note dm = decided_step[OF reach_step.hyps(1,2)]
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2) dm
    by (cases e) (auto split: if_splits)
qed

lemma hpre_inv:
  "sys.reach st \<Longrightarrow> (i, p, s) \<in> hpre st
     \<Longrightarrow> i < n \<and> p = \<pi> (hgt s) \<and> (status st i p = Locked s \<or> status st i p = Consumed s)"
proof (induction arbitrary: i p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2)
    by (cases e) (auto split: if_splits)
qed

lemma hrel_inv:
  "sys.reach st \<Longrightarrow> (i, p, s) \<in> hrel st \<Longrightarrow> i < n \<and> p = \<pi> (hgt s) \<and> status st i p = Consumed s"
proof (induction arbitrary: i p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2)
    by (cases e) (auto split: if_splits)
qed

lemma pre_inv:
  "sys.reach st \<Longrightarrow> (j, p, s) \<in> pre st \<Longrightarrow> (j, p, s) \<in> hpre st \<or> j \<in> corrupted (cst st)"
proof (induction arbitrary: j p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note cm = corrupted_step[OF reach_step.hyps(1,2)]
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2) cm
    by (cases e) (auto split: if_splits)
qed

lemma rel_inv:
  "sys.reach st \<Longrightarrow> (j, p, s) \<in> rel st \<Longrightarrow> (j, p, s) \<in> hrel st \<or> j \<in> corrupted (cst st)"
proof (induction arbitrary: j p s rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  note cm = corrupted_step[OF reach_step.hyps(1,2)]
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2) cm
    by (cases e) (auto split: if_splits)
qed

lemma pre_mono: "pstep st e = Some st' \<Longrightarrow> x \<in> pre st \<Longrightarrow> x \<in> pre st'"
  by (cases e) (auto split: if_splits)

lemma wcert_mono: "pstep st e = Some st' \<Longrightarrow> wcert st p s S \<Longrightarrow> wcert st' p s S"
  using pre_mono[of st e st'] by (auto simp add: wcert_def)

lemma hrel_new:
  "pstep st e = Some st' \<Longrightarrow> (i, p, s) \<in> hrel st'
     \<Longrightarrow> (i, p, s) \<in> hrel st \<or> (\<exists>S. wcert st p s S)"
  by (cases e) (auto split: if_splits)

text \<open>A release share was sent only under a W-certificate, and the certificate stays valid.\<close>

lemma hrel_cert: "sys.reach st \<Longrightarrow> (i, p, s) \<in> hrel st \<Longrightarrow> \<exists>S. wcert st p s S"
proof (induction arbitrary: i p s rule: sys.reach.induct)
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
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2)
    by (cases e) (auto split: if_splits)
qed

lemma status_pool: "sys.reach st \<Longrightarrow> status st i p \<noteq> Absent \<Longrightarrow> p \<in> pools st"
proof (induction arbitrary: i p rule: sys.reach.induct)
  case reach_init
  then show ?case by (simp add: pinit_def)
next
  case (reach_step st e st')
  show ?case using reach_step.prems reach_step.IH reach_step.hyps(2)
    by (cases e) (auto split: if_splits)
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
  then show False using pool_inv[OF assms] corrupted_bound[OF r] by linarith
qed

text \<open>The corrupt committee members cannot prevent a pool: f+1 members are honest.\<close>

theorem committee_honest_quorum:
  assumes "sys.reach st"
  shows "f + 1 \<le> card (committee p - corrupted (cst st))"
proof -
  have r: "reach (cst st)" by (rule reach_cst[OF assms])
  have "card (committee p) - card (corrupted (cst st)) \<le> card (committee p - corrupted (cst st))"
    by (rule diff_card_le_card_Diff[OF finite_corrupted[OF r]])
  then show ?thesis using committee_card[of p] corrupted_bound[OF r] by linarith
qed

section \<open>One identity per pool\<close>

text \<open>Locally, by the status of the pool alone: an honest validator signs a syndrome share for
  at most one slot per pool, and releases only for that slot. No consensus property is used.\<close>

theorem one_identity_per_validator:
  assumes "sys.reach st" "(i, p, s) \<in> hpre st" "(i, p, s') \<in> hpre st"
  shows "s = s'"
  using hpre_inv[OF assms(1,2)] hpre_inv[OF assms(1,3)] by auto

theorem pre_and_rel_same_identity:
  assumes "sys.reach st" "(i, p, s) \<in> hpre st" "(i, p, s') \<in> hrel st"
  shows "s = s'"
  using hpre_inv[OF assms(1,2)] hrel_inv[OF assms(1,3)] by auto

text \<open>Honest validators emit only for slots they have decided, on the pool of that height.\<close>

theorem honest_only_decided:
  assumes "sys.reach st" "(i, p, s) \<in> hpre st \<or> (i, p, s) \<in> hrel st"
  shows "s \<in> decided (cst st) i" and "p = \<pi> (hgt s)"
  using assms hpre_inv[OF assms(1), of i p s] hrel_inv[OF assms(1), of i p s]
    status_inv[OF assms(1), of i p s] by auto

text \<open>Two W-certificates on one pool for different slots: the validators in both are all
  corrupt, and there are at least f+1 of them.\<close>

theorem two_certificates_need_equivocators:
  assumes r: "sys.reach st" and c: "wcert st p s S" and c': "wcert st p s' S'" and ne: "s \<noteq> s'"
  shows "S \<inter> S' \<subseteq> corrupted (cst st)" and "f + 1 \<le> card (S \<inter> S')"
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
  have "S \<subseteq> {..<n}" "S' \<subseteq> {..<n}" "2 * f + 1 \<le> card S" "2 * f + 1 \<le> card S'"
    using c c' by (auto simp add: wcert_def)
  then show "f + 1 \<le> card (S \<inter> S')" by (intro quorum_intersection) auto
qed

text \<open>With at most f corrupt validators, a pool has W-certificates for at most one slot. Only
  the corruption bound is used, not agreement.\<close>

theorem certificate_slot_unique:
  assumes r: "sys.reach st" and c: "wcert st p s S" and c': "wcert st p s' S'"
  shows "s = s'"
proof (rule ccontr)
  assume ne: "s \<noteq> s'"
  have rc: "reach (cst st)" by (rule reach_cst[OF r])
  have "card (S \<inter> S') \<le> card (corrupted (cst st))"
    by (rule card_mono[OF finite_corrupted[OF rc] two_certificates_need_equivocators(1)[OF r c c' ne]])
  then show False
    using two_certificates_need_equivocators(2)[OF r c c' ne] corrupted_bound[OF rc] by linarith
qed

text \<open>The one-release rule: all release shares ever sent by honest validators on one pool are
  for one slot.\<close>

theorem one_release_per_pool:
  assumes r: "sys.reach st" and a: "(i, p, s) \<in> hrel st" and b: "(j, p, s') \<in> hrel st"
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
  have "hgt s = hgt s'" using da(2) db(2) \<pi>_inj by (auto dest: injD)
  moreover have "\<not> conflict s s'" by (rule agreement[OF reach_cst[OF r] da(1) db(1)])
  ultimately show ?thesis by (simp add: conflict_iff)
qed

section \<open>Nothing for a slot that is not decided\<close>

theorem undecided_sealed:
  assumes "sys.reach st" "\<forall>j. s \<notin> decided (cst st) j"
  shows "(i, p, s) \<notin> hpre st" and "(i, p, s) \<notin> hrel st"
  using honest_only_decided(1)[OF assms(1), of i p s] assms(2) by auto

text \<open>Once some honest validator has decided a different outcome at the height of s, no honest
  validator ever signs a syndrome share or a release share for s. This is the situation of the
  challenge identity in game G-ID-CPA-R: Decide(h*, X) for X \<noteq> X* is allowed, Decide(h*, X*)
  never happens.\<close>

theorem conflicting_decision_seals:
  assumes r: "sys.reach st" and d: "s' \<in> decided (cst st) i" and c: "conflict s s'"
    and l: "sys.later st st'"
  shows "(j, p, s) \<notin> hpre st'" and "(j, p, s) \<notin> hrel st'"
proof -
  have r': "sys.reach st'" by (rule sys.reach_later[OF l r])
  have "s' \<in> decided (cst st') i"
    using decided_later[OF later_cst[OF l] reach_cst[OF r], of i] d by blast
  then have "\<forall>j. s \<notin> decided (cst st') j" using agreement[OF reach_cst[OF r']] c by blast
  then show "(j, p, s) \<notin> hpre st'" "(j, p, s) \<notin> hrel st'" using undecided_sealed[OF r'] by auto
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
    have "hgt s = hgt s2" using p \<pi>_inj by (auto dest: injD)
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

end

end
