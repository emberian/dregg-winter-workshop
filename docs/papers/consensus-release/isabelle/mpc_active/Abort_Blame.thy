theory Abort_Blame
  imports Consensus_Coupling.Dispute
begin

text \<open>
  What an abort costs, from the rules of \<open>Dispute\<close>, and the run of sessions with exclusion,
  after \<open>run_session\<close>, \<open>Net::settle\<close>, \<open>excluded_from_the_chain\<close>, \<open>DisputeResult::settled\<close>
  (protocol.rs) and \<open>run_with_elimination\<close> (lib.rs) of pqtr-mpc at commit 13cf42d (the rules of
  these functions are unchanged since 2c69eea; the rules they call are those of \<open>Dispute\<close>).

  A session is aborted with exclusion for one of three reasons: a coin is not opened, a
  complaint about a message of some round is left unanswered, or the check fails and the dispute
  is resolved. Each sorts the parties at fault into \<open>blamed\<close> (a wrong post) and \<open>silent\<close>
  (nothing where something was due). (A fourth abort, too few usable rows, names nobody and is
  not caused by a party; it appears below as an abort with both sets empty.) Both sets are
  excluded from the sessions that follow and lower their corrupt bound; \<open>blamed\<close> is slashed.

  Three kinds of party: corrupt; honest and late (some round does not reach it in time);
  honest and in time. A party is \<^emph>\<open>faulty\<close> if it is corrupt or late. Here: every abort with
  exclusion names at least one participant; nobody named is honest and in time; nobody blamed is
  honest; so the number of such aborts in a run is at most the number of faulty parties, and
  only corrupt parties are slashed.
\<close>

datatype 'r abort = ACoin | AUnanswered 'r | ACheck

text \<open>What an aborted session hands the driver (\<open>DisputeResult\<close>), and the state of a run
  (\<open>RunReport\<close>, \<open>FaultRecord\<close>); both are used from the section on the run on.\<close>

record 'p report =
  excl :: "'p set"
  slsh :: "'p set"
  absn :: "'p set"
  prs :: "('p \<times> 'p) set"

record 'p outcome =
  oblamed :: "'p set"
  osilent :: "'p set"
  opairs :: "('p \<times> 'p) set"

context dispute
begin

text \<open>When each abort fires (\<open>run_session\<close>): \<open>public_coin\<close> gives a fault for some participant;
  \<open>Net::settle\<close> finds a complaint without a valid answer; the check fails.\<close>

definition abort_fires :: "'r abort \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> bool" where
  "abort_fires w C = (case w of ACoin \<Rightarrow> (\<exists>p \<in> parts. coin_fault (posts C) p \<noteq> None)
     | AUnanswered r \<Rightarrow> (\<exists>p. unanswered C r p)
     | ACheck \<Rightarrow> check_fails (posts C))"

text \<open>The two sets of \<open>DisputeResult\<close>, after \<open>settled\<close>: a blamed party is not listed as silent.\<close>

definition abort_blamed :: "'r abort \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p set" where
  "abort_blamed w C = (case w of ACoin \<Rightarrow> {p. coin_wrong C p}
     | AUnanswered r \<Rightarrow> {p. answered_wrongly C r p}
     | ACheck \<Rightarrow> {p. blamed C p})"

definition abort_silent :: "'r abort \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p set" where
  "abort_silent w C = (case w of ACoin \<Rightarrow> {p. coin_missing C p}
     | AUnanswered r \<Rightarrow> {p. unanswered C r p \<and> \<not> answered_wrongly C r p}
     | ACheck \<Rightarrow> {p. silent C p})"

text \<open>\<open>DisputeResult::excluded\<close>.\<close>

definition abort_excluded :: "'r abort \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p set" where
  "abort_excluded w C = abort_blamed w C \<union> abort_silent w C"

text \<open>The pairs an aborted session reports: its complaint pairs without those of an excluded
  party.\<close>

definition abort_pairs :: "'r abort \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> ('p \<times> 'p) set" where
  "abort_pairs w C = {(a, b). cpair C a b \<and> a \<notin> abort_excluded w C \<and> b \<notin> abort_excluded w C}"

lemma abort_sets_disjoint: "abort_blamed w C \<inter> abort_silent w C = {}"
  by (cases w) (auto simp add: abort_blamed_def abort_silent_def coin_wrong_def coin_missing_def silent_def)

text \<open>
  H is the set of honest parties that every round reaches in time. For an abort before the
  dispute they need only have behaved (\<open>honest_live_view\<close>); for the dispute they have also
  posted their reveals (\<open>honest_view\<close>). No assumption on delivery is used. Every abort with
  exclusion names somebody, and nobody in H. For the failed check the first conclusion rests on
  the locale hypothesis \<open>complete\<close> (through \<open>failed_check_names_someone\<close>); for the other two
  aborts it rests on nothing.
\<close>

theorem abort_names_faulty:
  assumes fires: "abort_fires w C"
    and live: "\<And>p. p \<in> H \<Longrightarrow> honest_live_view C p"
    and rev: "w = ACheck \<Longrightarrow> (\<And>p. p \<in> H \<Longrightarrow> honest_view C p)"
  shows "abort_excluded w C \<noteq> {}" and "abort_excluded w C \<inter> H = {}"
proof -
  show "abort_excluded w C \<noteq> {}"
  proof (cases w)
    case ACoin
    with fires obtain p k where p: "p \<in> parts" "coin_fault (posts C) p = Some k"
      by (auto simp add: abort_fires_def)
    then have "coin_wrong C p \<or> coin_missing C p" by (auto simp add: coin_wrong_def coin_missing_def)
    then show ?thesis using ACoin by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  next
    case (AUnanswered r)
    with fires obtain p where "unanswered C r p" by (auto simp add: abort_fires_def)
    then have "answered_wrongly C r p \<or> (unanswered C r p \<and> \<not> answered_wrongly C r p)" by blast
    then show ?thesis using AUnanswered by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  next
    case ACheck
    then have "check_fails (posts C)" using fires by (simp add: abort_fires_def)
    from failed_check_names_someone[OF this] show ?thesis
      using ACheck by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  qed
  show "abort_excluded w C \<inter> H = {}"
  proof (cases w)
    case ACoin
    then show ?thesis using honest_opens_coins[OF live]
      by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  next
    case (AUnanswered r)
    have u: "\<not> unanswered C r p" if "p \<in> H" for p by (rule honest_answers[OF live[OF that]])
    have "\<not> answered_wrongly C r p" if "p \<in> H" for p using u[OF that] answered_wrongly_unanswered by blast
    then show ?thesis using AUnanswered u
      by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  next
    case ACheck
    have "\<not> blamed C p" "\<not> silent C p" if "p \<in> H" for p
      using honest_never_blamed[OF rev[OF ACheck that]] honest_never_silent(2)[OF rev[OF ACheck that]] by simp_all
    then show ?thesis using ACheck
      by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  qed
qed

text \<open>
  Hl is the set of all honest parties, the late ones included. Nobody in Hl is blamed. For the
  two aborts read from the chain nothing is asked of a late party beyond \<open>honest_late\<close>. For the
  dispute it must have read the chain as it is (\<open>view_current\<close>, inside \<open>late_view\<close>).
\<close>

theorem abort_blames_corrupt:
  assumes late: "\<And>p. p \<in> Hl \<Longrightarrow> late_live_view C p"
    and view: "w = ACheck \<Longrightarrow> (\<And>p. p \<in> Hl \<Longrightarrow> late_view C p)"
  shows "abort_blamed w C \<inter> Hl = {}"
proof (cases w)
  case ACoin
  have "\<not> coin_wrong C p" if "p \<in> Hl" for p
    using late[OF that] late_not_wrong_from_chain(1) unfolding late_live_view_def by blast
  then show ?thesis using ACoin by (auto simp add: abort_blamed_def)
next
  case (AUnanswered r)
  have "\<not> answered_wrongly C r p" if "p \<in> Hl" for p
    using late[OF that] late_not_wrong_from_chain(2) unfolding late_live_view_def by blast
  then show ?thesis using AUnanswered by (auto simp add: abort_blamed_def)
next
  case ACheck
  then show ?thesis using late_view_never_blamed[OF view[OF ACheck]] by (auto simp add: abort_blamed_def)
qed

text \<open>With delivery between the parties of H, every reported pair has a member outside H.\<close>

theorem abort_pairs_have_corrupt:
  assumes hon: "\<And>p. p \<in> H \<Longrightarrow> honest_live C p (sd p) (held p)"
    and del: "\<And>a b r. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> expects r a b \<Longrightarrow> \<not> relayed a b \<Longrightarrow> pick (held b r) r a b \<noteq> None"
    and ab: "(a, b) \<in> abort_pairs w C"
  shows "a \<notin> H \<or> b \<notin> H"
proof -
  from ab have c: "cpair C a b" by (simp add: abort_pairs_def)
  note ph = pair_has_corrupt[where H = H and sd = sd and held = held and C = C, OF hon del]
  show ?thesis using ph c by blast
qed

text \<open>No party of H is excluded by an abort, and none is in pairs with more parties than can be
  outside H (at most t parties are outside H).\<close>

theorem abort_spares_honest:
  assumes hon: "\<And>p. p \<in> H \<Longrightarrow> honest_live C p (sd p) (held p)"
    and rev: "w = ACheck \<Longrightarrow> (\<And>p. p \<in> H \<Longrightarrow> honest_view C p)"
    and del: "\<And>a b r. a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> expects r a b \<Longrightarrow> \<not> relayed a b \<Longrightarrow> pick (held b r) r a b \<noteq> None"
    and fin: "finite (- H)" "card (- H) \<le> t"
    and p: "p \<in> H"
  shows "p \<notin> abort_excluded w C" and "\<not> (\<exists>Q. (\<forall>q\<in>Q. cpair C p q) \<and> t < card Q)"
proof -
  have live: "honest_live_view C q" if "q \<in> H" for q
    unfolding honest_live_view_def using hon[OF that] by blast
  show "p \<notin> abort_excluded w C"
  proof (cases w)
    case ACoin
    then show ?thesis using honest_opens_coins[OF live[OF p]]
      by (simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  next
    case (AUnanswered r)
    have u: "\<not> unanswered C r p" by (rule honest_answers[OF live[OF p]])
    then have "\<not> answered_wrongly C r p" using answered_wrongly_unanswered by blast
    then show ?thesis using AUnanswered u
      by (simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  next
    case ACheck
    then show ?thesis using honest_never_blamed[OF rev[OF ACheck p]] honest_never_silent(2)[OF rev[OF ACheck p]]
      by (simp add: abort_excluded_def abort_blamed_def abort_silent_def)
  qed
  show "\<not> (\<exists>Q. (\<forall>q\<in>Q. cpair C p q) \<and> t < card Q)"
  proof
    assume "\<exists>Q. (\<forall>q\<in>Q. cpair C p q) \<and> t < card Q"
    then obtain Q where Q: "\<And>q. q \<in> Q \<Longrightarrow> cpair C p q" "t < card Q" by blast
    have "p \<notin> H" using hon del fin Q by (rule many_pairs_corrupt)
    then show False using p by simp
  qed
qed

text \<open>An abort excludes participants only.\<close>

theorem abort_blames_participants: "abort_excluded w C \<subseteq> parts"
proof
  fix p assume a: "p \<in> abort_excluded w C"
  show "p \<in> parts"
  proof (cases w)
    case ACoin
    then have "coin_wrong C p \<or> coin_missing C p"
      using a by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
    then show ?thesis using blamed_is_participant(4,5) by blast
  next
    case (AUnanswered r)
    then have "unanswered C r p"
      using a answered_wrongly_unanswered by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def)
    then show ?thesis by (rule blamed_is_participant(3))
  next
    case ACheck
    then have "blamed C p \<or> omitted C p"
      using a by (auto simp add: abort_excluded_def abort_blamed_def abort_silent_def silent_def)
    then show ?thesis using blamed_is_participant(1,2) by blast
  qed
qed

subsection \<open>One aborted session, with the honest parties' behaviour as the hypothesis\<close>

text \<open>
  \<open>good_session H Hl X w C a\<close>: a session among participants none of whom is in X (the parties
  excluded so far) is aborted for the reason w on the chain C and hands the driver the outcome
  a. \<open>w = None\<close> is the abort for too few usable rows, which names nobody and reports the
  complaint pairs (\<open>run_session\<close>: \<open>DisputeResult { pairs, .. }\<close>). The hypotheses are about the
  honest participants only: those of H (in time) follow their programs and present what is due,
  messages between them arrive; those of Hl (late ones included) have on the chain only what
  their programs made, and for the dispute read the chain as it is (\<open>late_view\<close>; under the
  finality rule of \<open>Dispute\<close> that is \<open>final_view\<close>, a property of the party).
\<close>

definition good_session :: "'p set \<Rightarrow> 'p set \<Rightarrow> 'p set \<Rightarrow> 'r abort option
    \<Rightarrow> ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain \<Rightarrow> 'p outcome \<Rightarrow> bool" where
  "good_session H Hl X w C a \<longleftrightarrow> parts \<inter> X = {}
     \<and> (\<exists>sd held. (\<forall>p \<in> H \<inter> parts. honest_live C p (sd p) (held p))
          \<and> (\<forall>x y r. x \<in> H \<inter> parts \<longrightarrow> y \<in> H \<inter> parts \<longrightarrow> expects r x y \<longrightarrow> \<not> relayed x y \<longrightarrow> pick (held y r) r x y \<noteq> None))
     \<and> (\<forall>p \<in> Hl \<inter> parts. late_live_view C p)
     \<and> (case w of None \<Rightarrow> a = \<lparr>oblamed = {}, osilent = {}, opairs = {(x, y). cpair C x y}\<rparr>
        | Some v \<Rightarrow> abort_fires v C
             \<and> a = \<lparr>oblamed = abort_blamed v C, osilent = abort_silent v C, opairs = abort_pairs v C\<rparr>
             \<and> (v = ACheck \<longrightarrow> (\<forall>p \<in> H \<inter> parts. honest_view C p) \<and> (\<forall>p \<in> Hl \<inter> parts. late_view C p)))"

lemma cpair_parts: "cpair C x y \<Longrightarrow> x \<in> parts \<and> y \<in> parts"
  unfolding cpair_def complained_def using expects_parts by blast

text \<open>What the run theorem below asks of an aborted session, derived: nobody blamed is honest,
  nobody named is honest and in time or was excluded before, every pair has a member that is
  not honest and in time, and an abort for a reason names somebody.\<close>

theorem good_session_outcome:
  assumes g: "good_session H Hl X w C a"
  shows "oblamed a \<inter> Hl = {}" and "(oblamed a \<union> osilent a) \<inter> H = {}" and "(oblamed a \<union> osilent a) \<inter> X = {}"
    and "\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H" and "w \<noteq> None \<Longrightarrow> oblamed a \<union> osilent a \<noteq> {}"
proof -
  from g obtain sd held where px: "parts \<inter> X = {}"
    and hon: "\<And>p. p \<in> H \<inter> parts \<Longrightarrow> honest_live C p (sd p) (held p)"
    and del: "\<And>x y r. x \<in> H \<inter> parts \<Longrightarrow> y \<in> H \<inter> parts \<Longrightarrow> expects r x y \<Longrightarrow> \<not> relayed x y \<Longrightarrow> pick (held y r) r x y \<noteq> None"
    and late: "\<And>p. p \<in> Hl \<inter> parts \<Longrightarrow> late_live_view C p"
    unfolding good_session_def by blast
  have live: "honest_live_view C p" if "p \<in> H \<inter> parts" for p
    unfolding honest_live_view_def using hon[OF that] by blast
  have prs: "x \<notin> H \<or> y \<notin> H" if "cpair C x y" for x y
    using pair_has_corrupt[where H = "H \<inter> parts" and sd = sd and held = held and C = C, OF hon del that]
      cpair_parts[OF that] by blast
  have all: "oblamed a \<inter> Hl = {} \<and> (oblamed a \<union> osilent a) \<inter> H = {} \<and> (oblamed a \<union> osilent a) \<inter> X = {}
      \<and> (\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H) \<and> (w \<noteq> None \<longrightarrow> oblamed a \<union> osilent a \<noteq> {})"
  proof (cases w)
    case None
    then have a: "a = \<lparr>oblamed = {}, osilent = {}, opairs = {(x, y). cpair C x y}\<rparr>"
      using g by (simp add: good_session_def)
    show ?thesis using prs None by (auto simp add: a)
  next
    case (Some v)
    then have fires: "abort_fires v C"
      and a: "a = \<lparr>oblamed = abort_blamed v C, osilent = abort_silent v C, opairs = abort_pairs v C\<rparr>"
      and chk: "v = ACheck \<Longrightarrow> (\<forall>p \<in> H \<inter> parts. honest_view C p) \<and> (\<forall>p \<in> Hl \<inter> parts. late_view C p)"
      using g by (simp_all add: good_session_def)
    have ex: "oblamed a \<union> osilent a = abort_excluded v C" by (simp add: a abort_excluded_def)
    have rv: "honest_view C p" if "v = ACheck" "p \<in> H \<inter> parts" for p using chk that by blast
    have lv: "late_view C p" if "v = ACheck" "p \<in> Hl \<inter> parts" for p using chk that by blast
    note nf = abort_names_faulty[where H = "H \<inter> parts" and w = v, OF fires live rv]
    have sub: "abort_excluded v C \<subseteq> parts" by (rule abort_blames_participants)
    note bl = abort_blames_corrupt[where Hl = "Hl \<inter> parts" and w = v, OF late lv]
    have bsub: "abort_blamed v C \<subseteq> parts" using sub by (auto simp add: abort_excluded_def)
    have c1: "oblamed a \<inter> Hl = {}" using bl bsub by (auto simp add: a)
    have c2: "(oblamed a \<union> osilent a) \<inter> H = {}" unfolding ex using nf(2) sub by blast
    have c3: "(oblamed a \<union> osilent a) \<inter> X = {}" unfolding ex using sub px by blast
    have c4: "\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H" using prs by (auto simp add: a abort_pairs_def)
    have c5: "oblamed a \<union> osilent a \<noteq> {}" unfolding ex by (rule nf(1))
    show ?thesis using c1 c2 c3 c4 c5 by blast
  qed
  show "oblamed a \<inter> Hl = {}" "(oblamed a \<union> osilent a) \<inter> H = {}" "(oblamed a \<union> osilent a) \<inter> X = {}"
    "\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H" "w \<noteq> None \<Longrightarrow> oblamed a \<union> osilent a \<noteq> {}"
    using all by blast+
qed

text \<open>The form in which an instance gives the hypotheses of a session aborted for a reason.\<close>

lemma good_session_reasonI:
  assumes "parts \<inter> X = {}"
    and "\<And>p. p \<in> H \<inter> parts \<Longrightarrow> honest_live C p (sd p) (held p)"
    and "\<And>x y r. x \<in> H \<inter> parts \<Longrightarrow> y \<in> H \<inter> parts \<Longrightarrow> expects r x y \<Longrightarrow> \<not> relayed x y \<Longrightarrow> pick (held y r) r x y \<noteq> None"
    and "\<And>p. p \<in> Hl \<inter> parts \<Longrightarrow> late_live_view C p"
    and "abort_fires v C"
    and "v = ACheck \<Longrightarrow> (\<forall>p \<in> H \<inter> parts. honest_view C p) \<and> (\<forall>p \<in> Hl \<inter> parts. late_view C p)"
  shows "good_session H Hl X (Some v) C
     \<lparr>oblamed = abort_blamed v C, osilent = abort_silent v C, opairs = abort_pairs v C\<rparr>"
proof -
  have "\<exists>sd held. (\<forall>p \<in> H \<inter> parts. honest_live C p (sd p) (held p))
      \<and> (\<forall>x y r. x \<in> H \<inter> parts \<longrightarrow> y \<in> H \<inter> parts \<longrightarrow> expects r x y \<longrightarrow> \<not> relayed x y \<longrightarrow> pick (held y r) r x y \<noteq> None)"
    using assms(2,3) by blast
  then show ?thesis unfolding good_session_def using assms(1,4,5,6) by auto
qed

end

text \<open>With the ranks of the rounds and causal programs (\<open>dispute_final\<close>), a late honest party
  that keeps the finality rule needs no hypothesis about what it saw.\<close>

locale dispute_ordered = dispute valid relayed expects parts prog coin_fault check_fails
    + dispute_final valid relayed expects parts prog coin_fault rkr rkk
  for valid :: "('r, 'p::linorder, 'b, 'sig) msg \<Rightarrow> bool" and relayed and expects and parts
    and prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)"
    and coin_fault and check_fails and rkr and rkk
begin

theorem abort_blames_corrupt_final:
  assumes "\<And>p. p \<in> Hl \<Longrightarrow> final_view C p"
  shows "abort_blamed w C \<inter> Hl = {}"
proof (rule abort_blames_corrupt)
  fix p assume "p \<in> Hl"
  then have l: "late_view C p" using assms final_view_late by blast
  show "late_view C p" by (rule l)
  show "late_live_view C p" using l unfolding late_view_def late_live_view_def by blast
qed

end

section \<open>The aborts of the instances\<close>

text \<open>
  The chains of \<open>Dispute\<close>, as aborts. A party deviates and is blamed: by its replay
  (\<open>toy_chain\<close>), for a wrong answer (\<open>junk_chain\<close>), for a reveal that does not open
  (\<open>coin_chain\<close>). A party is only late and is silent, not blamed: its check post is missing
  (\<open>late_run_chain\<close>), its complaint is missing (\<open>late_chain\<close>, where nobody else is named), its
  answer is missing (\<open>silent_chain\<close>), its coin commitment is missing (\<open>coin_late_chain\<close>).
\<close>

lemma toy_aborts:
  "toy.abort_fires ACheck toy_chain" "False \<in> toy.abort_blamed ACheck toy_chain"
  "True \<notin> toy.abort_excluded ACheck toy_chain"
  "toy.abort_fires (AUnanswered ()) junk_chain" "False \<in> toy.abort_blamed (AUnanswered ()) junk_chain"
  "toy.abort_fires ACoin coin_chain" "False \<in> toy.abort_blamed ACoin coin_chain"
  "True \<notin> toy.abort_excluded ACoin coin_chain"
proof -
  show "toy.abort_fires ACheck toy_chain" using toy_run(2) by (simp add: toy.abort_fires_def)
  show "False \<in> toy.abort_blamed ACheck toy_chain" using toy_run(3) by (simp add: toy.abort_blamed_def)
  show "True \<notin> toy.abort_excluded ACheck toy_chain"
    using toy_run(4,5) by (simp add: toy.abort_excluded_def toy.abort_blamed_def toy.abort_silent_def)
  have "toy.unanswered junk_chain () False" by (rule junk_answer_run(1))
  then show "toy.abort_fires (AUnanswered ()) junk_chain" unfolding toy.abort_fires_def by auto
  show "False \<in> toy.abort_blamed (AUnanswered ()) junk_chain"
    using junk_answer_run(2) by (simp add: toy.abort_blamed_def)
  have "\<exists>k. toy_coin (posts coin_chain) False = Some k" using coin_run(1) unfolding toy.coin_wrong_def by blast
  then show "toy.abort_fires ACoin coin_chain" unfolding toy.abort_fires_def by auto
  show "False \<in> toy.abort_blamed ACoin coin_chain" using coin_run(1) by (simp add: toy.abort_blamed_def)
  show "True \<notin> toy.abort_excluded ACoin coin_chain"
    using coin_run(3,4) by (simp add: toy.abort_excluded_def toy.abort_blamed_def toy.abort_silent_def)
qed

lemma toy_late_aborts:
  "toy.abort_fires ACheck late_run_chain" "False \<in> toy.abort_silent ACheck late_run_chain"
  "False \<notin> toy.abort_blamed ACheck late_run_chain" "True \<notin> toy.abort_excluded ACheck late_run_chain"
  "toy.abort_fires ACheck late_chain" "toy.abort_blamed ACheck late_chain = {}"
  "toy.abort_silent ACheck late_chain = {True}"
  "toy.abort_fires (AUnanswered ()) silent_chain" "False \<in> toy.abort_silent (AUnanswered ()) silent_chain"
  "False \<notin> toy.abort_blamed (AUnanswered ()) silent_chain"
  "toy.abort_fires ACoin coin_late_chain" "False \<in> toy.abort_silent ACoin coin_late_chain"
  "False \<notin> toy.abort_blamed ACoin coin_late_chain"
proof -
  show "toy.abort_fires ACheck late_run_chain" using late_run(4) by (simp add: toy.abort_fires_def)
  show "False \<in> toy.abort_silent ACheck late_run_chain" using late_run(6) by (simp add: toy.abort_silent_def)
  show "False \<notin> toy.abort_blamed ACheck late_run_chain" using late_run(5) by (simp add: toy.abort_blamed_def)
  show "True \<notin> toy.abort_excluded ACheck late_run_chain"
    using late_run(7,8) by (simp add: toy.abort_excluded_def toy.abort_blamed_def toy.abort_silent_def)
  show "toy.abort_fires ACheck late_chain" using late_complaint_run(4) by (simp add: toy.abort_fires_def)
  have b: "\<not> toy.blamed late_chain p" for p using late_complaint_run(7,8) by (cases p) simp_all
  then show "toy.abort_blamed ACheck late_chain = {}" by (simp add: toy.abort_blamed_def)
  have "toy.silent late_chain p \<longleftrightarrow> p" for p using late_complaint_run(6,9) by (cases p) simp_all
  then show "toy.abort_silent ACheck late_chain = {True}" by (auto simp add: toy.abort_silent_def)
  have "toy.unanswered silent_chain () False" by (rule silent_run(2))
  then show "toy.abort_fires (AUnanswered ()) silent_chain" unfolding toy.abort_fires_def by auto
  show "False \<in> toy.abort_silent (AUnanswered ()) silent_chain"
    using silent_run(2,3) by (simp add: toy.abort_silent_def)
  show "False \<notin> toy.abort_blamed (AUnanswered ()) silent_chain"
    using silent_run(3) by (simp add: toy.abort_blamed_def)
  have "\<exists>k. toy_coin (posts coin_late_chain) False = Some k"
    using coin_late_run(2) unfolding toy.coin_missing_def by blast
  then show "toy.abort_fires ACoin coin_late_chain" unfolding toy.abort_fires_def by auto
  show "False \<in> toy.abort_silent ACoin coin_late_chain" using coin_late_run(2) by (simp add: toy.abort_silent_def)
  show "False \<notin> toy.abort_blamed ACoin coin_late_chain" using coin_late_run(3) by (simp add: toy.abort_blamed_def)
qed

section \<open>The run: exclusion, pairs, bounds, and the number of aborts\<close>

text \<open>
  The state of a run (\<open>RunReport\<close>, and the \<open>FaultRecord\<close> it starts from and writes to): the
  parties excluded, slashed and absent, and the pairs. What an aborted session hands the driver
  (\<open>DisputeResult\<close>): its blamed set, its silent set, its pairs.
\<close>

text \<open>
  \<open>com p\<close> is the committee of party p and \<open>f c\<close> the fault threshold of committee c.
  \<open>gone\<close>: the members of c that are excluded. \<open>bound\<close>: the corrupt bound of committee c in the
  next session, \<open>bounds[c] = f[c] - gone\<close> (the driver stops with \<open>TooManyFaults\<close> if
  \<open>gone > f[c]\<close>). \<open>remaining\<close>: the closure \<open>remaining\<close> of the driver, the sum of the bounds.
\<close>

definition gone :: "('p \<Rightarrow> 'c) \<Rightarrow> 'p set \<Rightarrow> 'c \<Rightarrow> nat" where
  "gone com X c = card {p \<in> X. com p = c}"

definition bound :: "('p \<Rightarrow> 'c) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p set \<Rightarrow> 'c \<Rightarrow> nat" where
  "bound com f X c = f c - gone com X c"

definition remaining :: "('p \<Rightarrow> 'c::finite) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p set \<Rightarrow> nat" where
  "remaining com f X = (\<Sum>c\<in>UNIV. bound com f X c)"

definition partners :: "('p \<times> 'p) set \<Rightarrow> 'p set \<Rightarrow> 'p \<Rightarrow> 'p set" where
  "partners R X p = {q. ((p, q) \<in> R \<or> (q, p) \<in> R) \<and> p \<notin> X \<and> q \<notin> X}"

text \<open>
  After an aborted session (\<open>run_with_elimination\<close>, the \<open>Aborted\<close> arm): blamed and silent are
  excluded, blamed is slashed, silent is absent, the pairs are added, and then every party that
  is in pairs with more parties than the bound that remains, counting only pairs between
  parties not excluded, is excluded too (and neither slashed nor absent).
\<close>

definition after_abort :: "('p \<Rightarrow> 'c::finite) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p report \<Rightarrow> 'p outcome \<Rightarrow> 'p report" where
  "after_abort com f st a = (let X1 = excl st \<union> oblamed a \<union> osilent a; R1 = prs st \<union> opairs a
     in \<lparr>excl = X1 \<union> {p. remaining com f X1 < card (partners R1 X1 p)},
         slsh = slsh st \<union> oblamed a, absn = absn st \<union> osilent a, prs = R1\<rparr>)"

text \<open>
  H: the honest parties in time. Hl: all honest parties. The invariant: nobody excluded is in
  H, nobody slashed is in Hl, and every pair has a member outside H.
\<close>

definition run_inv :: "'p set \<Rightarrow> 'p set \<Rightarrow> 'p report \<Rightarrow> bool" where
  "run_inv H Hl st \<longleftrightarrow> excl st \<inter> H = {} \<and> slsh st \<inter> Hl = {} \<and> slsh st \<union> absn st \<subseteq> excl st
     \<and> (\<forall>(a, b) \<in> prs st. a \<notin> H \<or> b \<notin> H)"

text \<open>The assumption of the driver: in every committee at most \<open>f c\<close> members are faulty, that
  is, outside H.\<close>

definition faulty_bound :: "('p \<Rightarrow> 'c) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p set \<Rightarrow> bool" where
  "faulty_bound com f H \<longleftrightarrow> finite (- H) \<and> (\<forall>c. card {p \<in> - H. com p = c} \<le> f c)"

lemma card_by_com:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes "finite A"
  shows "card A = (\<Sum>c\<in>UNIV. card {p \<in> A. com p = c})"
proof -
  have "(\<Sum>c\<in>UNIV. sum (\<lambda>_. 1 :: nat) {p \<in> A. com p = c}) = sum (\<lambda>_. 1) A"
    by (rule sum.group) (use assms in auto)
  then show ?thesis by simp
qed

text \<open>
  The bound the next session is planned with is right: among the members of committee c that
  remain, at most \<open>bound com f X c\<close> are faulty, when every excluded party is faulty. And the
  driver never stops with \<open>TooManyFaults\<close> for a committee. This is why the bound is lowered for
  silent parties too: under the assumption each of them is one of the \<open>f c\<close>. The other reason
  is in the code: the square check of a key generation opens a polynomial of degree \<open>2 * degree\<close>
  among the members, which their posts fix only if \<open>2 * degree + 1\<close> of them are honest
  (\<open>Plan::new\<close> asserts \<open>members - corrupt_bound \<ge> 2 * degree + 1\<close>); with n = 3f + 1, one member
  gone and the bound left at f, that would fail. That statement is not proved here.
\<close>

lemma bound_is_sound:
  assumes fb: "faulty_bound com f H" and X: "X \<subseteq> - H"
  shows "card {p \<in> - H - X. com p = c} \<le> bound com f X c" and "gone com X c \<le> f c"
proof -
  let ?A = "{p \<in> - H. com p = c}" and ?B = "{p \<in> X. com p = c}"
  have "finite (- H)" using fb by (simp add: faulty_bound_def)
  moreover have "?A \<subseteq> - H" by auto
  ultimately have fA: "finite ?A" by (rule rev_finite_subset)
  have sub: "?B \<subseteq> ?A" using X by auto
  have fB: "finite ?B" using sub fA by (rule finite_subset)
  have le: "card ?A \<le> f c" using fb by (simp add: faulty_bound_def)
  have "{p \<in> - H - X. com p = c} = ?A - ?B" by auto
  then have "card {p \<in> - H - X. com p = c} = card ?A - card ?B" using card_Diff_subset[OF fB sub] by simp
  then show "card {p \<in> - H - X. com p = c} \<le> bound com f X c" using le by (simp add: bound_def gone_def)
  have "card ?B \<le> card ?A" using sub fA by (intro card_mono)
  then show "gone com X c \<le> f c" using le by (simp add: gone_def)
qed

text \<open>The faulty parties that are not excluded number at most \<open>remaining\<close>, and the faulty
  parties at most the sum of the thresholds.\<close>

lemma faulty_left_bound:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H" and X: "X \<subseteq> - H"
  shows "card (- H - X) \<le> remaining com f X"
proof -
  have fin: "finite (- H - X)" using fb by (simp add: faulty_bound_def)
  have "card (- H - X) = (\<Sum>c\<in>UNIV. card {p \<in> - H - X. com p = c})" by (rule card_by_com[OF fin])
  also have "\<dots> \<le> (\<Sum>c\<in>UNIV. bound com f X c)" by (rule sum_mono) (rule bound_is_sound(1)[OF fb X])
  finally show ?thesis by (simp add: remaining_def)
qed

lemma faulty_total:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H"
  shows "card (- H) \<le> (\<Sum>c\<in>UNIV. f c)"
proof -
  have fin: "finite (- H)" using fb by (simp add: faulty_bound_def)
  have "card (- H) = (\<Sum>c\<in>UNIV. card {p \<in> - H. com p = c})" by (rule card_by_com[OF fin])
  also have "\<dots> \<le> (\<Sum>c\<in>UNIV. f c)" by (rule sum_mono) (use fb in \<open>simp add: faulty_bound_def\<close>)
  finally show ?thesis .
qed

text \<open>The pair-count rule never excludes a party of H: its partners are faulty parties that are
  not excluded.\<close>

lemma honest_partners_bound:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H"
    and X: "X \<subseteq> - H" and R: "\<forall>(a, b) \<in> R. a \<notin> H \<or> b \<notin> H" and p: "p \<in> H"
  shows "card (partners R X p) \<le> remaining com f X"
proof -
  have sub: "partners R X p \<subseteq> - H - X" using R p by (auto simp add: partners_def)
  have fin: "finite (- H - X)" using fb by (simp add: faulty_bound_def)
  have "card (partners R X p) \<le> card (- H - X)" using sub fin by (intro card_mono)
  also have "\<dots> \<le> remaining com f X" by (rule faulty_left_bound[OF fb X])
  finally show ?thesis .
qed

lemma after_abort_inv:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H" and HL: "H \<subseteq> Hl"
    and inv: "run_inv H Hl st" and B: "oblamed a \<inter> Hl = {}" and S: "osilent a \<inter> H = {}"
    and Pn: "\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H"
  shows "run_inv H Hl (after_abort com f st a)"
proof -
  let ?X1 = "excl st \<union> oblamed a \<union> osilent a" and ?R1 = "prs st \<union> opairs a"
  have X1: "?X1 \<subseteq> - H" using inv B S HL by (auto simp add: run_inv_def)
  have R1: "\<forall>(x, y) \<in> ?R1. x \<notin> H \<or> y \<notin> H" using inv Pn by (auto simp add: run_inv_def)
  have cnt: "{p. remaining com f ?X1 < card (partners ?R1 ?X1 p)} \<subseteq> - H"
  proof
    fix p assume "p \<in> {p. remaining com f ?X1 < card (partners ?R1 ?X1 p)}"
    then have gt: "remaining com f ?X1 < card (partners ?R1 ?X1 p)" by simp
    show "p \<in> - H"
    proof (rule ccontr)
      assume "p \<notin> - H"
      then have "p \<in> H" by simp
      from honest_partners_bound[OF fb X1 R1 this] gt show False by simp
    qed
  qed
  have e: "excl (after_abort com f st a) \<inter> H = {}" using X1 cnt by (auto simp add: after_abort_def Let_def)
  have s: "slsh (after_abort com f st a) \<inter> Hl = {}" using inv B by (auto simp add: after_abort_def Let_def run_inv_def)
  have i: "slsh (after_abort com f st a) \<union> absn (after_abort com f st a) \<subseteq> excl (after_abort com f st a)"
    using inv by (auto simp add: after_abort_def Let_def run_inv_def)
  have r: "\<forall>(x, y) \<in> prs (after_abort com f st a). x \<notin> H \<or> y \<notin> H" using R1 by (simp add: after_abort_def Let_def)
  show ?thesis unfolding run_inv_def using e s i r by blast
qed

lemma after_abort_excludes: "excl st \<union> oblamed a \<union> osilent a \<subseteq> excl (after_abort com f st a)"
  by (simp add: after_abort_def Let_def)

text \<open>
  A run of aborted sessions, each given by its outcome. \<open>ok_run\<close> says of every session what
  the theorems above say of an abort: nobody blamed is honest (\<open>abort_blames_corrupt\<close>), nobody
  blamed or silent is honest and in time (\<open>abort_names_faulty\<close>), they are participants of that
  session and therefore not excluded before (\<open>abort_blames_participants\<close>), and its pairs have
  a member that is not honest and in time (\<open>abort_pairs_have_corrupt\<close>).
\<close>

fun run :: "('p \<Rightarrow> 'c::finite) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p report \<Rightarrow> 'p outcome list \<Rightarrow> 'p report" where
  "run com f st [] = st"
| "run com f st (a # as) = run com f (after_abort com f st a) as"

fun ok_run :: "'p set \<Rightarrow> 'p set \<Rightarrow> ('p \<Rightarrow> 'c::finite) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p report \<Rightarrow> 'p outcome list \<Rightarrow> bool" where
  "ok_run H Hl com f st [] = True"
| "ok_run H Hl com f st (a # as) = (oblamed a \<inter> Hl = {} \<and> (oblamed a \<union> osilent a) \<inter> H = {}
     \<and> (oblamed a \<union> osilent a) \<inter> excl st = {} \<and> (\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H)
     \<and> ok_run H Hl com f (after_abort com f st a) as)"

text \<open>The aborts with exclusion: those that name somebody.\<close>

definition excl_aborts :: "'p outcome list \<Rightarrow> nat" where
  "excl_aborts as = length (filter (\<lambda>a. oblamed a \<union> osilent a \<noteq> {}) as)"

theorem run_bound:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H" and HL: "H \<subseteq> Hl"
  shows "run_inv H Hl st \<Longrightarrow> ok_run H Hl com f st as
     \<Longrightarrow> run_inv H Hl (run com f st as) \<and> excl_aborts as + card (excl st) \<le> card (- H)"
proof (induction as arbitrary: st)
  case Nil
  have fin: "finite (- H)" using fb by (simp add: faulty_bound_def)
  have "excl st \<subseteq> - H" using Nil(1) by (auto simp add: run_inv_def)
  then have "card (excl st) \<le> card (- H)" by (rule card_mono[OF fin])
  then show ?case using Nil(1) by (simp add: excl_aborts_def)
next
  case (Cons a as)
  let ?st' = "after_abort com f st a"
  let ?N = "oblamed a \<union> osilent a"
  have fin: "finite (- H)" using fb by (simp add: faulty_bound_def)
  from Cons.prems(2) have B: "oblamed a \<inter> Hl = {}" and N: "?N \<inter> H = {}" and dis: "?N \<inter> excl st = {}"
    and Pn: "\<forall>(x, y) \<in> opairs a. x \<notin> H \<or> y \<notin> H" and ok: "ok_run H Hl com f ?st' as" by simp_all
  have S: "osilent a \<inter> H = {}" using N by blast
  have inv': "run_inv H Hl ?st'" by (rule after_abort_inv[OF fb HL Cons.prems(1) B S Pn])
  from Cons.IH[OF inv' ok] have ih: "run_inv H Hl (run com f ?st' as)" "excl_aborts as + card (excl ?st') \<le> card (- H)"
    by simp_all
  have "excl ?st' \<subseteq> - H" using inv' by (auto simp add: run_inv_def)
  then have fs': "finite (excl ?st')" using fin by (rule finite_subset)
  have "?N \<subseteq> - H" using N by blast
  then have fa: "finite ?N" using fin by (rule finite_subset)
  have "excl st \<subseteq> - H" using Cons.prems(1) by (auto simp add: run_inv_def)
  then have fs0: "finite (excl st)" using fin by (rule finite_subset)
  have "card (excl st) + card ?N = card (excl st \<union> ?N)"
    using card_Un_disjoint[OF fs0 fa] dis by (simp add: Int_commute)
  also have "\<dots> \<le> card (excl ?st')" by (rule card_mono[OF fs']) (use after_abort_excludes[of st a com f] in auto)
  finally have grow: "card (excl st) + card ?N \<le> card (excl ?st')" .
  have one: "(if ?N \<noteq> {} then 1 else 0) \<le> card ?N"
    using fa by (auto simp add: Suc_le_eq card_gt_0_iff)
  have "excl_aborts (a # as) = (if ?N \<noteq> {} then 1 else 0) + excl_aborts as"
    by (simp add: excl_aborts_def)
  then have "excl_aborts (a # as) + card (excl st) \<le> excl_aborts as + card (excl ?st')"
    using one grow by linarith
  then show ?case using ih by simp
qed

text \<open>
  From any record that satisfies the invariant, the empty one in particular: at most as many
  sessions are aborted with exclusion as there are faulty parties not yet excluded, which is at
  most the sum of the thresholds; no honest party in time is ever excluded; no honest party is
  ever slashed; and the driver never finds more members of a committee gone than its threshold.
  The record may outlive the run (\<open>FaultStore\<close>): the statement is about any list of aborts from
  a record, whichever runs they belong to.
\<close>

corollary at_most_f_aborts_with_exclusion:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H" and HL: "H \<subseteq> Hl"
    and inv: "run_inv H Hl st" and ok: "ok_run H Hl com f st as"
  shows "excl_aborts as + card (excl st) \<le> (\<Sum>c\<in>UNIV. f c)"
    and "excl (run com f st as) \<inter> H = {}"
    and "slsh (run com f st as) \<inter> Hl = {}"
    and "gone com (excl (run com f st as)) c \<le> f c"
proof -
  from run_bound[OF fb HL inv ok] have r: "run_inv H Hl (run com f st as)" "excl_aborts as + card (excl st) \<le> card (- H)"
    by simp_all
  show "excl_aborts as + card (excl st) \<le> (\<Sum>c\<in>UNIV. f c)" using r(2) faulty_total[OF fb] by linarith
  show e: "excl (run com f st as) \<inter> H = {}" using r(1) by (simp add: run_inv_def)
  show "slsh (run com f st as) \<inter> Hl = {}" using r(1) by (simp add: run_inv_def)
  have "excl (run com f st as) \<subseteq> - H" using e by blast
  then show "gone com (excl (run com f st as)) c \<le> f c" by (rule bound_is_sound(2)[OF fb])
qed

definition report0 :: "'p report" where
  "report0 = \<lparr>excl = {}, slsh = {}, absn = {}, prs = {}\<rparr>"

lemma report0_inv: "run_inv H Hl report0"
  by (simp add: run_inv_def report0_def)

text \<open>
  The attempt budget. \<open>run_with_elimination\<close> allows \<open>total_f + 1 + 8\<close> attempts. If at most k of
  the aborted attempts name nobody (too few usable rows), there are at most \<open>total_f + k\<close> aborted
  attempts, so among \<open>total_f + 1 + k\<close> attempts one is not aborted. The code's 8 is this k.
  Nothing here bounds how often an abort that names nobody happens: that is a probability, of
  the order of \<open>2^-160\<close> per session by the count of usable rows, and it is not modelled.
\<close>

corollary attempt_budget:
  fixes com :: "'p \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H" and HL: "H \<subseteq> Hl" and ok: "ok_run H Hl com f report0 as"
    and rows: "length (filter (\<lambda>a. oblamed a \<union> osilent a = {}) as) \<le> k"
  shows "length as \<le> (\<Sum>c\<in>UNIV. f c) + k"
proof -
  have "length as = length (filter (\<lambda>a. oblamed a \<union> osilent a \<noteq> {}) as)
      + length (filter (\<lambda>a. \<not> oblamed a \<union> osilent a \<noteq> {}) as)"
    by (rule sum_length_filter_compl[symmetric])
  then have "length as = excl_aborts as + length (filter (\<lambda>a. oblamed a \<union> osilent a = {}) as)"
    by (simp add: excl_aborts_def)
  then show ?thesis using at_most_f_aborts_with_exclusion(1)[OF fb HL report0_inv ok] rows by linarith
qed

section \<open>Instances of the run\<close>

text \<open>One committee of four parties, threshold 1.\<close>

abbreviation one_com :: "nat \<Rightarrow> unit" where "one_com \<equiv> (\<lambda>_. ())"
abbreviation f1 :: "unit \<Rightarrow> nat" where "f1 \<equiv> (\<lambda>_. 1)"

lemma remaining_one: "remaining one_com f X = f () - card X"
  by (simp add: remaining_def bound_def gone_def UNIV_unit)

lemma faulty_one: "faulty_bound one_com f1 (- {p})"
  by (simp add: faulty_bound_def)

lemma no_partners [simp]: "partners {} X p = {}"
  by (simp add: partners_def)

text \<open>
  Party 3 is corrupt and the others are honest and in time. First session: party 3 is blamed
  (as in \<open>toy_run\<close> of \<open>Dispute\<close>). Second attempt: too few rows, nobody named. The run is
  admissible; party 3 is excluded and slashed; nobody else is excluded.
\<close>

lemma toy_run_of_aborts:
  "ok_run (- {3 :: nat}) (- {3}) one_com f1 report0
     [\<lparr>oblamed = {3}, osilent = {}, opairs = {}\<rparr>, \<lparr>oblamed = {}, osilent = {}, opairs = {}\<rparr>]"
  "run one_com f1 report0 [\<lparr>oblamed = {3 :: nat}, osilent = {}, opairs = {}\<rparr>, \<lparr>oblamed = {}, osilent = {}, opairs = {}\<rparr>]
     = \<lparr>excl = {3}, slsh = {3}, absn = {}, prs = {}\<rparr>"
  "excl_aborts [\<lparr>oblamed = {3 :: nat}, osilent = {}, opairs = {}\<rparr>, \<lparr>oblamed = {}, osilent = {}, opairs = {}\<rparr>] = 1"
  by (simp_all add: after_abort_def report0_def excl_aborts_def Let_def)

text \<open>
  Party 3 is honest and late, nobody is corrupt. Its check post misses the check round, the
  check fails, and the dispute lists it as silent (as in \<open>late_run\<close> of \<open>Dispute\<close>). The run is
  admissible with every party honest; party 3 is excluded and absent and is not slashed.
\<close>

lemma late_run_of_aborts:
  "ok_run (- {3 :: nat}) UNIV one_com f1 report0 [\<lparr>oblamed = {}, osilent = {3}, opairs = {}\<rparr>]"
  "run one_com f1 report0 [\<lparr>oblamed = {}, osilent = {3 :: nat}, opairs = {}\<rparr>]
     = \<lparr>excl = {3}, slsh = {}, absn = {3}, prs = {}\<rparr>"
  "excl_aborts [\<lparr>oblamed = {}, osilent = {3 :: nat}, opairs = {}\<rparr>] = 1"
  by (simp_all add: after_abort_def report0_def excl_aborts_def Let_def)

text \<open>The pair-count rule at work: with threshold 1 and nobody excluded, party 3 in pairs with
  parties 0 and 1 is excluded although no session named it. It is neither slashed nor absent.\<close>

lemma pair_partners:
  "partners {(3 :: nat, 0), (3, 1)} {} q = (if q = 3 then {0, 1} else if q = 0 \<or> q = 1 then {3} else {})"
  by (auto simp add: partners_def)

lemma toy_pair_count:
  "after_abort one_com f1 report0 \<lparr>oblamed = {}, osilent = {}, opairs = {(3 :: nat, 0), (3, 1)}\<rparr>
     = \<lparr>excl = {3}, slsh = {}, absn = {}, prs = {(3, 0), (3, 1)}\<rparr>"
proof -
  have "{p. (1 :: nat) < card (partners {(3 :: nat, 0), (3, 1)} {} p)} = {3}"
    unfolding pair_partners by (auto split: if_split_asm)
  then show ?thesis by (simp add: after_abort_def report0_def Let_def remaining_one)
qed

text \<open>
  What the assumption is for. Take the threshold as a bound on the corrupt parties alone:
  party 3 is corrupt, party 2 is honest and late, parties 0 and 1 are honest and in time, and
  the threshold is 1. First session: party 2 is silent and is excluded; the bound of the next
  session is 0 although the corrupt party 3 is still a member. Second session: party 3 complains
  about party 0, falsely, and the session aborts for too few rows. The pair-count rule now
  excludes party 0, which is honest and in time, with party 3. So with late parties outside the
  count, the bound handed to the next session is too small and the pair count is not safe.
\<close>

lemma late_not_counted:
  "\<not> faulty_bound one_com f1 (- {2 :: nat, 3})"
  "bound one_com f1 {2 :: nat} () = 0"
  "excl (run one_com f1 report0 [\<lparr>oblamed = {}, osilent = {2 :: nat}, opairs = {}\<rparr>,
       \<lparr>oblamed = {}, osilent = {}, opairs = {(0, 3)}\<rparr>]) = {0, 2, 3}"
proof -
  have "{p :: nat. p = 2 \<or> p = 3} = {2, 3}" by auto
  then show "\<not> faulty_bound one_com f1 (- {2 :: nat, 3})" by (simp add: faulty_bound_def)
  show "bound one_com f1 {2 :: nat} () = 0" by (simp add: bound_def gone_def)
  have pp: "partners {(0 :: nat, 3)} {2} q = (if q = 0 then {3} else if q = 3 then {0} else {})" for q
    by (auto simp add: partners_def)
  have "{p. 0 < card (partners {(0 :: nat, 3)} {2} p)} = {0, 3}"
    unfolding pp by (auto split: if_split_asm)
  then show "excl (run one_com f1 report0 [\<lparr>oblamed = {}, osilent = {2 :: nat}, opairs = {}\<rparr>,
       \<lparr>oblamed = {}, osilent = {}, opairs = {(0, 3)}\<rparr>]) = {0, 2, 3}"
    by (auto simp add: after_abort_def report0_def Let_def remaining_one)
qed

section \<open>The run, from the sessions\<close>

text \<open>
  \<open>ok_run\<close> above is stated of outcomes. Here it is derived. A run is a list of aborted sessions,
  each with its own plan (participants, expected messages, relayed links, programs: the driver
  makes a new plan for every attempt), its chain, the reason of its abort and its outcome. Each
  is an instance of the rules of \<open>Dispute\<close>, among participants not excluded before, in which
  the honest parties behave as \<open>good_session\<close> says. Then the list of outcomes is an admissible
  run, and the bounds follow with no hypothesis about any outcome.
\<close>

record ('r, 'p, 'b, 'sig, 'k, 'post, 'seed) session =
  s_valid :: "('r, 'p, 'b, 'sig) msg \<Rightarrow> bool"
  s_relayed :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  s_expects :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
  s_parts :: "'p set"
  s_prog :: "'p \<Rightarrow> 'seed \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<Rightarrow> ('k \<Rightarrow> 'p \<Rightarrow> 'post option)
        \<Rightarrow> ('r \<Rightarrow> 'p \<Rightarrow> 'b option) \<times> ('k \<Rightarrow> 'post option)"
  s_coin :: "('k \<Rightarrow> 'p \<Rightarrow> 'post option) \<Rightarrow> 'p \<Rightarrow> 'k option"
  s_check :: "('k \<Rightarrow> 'p \<Rightarrow> 'post option) \<Rightarrow> bool"
  s_why :: "'r abort option"
  s_chain :: "('r, 'p, 'b, 'sig, 'k, 'post, 'seed) chain"
  s_out :: "'p outcome"

definition session_ok :: "'p set \<Rightarrow> 'p set \<Rightarrow> 'p set \<Rightarrow> ('r, 'p::linorder, 'b, 'sig, 'k, 'post, 'seed) session \<Rightarrow> bool" where
  "session_ok H Hl X S \<longleftrightarrow>
     dispute (s_valid S) (s_expects S) (s_parts S) (s_prog S) (s_coin S) (s_check S)
   \<and> dispute.good_session (s_valid S) (s_relayed S) (s_expects S) (s_parts S) (s_prog S) (s_coin S) (s_check S)
       H Hl X (s_why S) (s_chain S) (s_out S)"

fun sessions_ok :: "'p set \<Rightarrow> 'p set \<Rightarrow> ('p \<Rightarrow> 'c::finite) \<Rightarrow> ('c \<Rightarrow> nat) \<Rightarrow> 'p report
    \<Rightarrow> ('r, 'p::linorder, 'b, 'sig, 'k, 'post, 'seed) session list \<Rightarrow> bool" where
  "sessions_ok H Hl com f st [] = True"
| "sessions_ok H Hl com f st (S # Ss) = (session_ok H Hl (excl st) S
     \<and> sessions_ok H Hl com f (after_abort com f st (s_out S)) Ss)"

theorem sessions_ok_run:
  "sessions_ok H Hl com f st Ss \<Longrightarrow> ok_run H Hl com f st (map s_out Ss)"
proof (induction Ss arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons S Ss)
  from Cons.prems have d: "dispute (s_valid S) (s_expects S) (s_parts S) (s_prog S) (s_coin S) (s_check S)"
    and g: "dispute.good_session (s_valid S) (s_relayed S) (s_expects S) (s_parts S) (s_prog S) (s_coin S) (s_check S)
       H Hl (excl st) (s_why S) (s_chain S) (s_out S)"
    and rest: "sessions_ok H Hl com f (after_abort com f st (s_out S)) Ss"
    by (simp_all add: session_ok_def)
  note o = dispute.good_session_outcome[OF d g]
  show ?case using o(1,2,3,4) Cons.IH[OF rest] by simp
qed

text \<open>The sessions aborted for a reason are exactly the aborts with exclusion.\<close>

lemma sessions_excl_aborts:
  "sessions_ok H Hl com f st Ss \<Longrightarrow> excl_aborts (map s_out Ss) = length (filter (\<lambda>S. s_why S \<noteq> None) Ss)"
proof (induction Ss arbitrary: st)
  case Nil
  then show ?case by (simp add: excl_aborts_def)
next
  case (Cons S Ss)
  from Cons.prems have d: "dispute (s_valid S) (s_expects S) (s_parts S) (s_prog S) (s_coin S) (s_check S)"
    and g: "dispute.good_session (s_valid S) (s_relayed S) (s_expects S) (s_parts S) (s_prog S) (s_coin S) (s_check S)
       H Hl (excl st) (s_why S) (s_chain S) (s_out S)"
    and rest: "sessions_ok H Hl com f (after_abort com f st (s_out S)) Ss"
    by (simp_all add: session_ok_def)
  have "s_why S \<noteq> None \<longleftrightarrow> oblamed (s_out S) \<union> osilent (s_out S) \<noteq> {}"
  proof
    show "s_why S \<noteq> None \<Longrightarrow> oblamed (s_out S) \<union> osilent (s_out S) \<noteq> {}"
      by (rule dispute.good_session_outcome(5)[OF d g])
    show "oblamed (s_out S) \<union> osilent (s_out S) \<noteq> {} \<Longrightarrow> s_why S \<noteq> None"
      using g unfolding dispute.good_session_def[OF d] by (cases "s_why S") auto
  qed
  then show ?case using Cons.IH[OF rest] by (simp add: excl_aborts_def)
qed

text \<open>
  The bound, with the honest parties' behaviour in each session as the only hypothesis: with at
  most \<open>f c\<close> faulty members in committee c, at most \<open>\<Sum>f\<close> sessions are aborted for a reason
  (a coin, an unanswered complaint, a failed check); no honest party in time is excluded; no
  honest party is slashed; the driver never finds a committee with more members gone than its
  threshold.
\<close>

theorem run_of_sessions:
  fixes com :: "'p::linorder \<Rightarrow> 'c::finite"
  assumes fb: "faulty_bound com f H" and HL: "H \<subseteq> Hl"
    and inv: "run_inv H Hl st" and ok: "sessions_ok H Hl com f st Ss"
  shows "length (filter (\<lambda>S. s_why S \<noteq> None) Ss) + card (excl st) \<le> (\<Sum>c\<in>UNIV. f c)"
    and "excl (run com f st (map s_out Ss)) \<inter> H = {}"
    and "slsh (run com f st (map s_out Ss)) \<inter> Hl = {}"
    and "gone com (excl (run com f st (map s_out Ss))) c \<le> f c"
  using at_most_f_aborts_with_exclusion[OF fb HL inv sessions_ok_run[OF ok]] sessions_excl_aborts[OF ok]
  by simp_all

text \<open>
  A session that reaches its output (\<open>SessionResult::Done\<close>) ends the run. The record of the
  committee outlives it (\<open>FaultStore\<close>): the parties slashed in the output phase are added to
  its excluded and slashed members and the session's pairs to its pairs; the members benched
  for later openings are recorded too, and that changes neither who is excluded nor the bound
  of a later plan (\<open>Packed::bench\<close> changes who the opening relies on). The invariant is kept if
  nobody slashed in the output phase is honest and the pairs have a faulty member; then every
  bound above holds for the runs that start from the record. That an output phase slashes only
  corrupt parties is a statement about the opening, not proved in this theory.
\<close>

definition after_done :: "'p report \<Rightarrow> 'p set \<Rightarrow> ('p \<times> 'p) set \<Rightarrow> 'p report" where
  "after_done st sl ps = st\<lparr>excl := excl st \<union> sl, slsh := slsh st \<union> sl, prs := prs st \<union> ps\<rparr>"

lemma after_done_inv:
  assumes "run_inv H Hl st" and "H \<subseteq> Hl" and "sl \<inter> Hl = {}" and "\<forall>(x, y) \<in> ps. x \<notin> H \<or> y \<notin> H"
  shows "run_inv H Hl (after_done st sl ps)"
  using assms by (auto simp add: run_inv_def after_done_def)

subsection \<open>An instance: the run of one session of \<open>Dispute\<close>\<close>

text \<open>The session of \<open>toy_run\<close>: the party False is corrupt and is blamed by its replay, the party
  True is honest and in time. As a run of one session from the empty record, with one committee
  of threshold 1.\<close>

definition toy_session :: "(unit, bool, bool, unit, tk, bool, bool) session" where
  "toy_session = \<lparr>s_valid = toy_valid, s_relayed = (\<lambda>_ _. False), s_expects = toy_expects, s_parts = UNIV,
     s_prog = toy_prog, s_coin = toy_coin, s_check = toy_check, s_why = Some ACheck, s_chain = toy_chain,
     s_out = \<lparr>oblamed = toy.abort_blamed ACheck toy_chain, osilent = toy.abort_silent ACheck toy_chain,
              opairs = toy.abort_pairs ACheck toy_chain\<rparr>\<rparr>"

lemma toy_sessions_ok: "sessions_ok {True} {True} (\<lambda>_ :: bool. ()) (\<lambda>_. 1) report0 [toy_session]"
proof -
  have d: "dispute toy_valid toy_expects UNIV toy_prog toy_coin toy_check" by (rule toy.dispute_axioms)
  from toy_run(1) obtain s held where h: "toy.honest_run toy_chain True s held"
    unfolding toy.honest_view_def by blast
  have live: "toy.honest_live toy_chain True s held" by (rule toy.runD(1)[OF h])
  have g: "toy.good_session {True} {True} {} (Some ACheck) toy_chain
      \<lparr>oblamed = toy.abort_blamed ACheck toy_chain, osilent = toy.abort_silent ACheck toy_chain,
       opairs = toy.abort_pairs ACheck toy_chain\<rparr>"
  proof (rule toy.good_session_reasonI[where sd = "\<lambda>_. s" and held = "\<lambda>_. held"])
    show "UNIV \<inter> {} = ({} :: bool set)" by simp
    show "toy.honest_live toy_chain p s held" if "p \<in> {True} \<inter> UNIV" for p using that live by simp
    show "toy.pick (held r) r x y \<noteq> None" if "x \<in> {True} \<inter> UNIV" "y \<in> {True} \<inter> UNIV" "toy_expects r x y" for x y r
      using that by (simp add: toy_expects_def)
    show "toy.late_live_view toy_chain p" if "p \<in> {True} \<inter> UNIV" for p
      using that toy.honest_live_late[OF toy.honest_view_live[OF toy_run(1)]] by simp
    show "toy.abort_fires ACheck toy_chain" by (rule toy_aborts(1))
    show "(\<forall>p \<in> {True} \<inter> UNIV. toy.honest_view toy_chain p) \<and> (\<forall>p \<in> {True} \<inter> UNIV. toy.late_view toy_chain p)"
      using toy_run(1) toy.honest_view_late[OF toy_run(1)] by simp
  qed
  show ?thesis using d g by (simp add: session_ok_def toy_session_def report0_def)
qed

lemma toy_sessions_bound:
  "length (filter (\<lambda>S. s_why S \<noteq> None) [toy_session]) = 1"
  "excl (run (\<lambda>_ :: bool. ()) (\<lambda>_. 1) report0 (map s_out [toy_session])) \<inter> {True} = {}"
proof -
  show "length (filter (\<lambda>S. s_why S \<noteq> None) [toy_session]) = 1" by (simp add: toy_session_def)
  have fb: "faulty_bound (\<lambda>_ :: bool. ()) (\<lambda>_. 1) {True}"
  proof -
    have "{p. \<not> p} = {False}" by auto
    then show ?thesis by (simp add: faulty_bound_def)
  qed
  show "excl (run (\<lambda>_ :: bool. ()) (\<lambda>_. 1) report0 (map s_out [toy_session])) \<inter> {True} = {}"
    by (rule run_of_sessions(2)[OF fb subset_refl report0_inv toy_sessions_ok])
qed

end
