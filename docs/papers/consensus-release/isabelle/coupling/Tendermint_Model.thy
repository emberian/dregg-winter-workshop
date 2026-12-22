theory Tendermint_Model
  imports Consensus_Coupling
begin

text \<open>
  A Tendermint-style consensus for one height (Buchman, Kwon, Milosevic, arXiv 1807.04938,
  Algorithm 1), as an adversary-driven transition system over n = 3f+1 parties.

  What is modelled: rounds, the three steps, the lock (lockedValue, lockedRound), prevotes and
  precommits with their guards (lines 22-33, 36-43, 44-46, 57-64), the decision on 2f+1
  precommits (line 49), round changes, adaptive corruption of at most f parties, and Byzantine
  parties that sign any prevote or precommit.

  What is abstracted: proposals are supplied by the environment (any value, any valid round),
  so an honest proposer's own rule is not enforced; validValue is not kept. With
  \<open>strict = False\<close> timeouts and round changes are unconstrained, which over-approximates the
  algorithm; safety is proved for that system. With \<open>strict = True\<close> a nil precommit needs 2f+1
  prevotes of the round (line 34) and a round change goes to the next round after 2f+1
  precommits of the round (line 47); the counterexample execution runs under these guards.
\<close>

record 'v pstate =
  rnd :: nat
  stp :: nat                  \<comment> \<open>0 propose, 1 prevote, 2 precommit\<close>
  lockedV :: "'v option"
  lockedR :: "nat option"
  dec :: "(nat \<times> 'v) option"   \<comment> \<open>the decision and the round of its precommit quorum\<close>

record 'v tstate =
  ps :: "nat \<Rightarrow> 'v pstate"
  prevotes :: "(nat \<times> nat \<times> 'v option) set"     \<comment> \<open>(sender, round, value or nil)\<close>
  precommits :: "(nat \<times> nat \<times> 'v option) set"
  corr :: "nat set"

datatype 'v event =
    Prevote nat 'v "nat option"   \<comment> \<open>p prevotes v on a proposal with valid round vr (lines 22-33)\<close>
  | PrevoteNil nat                \<comment> \<open>p prevotes nil (lines 26, 32, 57-60)\<close>
  | Precommit nat 'v              \<comment> \<open>p sees 2f+1 prevotes for v in its round, locks, precommits (36-43)\<close>
  | PrecommitNil nat              \<comment> \<open>p precommits nil (lines 44-46, 61-64)\<close>
  | Decide nat nat 'v             \<comment> \<open>p sees 2f+1 precommits for v of round r (line 49)\<close>
  | NextRound nat nat             \<comment> \<open>p moves to a higher round\<close>
  | Corrupt nat
  | ByzPrevote nat nat "'v option"
  | ByzPrecommit nat nat "'v option"

definition tinit :: "'v tstate" where
  "tinit = \<lparr>ps = (\<lambda>_. \<lparr>rnd = 0, stp = 0, lockedV = None, lockedR = None, dec = None\<rparr>),
            prevotes = {}, precommits = {}, corr = {}\<rparr>"

definition voters :: "(nat \<times> nat \<times> 'v option) set \<Rightarrow> nat \<Rightarrow> 'v option \<Rightarrow> nat set" where
  "voters M r v = {p. (p, r, v) \<in> M}"

definition senders :: "(nat \<times> nat \<times> 'v option) set \<Rightarrow> nat \<Rightarrow> nat set" where
  "senders M r = {p. \<exists>v. (p, r, v) \<in> M}"

lemma voters_code [code]: "voters M r v = fst ` Set.filter (\<lambda>(p, r', v'). r' = r \<and> v' = v) M"
  by (force simp add: voters_def)

lemma senders_code [code]: "senders M r = fst ` Set.filter (\<lambda>(p, r', v'). r' = r) M"
  by (force simp add: senders_def)

definition polka :: "nat \<Rightarrow> (nat \<times> nat \<times> 'v option) set \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "polka f M r v \<longleftrightarrow> 2 * f + 1 \<le> card (voters M r (Some v))"

definition setp :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v pstate \<Rightarrow> 'v tstate" where
  "setp st p s = st\<lparr>ps := (ps st)(p := s)\<rparr>"

fun tstep :: "nat \<Rightarrow> bool \<Rightarrow> 'v tstate \<Rightarrow> 'v event \<Rightarrow> 'v tstate option" where
  "tstep f strict st (Prevote p v vr) =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> stp (ps st p) = 0 \<and>
        (case vr of
           None \<Rightarrow> lockedR (ps st p) = None \<or> lockedV (ps st p) = Some v
         | Some r' \<Rightarrow> r' < rnd (ps st p) \<and> polka f (prevotes st) r' v
                     \<and> ((case lockedR (ps st p) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> r') \<or> lockedV (ps st p) = Some v))
     then Some ((setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), Some v) (prevotes st)\<rparr>)
     else None)"
| "tstep f strict st (PrevoteNil p) =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> stp (ps st p) = 0
     then Some ((setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), None) (prevotes st)\<rparr>)
     else None)"
| "tstep f strict st (Precommit p v) =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> stp (ps st p) = 1 \<and> polka f (prevotes st) (rnd (ps st p)) v
     then Some ((setp st p ((ps st p)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps st p))\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), Some v) (precommits st)\<rparr>)
     else None)"
| "tstep f strict st (PrecommitNil p) =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> stp (ps st p) = 1
        \<and> (strict \<longrightarrow> 2 * f + 1 \<le> card (senders (prevotes st) (rnd (ps st p))))
     then Some ((setp st p ((ps st p)\<lparr>stp := 2\<rparr>))\<lparr>precommits := insert (p, rnd (ps st p), None) (precommits st)\<rparr>)
     else None)"
| "tstep f strict st (Decide p r v) =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> dec (ps st p) = None \<and> 2 * f + 1 \<le> card (voters (precommits st) r (Some v))
     then Some (setp st p ((ps st p)\<lparr>dec := Some (r, v)\<rparr>))
     else None)"
| "tstep f strict st (NextRound p r') =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> rnd (ps st p) < r'
        \<and> (strict \<longrightarrow> r' = rnd (ps st p) + 1 \<and> 2 * f + 1 \<le> card (senders (precommits st) (rnd (ps st p))))
     then Some (setp st p ((ps st p)\<lparr>rnd := r', stp := 0\<rparr>))
     else None)"
| "tstep f strict st (Corrupt p) =
    (if p < 3 * f + 1 \<and> p \<notin> corr st \<and> card (corr st) < f
     then Some (st\<lparr>corr := insert p (corr st)\<rparr>)
     else None)"
| "tstep f strict st (ByzPrevote p r v) =
    (if p < 3 * f + 1 \<and> p \<in> corr st then Some (st\<lparr>prevotes := insert (p, r, v) (prevotes st)\<rparr>) else None)"
| "tstep f strict st (ByzPrecommit p r v) =
    (if p < 3 * f + 1 \<and> p \<in> corr st then Some (st\<lparr>precommits := insert (p, r, v) (precommits st)\<rparr>) else None)"

lemma strict_step: "tstep f True st e = Some st' \<Longrightarrow> tstep f False st e = Some st'"
  by (cases e) (auto split: if_split_asm)

lemma finite_voters: "finite M \<Longrightarrow> finite (voters M r v)"
  unfolding voters_code by simp

lemma card_voters_insert: "finite M \<Longrightarrow> card (voters M r v) \<le> card (voters (insert x M) r v)"
  by (rule card_mono) (auto simp add: finite_voters, auto simp add: voters_def)

lemma polka_insert [simp]: "\<lbrakk> finite M; polka f M r v \<rbrakk> \<Longrightarrow> polka f (insert x M) r v"
  unfolding polka_def using card_voters_insert[of M r "Some v" x] by linarith

lemma quorum_insert [simp]:
  "\<lbrakk> finite M; 2 * f + 1 \<le> card (voters M r v) \<rbrakk> \<Longrightarrow> 2 * f + 1 \<le> card (voters (insert x M) r v)"
  using card_voters_insert[of M r v x] by linarith

section \<open>Safety\<close>

context
  fixes f :: nat
begin

abbreviation (input) n :: nat where "n \<equiv> 3 * f + 1"
abbreviation (input) hon :: "'v tstate \<Rightarrow> nat \<Rightarrow> bool" where "hon st p \<equiv> p < n \<and> p \<notin> corr st"
abbreviation reach :: "'v tstate \<Rightarrow> bool" where "reach \<equiv> execution.reach tinit (tstep f False)"

definition inv_corr :: "'v tstate \<Rightarrow> bool" where
  "inv_corr st \<longleftrightarrow> corr st \<subseteq> {..<n} \<and> card (corr st) \<le> f"
definition inv_msgs :: "'v tstate \<Rightarrow> bool" where
  "inv_msgs st \<longleftrightarrow> finite (prevotes st) \<and> finite (precommits st)
     \<and> (\<forall>p r v. (p, r, v) \<in> prevotes st \<or> (p, r, v) \<in> precommits st \<longrightarrow> p < n)"
definition inv_pv :: "'v tstate \<Rightarrow> bool" where
  "inv_pv st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, v) \<in> prevotes st
     \<longrightarrow> r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> 1 \<le> stp (ps st p)))"
definition inv_pc :: "'v tstate \<Rightarrow> bool" where
  "inv_pc st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, v) \<in> precommits st
     \<longrightarrow> r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2))"
definition inv_uniq :: "'v tstate \<Rightarrow> bool" where
  "inv_uniq st \<longleftrightarrow> (\<forall>p r v v'. hon st p \<and> (p, r, v) \<in> prevotes st \<and> (p, r, v') \<in> prevotes st \<longrightarrow> v = v')"
definition inv_lock1 :: "'v tstate \<Rightarrow> bool" where
  "inv_lock1 st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, Some v) \<in> precommits st
     \<longrightarrow> (\<exists>lr. lockedR (ps st p) = Some lr \<and> r \<le> lr \<and> (lr = r \<longrightarrow> lockedV (ps st p) = Some v)))"
definition inv_lock2 :: "'v tstate \<Rightarrow> bool" where
  "inv_lock2 st \<longleftrightarrow> (\<forall>p lr. hon st p \<and> lockedR (ps st p) = Some lr
     \<longrightarrow> (\<exists>v. lockedV (ps st p) = Some v \<and> polka f (prevotes st) lr v)
         \<and> (lr < rnd (ps st p) \<or> (lr = rnd (ps st p) \<and> stp (ps st p) = 2)))"
definition inv_pcpolka :: "'v tstate \<Rightarrow> bool" where
  "inv_pcpolka st \<longleftrightarrow> (\<forall>p r v. hon st p \<and> (p, r, Some v) \<in> precommits st \<longrightarrow> polka f (prevotes st) r v)"
definition inv_switch :: "'v tstate \<Rightarrow> bool" where
  "inv_switch st \<longleftrightarrow> (\<forall>p r r' v w. hon st p \<and> (p, r', Some w) \<in> prevotes st \<and> (p, r, Some v) \<in> precommits st
        \<and> r < r' \<and> v \<noteq> w
     \<longrightarrow> (\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st) vr w))"
definition inv_dec :: "'v tstate \<Rightarrow> bool" where
  "inv_dec st \<longleftrightarrow> (\<forall>p r v. dec (ps st p) = Some (r, v) \<longrightarrow> 2 * f + 1 \<le> card (voters (precommits st) r (Some v)))"

definition Inv :: "'v tstate \<Rightarrow> bool" where
  "Inv st \<longleftrightarrow> inv_corr st \<and> inv_msgs st \<and> inv_pv st \<and> inv_pc st \<and> inv_uniq st \<and> inv_lock1 st
     \<and> inv_lock2 st \<and> inv_pcpolka st \<and> inv_switch st \<and> inv_dec st"

lemma Inv_init: "Inv (tinit :: 'v tstate)"
  by (simp add: Inv_def tinit_def inv_corr_def inv_msgs_def inv_pv_def inv_pc_def inv_uniq_def inv_lock1_def
      inv_lock2_def inv_pcpolka_def inv_switch_def inv_dec_def)

lemma step_corr:
  assumes "inv_corr st" "tstep f b st e = Some st'"
  shows "inv_corr st'"
proof (cases e)
  case (Corrupt p)
  with assms have g: "p < n" "p \<notin> corr st" "card (corr st) < f" and st': "st' = st\<lparr>corr := insert p (corr st)\<rparr>"
    by (auto split: if_split_asm)
  have "finite (corr st)" using assms(1) by (auto simp add: inv_corr_def intro: finite_subset)
  then have "card (insert p (corr st)) = Suc (card (corr st))" using g by simp
  then show ?thesis using assms(1) g unfolding st' inv_corr_def by auto
qed (use assms in \<open>auto simp add: inv_corr_def setp_def split: if_split_asm\<close>)

lemma step_msgs:
  assumes "inv_msgs st" "tstep f b st e = Some st'"
  shows "inv_msgs st'"
  using assms unfolding inv_msgs_def by (cases e) (auto simp add: setp_def split: if_split_asm)

lemma pv_frame:
  assumes "inv_pv st"
    and "\<And>p r v. p < n \<Longrightarrow> p \<notin> corr st' \<Longrightarrow> (p, r, v) \<in> prevotes st'
      \<Longrightarrow> (p \<notin> corr st \<and> (p, r, v) \<in> prevotes st \<and> rnd (ps st p) \<le> rnd (ps st' p)
            \<and> (rnd (ps st p) = rnd (ps st' p) \<longrightarrow> 1 \<le> stp (ps st p) \<longrightarrow> 1 \<le> stp (ps st' p)))
          \<or> (r = rnd (ps st' p) \<and> 1 \<le> stp (ps st' p))"
  shows "inv_pv st'"
  unfolding inv_pv_def
proof (intro allI impI, elim conjE)
  fix p r v
  assume a: "p < n" "p \<notin> corr st'" "(p, r, v) \<in> prevotes st'"
  from assms(2)[OF a] show "r \<le> rnd (ps st' p) \<and> (r = rnd (ps st' p) \<longrightarrow> 1 \<le> stp (ps st' p))"
  proof
    assume o: "p \<notin> corr st \<and> (p, r, v) \<in> prevotes st \<and> rnd (ps st p) \<le> rnd (ps st' p)
            \<and> (rnd (ps st p) = rnd (ps st' p) \<longrightarrow> 1 \<le> stp (ps st p) \<longrightarrow> 1 \<le> stp (ps st' p))"
    then have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> 1 \<le> stp (ps st p))"
      using assms(1) a(1) unfolding inv_pv_def by blast
    then show ?thesis using o by auto
  qed simp
qed

lemma step_shape:
  assumes "tstep f b st e = Some st'"
  shows sh_corr: "corr st \<subseteq> corr st'"
    and sh_rnd: "rnd (ps st p) \<le> rnd (ps st' p)"
    and sh_stp: "rnd (ps st p) = rnd (ps st' p)
      \<Longrightarrow> (1 \<le> stp (ps st p) \<longrightarrow> 1 \<le> stp (ps st' p)) \<and> (stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2)"
    and sh_pv: "(p, r, v) \<in> prevotes st'
      \<Longrightarrow> (p, r, v) \<in> prevotes st \<or> p \<in> corr st' \<or> (r = rnd (ps st' p) \<and> 1 \<le> stp (ps st' p))"
    and sh_pc: "(p, r, v) \<in> precommits st'
      \<Longrightarrow> (p, r, v) \<in> precommits st \<or> p \<in> corr st' \<or> (r = rnd (ps st' p) \<and> stp (ps st' p) = 2)"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

lemma step_pv:
  assumes "inv_pv st" "tstep f b st e = Some st'"
  shows "inv_pv st'"
proof (rule pv_frame[OF assms(1)])
  fix p r v
  assume a: "p < n" "p \<notin> corr st'" "(p, r, v) \<in> prevotes st'"
  note s = step_shape[OF assms(2)]
  have c: "p \<notin> corr st" using s(1) a(2) by blast
  show "(p \<notin> corr st \<and> (p, r, v) \<in> prevotes st \<and> rnd (ps st p) \<le> rnd (ps st' p)
            \<and> (rnd (ps st p) = rnd (ps st' p) \<longrightarrow> 1 \<le> stp (ps st p) \<longrightarrow> 1 \<le> stp (ps st' p)))
          \<or> (r = rnd (ps st' p) \<and> 1 \<le> stp (ps st' p))"
    using s(4)[OF a(3)] a(2) c s(2)[of p] s(3)[of p] by blast
qed

lemma pc_frame:
  assumes "inv_pc st"
    and "\<And>p r v. p < n \<Longrightarrow> p \<notin> corr st' \<Longrightarrow> (p, r, v) \<in> precommits st'
      \<Longrightarrow> (p \<notin> corr st \<and> (p, r, v) \<in> precommits st \<and> rnd (ps st p) \<le> rnd (ps st' p)
            \<and> (rnd (ps st p) = rnd (ps st' p) \<longrightarrow> stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2))
          \<or> (r = rnd (ps st' p) \<and> stp (ps st' p) = 2)"
  shows "inv_pc st'"
  unfolding inv_pc_def
proof (intro allI impI, elim conjE)
  fix p r v
  assume a: "p < n" "p \<notin> corr st'" "(p, r, v) \<in> precommits st'"
  from assms(2)[OF a] show "r \<le> rnd (ps st' p) \<and> (r = rnd (ps st' p) \<longrightarrow> stp (ps st' p) = 2)"
  proof
    assume o: "p \<notin> corr st \<and> (p, r, v) \<in> precommits st \<and> rnd (ps st p) \<le> rnd (ps st' p)
            \<and> (rnd (ps st p) = rnd (ps st' p) \<longrightarrow> stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2)"
    then have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2)"
      using assms(1) a(1) unfolding inv_pc_def by blast
    then show ?thesis using o by auto
  qed simp
qed

lemma step_pc:
  assumes "inv_pc st" "tstep f b st e = Some st'"
  shows "inv_pc st'"
proof (rule pc_frame[OF assms(1)])
  fix p r v
  assume a: "p < n" "p \<notin> corr st'" "(p, r, v) \<in> precommits st'"
  note s = step_shape[OF assms(2)]
  have c: "p \<notin> corr st" using s(1) a(2) by blast
  show "(p \<notin> corr st \<and> (p, r, v) \<in> precommits st \<and> rnd (ps st p) \<le> rnd (ps st' p)
            \<and> (rnd (ps st p) = rnd (ps st' p) \<longrightarrow> stp (ps st p) = 2 \<longrightarrow> stp (ps st' p) = 2))
          \<or> (r = rnd (ps st' p) \<and> stp (ps st' p) = 2)"
    using s(5)[OF a(3)] a(2) c s(2)[of p] s(3)[of p] by blast
qed

lemma step_uniq:
  assumes "inv_uniq st" "inv_pv st" "tstep f b st e = Some st'"
  shows "inv_uniq st'"
proof -
  have nopv: "(p, r, v) \<in> prevotes st \<Longrightarrow> p < Suc (3 * f) \<Longrightarrow> p \<notin> corr st \<Longrightarrow> stp (ps st p) = 0
      \<Longrightarrow> r \<noteq> rnd (ps st p)" for p r v
    using assms(2) unfolding inv_pv_def by fastforce
  show ?thesis
    using assms(1,3) unfolding inv_uniq_def
    by (cases e) (auto simp add: setp_def split: if_split_asm dest: nopv)
qed

lemma lock1_frame:
  assumes "inv_lock1 st"
    and "\<And>q r v. q < n \<Longrightarrow> q \<notin> corr st' \<Longrightarrow> (q, r, Some v) \<in> precommits st'
      \<Longrightarrow> q \<notin> corr st \<and> (q, r, Some v) \<in> precommits st
          \<and> lockedR (ps st' q) = lockedR (ps st q) \<and> lockedV (ps st' q) = lockedV (ps st q)"
  shows "inv_lock1 st'"
  unfolding inv_lock1_def
proof (intro allI impI, elim conjE)
  fix q r v
  assume a: "q < n" "q \<notin> corr st'" "(q, r, Some v) \<in> precommits st'"
  from assms(2)[OF a] have b: "q \<notin> corr st" "(q, r, Some v) \<in> precommits st"
    and c: "lockedR (ps st' q) = lockedR (ps st q)" "lockedV (ps st' q) = lockedV (ps st q)" by auto
  from assms(1) a(1) b obtain lr where "lockedR (ps st q) = Some lr \<and> r \<le> lr \<and> (lr = r \<longrightarrow> lockedV (ps st q) = Some v)"
    unfolding inv_lock1_def by blast
  then show "\<exists>lr. lockedR (ps st' q) = Some lr \<and> r \<le> lr \<and> (lr = r \<longrightarrow> lockedV (ps st' q) = Some v)"
    unfolding c by blast
qed

lemma step_lock1:
  assumes "inv_lock1 st" "inv_pc st" "tstep f b st e = Some st'"
  shows "inv_lock1 st'"
proof (cases e)
  case (Precommit p v)
  with assms(3) have g: "hon st p" "stp (ps st p) = 1"
    and st': "st' = (setp st p ((ps st p)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps st p))\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), Some v) (precommits st)\<rparr>"
    by (auto split: if_split_asm)
  have old: "r < rnd (ps st p)" if "(p, r, x) \<in> precommits st" for r x
  proof -
    have "r \<le> rnd (ps st p) \<and> (r = rnd (ps st p) \<longrightarrow> stp (ps st p) = 2)"
      using assms(2) g that unfolding inv_pc_def by blast
    then show ?thesis using g(2) by auto
  qed
  show ?thesis
    unfolding inv_lock1_def
  proof (intro allI impI, elim conjE)
    fix q r v0
    assume h: "q < n" "q \<notin> corr st'" and pc: "(q, r, Some v0) \<in> precommits st'"
    show "\<exists>lr. lockedR (ps st' q) = Some lr \<and> r \<le> lr \<and> (lr = r \<longrightarrow> lockedV (ps st' q) = Some v0)"
    proof (cases "q = p")
      case True
      have "(r = rnd (ps st p) \<and> v0 = v) \<or> r < rnd (ps st p)"
        using pc old[of r "Some v0"] unfolding st' True by (auto simp add: setp_def)
      then show ?thesis unfolding st' True by (auto simp add: setp_def)
    next
      case False
      then have a: "(q, r, Some v0) \<in> precommits st" "hon st q" and b: "ps st' q = ps st q"
        using pc h unfolding st' by (auto simp add: setp_def)
      from assms(1) a obtain lr where "lockedR (ps st q) = Some lr \<and> r \<le> lr \<and> (lr = r \<longrightarrow> lockedV (ps st q) = Some v0)"
        unfolding inv_lock1_def by blast
      then show ?thesis unfolding b by blast
    qed
  qed
qed (use assms(3) in \<open>auto intro!: lock1_frame[OF assms(1)] simp add: setp_def split: if_split_asm\<close>)

lemma lock2_frame:
  assumes "inv_lock2 st"
    and "\<And>q lr. q < n \<Longrightarrow> q \<notin> corr st' \<Longrightarrow> lockedR (ps st' q) = Some lr
      \<Longrightarrow> q \<notin> corr st \<and> lockedR (ps st q) = Some lr \<and> lockedV (ps st' q) = lockedV (ps st q)
          \<and> ((lr < rnd (ps st q) \<or> (lr = rnd (ps st q) \<and> stp (ps st q) = 2))
               \<longrightarrow> (lr < rnd (ps st' q) \<or> (lr = rnd (ps st' q) \<and> stp (ps st' q) = 2)))"
    and "\<And>r w. polka f (prevotes st) r w \<Longrightarrow> polka f (prevotes st') r w"
  shows "inv_lock2 st'"
  unfolding inv_lock2_def
proof (intro allI impI, elim conjE)
  fix q lr
  assume a: "q < n" "q \<notin> corr st'" "lockedR (ps st' q) = Some lr"
  note b = assms(2)[OF a]
  from assms(1) a(1) b have o: "(\<exists>v. lockedV (ps st q) = Some v \<and> polka f (prevotes st) lr v)
         \<and> (lr < rnd (ps st q) \<or> (lr = rnd (ps st q) \<and> stp (ps st q) = 2))"
    unfolding inv_lock2_def by blast
  then obtain v where v: "lockedV (ps st q) = Some v" "polka f (prevotes st) lr v" by blast
  have "lockedV (ps st' q) = Some v" using b v(1) by simp
  moreover have "polka f (prevotes st') lr v" using assms(3) v(2) by blast
  moreover have "lr < rnd (ps st' q) \<or> (lr = rnd (ps st' q) \<and> stp (ps st' q) = 2)" using b o by blast
  ultimately show "(\<exists>v. lockedV (ps st' q) = Some v \<and> polka f (prevotes st') lr v)
         \<and> (lr < rnd (ps st' q) \<or> (lr = rnd (ps st' q) \<and> stp (ps st' q) = 2))" by blast
qed

lemma step_lock2:
  assumes "inv_lock2 st" "inv_msgs st" "tstep f b st e = Some st'"
  shows "inv_lock2 st'"
proof -
  have fin: "finite (prevotes st)" using assms(2) by (simp add: inv_msgs_def)
  show ?thesis
  proof (cases e)
    case (Precommit p v)
    with assms(3) have g: "hon st p" "stp (ps st p) = 1" "polka f (prevotes st) (rnd (ps st p)) v"
      and st': "st' = (setp st p ((ps st p)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps st p))\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), Some v) (precommits st)\<rparr>"
      by (auto split: if_split_asm)
    show ?thesis
      unfolding inv_lock2_def
    proof (intro allI impI, elim conjE)
      fix q lr
      assume h: "q < n" "q \<notin> corr st'" and l: "lockedR (ps st' q) = Some lr"
      show "(\<exists>v. lockedV (ps st' q) = Some v \<and> polka f (prevotes st') lr v)
         \<and> (lr < rnd (ps st' q) \<or> (lr = rnd (ps st' q) \<and> stp (ps st' q) = 2))"
      proof (cases "q = p")
        case True
        then show ?thesis using l g unfolding st' by (auto simp add: setp_def)
      next
        case False
        then have a: "hon st q" "lockedR (ps st q) = Some lr" and c: "ps st' q = ps st q" "prevotes st' = prevotes st"
          using h l unfolding st' by (auto simp add: setp_def)
        from assms(1) a have "(\<exists>v. lockedV (ps st q) = Some v \<and> polka f (prevotes st) lr v)
           \<and> (lr < rnd (ps st q) \<or> (lr = rnd (ps st q) \<and> stp (ps st q) = 2))"
          unfolding inv_lock2_def by blast
        then show ?thesis by (simp only: c)
      qed
    qed
  qed (use assms(3) fin in \<open>auto intro!: lock2_frame[OF assms(1)] simp add: setp_def split: if_split_asm\<close>)
qed

lemma step_pcpolka:
  assumes "inv_pcpolka st" "inv_msgs st" "tstep f b st e = Some st'"
  shows "inv_pcpolka st'"
proof -
  have fin: "finite (prevotes st)" using assms(2) by (simp add: inv_msgs_def)
  show ?thesis
    using assms(1,3) fin unfolding inv_pcpolka_def
    by (cases e) (auto simp add: setp_def split: if_split_asm)
qed

lemma switch_frame:
  assumes "inv_switch st"
    and "\<And>q. q < n \<Longrightarrow> q \<notin> corr st' \<Longrightarrow> q \<notin> corr st"
    and "\<And>q r w. q < n \<Longrightarrow> q \<notin> corr st' \<Longrightarrow> (q, r, Some w) \<in> prevotes st' \<Longrightarrow> (q, r, Some w) \<in> prevotes st"
    and "\<And>q r v. q < n \<Longrightarrow> q \<notin> corr st' \<Longrightarrow> (q, r, Some v) \<in> precommits st' \<Longrightarrow> (q, r, Some v) \<in> precommits st"
    and "\<And>r w. polka f (prevotes st) r w \<Longrightarrow> polka f (prevotes st') r w"
  shows "inv_switch st'"
  unfolding inv_switch_def
proof (intro allI impI, elim conjE)
  fix p r r' v w
  assume a: "p < n" "p \<notin> corr st'" "(p, r', Some w) \<in> prevotes st'" "(p, r, Some v) \<in> precommits st'" "r < r'" "v \<noteq> w"
  have b: "p \<notin> corr st" "(p, r', Some w) \<in> prevotes st" "(p, r, Some v) \<in> precommits st"
    using assms(2)[OF a(1,2)] assms(3)[OF a(1,2,3)] assms(4)[OF a(1,2,4)] by auto
  from assms(1) a(1,5,6) b have "\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st) vr w"
    unfolding inv_switch_def by blast
  then show "\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st') vr w" using assms(5) by blast
qed

lemma step_switch:
  assumes "inv_switch st" "inv_msgs st" "inv_pv st" "inv_pc st" "inv_lock1 st" "inv_lock2 st"
    and s: "tstep f b st e = Some st'"
  shows "inv_switch st'"
proof -
  have fin: "finite (prevotes st)" using assms(2) by (simp add: inv_msgs_def)
  have sw: "\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st) vr w"
    if "hon st q" "(q, r', Some w) \<in> prevotes st" "(q, r, Some v) \<in> precommits st" "r < r'" "v \<noteq> w" for q r r' v w
    using assms(1) that unfolding inv_switch_def by blast
  show ?thesis
  proof (cases e)
    case (Prevote p v vr)
    with s have g: "hon st p" "stp (ps st p) = 0"
      and guard: "case vr of
           None \<Rightarrow> lockedR (ps st p) = None \<or> lockedV (ps st p) = Some v
         | Some r' \<Rightarrow> r' < rnd (ps st p) \<and> polka f (prevotes st) r' v
                     \<and> ((case lockedR (ps st p) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> r') \<or> lockedV (ps st p) = Some v)"
      and st': "st' = (setp st p ((ps st p)\<lparr>stp := 1\<rparr>))\<lparr>prevotes := insert (p, rnd (ps st p), Some v) (prevotes st)\<rparr>"
      by (auto split: if_split_asm)
    have new: "\<exists>vr. r \<le> vr \<and> vr < rnd (ps st p) \<and> polka f (prevotes st) vr v"
      if pc: "(p, r, Some v0) \<in> precommits st" and lt: "r < rnd (ps st p)" and ne: "v0 \<noteq> v" for r v0
    proof -
      from assms(5) g pc obtain lr where lr: "lockedR (ps st p) = Some lr" "r \<le> lr" "lr = r \<longrightarrow> lockedV (ps st p) = Some v0"
        unfolding inv_lock1_def by blast
      from assms(6) g lr(1) obtain x where x: "lockedV (ps st p) = Some x" "polka f (prevotes st) lr x"
        and pos: "lr < rnd (ps st p) \<or> (lr = rnd (ps st p) \<and> stp (ps st p) = 2)"
        unfolding inv_lock2_def by blast
      have lrlt: "lr < rnd (ps st p)" using pos g(2) by auto
      show ?thesis
      proof (cases "lockedV (ps st p) = Some v")
        case True
        then have "x = v" using x(1) by simp
        moreover have "lr \<noteq> r" using lr(3) True ne by auto
        ultimately show ?thesis using x(2) lr(2) lrlt by (intro exI[of _ lr]) auto
      next
        case False
        with guard lr(1) obtain r0 where "vr = Some r0" "r0 < rnd (ps st p)" "polka f (prevotes st) r0 v" "lr \<le> r0"
          by (cases vr) auto
        then show ?thesis using lr(2) by (intro exI[of _ r0]) auto
      qed
    qed
    show ?thesis
      unfolding inv_switch_def
    proof (intro allI impI, elim conjE)
      fix q r r' v0 w
      assume h: "q < n" "q \<notin> corr st'" and pv: "(q, r', Some w) \<in> prevotes st'" and pc: "(q, r, Some v0) \<in> precommits st'"
        and lt: "r < r'" and ne: "v0 \<noteq> w"
      have pc0: "(q, r, Some v0) \<in> precommits st" using pc by (simp add: st' setp_def)
      have hq: "hon st q" using h by (simp add: st' setp_def)
      have "\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st) vr w"
      proof (cases "(q, r', Some w) \<in> prevotes st")
        case True
        then show ?thesis using sw[OF hq True pc0 lt ne] by simp
      next
        case False
        then have "q = p" "r' = rnd (ps st p)" "w = v" using pv by (auto simp add: st' setp_def)
        then show ?thesis using new[of r v0] pc0 lt ne by auto
      qed
      then show "\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st') vr w"
        using fin by (auto simp add: st' setp_def)
    qed
  next
    case (Precommit p v)
    with s have g: "hon st p" "stp (ps st p) = 1"
      and st': "st' = (setp st p ((ps st p)\<lparr>stp := 2, lockedV := Some v, lockedR := Some (rnd (ps st p))\<rparr>))
                 \<lparr>precommits := insert (p, rnd (ps st p), Some v) (precommits st)\<rparr>"
      by (auto split: if_split_asm)
    have nopv: "r' \<le> rnd (ps st p)" if "(p, r', x) \<in> prevotes st" for r' x
      using assms(3) g that unfolding inv_pv_def by blast
    show ?thesis
      unfolding inv_switch_def
    proof (intro allI impI, elim conjE)
      fix q r r' v0 w
      assume h: "q < n" "q \<notin> corr st'" and pv: "(q, r', Some w) \<in> prevotes st'" and pc: "(q, r, Some v0) \<in> precommits st'"
        and lt: "r < r'" and ne: "v0 \<noteq> w"
      have pv0: "(q, r', Some w) \<in> prevotes st" and hq: "hon st q" using pv h by (simp_all add: st' setp_def)
      have pc0: "(q, r, Some v0) \<in> precommits st"
      proof (rule ccontr)
        assume "(q, r, Some v0) \<notin> precommits st"
        then have "q = p" "r = rnd (ps st p)" using pc by (auto simp add: st' setp_def)
        then show False using nopv[of r' "Some w"] pv0 lt by simp
      qed
      show "\<exists>vr. r \<le> vr \<and> vr < r' \<and> polka f (prevotes st') vr w"
        using sw[OF hq pv0 pc0 lt ne] by (simp add: st' setp_def)
    qed
  qed (use s fin in \<open>auto intro!: switch_frame[OF assms(1)] simp add: setp_def split: if_split_asm\<close>)
qed

lemma dec_frame:
  assumes "inv_dec st"
    and "\<And>p r v. dec (ps st' p) = Some (r, v)
      \<Longrightarrow> dec (ps st p) = Some (r, v) \<or> Suc (2 * f) \<le> card (voters (precommits st') r (Some v))"
    and "\<And>r v. card (voters (precommits st) r v) \<le> card (voters (precommits st') r v)"
  shows "inv_dec st'"
  unfolding inv_dec_def
proof (intro allI impI)
  fix p r v
  assume "dec (ps st' p) = Some (r, v)"
  from assms(2)[OF this] show "2 * f + 1 \<le> card (voters (precommits st') r (Some v))"
  proof
    assume "dec (ps st p) = Some (r, v)"
    then have "2 * f + 1 \<le> card (voters (precommits st) r (Some v))" using assms(1) unfolding inv_dec_def by blast
    then show ?thesis using assms(3)[of r "Some v"] by linarith
  qed simp
qed

lemma step_dec:
  assumes "inv_dec st" "inv_msgs st" "tstep f b st e = Some st'"
  shows "inv_dec st'"
proof -
  have fin: "finite (precommits st)" using assms(2) by (simp add: inv_msgs_def)
  show ?thesis
    using assms(3) fin
    by (cases e) (auto intro!: dec_frame[OF assms(1)] simp add: setp_def card_voters_insert split: if_split_asm)
qed

lemma Inv_step:
  assumes "Inv st" "tstep f b st e = Some st'"
  shows "Inv st'"
  using assms unfolding Inv_def
  by (intro conjI) (blast intro: step_corr step_msgs step_pv step_pc step_uniq step_lock1 step_lock2
      step_pcpolka step_switch step_dec)+

lemma reach_Inv: "reach st \<Longrightarrow> Inv st"
proof (erule execution.reach.induct)
  show "Inv tinit" by (rule Inv_init)
next
  fix st e st'
  assume "Inv st" "tstep f False st e = Some st'"
  then show "Inv st'" by (rule Inv_step)
qed

subsection \<open>Quorum arithmetic\<close>

lemma quorum_inter:
  assumes "A \<subseteq> {..<n}" "B \<subseteq> {..<n}" "2 * f + 1 \<le> card A" "f + 1 \<le> card B"
  shows "A \<inter> B \<noteq> {}"
proof
  assume e: "A \<inter> B = {}"
  have fin: "finite A" "finite B" using assms(1,2) by (auto intro: finite_subset)
  have "card (A \<union> B) = card A + card B" using fin e by (rule card_Un_disjoint)
  moreover have "card (A \<union> B) \<le> card {..<n}" by (rule card_mono) (use assms(1,2) in auto)
  ultimately show False using assms(3,4) by simp
qed

lemma honest_part:
  assumes "inv_corr st" "A \<subseteq> {..<n}" "2 * f + 1 \<le> card A"
  shows "f + 1 \<le> card (A - corr st)"
proof -
  have "finite (corr st)" using assms(1) by (auto simp add: inv_corr_def intro: finite_subset)
  then have "card A - card (corr st) \<le> card (A - corr st)" by (rule diff_card_le_card_Diff)
  then show ?thesis using assms(1,3) unfolding inv_corr_def by arith
qed

lemma voters_bound: "inv_msgs st \<Longrightarrow> voters (prevotes st) r v \<subseteq> {..<n}" "inv_msgs st \<Longrightarrow> voters (precommits st) r v \<subseteq> {..<n}"
  by (auto simp add: inv_msgs_def voters_def)

subsection \<open>Two different values never both have 2f+1 prevotes in one round\<close>

lemma no_two_polkas:
  assumes I: "Inv st" and "polka f (prevotes st) r v" "polka f (prevotes st) r w"
  shows "v = w"
proof -
  let ?A = "voters (prevotes st) r (Some v)" and ?B = "voters (prevotes st) r (Some w)"
  have m: "inv_msgs st" and c: "inv_corr st" and u: "inv_uniq st" using I by (simp_all add: Inv_def)
  have "f + 1 \<le> card (?B - corr st)" using honest_part[OF c voters_bound(1)[OF m]] assms(3) by (simp add: polka_def)
  moreover have "?B - corr st \<subseteq> {..<n}" using voters_bound(1)[OF m, of r "Some w"] by auto
  ultimately have "?A \<inter> (?B - corr st) \<noteq> {}"
    using quorum_inter[OF voters_bound(1)[OF m, of r "Some v"]] assms(2) by (simp add: polka_def)
  then obtain p where p: "p \<in> ?A" "p \<in> ?B" "p \<notin> corr st" by blast
  have "p < n" using voters_bound(1)[OF m, of r "Some v"] p(1) by auto
  then show ?thesis using u p unfolding inv_uniq_def voters_def by blast
qed

subsection \<open>The locking lemma\<close>

text \<open>If more than f parties that are honest in st have precommitted v in round r, then no
  other value has 2f+1 prevotes in round r or in any later round.\<close>

definition locked_on :: "'v tstate \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> nat set" where
  "locked_on st r v = {p. hon st p \<and> (p, r, Some v) \<in> precommits st}"

lemma lock_no_polka:
  assumes I: "Inv st" and L: "f < card (locked_on st r v)"
  shows "r \<le> r' \<Longrightarrow> polka f (prevotes st) r' w \<Longrightarrow> w = v"
proof (induction r' rule: less_induct)
  case (less r')
  have m: "inv_msgs st" using I by (simp add: Inv_def)
  show ?case
  proof (rule ccontr)
    assume ne: "w \<noteq> v"
    have "voters (prevotes st) r' (Some w) \<inter> locked_on st r v \<noteq> {}"
      using quorum_inter[OF voters_bound(1)[OF m, of r' "Some w"], of "locked_on st r v"] less.prems(2) L
      by (auto simp add: polka_def locked_on_def)
    then obtain p where p: "hon st p" "(p, r', Some w) \<in> prevotes st" "(p, r, Some v) \<in> precommits st"
      by (auto simp add: voters_def locked_on_def)
    show False
    proof (cases "r' = r")
      case True
      have "polka f (prevotes st) r v" using I p(1,3) by (auto simp add: Inv_def inv_pcpolka_def)
      then show False using no_two_polkas[OF I _ less.prems(2)[unfolded True]] ne by simp
    next
      case False
      then have "r < r'" using less.prems(1) by simp
      then obtain vr where vr: "r \<le> vr" "vr < r'" "polka f (prevotes st) vr w"
        using I p ne unfolding Inv_def inv_switch_def by metis
      then show False using less.IH[of vr] ne by simp
    qed
  qed
qed

lemma quorum_locked:
  assumes I: "Inv st" and q: "2 * f + 1 \<le> card (voters (precommits st) r (Some v))"
  shows "f < card (locked_on st r v)"
proof -
  have m: "inv_msgs st" and c: "inv_corr st" using I by (simp_all add: Inv_def)
  have "locked_on st r v = voters (precommits st) r (Some v) - corr st"
    using voters_bound(2)[OF m, of r "Some v"] by (auto simp add: locked_on_def voters_def)
  then show ?thesis using honest_part[OF c voters_bound(2)[OF m] q] by simp
qed

lemma locked_polka:
  assumes I: "Inv st" and L: "f < card (locked_on st r v)"
  shows "polka f (prevotes st) r v"
proof -
  have "locked_on st r v \<noteq> {}" using L by auto
  then show ?thesis using I by (auto simp add: locked_on_def Inv_def inv_pcpolka_def)
qed

lemma locks_agree:
  assumes I: "Inv st" and "f < card (locked_on st r v)" "f < card (locked_on st r' w)"
  shows "v = w"
proof (cases "r \<le> r'")
  case True
  then show ?thesis using lock_no_polka[OF I assms(2) True locked_polka[OF I assms(3)]] by simp
next
  case False
  then have "r' \<le> r" by simp
  then show ?thesis using lock_no_polka[OF I assms(3) _ locked_polka[OF I assms(2)]] by simp
qed

text \<open>Agreement, over every decision taken by a party while it was honest.\<close>

theorem tm_agreement:
  assumes "reach st" "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"
proof -
  have I: "Inv st" using assms(1) by (rule reach_Inv)
  then have d: "inv_dec st" by (simp add: Inv_def)
  show ?thesis
    using locks_agree[OF I quorum_locked[OF I] quorum_locked[OF I]] d assms(2,3) unfolding inv_dec_def by blast
qed

text \<open>The locking property: when more than f parties that are honest in a state have
  precommitted (r, v), every decision recorded in that state is for v. The statement is about
  one state. For later states see \<open>tm_exposed_binding_cannot_lose\<close> below.\<close>

theorem tm_locking:
  assumes "reach st" "f < card {p. p < n \<and> p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"
proof -
  have I: "Inv st" using assms(1) by (rule reach_Inv)
  then have d: "inv_dec st" by (simp add: Inv_def)
  have "f < card (locked_on st r' w)" using quorum_locked[OF I] d assms(3) unfolding inv_dec_def by blast
  moreover have "{p. p < n \<and> p \<notin> corr st \<and> (p, r, Some v) \<in> precommits st} = locked_on st r v"
    by (auto simp add: locked_on_def)
  ultimately show ?thesis using locks_agree[OF I, of r' w r v] assms(2) by simp
qed

subsection \<open>The model is an instance of both release rules\<close>

lemma step_mono:
  assumes "tstep f b st e = Some st'"
  shows "corr st \<subseteq> corr st'" "precommits st \<subseteq> precommits st'" "dec (ps st i) = Some x \<Longrightarrow> dec (ps st' i) = Some x"
  using assms by (cases e; auto simp add: setp_def split: if_split_asm)+

text \<open>Rule (a). Slots are values (one height); every party that has decided v has sent its
  share of v.\<close>

lemma tm_release_after_decision:
  "release_after_decision tinit (tstep f False) f corr
     (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)})"
proof (unfold_locales, goal_cases)
  case (1 st)
  then show ?case using reach_Inv[of st] by (simp add: Inv_def inv_corr_def)
next
  case (2 st e st')
  then show ?case using step_mono(1) by blast
next
  case (3 st e st' i)
  then show ?case using step_mono(3)[of False st e st' i] by auto
next
  case (4 st s i s' j)
  then show ?case using tm_agreement[of st i _ s j _ s'] by auto
next
  case (5 st e st')
  then show ?case using step_mono(3)[of False st e st'] by auto
next
  case (6 st j s)
  then show ?case by auto
qed

text \<open>Rule (b). Slots are bindings (round, value); a precommit for (r, v) carries the share
  of (r, v). Two bindings conflict when their values differ.\<close>

lemma tm_release_on_locked_vote:
  "release_on_locked_vote tinit (tstep f False) f corr
     (\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})"
proof (unfold_locales, goal_cases)
  case (1 st)
  then show ?case using reach_Inv[of st] by (simp add: Inv_def inv_corr_def)
next
  case (2 st e st')
  then show ?case using step_mono(1) by blast
next
  case (3 st e st' i)
  then show ?case using step_mono(3)[of False st e st' i] by auto
next
  case (4 st s i s' j)
  then show ?case using tm_agreement[of st i "fst s" "snd s" j "fst s'" "snd s'"] by auto
next
  case (5 st e st')
  then show ?case using step_mono(2)[of False st e st'] by auto
next
  case (6 st s s' i)
  obtain r v where s: "s = (r, v)" by (cases s)
  obtain r' w where s': "s' = (r', w)" by (cases s')
  show ?case using tm_locking[of st r v i r' w] 6 unfolding s s' by auto
next
  case (7 st j s)
  then show ?case by auto
qed

subsection \<open>A binding of which 2f+1 shares are exposed cannot lose\<close>

text \<open>
  \<open>tm_locking\<close> is about one state and counts parties that are honest in it. The usual stronger
  wording, "more than f honest precommits for (r, v), so no other value is ever decided", is
  false with adaptive corruption: a party that precommitted while honest may be corrupted later
  and then help a quorum for another value.

  What rule (b) needs about later states is true. Let S be a set of 2f+1 parties whose share of
  the binding (r, v) the adversary holds in a state, where a share leaves an honest party only
  with its precommit of v in round r or after it has decided v. So every party in S is
  corrupted, or has precommitted (r, v), or has decided v. Then every decision recorded in that
  state or in any later state is for v.

  The reason: each of the three conditions, once true of a party, stays true, so S satisfies
  the hypothesis in every later state as well. In such a state, if a party of S has decided v,
  agreement gives the claim. Otherwise at most f parties of S are corrupted there, so more than
  f parties of S are honest there and have precommitted (r, v), and \<open>tm_locking\<close> applies to
  that state.
\<close>

lemma later_mono:
  "execution.later (tstep f b) st st' \<Longrightarrow> corr st \<subseteq> corr st' \<and> precommits st \<subseteq> precommits st'
    \<and> (\<forall>i x. dec (ps st i) = Some x \<longrightarrow> dec (ps st' i) = Some x)"
proof (erule execution.later.induct)
  fix st :: "'v tstate"
  show "corr st \<subseteq> corr st \<and> precommits st \<subseteq> precommits st
    \<and> (\<forall>i x. dec (ps st i) = Some x \<longrightarrow> dec (ps st i) = Some x)" by simp
next
  fix st st' st'' :: "'v tstate" and e
  assume "corr st \<subseteq> corr st' \<and> precommits st \<subseteq> precommits st'
    \<and> (\<forall>i x. dec (ps st i) = Some x \<longrightarrow> dec (ps st' i) = Some x)"
    and s: "tstep f b st' e = Some st''"
  then show "corr st \<subseteq> corr st'' \<and> precommits st \<subseteq> precommits st''
    \<and> (\<forall>i x. dec (ps st i) = Some x \<longrightarrow> dec (ps st'' i) = Some x)"
    using step_mono[OF s] by blast
qed

theorem tm_exposed_binding_cannot_lose:
  assumes "reach st"
    and S: "S \<subseteq> {..<n}" "2 * f + 1 \<le> card S"
    and held: "\<And>j. j \<in> S \<Longrightarrow> j \<in> corr st \<or> (j, r, Some v) \<in> precommits st \<or> (\<exists>r''. dec (ps st j) = Some (r'', v))"
    and later: "execution.later (tstep f False) st st'"
    and d: "dec (ps st' q) = Some (r', w)"
  shows "w = v"
proof -
  have R: "reach st'" using later assms(1) by (rule execution.reach_later)
  have held': "j \<in> corr st' \<or> (j, r, Some v) \<in> precommits st' \<or> (\<exists>r''. dec (ps st' j) = Some (r'', v))" if "j \<in> S" for j
    using held[OF that] later_mono[OF later] by blast
  show ?thesis
  proof (cases "\<exists>j\<in>S. \<exists>r''. dec (ps st' j) = Some (r'', v)")
    case True
    then obtain j r'' where "dec (ps st' j) = Some (r'', v)" by blast
    then show ?thesis using tm_agreement[OF R _ d] by blast
  next
    case False
    have c: "inv_corr st'" using reach_Inv[OF R] by (simp add: Inv_def)
    let ?L = "{p. p < n \<and> p \<notin> corr st' \<and> (p, r, Some v) \<in> precommits st'}"
    have "S - corr st' \<subseteq> ?L"
    proof
      fix j assume j: "j \<in> S - corr st'"
      then have "j < n" using S(1) by auto
      moreover have "(j, r, Some v) \<in> precommits st'" using held'[of j] j False by blast
      ultimately show "j \<in> ?L" using j by simp
    qed
    then have "card (S - corr st') \<le> card ?L" by (intro card_mono) simp_all
    moreover have "f + 1 \<le> card (S - corr st')" using c S by (rule honest_part)
    ultimately have L: "f < card ?L" by linarith
    show ?thesis using R L d by (rule tm_locking)
  qed
qed

text \<open>The hypothesis with the sets written out: the adversary holds the shares of the corrupted
  parties and of every party that has precommitted (r, v).\<close>

corollary tm_exposed_precommits_cannot_lose:
  assumes "reach st"
    and "2 * f + 1 \<le> card {j. j < n \<and> (j \<in> corr st \<or> (j, r, Some v) \<in> precommits st)}"
    and "execution.later (tstep f False) st st'"
    and "dec (ps st' q) = Some (r', w)"
  shows "w = v"
  by (rule tm_exposed_binding_cannot_lose[OF assms(1) _ assms(2) _ assms(3,4)]) auto

end

section \<open>The counterexample: a share bound to the value but not to the round\<close>

text \<open>
  f = 1, parties 0, 1, 2 honest, party 3 Byzantine; values u = False and w = True. Six rounds,
  as in L19's tendermint_six_rounds.py: the Byzantine party supplies every proposal, prevotes
  the proposed value once per round, and precommits only to complete the decision of w.
  Every step runs under the strict guards.
\<close>

fun run :: "nat \<Rightarrow> bool \<Rightarrow> 'v tstate \<Rightarrow> 'v event list \<Rightarrow> 'v tstate option" where
  "run f b st [] = Some st"
| "run f b st (e # es) = (case tstep f b st e of None \<Rightarrow> None | Some st' \<Rightarrow> run f b st' es)"

lemma run_reach:
  "\<lbrakk> execution.reach tinit (tstep f False) st; run f b st es = Some st' \<rbrakk> \<Longrightarrow> execution.reach tinit (tstep f False) st'"
proof (induction es arbitrary: st)
  case (Cons e es)
  then obtain st1 where s1: "tstep f b st e = Some st1" and r: "run f b st1 es = Some st'"
    by (auto split: option.split_asm)
  have "tstep f False st e = Some st1" using s1 by (cases b) (auto dest: strict_step)
  then show ?case using Cons.IH[OF _ r] Cons.prems(1) by (blast intro: execution.reach_step)
qed simp

definition next_all :: "nat \<Rightarrow> bool event list" where
  "next_all r = [NextRound 0 (Suc r), NextRound 1 (Suc r), NextRound 2 (Suc r)]"

definition six_rounds :: "bool event list" where
  "six_rounds = [Corrupt 3,
     \<comment> \<open>round 0: u; parties 0 and 1 prevote it, party 0 sees the 2f+1 prevotes and locks u\<close>
     Prevote 0 False None, Prevote 1 False None, PrevoteNil 2, ByzPrevote 3 0 (Some False),
     Precommit 0 False, PrecommitNil 1, PrecommitNil 2] @ next_all 0 @
    \<comment> \<open>round 1: w, valid round none; parties 1 and 2 prevote it, nobody sees the prevotes in time\<close>
    [PrevoteNil 0, Prevote 1 True None, Prevote 2 True None, ByzPrevote 3 1 (Some True),
     PrecommitNil 0, PrecommitNil 1, PrecommitNil 2] @ next_all 1 @
    \<comment> \<open>round 2: u, valid round 0; party 1 locks u\<close>
    [Prevote 0 False (Some 0), Prevote 1 False (Some 0), PrevoteNil 2, ByzPrevote 3 2 (Some False),
     PrecommitNil 0, Precommit 1 False, PrecommitNil 2] @ next_all 2 @
    \<comment> \<open>round 3: w, valid round 1; party 0 (locked in round 0) and party 2 prevote it, unseen\<close>
    [Prevote 0 True (Some 1), PrevoteNil 1, Prevote 2 True (Some 1), ByzPrevote 3 3 (Some True),
     PrecommitNil 0, PrecommitNil 1, PrecommitNil 2] @ next_all 3 @
    \<comment> \<open>round 4: u, valid round 2; party 2 sees the prevotes and locks u\<close>
    [Prevote 0 False (Some 2), Prevote 1 False (Some 2), PrevoteNil 2, ByzPrevote 3 4 (Some False),
     PrecommitNil 0, PrecommitNil 1, Precommit 2 False] @ next_all 4 @
    \<comment> \<open>round 5: w, valid round 3; parties 0 and 1 prevote and precommit it; party 3 completes\<close>
    [Prevote 0 True (Some 3), Prevote 1 True (Some 3), PrevoteNil 2, ByzPrevote 3 5 (Some True),
     Precommit 0 True, Precommit 1 True, PrecommitNil 2, ByzPrecommit 3 5 (Some True),
     Decide 0 5 True]"

definition six_final :: "bool tstate" where
  "six_final = the (run 1 True tinit six_rounds)"

lemma six_some: "\<not> Option.is_none (run 1 True (tinit :: bool tstate) six_rounds)"
  by code_simp

lemma six_runs: "run 1 True (tinit :: bool tstate) six_rounds = Some six_final"
  unfolding six_final_def using six_some by (cases "run 1 True (tinit :: bool tstate) six_rounds") auto

lemma six_facts:
  "corr six_final = {3}"
  "dec (ps six_final 0) = Some (5, True)"
  "(0, 0, Some False) \<in> precommits six_final"
  "(1, 2, Some False) \<in> precommits six_final"
  "(2, 4, Some False) \<in> precommits six_final"
  by code_simp+

lemma six_reach: "execution.reach tinit (tstep 1 False) six_final"
  using run_reach[OF execution.reach_init six_runs] .

text \<open>In a reachable state, an honest party has decided w, and every honest party has sent a
  precommit for u in some round. If the share for (height, u) rides on the precommit without
  the round in its binding, the adversary holds all n shares of the key of the losing value.\<close>

theorem round_free_binding_exposes_all:
  "\<exists>st :: bool tstate. execution.reach tinit (tstep 1 False) st
     \<and> card (corr st) = 1
     \<and> (\<exists>i r. i < 4 \<and> i \<notin> corr st \<and> dec (ps st i) = Some (r, True))
     \<and> (\<forall>j < 4. j \<notin> corr st \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits st))
     \<and> {j. j < 4 \<and> (j \<in> corr st \<or> (\<exists>r. (j, r, Some False) \<in> precommits st))} = {..<4}"
proof (intro exI[of _ six_final] conjI)
  show "execution.reach tinit (tstep 1 False) six_final" by (rule six_reach)
  show "card (corr six_final) = 1" by (simp add: six_facts)
  show "\<exists>i r. i < 4 \<and> i \<notin> corr six_final \<and> dec (ps six_final i) = Some (r, True)"
    by (intro exI[of _ 0] exI[of _ 5]) (simp add: six_facts)
  have each: "\<exists>r. (j, r, Some False) \<in> precommits six_final" if "j < 3" for j :: nat
  proof -
    from that consider "j = 0" | "j = 1" | "j = 2" by linarith
    then show ?thesis using six_facts(3-5) by cases blast+
  qed
  show "\<forall>j<4. j \<notin> corr six_final \<longrightarrow> (\<exists>r. (j, r, Some False) \<in> precommits six_final)"
  proof (intro allI impI)
    fix j :: nat assume "j < 4" "j \<notin> corr six_final"
    then have "j < 3" by (simp add: six_facts)
    then show "\<exists>r. (j, r, Some False) \<in> precommits six_final" by (rule each)
  qed
  show "{j. j < 4 \<and> (j \<in> corr six_final \<or> (\<exists>r. (j, r, Some False) \<in> precommits six_final))} = {..<4}"
  proof (intro set_eqI iffI)
    fix j assume "j \<in> {..<4::nat}"
    then have "j < 3 \<or> j = 3" by auto
    then show "j \<in> {j. j < 4 \<and> (j \<in> corr six_final \<or> (\<exists>r. (j, r, Some False) \<in> precommits six_final))}"
      using each by (auto simp add: six_facts)
  qed auto
qed

text \<open>Hence the locking property of rule (b) fails when the binding leaves out the round:
  with lvoted = "some precommit for the value", all 2f+1 = 3 honest parties have a locked vote
  for u while w is decided.\<close>

corollary round_free_binding_not_locking:
  "\<not> (\<forall>(st :: bool tstate) v w i r. execution.reach tinit (tstep 1 False) st
        \<longrightarrow> 1 < card {j. j < 4 \<and> j \<notin> corr st \<and> (\<exists>r. (j, r, Some v) \<in> precommits st)}
        \<longrightarrow> dec (ps st i) = Some (r, w) \<longrightarrow> w = v)"
proof
  assume a: "\<forall>(st :: bool tstate) v w i r. execution.reach tinit (tstep 1 False) st
        \<longrightarrow> 1 < card {j. j < 4 \<and> j \<notin> corr st \<and> (\<exists>r. (j, r, Some v) \<in> precommits st)}
        \<longrightarrow> dec (ps st i) = Some (r, w) \<longrightarrow> w = v"
  have "{0, 1, 2} \<subseteq> {j. j < 4 \<and> j \<notin> corr six_final \<and> (\<exists>r. (j, r, Some False) \<in> precommits six_final)}"
    using six_facts(3-5) by (auto simp add: six_facts(1))
  then have "card {0, 1, 2 :: nat} \<le> card {j. j < 4 \<and> j \<notin> corr six_final \<and> (\<exists>r. (j, r, Some False) \<in> precommits six_final)}"
    by (intro card_mono) auto
  then have "1 < card {j. j < 4 \<and> j \<notin> corr six_final \<and> (\<exists>r. (j, r, Some False) \<in> precommits six_final)}" by simp
  then have "True = False" using a six_reach six_facts(2) by blast
  then show False by simp
qed

text \<open>The round-bound binding in the same execution. In its final state the adversary holds
  three shares of the binding (round 5, w): its own and those of parties 0 and 1, which
  precommitted w in round 5. So the hypothesis of \<open>tm_exposed_binding_cannot_lose\<close> is met in a
  reachable state, and whatever the adversary does from there, every decision is w.\<close>

lemma six_round5:
  "(0, 5, Some True) \<in> precommits six_final"
  "(1, 5, Some True) \<in> precommits six_final"
  by code_simp+

corollary six_w_cannot_lose:
  assumes "execution.later (tstep 1 False) six_final st'" "dec (ps st' q) = Some (r', w)"
  shows "w = True"
proof (rule tm_exposed_binding_cannot_lose[where f = 1 and S = "{0, 1, 3}" and r = 5, OF six_reach _ _ _ assms])
  show "j \<in> corr six_final \<or> (j, 5, Some True) \<in> precommits six_final \<or> (\<exists>r''. dec (ps six_final j) = Some (r'', True))"
    if "j \<in> {0, 1, 3}" for j :: nat
    using that six_round5 by (auto simp add: six_facts(1))
qed simp_all

end
