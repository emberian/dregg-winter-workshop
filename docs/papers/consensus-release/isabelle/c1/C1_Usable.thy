theory C1_Usable
  imports
    Consensus_Coupling.Consensus_Coupling
    Consensus_Release_Libs.Libs
begin

text \<open>
  Machine-checked foundations for the three protocol and proof upgrades of C1 v2
  (docs/c1/v2/usable.md, docs/reeval/lattice-tier.md sections 1 to 3):

  1. Arbitrary-board safety via a pre-\<omega> quorum Lock (guard G6, Theorem B(1-4)):
     Without consensus agreement on an external board, showing two honest seats different
     identities id_1 \<noteq> id_2 for one pool \<sigma> before \<omega> exposes two syndromes w_1, w_2
     and reveals p_3 = (w_1 - w_2)/(h_1 - h_2). Requiring n - f matching durable Locks keyed
     by pool \<sigma>, assignment number u < Q, and (request, attempt) before any honest seat emits \<omega>
     forces at most one syndrome tuple per pool, prevents any pad from touching two pools, and
     enforces the release budget Q on every forked or reverting board under adaptive corruption.

  2. Approve-time gate incarnation advance (Rule 1, closing stealth partial-pad extraction):
     Advancing a gate's incarnation counter k at board approval rather than visible completion
     ensures that even if a corrupt claimant extracts f + 1 honest shares quietly and withholds
     completion, incarnation (gate, k) is permanently consumed and every subsequent approved
     claim receives a strictly higher incarnation k' > k.

  3. Erasure-free adaptive dealer simulation via exchangeability (Lemma X):
     Over any abelian group 'g and any distribution \<Phi> :: 'g pmf (including discrete Gaussians
     on \<int>^N), if the protocol's public transcript depends on m honestly dealt qualified fresh
     parts (\<phi>_i)_{i \<in> A} only through their aggregate sum S = (\<Sum>i\<in>A. \<phi>_i), then any adaptive
     adversary making k \<le> card A - r corruptions (r \<ge> 1) sees the exact same joint distribution
     when answered lazily with k pre-sampled draws v_1, ..., v_k \<sim> \<Phi> while U \<sim> \<Phi>^{\<otimes> r} remains
     unrevealed (S = U + \<Sum> v_t), requiring zero randomness erasure.
\<close>

section \<open>Quorum intersection\<close>

lemma quorum_inter_gen:
  assumes A: "A \<subseteq> {..<n}" and B: "B \<subseteq> {..<n}"
    and cA: "qa \<le> card A" and cB: "qb \<le> card B" and q: "n + k \<le> qa + qb"
  shows "k \<le> card (A \<inter> B)"
proof -
  have fA: "finite A" and fB: "finite B" using A B by (auto intro: finite_subset)
  have "card (A \<union> B) \<le> card {..<n}" by (rule card_mono) (use A B in auto)
  then have "card (A \<union> B) \<le> n" by simp
  moreover have "card A + card B = card (A \<union> B) + card (A \<inter> B)"
    using fA fB by (rule card_Un_Int)
  ultimately show ?thesis using q cA cB by linarith
qed

section \<open>1. Arbitrary-board safety with pre-\<omega> quorum Lock (G6, Theorem B)\<close>

type_synonym ('ra, 'rec, 'id) lock_tup = "nat \<times> nat \<times> 'ra \<times> 'rec \<times> 'id"

record ('ra, 'rec, 'id, 'w, 'd) bstate =
  bcorr  :: "nat set"
  lpool  :: "nat \<Rightarrow> nat \<Rightarrow> ('ra, 'rec, 'id) lock_tup option"
  lnum   :: "nat \<Rightarrow> nat \<Rightarrow> ('ra, 'rec, 'id) lock_tup option"
  latt   :: "nat \<Rightarrow> 'ra \<Rightarrow> ('ra, 'rec, 'id) lock_tup option"
  epool  :: "nat \<Rightarrow> nat \<Rightarrow> 'd option"
  hlocks :: "(nat \<times> ('ra, 'rec, 'id) lock_tup) set"
  locks  :: "(nat \<times> ('ra, 'rec, 'id) lock_tup) set"
  homega :: "(nat \<times> ('ra, 'rec, 'id) lock_tup) set"
  omega  :: "(nat \<times> ('ra, 'rec, 'id) lock_tup) set"
  hecho  :: "(nat \<times> nat \<times> 'd) set"
  echo   :: "(nat \<times> nat \<times> 'd) set"
  hrel   :: "(nat \<times> ('ra, 'rec, 'id) lock_tup \<times> 'w) set"
  rel    :: "(nat \<times> ('ra, 'rec, 'id) lock_tup \<times> 'w) set"

datatype ('ra, 'rec, 'id, 'w, 'd) bevent =
    Corrupt nat
  | SignLock nat "('ra, 'rec, 'id) lock_tup"
  | SendOmega nat "('ra, 'rec, 'id) lock_tup" "nat set"
  | SignEcho nat "('ra, 'rec, 'id) lock_tup" 'w "nat set" "nat set"
  | SendRel nat "('ra, 'rec, 'id) lock_tup" 'w "nat set" "nat set"
  | ByzLock nat "('ra, 'rec, 'id) lock_tup"
  | ByzOmega nat "('ra, 'rec, 'id) lock_tup"
  | ByzEcho nat nat 'd
  | ByzRel nat "('ra, 'rec, 'id) lock_tup" 'w

locale c1_board =
  fixes n f Q lq eq :: nat
    and dig :: "('ra, 'rec, 'id) lock_tup \<Rightarrow> 'w \<Rightarrow> 'd"
  assumes size: "3 * f + 1 \<le> n"
    and lq_quorum: "n + f + 1 \<le> 2 * lq"
    and eq_quorum: "n + f + 1 \<le> 2 * eq"
begin

definition lquorum :: "('ra, 'rec, 'id, 'w, 'd) bstate \<Rightarrow> ('ra, 'rec, 'id) lock_tup \<Rightarrow> nat set \<Rightarrow> bool" where
  "lquorum st tup L \<longleftrightarrow> L \<subseteq> {..<n} \<and> lq \<le> card L \<and> (\<forall>j\<in>L. (j, tup) \<in> locks st)"

definition bwcert :: "('ra, 'rec, 'id, 'w, 'd) bstate \<Rightarrow> ('ra, 'rec, 'id) lock_tup \<Rightarrow> nat set \<Rightarrow> bool" where
  "bwcert st tup S \<longleftrightarrow> S \<subseteq> {..<n} \<and> 2 * f + 1 \<le> card S \<and> (\<forall>j\<in>S. (j, tup) \<in> omega st)"

definition bequorum :: "('ra, 'rec, 'id, 'w, 'd) bstate \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> nat set \<Rightarrow> bool" where
  "bequorum st p d E \<longleftrightarrow> E \<subseteq> {..<n} \<and> eq \<le> card E \<and> (\<forall>j\<in>E. (j, p, d) \<in> echo st)"

definition lock_free :: "('ra, 'rec, 'id, 'w, 'd) bstate \<Rightarrow> nat \<Rightarrow> ('ra, 'rec, 'id) lock_tup \<Rightarrow> bool" where
  "lock_free st i tup \<longleftrightarrow>
     (case tup of (p, u, ra, rec, ident) \<Rightarrow>
        u < Q
        \<and> (lpool st i p = None \<or> lpool st i p = Some tup)
        \<and> (lnum st i u = None \<or> lnum st i u = Some tup)
        \<and> (latt st i ra = None \<or> latt st i ra = Some tup))"

definition binit :: "('ra, 'rec, 'id, 'w, 'd) bstate" where
  "binit = \<lparr>bcorr = {}, lpool = (\<lambda>_ _. None), lnum = (\<lambda>_ _. None), latt = (\<lambda>_ _. None),
            epool = (\<lambda>_ _. None), hlocks = {}, locks = {}, homega = {}, omega = {},
            hecho = {}, echo = {}, hrel = {}, rel = {}\<rparr>"

fun bstep :: "('ra, 'rec, 'id, 'w, 'd) bstate \<Rightarrow> ('ra, 'rec, 'id, 'w, 'd) bevent
              \<Rightarrow> ('ra, 'rec, 'id, 'w, 'd) bstate option" where
  "bstep st (Corrupt j) =
    (if j < n \<and> card (insert j (bcorr st)) \<le> f
     then Some (st\<lparr>bcorr := insert j (bcorr st)\<rparr>) else None)"
| "bstep st (SignLock i tup) =
    (case tup of (p, u, ra, rec, ident) \<Rightarrow>
      if i < n \<and> i \<notin> bcorr st \<and> lock_free st i tup
      then Some (st\<lparr>lpool := (lpool st)(i := (lpool st i)(p := Some tup)),
                    lnum  := (lnum st)(i := (lnum st i)(u := Some tup)),
                    latt  := (latt st)(i := (latt st i)(ra := Some tup)),
                    hlocks := insert (i, tup) (hlocks st),
                    locks  := insert (i, tup) (locks st)\<rparr>)
      else None)"
| "bstep st (SendOmega i tup L) =
    (if i < n \<and> i \<notin> bcorr st \<and> lquorum st tup L
     then Some (st\<lparr>homega := insert (i, tup) (homega st),
                   omega  := insert (i, tup) (omega st)\<rparr>)
     else None)"
| "bstep st (SignEcho i tup w L S) =
    (case tup of (p, u, ra, rec, ident) \<Rightarrow>
      if i < n \<and> i \<notin> bcorr st \<and> lquorum st tup L \<and> bwcert st tup S \<and> epool st i p = None
      then Some (st\<lparr>epool := (epool st)(i := (epool st i)(p := Some (dig tup w))),
                    hecho := insert (i, p, dig tup w) (hecho st),
                    echo  := insert (i, p, dig tup w) (echo st)\<rparr>)
      else None)"
| "bstep st (SendRel i tup w L E) =
    (case tup of (p, u, ra, rec, ident) \<Rightarrow>
      if i < n \<and> i \<notin> bcorr st \<and> lquorum st tup L \<and> bequorum st p (dig tup w) E
      then Some (st\<lparr>hrel := insert (i, tup, w) (hrel st),
                    rel  := insert (i, tup, w) (rel st)\<rparr>)
      else None)"
| "bstep st (ByzLock j tup) =
    (if j \<in> bcorr st then Some (st\<lparr>locks := insert (j, tup) (locks st)\<rparr>) else None)"
| "bstep st (ByzOmega j tup) =
    (if j \<in> bcorr st then Some (st\<lparr>omega := insert (j, tup) (omega st)\<rparr>) else None)"
| "bstep st (ByzEcho j p d) =
    (if j \<in> bcorr st then Some (st\<lparr>echo := insert (j, p, d) (echo st)\<rparr>) else None)"
| "bstep st (ByzRel j tup w) =
    (if j \<in> bcorr st then Some (st\<lparr>rel := insert (j, tup, w) (rel st)\<rparr>) else None)"

sublocale bsys: execution binit bstep .

lemma bcorr_mono:
  "bstep st e = Some st' \<Longrightarrow> j \<in> bcorr st \<Longrightarrow> j \<in> bcorr st'"
  by (cases e) (auto split: if_splits prod.splits)

lemma bcorr_inv:
  "bsys.reach st \<Longrightarrow> bcorr st \<subseteq> {..<n} \<and> card (bcorr st) \<le> f"
proof (induction rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  then show ?case by (cases e) (auto split: if_splits prod.splits)
qed

lemma finite_bcorr: "bsys.reach st \<Longrightarrow> finite (bcorr st)"
  using bcorr_inv[of st] by (auto intro: finite_subset)

lemma honest_in_set:
  assumes r: "bsys.reach st" and c: "f < card A"
  shows "\<exists>k\<in>A. k \<notin> bcorr st"
proof (rule ccontr)
  assume "\<not> (\<exists>k\<in>A. k \<notin> bcorr st)"
  then have "A \<subseteq> bcorr st" by blast
  then have "card A \<le> card (bcorr st)" by (rule card_mono[OF finite_bcorr[OF r]])
  then show False using c bcorr_inv[OF r] by linarith
qed

lemma lpool_keeps:
  "bstep st e = Some st' \<Longrightarrow> lpool st i p = Some tup \<Longrightarrow> lpool st' i p = Some tup"
  by (cases e) (auto simp add: lock_free_def split: if_splits prod.splits)

lemma lnum_keeps:
  "bstep st e = Some st' \<Longrightarrow> lnum st i u = Some tup \<Longrightarrow> lnum st' i u = Some tup"
  by (cases e) (auto simp add: lock_free_def split: if_splits prod.splits)

lemma latt_keeps:
  "bstep st e = Some st' \<Longrightarrow> latt st i ra = Some tup \<Longrightarrow> latt st' i ra = Some tup"
  by (cases e) (auto simp add: lock_free_def split: if_splits prod.splits)

lemma epool_keeps:
  "bstep st e = Some st' \<Longrightarrow> epool st i p = Some d \<Longrightarrow> epool st' i p = Some d"
  by (cases e) (auto split: if_splits prod.splits)

lemma hlocks_inv:
  "bsys.reach st \<Longrightarrow> (i, (p, u, ra, rec, ident)) \<in> hlocks st \<Longrightarrow>
     u < Q
     \<and> lpool st i p = Some (p, u, ra, rec, ident)
     \<and> lnum st i u = Some (p, u, ra, rec, ident)
     \<and> latt st i ra = Some (p, u, ra, rec, ident)"
proof (induction arbitrary: i p u ra rec ident rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  let ?tup = "(p, u, ra, rec, ident)"
  show ?case
  proof (cases "(i, ?tup) \<in> hlocks st")
    case True
    from reach_step.IH[OF True]
      lpool_keeps[OF reach_step.hyps(2), of i p ?tup]
      lnum_keeps[OF reach_step.hyps(2), of i u ?tup]
      latt_keeps[OF reach_step.hyps(2), of i ra ?tup]
    show ?thesis by simp
  next
    case False
    with reach_step.hyps(2) reach_step.prems show ?thesis
      by (cases e) (auto simp add: lock_free_def split: if_splits prod.splits)
  qed
qed

lemma locks_inv:
  "bsys.reach st \<Longrightarrow> (j, tup) \<in> locks st \<Longrightarrow> (j, tup) \<in> hlocks st \<or> j \<in> bcorr st"
proof (induction arbitrary: j tup rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(j, tup) \<in> locks st")
    case True
    have hm: "(j, tup) \<in> hlocks st \<Longrightarrow> (j, tup) \<in> hlocks st'"
      using reach_step.hyps(2) by (cases e) (auto split: if_splits prod.splits)
    from reach_step.IH[OF True] hm bcorr_mono[OF reach_step.hyps(2)] show ?thesis by blast
  next
    case False
    with reach_step.hyps(2) reach_step.prems bcorr_mono[OF reach_step.hyps(2)] show ?thesis
      by (cases e) (auto split: if_splits prod.splits)
  qed
qed

lemma lquorum_mono:
  "bstep st e = Some st' \<Longrightarrow> lquorum st tup L \<Longrightarrow> lquorum st' tup L"
  by (cases e) (auto simp add: lquorum_def split: if_splits prod.splits)

lemma homega_quorum:
  "bsys.reach st \<Longrightarrow> (i, tup) \<in> homega st \<Longrightarrow> \<exists>L. lquorum st tup L"
proof (induction arbitrary: i tup rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(i, tup) \<in> homega st")
    case True
    from reach_step.IH[OF True] lquorum_mono[OF reach_step.hyps(2)] show ?thesis by blast
  next
    case False
    with reach_step.hyps(2) reach_step.prems have "\<exists>L. lquorum st tup L"
      by (cases e) (auto split: if_splits prod.splits)
    then show ?thesis using lquorum_mono[OF reach_step.hyps(2)] by blast
  qed
qed

lemma hecho_inv:
  "bsys.reach st \<Longrightarrow> (i, p, d) \<in> hecho st \<Longrightarrow> epool st i p = Some d"
proof (induction arbitrary: i p d rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(i, p, d) \<in> hecho st")
    case True
    from epool_keeps[OF reach_step.hyps(2) reach_step.IH[OF True]] show ?thesis .
  next
    case False
    with reach_step.hyps(2) reach_step.prems show ?thesis
      by (cases e) (auto split: if_splits prod.splits)
  qed
qed

lemma echo_inv:
  "bsys.reach st \<Longrightarrow> (j, p, d) \<in> echo st \<Longrightarrow> (j, p, d) \<in> hecho st \<or> j \<in> bcorr st"
proof (induction arbitrary: j p d rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(j, p, d) \<in> echo st")
    case True
    have hm: "(j, p, d) \<in> hecho st \<Longrightarrow> (j, p, d) \<in> hecho st'"
      using reach_step.hyps(2) by (cases e) (auto split: if_splits prod.splits)
    from reach_step.IH[OF True] hm bcorr_mono[OF reach_step.hyps(2)] show ?thesis by blast
  next
    case False
    with reach_step.hyps(2) reach_step.prems bcorr_mono[OF reach_step.hyps(2)] show ?thesis
      by (cases e) (auto split: if_splits prod.splits)
  qed
qed

lemma bequorum_mono:
  "bstep st e = Some st' \<Longrightarrow> bequorum st p d E \<Longrightarrow> bequorum st' p d E"
  by (cases e) (auto simp add: bequorum_def split: if_splits prod.splits)

lemma hrel_quorums:
  "bsys.reach st \<Longrightarrow> (i, tup, w) \<in> hrel st \<Longrightarrow>
     (\<exists>L. lquorum st tup L) \<and> (\<exists>E. bequorum st (fst tup) (dig tup w) E)"
proof (induction arbitrary: i tup w rule: bsys.reach.induct)
  case reach_init
  then show ?case by (simp add: binit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases "(i, tup, w) \<in> hrel st")
    case True
    from reach_step.IH[OF True]
      lquorum_mono[OF reach_step.hyps(2)]
      bequorum_mono[OF reach_step.hyps(2)]
    show ?thesis by blast
  next
    case False
    with reach_step.hyps(2) reach_step.prems
    have "(\<exists>L. lquorum st tup L) \<and> (\<exists>E. bequorum st (fst tup) (dig tup w) E)"
      by (cases e) (auto split: if_splits prod.splits)
    with lquorum_mono[OF reach_step.hyps(2)] bequorum_mono[OF reach_step.hyps(2)]
    show ?thesis by blast
  qed
qed

theorem lock_quorum_unique:
  assumes r: "bsys.reach st"
    and L1: "lquorum st (p1, u1, ra1, rec1, id1) A"
    and L2: "lquorum st (p2, u2, ra2, rec2, id2) B"
    and key_match: "p1 = p2 \<or> u1 = u2 \<or> ra1 = ra2"
  shows "(p1, u1, ra1, rec1, id1) = (p2, u2, ra2, rec2, id2)" and "u1 < Q"
proof -
  have sA: "A \<subseteq> {..<n}" and sB: "B \<subseteq> {..<n}"
    and cA: "lq \<le> card A" and cB: "lq \<le> card B"
    using L1 L2 by (auto simp add: lquorum_def)
  have "f + 1 \<le> card (A \<inter> B)"
    by (rule quorum_inter_gen[OF sA sB cA cB]) (use lq_quorum in linarith)
  then have "f < card (A \<inter> B)" by simp
  from honest_in_set[OF r this] obtain k where k: "k \<in> A \<inter> B" "k \<notin> bcorr st" by blast
  have k1: "(k, (p1, u1, ra1, rec1, id1)) \<in> locks st"
   and k2: "(k, (p2, u2, ra2, rec2, id2)) \<in> locks st"
    using L1 L2 k(1) by (auto simp add: lquorum_def)
  from locks_inv[OF r k1] locks_inv[OF r k2] k(2)
  have h1: "(k, (p1, u1, ra1, rec1, id1)) \<in> hlocks st"
   and h2: "(k, (p2, u2, ra2, rec2, id2)) \<in> hlocks st"
    by auto
  from hlocks_inv[OF r h1] hlocks_inv[OF r h2] key_match
  show "(p1, u1, ra1, rec1, id1) = (p2, u2, ra2, rec2, id2)" and "u1 < Q"
    by auto
qed

theorem lock_quorum_unique_syndrome:
  assumes r: "bsys.reach st"
    and a: "(i, (p, u1, ra1, rec1, id1)) \<in> homega st"
    and b: "(j, (p, u2, ra2, rec2, id2)) \<in> homega st"
  shows "u1 = u2 \<and> ra1 = ra2 \<and> rec1 = rec2 \<and> id1 = id2"
proof -
  from homega_quorum[OF r a] obtain L1 where L1: "lquorum st (p, u1, ra1, rec1, id1) L1" by blast
  from homega_quorum[OF r b] obtain L2 where L2: "lquorum st (p, u2, ra2, rec2, id2) L2" by blast
  from lock_quorum_unique(1)[OF r L1 L2] show ?thesis by simp
qed

theorem no_pad_on_two_pools:
  assumes r: "bsys.reach st"
    and a: "(i, (p1, u1, ra, rec1, id1), w1) \<in> hrel st"
    and b: "(j, (p2, u2, ra, rec2, id2), w2) \<in> hrel st"
    and cf: "\<And>tup w w'. dig tup w = dig tup w' \<Longrightarrow> w = w'"
  shows "p1 = p2 \<and> u1 = u2 \<and> rec1 = rec2 \<and> id1 = id2 \<and> w1 = w2"
proof -
  have q1: "(\<exists>L. lquorum st (p1, u1, ra, rec1, id1) L) \<and> (\<exists>E. bequorum st p1 (dig (p1, u1, ra, rec1, id1) w1) E)"
    using hrel_quorums[OF r a] by simp
  then obtain L1 E1
    where L1: "lquorum st (p1, u1, ra, rec1, id1) L1"
      and E1: "bequorum st p1 (dig (p1, u1, ra, rec1, id1) w1) E1" by blast
  have q2: "(\<exists>L. lquorum st (p2, u2, ra, rec2, id2) L) \<and> (\<exists>E. bequorum st p2 (dig (p2, u2, ra, rec2, id2) w2) E)"
    using hrel_quorums[OF r b] by simp
  then obtain L2 E2
    where L2: "lquorum st (p2, u2, ra, rec2, id2) L2"
      and E2: "bequorum st p2 (dig (p2, u2, ra, rec2, id2) w2) E2" by blast
  have tup_eq: "(p1, u1, ra, rec1, id1) = (p2, u2, ra, rec2, id2)"
    by (rule lock_quorum_unique(1)[OF r L1 L2]) simp
  then have p_eq: "p1 = p2" by simp
  have sE1: "E1 \<subseteq> {..<n}" and sE2: "E2 \<subseteq> {..<n}"
    and cE1: "eq \<le> card E1" and cE2: "eq \<le> card E2"
    using E1 E2 by (auto simp add: bequorum_def)
  have "f + 1 \<le> card (E1 \<inter> E2)"
    by (rule quorum_inter_gen[OF sE1 sE2 cE1 cE2]) (use eq_quorum in linarith)
  then have "f < card (E1 \<inter> E2)" by simp
  from honest_in_set[OF r this] obtain k where k: "k \<in> E1 \<inter> E2" "k \<notin> bcorr st" by blast
  have e1: "(k, p1, dig (p1, u1, ra, rec1, id1) w1) \<in> echo st"
   and e2: "(k, p1, dig (p2, u2, ra, rec2, id2) w2) \<in> echo st"
    using E1 E2 k(1) p_eq by (auto simp add: bequorum_def)
  from echo_inv[OF r e1] echo_inv[OF r e2] k(2)
  have he1: "(k, p1, dig (p1, u1, ra, rec1, id1) w1) \<in> hecho st"
   and he2: "(k, p1, dig (p2, u2, ra, rec2, id2) w2) \<in> hecho st"
    by auto
  from hecho_inv[OF r he1] hecho_inv[OF r he2]
  have "dig (p1, u1, ra, rec1, id1) w1 = dig (p2, u2, ra, rec2, id2) w2"
    by simp
  with tup_eq cf show ?thesis by auto
qed

theorem arbitrary_board_budget_bound:
  assumes r: "bsys.reach st"
  shows "card {p. \<exists>i u ra rec ident. (i, (p, u, ra, rec, ident)) \<in> homega st} \<le> Q"
proof -
  let ?P = "{p. \<exists>i u ra rec ident. (i, (p, u, ra, rec, ident)) \<in> homega st}"
  define num_of where "num_of p = (SOME u. \<exists>i ra rec ident. (i, (p, u, ra, rec, ident)) \<in> homega st)" for p
  have num_prop: "\<exists>i ra rec ident. (i, (p, num_of p, ra, rec, ident)) \<in> homega st" if "p \<in> ?P" for p
  proof -
    have "\<exists>u. \<exists>i ra rec ident. (i, (p, u, ra, rec, ident)) \<in> homega st" using that by blast
    then show ?thesis unfolding num_of_def by (rule someI_ex)
  qed
  have img: "num_of ` ?P \<subseteq> {..<Q}"
  proof
    fix u assume "u \<in> num_of ` ?P"
    then obtain p where p: "p \<in> ?P" and u: "u = num_of p" by (elim imageE)
    from num_prop[OF p] obtain i ra rec ident where h: "(i, (p, u, ra, rec, ident)) \<in> homega st"
      using u by auto
    from homega_quorum[OF r h] obtain L where L: "lquorum st (p, u, ra, rec, ident) L" by blast
    from lock_quorum_unique(2)[OF r L L] show "u \<in> {..<Q}" by simp
  qed
  have inj: "inj_on num_of ?P"
  proof (rule inj_onI)
    fix p1 p2 assume p1: "p1 \<in> ?P" and p2: "p2 \<in> ?P" and eq_u: "num_of p1 = num_of p2"
    from num_prop[OF p1] obtain i1 ra1 rec1 id1
      where h1: "(i1, (p1, num_of p1, ra1, rec1, id1)) \<in> homega st" by blast
    from num_prop[OF p2] obtain i2 ra2 rec2 id2
      where h2: "(i2, (p2, num_of p1, ra2, rec2, id2)) \<in> homega st" using eq_u by auto
    from homega_quorum[OF r h1] obtain L1 where L1: "lquorum st (p1, num_of p1, ra1, rec1, id1) L1" by blast
    from homega_quorum[OF r h2] obtain L2 where L2: "lquorum st (p2, num_of p1, ra2, rec2, id2) L2" by blast
    from lock_quorum_unique(1)[OF r L1 L2] show "p1 = p2" by simp
  qed
  have "card ?P = card (num_of ` ?P)" using inj by (simp add: card_image)
  also have "\<dots> \<le> card {..<Q}" by (rule card_mono[OF _ img]) simp
  finally show ?thesis by simp
qed

end

lemma c1_board_n_minus_f:
  assumes "3 * f + 1 \<le> N"
  shows "c1_board N f (N - f) (N - f)"
  by unfold_locales (use assms in arith)+

lemma c1_board_profiles:
  shows "c1_board 4 1 3 3 \<and> c1_board 100 33 67 67 \<and> c1_board 2000 666 1334 1334"
  using c1_board_n_minus_f[of 1 4] c1_board_n_minus_f[of 33 100] c1_board_n_minus_f[of 666 2000]
  by simp

context
  fixes ra :: 'ra and rec :: 'rec and ident :: 'id and w :: 'w
begin

interpretation B4: c1_board 4 1 8 3 3 "\<lambda>tup (w :: 'w). (tup, w)"
  using c1_board_n_minus_f[of 1 4] by simp

primrec brun where
  "brun st [] = Some st"
| "brun st (e # es) = (case B4.bstep st e of None \<Rightarrow> None | Some st' \<Rightarrow> brun st' es)"

lemma breach_brun: "B4.bsys.reach st \<Longrightarrow> brun st es = Some st' \<Longrightarrow> B4.bsys.reach st'"
proof (induction es arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  from Cons.prems(2) obtain st1 where a: "B4.bstep st e = Some st1" and b: "brun st1 es = Some st'"
    by (auto split: option.splits)
  have "B4.bsys.reach st1" by (rule B4.bsys.reach_step[OF Cons.prems(1) a])
  then show ?case using b by (rule Cons.IH)
qed

lemma board_release_reachable:
  "\<exists>st. B4.bsys.reach st \<and> (1, (0, 0, ra, rec, ident), w) \<in> hrel st"
proof -
  have ax: "c1_board 4 (Suc 0) 3 3" using c1_board_n_minus_f[of 1 4] by simp
  let ?t = "(0 :: nat, 0 :: nat, ra, rec, ident)"
  let ?T = "{1, 2, 3} :: nat set"
  let ?es = "[SignLock 1 ?t, SignLock 2 ?t, SignLock 3 ?t,
              SendOmega 1 ?t ?T, SendOmega 2 ?t ?T, SendOmega 3 ?t ?T,
              SignEcho 1 ?t w ?T ?T, SignEcho 2 ?t w ?T ?T, SignEcho 3 ?t w ?T ?T,
              SendRel 1 ?t w ?T ?T]"
  have "\<exists>st. brun B4.binit ?es = Some st \<and> (1, ?t, w) \<in> hrel st"
    by (simp add: c1_board.binit_def[OF ax] c1_board.bstep.simps[OF ax]
                  c1_board.lock_free_def[OF ax] c1_board.lquorum_def[OF ax]
                  c1_board.bwcert_def[OF ax] c1_board.bequorum_def[OF ax])
  then obtain st where st: "brun B4.binit ?es = Some st" "(1, ?t, w) \<in> hrel st" by blast
  have "B4.bsys.reach st" by (rule breach_brun[OF B4.bsys.reach_init st(1)])
  then show ?thesis using st(2) by blast
qed

end

section \<open>2. Approve-time gate incarnation advance (Rule 1)\<close>

record ('gate, 'claim) gstate =
  next_inc   :: "'gate \<Rightarrow> nat"
  gapproved  :: "'gate \<times> nat \<Rightarrow> 'claim option"
  gshares    :: "(nat \<times> 'gate \<times> nat \<times> 'claim) set"
  gcompleted :: "'claim set"

datatype ('gate, 'claim) gevent =
    ApproveClaim 'gate nat 'claim
  | EmitShare nat 'gate nat 'claim
  | CompleteClaim 'claim

definition ginit :: "('gate, 'claim) gstate" where
  "ginit = \<lparr>next_inc = (\<lambda>_. 0), gapproved = (\<lambda>_. None), gshares = {}, gcompleted = {}\<rparr>"

fun gstep :: "('gate, 'claim) gstate \<Rightarrow> ('gate, 'claim) gevent \<Rightarrow> ('gate, 'claim) gstate option" where
  "gstep st (ApproveClaim g k c) =
    (if k = next_inc st g \<and> gapproved st (g, k) = None
     then Some (st\<lparr>next_inc := (next_inc st)(g := Suc k),
                   gapproved := (gapproved st)((g, k) := Some c)\<rparr>)
     else None)"
| "gstep st (EmitShare i g k c) =
    (if gapproved st (g, k) = Some c
     then Some (st\<lparr>gshares := insert (i, g, k, c) (gshares st)\<rparr>)
     else None)"
| "gstep st (CompleteClaim c) =
    Some (st\<lparr>gcompleted := insert c (gcompleted st)\<rparr>)"

interpretation gsys: execution ginit gstep .

lemma gapproved_inv:
  "gsys.reach st \<Longrightarrow>
     (\<forall>g k c. gapproved st (g, k) = Some c \<longrightarrow> k < next_inc st g)
   \<and> (\<forall>g k. next_inc st g \<le> k \<longrightarrow> gapproved st (g, k) = None)
   \<and> (\<forall>i g k c. (i, g, k, c) \<in> gshares st \<longrightarrow> gapproved st (g, k) = Some c)"
proof (induction rule: gsys.reach.induct)
  case reach_init
  then show ?case by (simp add: ginit_def)
next
  case (reach_step st e st')
  show ?case
  proof (cases e)
    case (ApproveClaim g0 k0 c0)
    with reach_step.hyps(2) reach_step.IH show ?thesis
      by (fastforce split: if_splits)
  next
    case (EmitShare i0 g0 k0 c0)
    with reach_step.hyps(2) reach_step.IH show ?thesis
      by (auto split: if_splits)
  next
    case (CompleteClaim c0)
    with reach_step.hyps(2) reach_step.IH show ?thesis
      by auto
  qed
qed

lemma gapproved_keeps:
  "gstep st e = Some st' \<Longrightarrow> gapproved st (g, k) = Some c \<Longrightarrow> gapproved st' (g, k) = Some c"
  by (cases e) (auto split: if_splits)

lemma gapproved_later:
  "gsys.later st st' \<Longrightarrow> gapproved st (g, k) = Some c \<Longrightarrow> gapproved st' (g, k) = Some c"
  by (induction rule: gsys.later.induct) (auto intro: gapproved_keeps)

lemma next_inc_mono_step:
  "gstep st e = Some st' \<Longrightarrow> next_inc st g \<le> next_inc st' g"
  by (cases e) (auto split: if_splits)

lemma next_inc_later:
  "gsys.later st st' \<Longrightarrow> next_inc st g \<le> next_inc st' g"
proof (induction rule: gsys.later.induct)
  case (later_refl st)
  show ?case by simp
next
  case (later_step st st' e st'')
  from next_inc_mono_step[OF later_step.hyps(2), of g] later_step.IH show ?case by linarith
qed

theorem approve_time_incarnation_exclusive:
  assumes r: "gsys.reach st"
    and sh: "(i, g, k, c1) \<in> gshares st"
    and lat: "gsys.later st st'"
  shows "gapproved st' (g, k) = Some c1"
    and "k < next_inc st' g"
    and "(j, g, k, c2) \<in> gshares st' \<Longrightarrow> c2 = c1"
    and "gstep st' (ApproveClaim g k2 c_next) = Some st'' \<Longrightarrow> k < k2"
proof -
  have r': "gsys.reach st'" by (rule gsys.reach_later[OF lat r])
  have ap: "gapproved st (g, k) = Some c1"
    using gapproved_inv[OF r] sh by blast
  then show ap': "gapproved st' (g, k) = Some c1"
    using gapproved_later[OF lat] by blast
  have "k < next_inc st g" using gapproved_inv[OF r] ap by blast
  also have "next_inc st g \<le> next_inc st' g" by (rule next_inc_later[OF lat])
  finally show lt: "k < next_inc st' g" .
  show "c2 = c1" if "(j, g, k, c2) \<in> gshares st'"
    using gapproved_inv[OF r'] that ap' by auto
  show "k < k2" if "gstep st' (ApproveClaim g k2 c_next) = Some st''"
    using that lt by (auto split: if_splits)
qed

section \<open>3. Erasure-free adaptive dealer simulation via exchangeability (Lemma X)\<close>

primrec iid_sum :: "nat \<Rightarrow> 'g::ab_group_add pmf \<Rightarrow> 'g pmf" where
  "iid_sum 0 \<Phi> = return_pmf 0"
| "iid_sum (Suc m) \<Phi> = bind_pmf \<Phi> (\<lambda>v. map_pmf (\<lambda>u. v + u) (iid_sum m \<Phi>))"

lemma iid_sum_split:
  "iid_sum (a + b) \<Phi> = bind_pmf (iid_sum a \<Phi>) (\<lambda>x. map_pmf (\<lambda>y. x + y) (iid_sum b \<Phi>))"
proof (induction a)
  case 0
  show ?case by (simp add: bind_return_pmf pmf.map_ident_strong)
next
  case (Suc a)
  show ?case
    by (simp add: Suc map_pmf_def bind_assoc_pmf bind_return_pmf add.assoc)
qed

lemma iid_sum_replicate:
  "map_pmf sum_list (replicate_pmf m \<Phi>) = iid_sum m \<Phi>"
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  have "map_pmf sum_list (replicate_pmf (Suc m) \<Phi>)
      = bind_pmf \<Phi> (\<lambda>v. map_pmf (\<lambda>xs. v + sum_list xs) (replicate_pmf m \<Phi>))"
    by (simp add: map_pmf_def bind_assoc_pmf bind_return_pmf)
  also have "\<dots> = bind_pmf \<Phi> (\<lambda>v. map_pmf (\<lambda>u. v + u) (map_pmf sum_list (replicate_pmf m \<Phi>)))"
    by (simp add: pmf.map_comp o_def)
  also have "\<dots> = iid_sum (Suc m) \<Phi>"
    by (simp add: Suc.IH)
  finally show ?case .
qed

lemma pi_pmf_sum_eq_iid_sum:
  assumes "finite B"
  shows "map_pmf (\<lambda>f. \<Sum>i\<in>B. f i) (Pi_pmf B (0 :: 'g::ab_group_add) (\<lambda>_. \<Phi>)) = iid_sum (card B) \<Phi>"
  using assms
proof (induction B)
  case empty
  show ?case by (simp add: map_pmf_const)
next
  case (insert x B)
  have sum_upd: "(\<Sum>i\<in>B. if i = x then v else f i) = (\<Sum>i\<in>B. f i)" for f and v
    using insert.hyps(2) by (intro sum.cong refl) auto
  have "map_pmf (\<lambda>f. \<Sum>i\<in>insert x B. f i) (Pi_pmf (insert x B) 0 (\<lambda>_. \<Phi>))
      = bind_pmf \<Phi> (\<lambda>v. map_pmf (\<lambda>f. v + (\<Sum>i\<in>B. f i)) (Pi_pmf B 0 (\<lambda>_. \<Phi>)))"
    using insert.hyps by (subst Pi_pmf_insert') (simp_all add: map_pmf_def bind_assoc_pmf bind_return_pmf sum_upd)
  also have "\<dots> = bind_pmf \<Phi> (\<lambda>v. map_pmf (\<lambda>u. v + u) (map_pmf (\<lambda>f. \<Sum>i\<in>B. f i) (Pi_pmf B 0 (\<lambda>_. \<Phi>))))"
    by (simp add: pmf.map_comp o_def)
  also have "\<dots> = iid_sum (card (insert x B)) \<Phi>"
    using insert.hyps insert.IH by simp
  finally show ?case .
qed

text \<open>
  Adaptive dealer-corruption experiment over CryptHOL \<open>spmf\<close> (supporting partial/aborting strategies
  and directly specializing to exact \<open>pmf\<close> strategies via \<open>spmf_of_pmf\<close>):
  - A is the finite set of honestly dealt qualified dealers;
  - init :: 'g \<Rightarrow> 'st spmf generates the initial view from S = (\<Sum>i\<in>A. \<phi>_i) alone;
  - pick :: 'st \<Rightarrow> (nat + 'out) spmf either halts early with Inr out or corrupts seat Inl j;
  - upd :: 'st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st spmf absorbs Some \<phi>_j when j \<in> B (removing j from B)
    or None when j \<notin> B, and may generate further adaptive views from S and revealed values.
\<close>

primrec real_cont_spmf :: "nat set \<Rightarrow> (nat \<Rightarrow> 'g) \<Rightarrow> ('st \<Rightarrow> (nat + 'out) spmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st spmf) \<Rightarrow> ('st \<Rightarrow> 'out spmf) \<Rightarrow> nat \<Rightarrow> 'st \<Rightarrow> 'out spmf" where
  "real_cont_spmf B f pick upd fin 0 st = fin st"
| "real_cont_spmf B f pick upd fin (Suc k) st =
     bind_spmf (pick st) (\<lambda>cmd. case cmd of
       Inr out \<Rightarrow> return_spmf out
     | Inl j \<Rightarrow>
         if j \<in> B then do {
           st' \<leftarrow> upd st j (Some (f j));
           real_cont_spmf (B - {j}) f pick upd fin k st'
         } else do {
           st' \<leftarrow> upd st j None;
           real_cont_spmf B f pick upd fin k st'
         })"

definition real_adaptive_spmf :: "'g::ab_group_add pmf \<Rightarrow> nat set
  \<Rightarrow> ('g \<Rightarrow> 'st spmf) \<Rightarrow> ('st \<Rightarrow> (nat + 'out) spmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st spmf) \<Rightarrow> ('st \<Rightarrow> 'out spmf) \<Rightarrow> nat \<Rightarrow> 'out spmf" where
  "real_adaptive_spmf \<Phi> A init pick upd fin k = do {
     f \<leftarrow> spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>));
     st0 \<leftarrow> init (\<Sum>i\<in>A. f i);
     real_cont_spmf A f pick upd fin k st0
   }"

primrec lazy_cont_spmf :: "nat set \<Rightarrow> 'g list \<Rightarrow> ('st \<Rightarrow> (nat + 'out) spmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st spmf) \<Rightarrow> ('st \<Rightarrow> 'out spmf) \<Rightarrow> nat \<Rightarrow> 'st \<Rightarrow> 'out spmf" where
  "lazy_cont_spmf B vs pick upd fin 0 st = fin st"
| "lazy_cont_spmf B vs pick upd fin (Suc k) st =
     bind_spmf (pick st) (\<lambda>cmd. case cmd of
       Inr out \<Rightarrow> return_spmf out
     | Inl j \<Rightarrow>
         if j \<in> B then do {
           st' \<leftarrow> upd st j (Some (hd vs));
           lazy_cont_spmf (B - {j}) (tl vs) pick upd fin k st'
         } else do {
           st' \<leftarrow> upd st j None;
           lazy_cont_spmf B vs pick upd fin k st'
         })"

definition lazy_sim_spmf :: "'g::ab_group_add pmf \<Rightarrow> nat set \<Rightarrow> nat
  \<Rightarrow> ('g \<Rightarrow> 'st spmf) \<Rightarrow> ('st \<Rightarrow> (nat + 'out) spmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st spmf) \<Rightarrow> ('st \<Rightarrow> 'out spmf) \<Rightarrow> nat \<Rightarrow> 'out spmf" where
  "lazy_sim_spmf \<Phi> A r init pick upd fin k = do {
     vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>);
     U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
     st0 \<leftarrow> init (U + sum_list vs);
     lazy_cont_spmf A vs pick upd fin k st0
   }"

lemma real_cont_spmf_cong_on:
  assumes "\<And>i. i \<in> B \<Longrightarrow> f i = f' i"
  shows "real_cont_spmf B f pick upd fin k st = real_cont_spmf B f' pick upd fin k st"
  using assms
proof (induction k arbitrary: B st)
  case 0
  show ?case by simp
next
  case (Suc k)
  show ?case
    unfolding real_cont_spmf.simps
  proof (rule bind_spmf_cong[OF refl])
    fix cmd assume "cmd \<in> set_spmf (pick st)"
    show "(case cmd of Inr out \<Rightarrow> return_spmf out
            | Inl j \<Rightarrow> if j \<in> B then upd st j (Some (f j)) \<bind> real_cont_spmf (B - {j}) f pick upd fin k
                                else upd st j None \<bind> real_cont_spmf B f pick upd fin k)
        = (case cmd of Inr out \<Rightarrow> return_spmf out
            | Inl j \<Rightarrow> if j \<in> B then upd st j (Some (f' j)) \<bind> real_cont_spmf (B - {j}) f' pick upd fin k
                                else upd st j None \<bind> real_cont_spmf B f' pick upd fin k)"
    proof (cases cmd)
      case (Inr out)
      then show ?thesis by simp
    next
      case (Inl j)
      have rem_eq: "real_cont_spmf (B - {j}) f pick upd fin k = real_cont_spmf (B - {j}) f' pick upd fin k"
        by (rule ext, rule Suc.IH) (use Suc.prems in simp)
      have keep_eq: "real_cont_spmf B f pick upd fin k = real_cont_spmf B f' pick upd fin k"
        by (rule ext, rule Suc.IH) (use Suc.prems in simp)
      show ?thesis using Inl Suc.prems rem_eq keep_eq by simp
    qed
  qed
qed

lemma lazy_cont_spmf_append_unused:
  assumes "k \<le> length vs"
  shows "lazy_cont_spmf B (vs @ ws) pick upd fin k st = lazy_cont_spmf B vs pick upd fin k st"
  using assms
proof (induction k arbitrary: B vs st)
  case 0
  show ?case by simp
next
  case (Suc k)
  then obtain v vs' where vs_eq: "vs = v # vs'" and k_tl: "k \<le> length vs'" and k_keep: "k \<le> length vs"
    by (cases vs) auto
  have ih_tl: "lazy_cont_spmf B' (vs' @ ws) pick upd fin k = lazy_cont_spmf B' vs' pick upd fin k" for B'
    by (rule ext, rule Suc.IH[OF k_tl])
  have ih_keep: "lazy_cont_spmf B' (vs @ ws) pick upd fin k = lazy_cont_spmf B' vs pick upd fin k" for B'
    by (rule ext, rule Suc.IH[OF k_keep])
  have hd_eq: "hd (vs @ ws) = v" and tl_eq: "tl (vs @ ws) = vs' @ ws" and hd_vs: "hd vs = v" and tl_vs: "tl vs = vs'"
    by (simp_all add: vs_eq)
  show ?case
    unfolding lazy_cont_spmf.simps
  proof (rule bind_spmf_cong[OF refl])
    fix cmd
    show "(case cmd of Inr out \<Rightarrow> return_spmf out
            | Inl j \<Rightarrow> if j \<in> B then upd st j (Some (hd (vs @ ws))) \<bind> lazy_cont_spmf (B - {j}) (tl (vs @ ws)) pick upd fin k
                                else upd st j None \<bind> lazy_cont_spmf B (vs @ ws) pick upd fin k)
        = (case cmd of Inr out \<Rightarrow> return_spmf out
            | Inl j \<Rightarrow> if j \<in> B then upd st j (Some (hd vs)) \<bind> lazy_cont_spmf (B - {j}) (tl vs) pick upd fin k
                                else upd st j None \<bind> lazy_cont_spmf B vs pick upd fin k)"
      by (cases cmd) (simp_all add: hd_eq tl_eq hd_vs tl_vs ih_tl ih_keep)
  qed
qed

lemma replicate_pmf_append:
  "replicate_pmf (n1 + n2) \<Phi> =
     bind_pmf (replicate_pmf n1 \<Phi>) (\<lambda>xs. map_pmf (\<lambda>ys. xs @ ys) (replicate_pmf n2 \<Phi>))"
proof (induction n1)
  case 0
  show ?case by (simp add: bind_return_pmf pmf.map_ident_strong)
next
  case (Suc n1)
  show ?case by (simp add: Suc map_pmf_def bind_assoc_pmf bind_return_pmf)
qed

lemma spmf_of_pmf_bind_spmf:
  "spmf_of_pmf (bind_pmf p f) = bind_spmf (spmf_of_pmf p) (\<lambda>x. spmf_of_pmf (f x))"
  by (simp only: spmf_of_pmf_bind bind_spmf_of_pmf)

lemma none_bind_spmf [simp]:
  "bind_spmf (return_pmf None) F = return_pmf None"
  by (simp add: bind_spmf_def bind_return_pmf)

lemma lazy_sim_spmf_shift_r:
  assumes "k + r' \<le> card A" and "r \<le> r'"
  shows "lazy_sim_spmf \<Phi> A r init pick upd fin k = lazy_sim_spmf \<Phi> A r' init pick upd fin k"
proof -
  define d where "d = r' - r"
  have r'_eq: "r' = r + d" and len_eq: "card A - r = (card A - r') + d"
    using assms by (simp_all add: d_def)
  have k_le: "k \<le> card A - r'" using assms(1) by linarith
  have "lazy_sim_spmf \<Phi> A r init pick upd fin k = do {
          vs1 \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r') \<Phi>);
          vs2 \<leftarrow> spmf_of_pmf (replicate_pmf d \<Phi>);
          U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
          st0 \<leftarrow> init ((U + sum_list vs2) + sum_list vs1);
          lazy_cont_spmf A (vs1 @ vs2) pick upd fin k st0
        }"
    unfolding lazy_sim_spmf_def len_eq replicate_pmf_append map_pmf_def
    by (simp only: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf sum_list_append
                   add.assoc add.commute add.left_commute)
  also have "\<dots> = do {
          vs1 \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r') \<Phi>);
          vs2 \<leftarrow> spmf_of_pmf (replicate_pmf d \<Phi>);
          U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
          st0 \<leftarrow> init ((U + sum_list vs2) + sum_list vs1);
          lazy_cont_spmf A vs1 pick upd fin k st0
        }"
  proof (intro bind_spmf_cong refl)
    fix vs1 vs2 U st0
    assume "vs1 \<in> set_spmf (spmf_of_pmf (replicate_pmf (card A - r') \<Phi>))"
    then have "k \<le> length vs1" using k_le by (auto simp add: set_replicate_pmf)
    then show "lazy_cont_spmf A (vs1 @ vs2) pick upd fin k st0
             = lazy_cont_spmf A vs1 pick upd fin k st0"
      by (rule lazy_cont_spmf_append_unused)
  qed
  also have "\<dots> = do {
          vs1 \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r') \<Phi>);
          U' \<leftarrow> spmf_of_pmf (bind_pmf (iid_sum r \<Phi>) (\<lambda>U. map_pmf (\<lambda>w. U + w) (map_pmf sum_list (replicate_pmf d \<Phi>))));
          st0 \<leftarrow> init (U' + sum_list vs1);
          lazy_cont_spmf A vs1 pick upd fin k st0
        }"
  proof -
    have "do {
            vs2 \<leftarrow> spmf_of_pmf (replicate_pmf d \<Phi>);
            U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
            st0 \<leftarrow> init ((U + sum_list vs2) + sum_list vs1);
            lazy_cont_spmf A vs1 pick upd fin k st0
          }
        = do {
            U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
            vs2 \<leftarrow> spmf_of_pmf (replicate_pmf d \<Phi>);
            st0 \<leftarrow> init ((U + sum_list vs2) + sum_list vs1);
            lazy_cont_spmf A vs1 pick upd fin k st0
          }" for vs1
      by (rule bind_commute_spmf)
    then show ?thesis
      by (simp del: bind_spmf_of_pmf spmf_of_pmf_bind
               add: map_pmf_def spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf)
  qed
  also have "\<dots> = lazy_sim_spmf \<Phi> A r' init pick upd fin k"
    unfolding iid_sum_replicate r'_eq iid_sum_split[symmetric] lazy_sim_spmf_def
    by simp
  finally show ?thesis .
qed

lemma spmf_bind_cases_A:
  assumes finA: "finite A"
  shows "spmf (bind_spmf P (\<lambda>sc. case snd sc of
                  Inr out \<Rightarrow> return_spmf out
                | Inl j \<Rightarrow> if j \<in> A then G_in j sc else G_out j sc)) z
       = (spmf (bind_spmf P (\<lambda>sc. case snd sc of Inr out \<Rightarrow> return_spmf out | Inl _ \<Rightarrow> return_pmf None)) z
         + spmf (bind_spmf P (\<lambda>sc. case snd sc of Inr _ \<Rightarrow> return_pmf None | Inl j \<Rightarrow> if j \<notin> A then G_out j sc else return_pmf None)) z)
         + (\<Sum>j0\<in>A. spmf (bind_spmf P (\<lambda>sc. case snd sc of Inr _ \<Rightarrow> return_pmf None | Inl j \<Rightarrow> if j = j0 then G_in j0 sc else return_pmf None)) z)"
proof -
  let ?F = "\<lambda>sc. spmf (case snd sc of
                  Inr out \<Rightarrow> return_spmf out
                | Inl j \<Rightarrow> if j \<in> A then G_in j sc else G_out j sc) z"
  let ?F1 = "\<lambda>sc. spmf (case snd sc of Inr out \<Rightarrow> return_spmf out | Inl _ \<Rightarrow> return_pmf None) z"
  let ?F2 = "\<lambda>sc. spmf (case snd sc of Inr _ \<Rightarrow> return_pmf None | Inl j \<Rightarrow> if j \<notin> A then G_out j sc else return_pmf None) z"
  let ?F3 = "\<lambda>j0 sc. spmf (case snd sc of Inr _ \<Rightarrow> return_pmf None | Inl j \<Rightarrow> if j = j0 then G_in j0 sc else return_pmf None) z"

  have pt: "?F sc = ?F1 sc + ?F2 sc + (\<Sum>j0\<in>A. ?F3 j0 sc)" for sc
  proof (cases "snd sc")
    case (Inr out)
    then show ?thesis by simp
  next
    case (Inl j)
    show ?thesis
    proof (cases "j \<in> A")
      case True
      have "(\<Sum>j0\<in>A. ?F3 j0 sc) = (\<Sum>j0\<in>A. if j = j0 then spmf (G_in j sc) z else 0)"
        using Inl by (intro sum.cong refl) simp
      also have "\<dots> = spmf (G_in j sc) z"
        using finA True by simp
      finally show ?thesis using Inl True by simp
    next
      case False
      have "(\<Sum>j0\<in>A. ?F3 j0 sc) = 0"
        using Inl False by (intro sum.neutral ballI) auto
      then show ?thesis using Inl False by simp
    qed
  qed

  have bdd: "integrable (measure_spmf P) H"
    if "\<And>x. 0 \<le> H x" "\<And>x. H x \<le> 1" for H :: "_ \<Rightarrow> real"
  proof (rule measure_spmf.integrable_const_bound[where B=1])
    show "\<forall>\<^sub>F x in ae_filter (measure_spmf P). norm (H x) \<le> 1"
      using that by (intro always_eventually allI) simp
  qed simp

  have i1: "integrable (measure_spmf P) ?F1" by (rule bdd) (simp_all add: pmf_le_1)
  have i2: "integrable (measure_spmf P) ?F2" by (rule bdd) (simp_all add: pmf_le_1)
  have i3: "integrable (measure_spmf P) (?F3 j0)" for j0 by (rule bdd) (simp_all add: pmf_le_1)
  have i3_sum: "integrable (measure_spmf P) (\<lambda>sc. \<Sum>j0\<in>A. ?F3 j0 sc)"
    using i3 by (rule Bochner_Integration.integrable_sum)
  have i12: "integrable (measure_spmf P) (\<lambda>sc. ?F1 sc + ?F2 sc)"
    by (rule Bochner_Integration.integrable_add[OF i1 i2])

  have "spmf (bind_spmf P (\<lambda>sc. case snd sc of
                  Inr out \<Rightarrow> return_spmf out
                | Inl j \<Rightarrow> if j \<in> A then G_in j sc else G_out j sc)) z
      = (\<integral>sc. ?F sc \<partial>measure_spmf P)"
    by (simp add: spmf_bind)
  also have "\<dots> = (\<integral>sc. (?F1 sc + ?F2 sc) + (\<Sum>j0\<in>A. ?F3 j0 sc) \<partial>measure_spmf P)"
    by (intro Bochner_Integration.integral_cong refl) (use pt in simp)
  also have "\<dots> = (\<integral>sc. ?F1 sc + ?F2 sc \<partial>measure_spmf P) + (\<integral>sc. (\<Sum>j0\<in>A. ?F3 j0 sc) \<partial>measure_spmf P)"
    by (rule Bochner_Integration.integral_add[OF i12 i3_sum])
  also have "(\<integral>sc. ?F1 sc + ?F2 sc \<partial>measure_spmf P)
           = (\<integral>sc. ?F1 sc \<partial>measure_spmf P) + (\<integral>sc. ?F2 sc \<partial>measure_spmf P)"
    by (rule Bochner_Integration.integral_add[OF i1 i2])
  also have "(\<integral>sc. (\<Sum>j0\<in>A. ?F3 j0 sc) \<partial>measure_spmf P) = (\<Sum>j0\<in>A. (\<integral>sc. ?F3 j0 sc \<partial>measure_spmf P))"
    using i3 by (rule Bochner_Integration.integral_sum)
  finally show ?thesis
    by (simp add: spmf_bind)
qed

theorem exchangeable_sum_lazy_designation_spmf:
  assumes finA: "finite A" and kr: "k + r \<le> card A"
  shows "lazy_sim_spmf \<Phi> A r init pick upd fin k = real_adaptive_spmf \<Phi> A init pick upd fin k"
  using finA kr
proof (induction k arbitrary: A r init)
  case 0
  have rc0: "real_cont_spmf A f pick upd fin 0 = fin" for f
    by (rule ext) simp
  have "lazy_sim_spmf \<Phi> A r init pick upd fin 0 = lazy_sim_spmf \<Phi> A (card A) init pick upd fin 0"
    using "0.prems"(2) by (intro lazy_sim_spmf_shift_r) simp_all
  also have "\<dots> = do {
               U \<leftarrow> spmf_of_pmf (iid_sum (card A) \<Phi>);
               st0 \<leftarrow> init U;
               fin st0
             }"
    by (simp add: lazy_sim_spmf_def)
  also have "\<dots> = real_adaptive_spmf \<Phi> A init pick upd fin 0"
    unfolding pi_pmf_sum_eq_iid_sum[OF "0.prems"(1), symmetric] real_adaptive_spmf_def map_pmf_def
    by (simp del: bind_spmf_of_pmf spmf_of_pmf_bind
             add: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf rc0)
  finally show ?case .
next
  case (Suc k)
  show ?case
  proof (rule spmf_eqI)
    fix z
    define step1 where "step1 S = bind_spmf (init S) (\<lambda>st0. map_spmf (Pair st0) (pick st0))" for S
    define halt_s where
      "halt_s S = bind_spmf (step1 S) (\<lambda>sc. case snd sc of Inr out \<Rightarrow> return_spmf out | Inl _ \<Rightarrow> return_pmf None)" for S
    define init_out where
      "init_out S = bind_spmf (step1 S) (\<lambda>sc. case snd sc of
          Inr _ \<Rightarrow> return_pmf None | Inl j \<Rightarrow> if j \<notin> A then upd (fst sc) j None else return_pmf None)" for S
    define init_in where
      "init_in j0 v S' = bind_spmf (step1 (v + S')) (\<lambda>sc. case snd sc of
          Inr _ \<Rightarrow> return_pmf None | Inl j \<Rightarrow> if j = j0 then upd (fst sc) j0 (Some v) else return_pmf None)"
      for j0 v S'

    have bdd_spmf: "integrable (measure_spmf P) H"
      if "\<And>x. 0 \<le> H x" "\<And>x. H x \<le> 1" for P :: "'x spmf" and H :: "'x \<Rightarrow> real"
      by (rule measure_spmf.integrable_const_bound[where B=1]) (use that in auto)

    (* Decompose real_adaptive_spmf into the 3 disjoint branches *)
    have real_decomp:
      "spmf (real_adaptive_spmf \<Phi> A init pick upd fin (Suc k)) z
       = spmf (bind_spmf (spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))) (\<lambda>f. halt_s (\<Sum>i\<in>A. f i))) z
         + spmf (real_adaptive_spmf \<Phi> A init_out pick upd fin k) z
         + (\<Sum>j0\<in>A. spmf (bind_spmf (spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))) (\<lambda>f.
               bind_spmf (init_in j0 (f j0) (\<Sum>i\<in>A - {j0}. f i))
                         (real_cont_spmf (A - {j0}) f pick upd fin k))) z)"
    proof -
      let ?Pi = "spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))"
      let ?R1 = "\<lambda>f. spmf (halt_s (\<Sum>i\<in>A. f i)) z"
      let ?R2 = "\<lambda>f. spmf (bind_spmf (init_out (\<Sum>i\<in>A. f i)) (real_cont_spmf A f pick upd fin k)) z"
      let ?R3 = "\<lambda>j0 f. spmf (bind_spmf (init_in j0 (f j0) (\<Sum>i\<in>A - {j0}. f i)) (real_cont_spmf (A - {j0}) f pick upd fin k)) z"

      have inner_eq:
        "spmf (bind_spmf (init (\<Sum>i\<in>A. f i)) (real_cont_spmf A f pick upd fin (Suc k))) z
         = (?R1 f + ?R2 f) + (\<Sum>j0\<in>A. ?R3 j0 f)" for f
      proof -
        have lhs: "bind_spmf (init (\<Sum>i\<in>A. f i)) (real_cont_spmf A f pick upd fin (Suc k))
            = bind_spmf (step1 (\<Sum>i\<in>A. f i)) (\<lambda>sc. case snd sc of
                Inr out \<Rightarrow> return_spmf out
              | Inl j \<Rightarrow> if j \<in> A
                  then bind_spmf (upd (fst sc) j (Some (f j))) (real_cont_spmf (A - {j}) f pick upd fin k)
                  else bind_spmf (upd (fst sc) j None) (real_cont_spmf A f pick upd fin k))"
          unfolding step1_def map_spmf_conv_bind_spmf bind_spmf_assoc return_bind_spmf
          by (rule bind_spmf_cong[OF refl], simp add: real_cont_spmf.simps,
              rule bind_spmf_cong[OF refl], auto split: sum.splits)
        have r2_eq: "bind_spmf (init_out (\<Sum>i\<in>A. f i)) (real_cont_spmf A f pick upd fin k)
            = bind_spmf (step1 (\<Sum>i\<in>A. f i)) (\<lambda>sc. case snd sc of
                Inr _ \<Rightarrow> return_pmf None
              | Inl j \<Rightarrow> if j \<notin> A then bind_spmf (upd (fst sc) j None) (real_cont_spmf A f pick upd fin k) else return_pmf None)"
          unfolding init_out_def bind_spmf_assoc
          by (intro bind_spmf_cong refl) (auto split: sum.splits)
        have r3_eq: "bind_spmf (init_in j0 (f j0) (\<Sum>i\<in>A - {j0}. f i)) (real_cont_spmf (A - {j0}) f pick upd fin k)
            = bind_spmf (step1 (\<Sum>i\<in>A. f i)) (\<lambda>sc. case snd sc of
                Inr _ \<Rightarrow> return_pmf None
              | Inl j \<Rightarrow> if j = j0 then bind_spmf (upd (fst sc) j0 (Some (f j0))) (real_cont_spmf (A - {j0}) f pick upd fin k) else return_pmf None)"
          if "j0 \<in> A" for j0
        proof -
          have s_rem: "f j0 + (\<Sum>i\<in>A - {j0}. f i) = (\<Sum>i\<in>A. f i)"
            using sum.remove[OF Suc.prems(1) that, of f] by simp
          show ?thesis
            unfolding init_in_def s_rem bind_spmf_assoc
            by (intro bind_spmf_cong refl) (auto split: sum.splits)
        qed
        have sum_r3: "(\<Sum>j0\<in>A. ?R3 j0 f) = (\<Sum>j0\<in>A. spmf (bind_spmf (step1 (\<Sum>i\<in>A. f i)) (\<lambda>sc. case snd sc of
                Inr _ \<Rightarrow> return_pmf None
              | Inl j \<Rightarrow> if j = j0 then bind_spmf (upd (fst sc) j0 (Some (f j0))) (real_cont_spmf (A - {j0}) f pick upd fin k) else return_pmf None)) z)"
          by (intro sum.cong refl) (simp add: r3_eq)
        show ?thesis
          unfolding lhs spmf_bind_cases_A[OF Suc.prems(1)] halt_s_def r2_eq sum_r3
          by simp
      qed

      have i1: "integrable (measure_spmf ?Pi) ?R1" by (rule bdd_spmf) (simp_all add: pmf_le_1)
      have i2: "integrable (measure_spmf ?Pi) ?R2" by (rule bdd_spmf) (simp_all add: pmf_le_1)
      have i3: "integrable (measure_spmf ?Pi) (?R3 j0)" for j0 by (rule bdd_spmf) (simp_all add: pmf_le_1)
      have i3s: "integrable (measure_spmf ?Pi) (\<lambda>f. \<Sum>j0\<in>A. ?R3 j0 f)"
        using i3 by (rule Bochner_Integration.integrable_sum)
      have i12: "integrable (measure_spmf ?Pi) (\<lambda>f. ?R1 f + ?R2 f)"
        by (rule Bochner_Integration.integrable_add[OF i1 i2])

      have "spmf (real_adaptive_spmf \<Phi> A init pick upd fin (Suc k)) z
          = (\<integral>f. (?R1 f + ?R2 f) + (\<Sum>j0\<in>A. ?R3 j0 f) \<partial>measure_spmf ?Pi)"
        unfolding real_adaptive_spmf_def spmf_bind[of ?Pi]
        by (simp only: inner_eq)
      also have "\<dots> = (\<integral>f. ?R1 f + ?R2 f \<partial>measure_spmf ?Pi) + (\<integral>f. (\<Sum>j0\<in>A. ?R3 j0 f) \<partial>measure_spmf ?Pi)"
        by (rule Bochner_Integration.integral_add[OF i12 i3s])
      also have "(\<integral>f. ?R1 f + ?R2 f \<partial>measure_spmf ?Pi)
               = (\<integral>f. ?R1 f \<partial>measure_spmf ?Pi) + (\<integral>f. ?R2 f \<partial>measure_spmf ?Pi)"
        by (rule Bochner_Integration.integral_add[OF i1 i2])
      also have "(\<integral>f. (\<Sum>j0\<in>A. ?R3 j0 f) \<partial>measure_spmf ?Pi)
               = (\<Sum>j0\<in>A. (\<integral>f. ?R3 j0 f \<partial>measure_spmf ?Pi))"
        using i3 by (rule Bochner_Integration.integral_sum)
      finally show ?thesis
        unfolding real_adaptive_spmf_def spmf_bind[of ?Pi]
        by (simp only: add.assoc)
    qed

    (* Decompose lazy_sim_spmf into the matching 3 disjoint branches *)
    have sim_decomp:
      "spmf (lazy_sim_spmf \<Phi> A r init pick upd fin (Suc k)) z
       = spmf (do { vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>); U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>); halt_s (U + sum_list vs) }) z
         + spmf (lazy_sim_spmf \<Phi> A r init_out pick upd fin k) z
         + (\<Sum>j0\<in>A. spmf (do {
               vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>);
               U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
               st1 \<leftarrow> init_in j0 (hd vs) (U + sum_list (tl vs));
               lazy_cont_spmf (A - {j0}) (tl vs) pick upd fin k st1
             }) z)"
    proof -
      define VU where "VU = spmf_of_pmf (pair_pmf (replicate_pmf (card A - r) \<Phi>) (iid_sum r \<Phi>))"
      have vu_spmf: "do { vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>); U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>); F vs U }
          = bind_spmf VU (\<lambda>p. F (fst p) (snd p))" for F
        by (simp del: bind_spmf_of_pmf spmf_of_pmf_bind
                 add: VU_def pair_pmf_def spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf)
      have len_pos: "0 < card A - r" using Suc.prems(2) by linarith
      let ?ok = "\<lambda>p. length (fst p) = card A - r"
      let ?LHS = "\<lambda>p. if ?ok p then bind_spmf (init (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin (Suc k)) else return_pmf None"
      let ?S1 = "\<lambda>p. if ?ok p then spmf (halt_s (snd p + sum_list (fst p))) z else 0"
      let ?S2 = "\<lambda>p. if ?ok p then spmf (bind_spmf (init_out (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin k)) z else 0"
      let ?S3 = "\<lambda>j0 p. if ?ok p then spmf (bind_spmf (init_in j0 (hd (fst p)) (snd p + sum_list (tl (fst p)))) (lazy_cont_spmf (A - {j0}) (tl (fst p)) pick upd fin k)) z else 0"

      have ok_VU: "?ok p" if "p \<in> set_spmf VU" for p
        using that by (auto simp add: VU_def set_replicate_pmf)

      have vu_lhs: "bind_spmf VU (\<lambda>p. bind_spmf (init (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin (Suc k)))
                  = bind_spmf VU ?LHS"
        by (intro bind_spmf_cong refl) (use ok_VU in simp)
      have vu_s1: "bind_spmf VU (\<lambda>p. halt_s (snd p + sum_list (fst p)))
                 = bind_spmf VU (\<lambda>p. if ?ok p then halt_s (snd p + sum_list (fst p)) else return_pmf None)"
        by (intro bind_spmf_cong refl) (use ok_VU in simp)
      have vu_s2: "bind_spmf VU (\<lambda>p. bind_spmf (init_out (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin k))
                 = bind_spmf VU (\<lambda>p. if ?ok p then bind_spmf (init_out (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin k) else return_pmf None)"
        by (intro bind_spmf_cong refl) (use ok_VU in simp)
      have vu_s3: "bind_spmf VU (\<lambda>p. bind_spmf (init_in j0 (hd (fst p)) (snd p + sum_list (tl (fst p)))) (lazy_cont_spmf (A - {j0}) (tl (fst p)) pick upd fin k))
                 = bind_spmf VU (\<lambda>p. if ?ok p then bind_spmf (init_in j0 (hd (fst p)) (snd p + sum_list (tl (fst p)))) (lazy_cont_spmf (A - {j0}) (tl (fst p)) pick upd fin k) else return_pmf None)"
        for j0
        by (intro bind_spmf_cong refl) (use ok_VU in simp)

      have inner_eq:
        "spmf (?LHS p) z = (?S1 p + ?S2 p) + (\<Sum>j0\<in>A. ?S3 j0 p)" for p
      proof (cases "?ok p")
        case False
        then show ?thesis by simp
      next
        case True
        with len_pos obtain v vs' where vs_eq: "fst p = v # vs'" by (cases "fst p") auto
        have sum_hd_tl: "hd (fst p) + (snd p + sum_list (tl (fst p))) = snd p + sum_list (fst p)"
          by (simp add: vs_eq add.assoc add.commute add.left_commute)
        have lhs: "bind_spmf (init (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin (Suc k))
            = bind_spmf (step1 (snd p + sum_list (fst p))) (\<lambda>sc. case snd sc of
                Inr out \<Rightarrow> return_spmf out
              | Inl j \<Rightarrow> if j \<in> A
                  then bind_spmf (upd (fst sc) j (Some (hd (fst p)))) (lazy_cont_spmf (A - {j}) (tl (fst p)) pick upd fin k)
                  else bind_spmf (upd (fst sc) j None) (lazy_cont_spmf A (fst p) pick upd fin k))"
          unfolding step1_def map_spmf_conv_bind_spmf bind_spmf_assoc return_bind_spmf
          by (rule bind_spmf_cong[OF refl], simp add: lazy_cont_spmf.simps,
              rule bind_spmf_cong[OF refl], auto split: sum.splits)
        have s2_eq: "bind_spmf (init_out (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin k)
            = bind_spmf (step1 (snd p + sum_list (fst p))) (\<lambda>sc. case snd sc of
                Inr _ \<Rightarrow> return_pmf None
              | Inl j \<Rightarrow> if j \<notin> A then bind_spmf (upd (fst sc) j None) (lazy_cont_spmf A (fst p) pick upd fin k) else return_pmf None)"
          unfolding init_out_def bind_spmf_assoc
          by (intro bind_spmf_cong refl) (auto split: sum.splits)
        have s3_eq: "bind_spmf (init_in j0 (hd (fst p)) (snd p + sum_list (tl (fst p)))) (lazy_cont_spmf (A - {j0}) (tl (fst p)) pick upd fin k)
            = bind_spmf (step1 (snd p + sum_list (fst p))) (\<lambda>sc. case snd sc of
                Inr _ \<Rightarrow> return_pmf None
              | Inl j \<Rightarrow> if j = j0 then bind_spmf (upd (fst sc) j0 (Some (hd (fst p)))) (lazy_cont_spmf (A - {j0}) (tl (fst p)) pick upd fin k) else return_pmf None)"
          for j0
          unfolding init_in_def sum_hd_tl bind_spmf_assoc
          by (intro bind_spmf_cong refl) (auto split: sum.splits)
        have "spmf (?LHS p) z = spmf (bind_spmf (init (snd p + sum_list (fst p))) (lazy_cont_spmf A (fst p) pick upd fin (Suc k))) z"
          using True by simp
        also have "\<dots> = (?S1 p + ?S2 p) + (\<Sum>j0\<in>A. ?S3 j0 p)"
          using True unfolding lhs spmf_bind_cases_A[OF Suc.prems(1)] halt_s_def s2_eq s3_eq
          by simp
        finally show ?thesis .
      qed

      have i1: "integrable (measure_spmf VU) ?S1" by (rule bdd_spmf) (simp_all add: pmf_le_1)
      have i2: "integrable (measure_spmf VU) ?S2" by (rule bdd_spmf) (simp_all add: pmf_le_1)
      have i3: "integrable (measure_spmf VU) (?S3 j0)" for j0 by (rule bdd_spmf) (simp_all add: pmf_le_1)
      have i3s: "integrable (measure_spmf VU) (\<lambda>p. \<Sum>j0\<in>A. ?S3 j0 p)"
        using i3 by (rule Bochner_Integration.integrable_sum)
      have i12: "integrable (measure_spmf VU) (\<lambda>p. ?S1 p + ?S2 p)"
        by (rule Bochner_Integration.integrable_add[OF i1 i2])

      have spmf_none: "spmf (return_pmf None) z = 0" by simp

      have "spmf (lazy_sim_spmf \<Phi> A r init pick upd fin (Suc k)) z
          = (\<integral>p. (?S1 p + ?S2 p) + (\<Sum>j0\<in>A. ?S3 j0 p) \<partial>measure_spmf VU)"
        unfolding lazy_sim_spmf_def vu_spmf vu_lhs spmf_bind[of VU]
        by (simp only: inner_eq)
      also have "\<dots> = (\<integral>p. ?S1 p + ?S2 p \<partial>measure_spmf VU) + (\<integral>p. (\<Sum>j0\<in>A. ?S3 j0 p) \<partial>measure_spmf VU)"
        by (rule Bochner_Integration.integral_add[OF i12 i3s])
      also have "(\<integral>p. ?S1 p + ?S2 p \<partial>measure_spmf VU)
               = (\<integral>p. ?S1 p \<partial>measure_spmf VU) + (\<integral>p. ?S2 p \<partial>measure_spmf VU)"
        by (rule Bochner_Integration.integral_add[OF i1 i2])
      also have "(\<integral>p. (\<Sum>j0\<in>A. ?S3 j0 p) \<partial>measure_spmf VU)
               = (\<Sum>j0\<in>A. (\<integral>p. ?S3 j0 p \<partial>measure_spmf VU))"
        using i3 by (rule Bochner_Integration.integral_sum)
      finally show ?thesis
        unfolding lazy_sim_spmf_def vu_spmf vu_s1 vu_s2 vu_s3 spmf_bind[of VU]
        by (simp only: if_distrib[of "\<lambda>M. spmf M z"] spmf_none add.assoc)
    qed

    (* Match branch 1: halt_s depends only on S *)
    have eq1:
      "spmf (do { vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>); U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>); halt_s (U + sum_list vs) }) z
     = spmf (bind_spmf (spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))) (\<lambda>f. halt_s (\<Sum>i\<in>A. f i))) z"
    proof -
      have ca: "card A = r + (card A - r)" using Suc.prems(2) by linarith
      have "map_pmf (\<lambda>f. \<Sum>i\<in>A. f i) (Pi_pmf A 0 (\<lambda>_. \<Phi>))
          = do { vs \<leftarrow> replicate_pmf (card A - r) \<Phi>; U \<leftarrow> iid_sum r \<Phi>; return_pmf (U + sum_list vs) }"
      proof -
        have "map_pmf (\<lambda>f. \<Sum>i\<in>A. f i) (Pi_pmf A 0 (\<lambda>_. \<Phi>)) = iid_sum (r + (card A - r)) \<Phi>"
          using pi_pmf_sum_eq_iid_sum[OF Suc.prems(1)] ca by simp
        also have "\<dots> = bind_pmf (iid_sum r \<Phi>) (\<lambda>U. map_pmf (\<lambda>w. U + w) (map_pmf sum_list (replicate_pmf (card A - r) \<Phi>)))"
          by (simp add: iid_sum_split iid_sum_replicate)
        also have "\<dots> = do { vs \<leftarrow> replicate_pmf (card A - r) \<Phi>; U \<leftarrow> iid_sum r \<Phi>; return_pmf (U + sum_list vs) }"
          unfolding map_pmf_def bind_assoc_pmf bind_return_pmf
          by (rule bind_commute_pmf)
        finally show ?thesis .
      qed
      then have "bind_spmf (spmf_of_pmf (map_pmf (\<lambda>f. \<Sum>i\<in>A. f i) (Pi_pmf A 0 (\<lambda>_. \<Phi>)))) halt_s
               = bind_spmf (spmf_of_pmf (do { vs \<leftarrow> replicate_pmf (card A - r) \<Phi>; U \<leftarrow> iid_sum r \<Phi>; return_pmf (U + sum_list vs) })) halt_s"
        by simp
      then show ?thesis
        unfolding map_pmf_def
        by (simp del: bind_spmf_of_pmf spmf_of_pmf_bind
                 add: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf)
    qed

    (* Match branch 2: j \<notin> A uses IH on A *)
    have kr': "k + r \<le> card A" using Suc.prems(2) by linarith
    have eq2:
      "spmf (lazy_sim_spmf \<Phi> A r init_out pick upd fin k) z
     = spmf (real_adaptive_spmf \<Phi> A init_out pick upd fin k) z"
      using Suc.IH[OF Suc.prems(1) kr', of init_out] by simp

    (* Match branch 3: for each fixed j0 \<in> A, split Pi_pmf at j0 and apply IH on A - {j0} *)
    have eq3:
      "spmf (do {
               vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>);
               U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
               st1 \<leftarrow> init_in j0 (hd vs) (U + sum_list (tl vs));
               lazy_cont_spmf (A - {j0}) (tl vs) pick upd fin k st1
             }) z
     = spmf (bind_spmf (spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))) (\<lambda>f.
               bind_spmf (init_in j0 (f j0) (\<Sum>i\<in>A - {j0}. f i))
                         (real_cont_spmf (A - {j0}) f pick upd fin k))) z"
      if j0_in: "j0 \<in> A" for j0
    proof -
      have fin_rem: "finite (A - {j0})" using Suc.prems(1) by simp
      have card_A: "card A = Suc (card (A - {j0}))"
        by (rule card.remove[OF Suc.prems(1) j0_in])
      have kr_rem: "k + r \<le> card (A - {j0})"
        using Suc.prems(2) card_A by linarith
      have len_suc: "card A - r = Suc (card (A - {j0}) - r)"
        using Suc.prems(2) card_A by linarith
      have A_ins: "A = insert j0 (A - {j0})" using j0_in by auto

      have lhs_eq:
        "do {
           vs \<leftarrow> spmf_of_pmf (replicate_pmf (card A - r) \<Phi>);
           U \<leftarrow> spmf_of_pmf (iid_sum r \<Phi>);
           st1 \<leftarrow> init_in j0 (hd vs) (U + sum_list (tl vs));
           lazy_cont_spmf (A - {j0}) (tl vs) pick upd fin k st1
         }
       = bind_spmf (spmf_of_pmf \<Phi>) (\<lambda>v. lazy_sim_spmf \<Phi> (A - {j0}) r (init_in j0 v) pick upd fin k)"
        unfolding len_suc replicate_pmf.simps lazy_sim_spmf_def
        by (simp del: bind_spmf_of_pmf spmf_of_pmf_bind
                 add: map_pmf_def spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf)

      also have "\<dots> = bind_spmf (spmf_of_pmf \<Phi>) (\<lambda>v. real_adaptive_spmf \<Phi> (A - {j0}) (init_in j0 v) pick upd fin k)"
        using Suc.IH[OF fin_rem kr_rem] by simp

      also have "\<dots> = bind_spmf (spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))) (\<lambda>f.
                        bind_spmf (init_in j0 (f j0) (\<Sum>i\<in>A - {j0}. f i))
                                  (real_cont_spmf (A - {j0}) f pick upd fin k))"
      proof -
        have pi_split:
          "spmf_of_pmf (Pi_pmf A 0 (\<lambda>_. \<Phi>))
           = bind_spmf (spmf_of_pmf \<Phi>) (\<lambda>v. bind_spmf (spmf_of_pmf (Pi_pmf (A - {j0}) 0 (\<lambda>_. \<Phi>)))
               (\<lambda>f'. return_spmf (f'(j0 := v))))"
          by (subst A_ins, subst Pi_pmf_insert'[OF fin_rem])
             (simp_all del: bind_spmf_of_pmf spmf_of_pmf_bind
                       add: map_pmf_def spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf)
        have sum_upd: "(\<Sum>i\<in>A - {j0}. if i = j0 then v else f' i) = (\<Sum>i\<in>A - {j0}. f' i)" for f' v
          by (intro sum.cong refl) simp
        have rc_upd: "real_cont_spmf (A - {j0}) (f'(j0 := v)) pick upd fin k = real_cont_spmf (A - {j0}) f' pick upd fin k" for f' v
          by (rule ext, rule real_cont_spmf_cong_on) simp
        show ?thesis
          unfolding pi_split real_adaptive_spmf_def
          by (simp del: bind_spmf_of_pmf spmf_of_pmf_bind
                   add: bind_spmf_assoc return_bind_spmf sum_upd rc_upd)
      qed
      finally show ?thesis by simp
    qed

    from sim_decomp real_decomp eq1 eq2 eq3 show
      "spmf (lazy_sim_spmf \<Phi> A r init pick upd fin (Suc k)) z
     = spmf (real_adaptive_spmf \<Phi> A init pick upd fin (Suc k)) z"
      by simp
  qed
qed

text \<open>Exact \<open>pmf\<close> corollary for non-aborting adaptive adversaries.\<close>

primrec real_cont :: "nat set \<Rightarrow> (nat \<Rightarrow> 'g) \<Rightarrow> ('st \<Rightarrow> (nat + 'out) pmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st pmf) \<Rightarrow> ('st \<Rightarrow> 'out pmf) \<Rightarrow> nat \<Rightarrow> 'st \<Rightarrow> 'out pmf" where
  "real_cont B f pick upd fin 0 st = fin st"
| "real_cont B f pick upd fin (Suc k) st =
     bind_pmf (pick st) (\<lambda>cmd. case cmd of
       Inr out \<Rightarrow> return_pmf out
     | Inl j \<Rightarrow>
         if j \<in> B then do {
           st' \<leftarrow> upd st j (Some (f j));
           real_cont (B - {j}) f pick upd fin k st'
         } else do {
           st' \<leftarrow> upd st j None;
           real_cont B f pick upd fin k st'
         })"

definition real_adaptive_dealers :: "'g::ab_group_add pmf \<Rightarrow> nat set
  \<Rightarrow> ('g \<Rightarrow> 'st pmf) \<Rightarrow> ('st \<Rightarrow> (nat + 'out) pmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st pmf) \<Rightarrow> ('st \<Rightarrow> 'out pmf) \<Rightarrow> nat \<Rightarrow> 'out pmf" where
  "real_adaptive_dealers \<Phi> A init pick upd fin k = do {
     f \<leftarrow> Pi_pmf A 0 (\<lambda>_. \<Phi>);
     st0 \<leftarrow> init (\<Sum>i\<in>A. f i);
     real_cont A f pick upd fin k st0
   }"

primrec lazy_cont :: "nat set \<Rightarrow> 'g list \<Rightarrow> ('st \<Rightarrow> (nat + 'out) pmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st pmf) \<Rightarrow> ('st \<Rightarrow> 'out pmf) \<Rightarrow> nat \<Rightarrow> 'st \<Rightarrow> 'out pmf" where
  "lazy_cont B vs pick upd fin 0 st = fin st"
| "lazy_cont B vs pick upd fin (Suc k) st =
     bind_pmf (pick st) (\<lambda>cmd. case cmd of
       Inr out \<Rightarrow> return_pmf out
     | Inl j \<Rightarrow>
         if j \<in> B then do {
           st' \<leftarrow> upd st j (Some (hd vs));
           lazy_cont (B - {j}) (tl vs) pick upd fin k st'
         } else do {
           st' \<leftarrow> upd st j None;
           lazy_cont B vs pick upd fin k st'
         })"

definition lazy_sim_dealers :: "'g::ab_group_add pmf \<Rightarrow> nat set \<Rightarrow> nat
  \<Rightarrow> ('g \<Rightarrow> 'st pmf) \<Rightarrow> ('st \<Rightarrow> (nat + 'out) pmf)
  \<Rightarrow> ('st \<Rightarrow> nat \<Rightarrow> 'g option \<Rightarrow> 'st pmf) \<Rightarrow> ('st \<Rightarrow> 'out pmf) \<Rightarrow> nat \<Rightarrow> 'out pmf" where
  "lazy_sim_dealers \<Phi> A r init pick upd fin k = do {
     vs \<leftarrow> replicate_pmf (card A - r) \<Phi>;
     U \<leftarrow> iid_sum r \<Phi>;
     st0 \<leftarrow> init (U + sum_list vs);
     lazy_cont A vs pick upd fin k st0
   }"

lemma spmf_of_pmf_real_cont:
  "spmf_of_pmf (real_cont B f pick upd fin k st)
   = real_cont_spmf B f (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k st"
proof (induction k arbitrary: B st)
  case 0
  show ?case by simp
next
  case (Suc k)
  have ih: "real_cont_spmf B' f (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k
          = (\<lambda>s. spmf_of_pmf (real_cont B' f pick upd fin k s))" for B'
    using Suc.IH[of B'] by (intro ext) simp
  show ?case
    unfolding real_cont.simps real_cont_spmf.simps spmf_of_pmf_bind_spmf
  proof (rule bind_spmf_cong[OF refl])
    fix cmd
    show "spmf_of_pmf (case cmd of Inr out \<Rightarrow> return_pmf out
            | Inl j \<Rightarrow> if j \<in> B then upd st j (Some (f j)) \<bind> real_cont (B - {j}) f pick upd fin k
                                else upd st j None \<bind> real_cont B f pick upd fin k)
        = (case cmd of Inr out \<Rightarrow> return_spmf out
            | Inl j \<Rightarrow> if j \<in> B
                then spmf_of_pmf (upd st j (Some (f j))) \<bind>
                     real_cont_spmf (B - {j}) f (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k
                else spmf_of_pmf (upd st j None) \<bind>
                     real_cont_spmf B f (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k)"
      by (cases cmd)
         (simp_all del: bind_spmf_of_pmf spmf_of_pmf_bind
                   add: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf ih)
  qed
qed

lemma spmf_of_pmf_lazy_cont:
  "spmf_of_pmf (lazy_cont B vs pick upd fin k st)
   = lazy_cont_spmf B vs (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k st"
proof (induction k arbitrary: B vs st)
  case 0
  show ?case by simp
next
  case (Suc k)
  have ih: "lazy_cont_spmf B' vs' (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k
          = (\<lambda>s. spmf_of_pmf (lazy_cont B' vs' pick upd fin k s))" for B' vs'
    using Suc.IH[of B' vs'] by (intro ext) simp
  show ?case
    unfolding lazy_cont.simps lazy_cont_spmf.simps spmf_of_pmf_bind_spmf
  proof (rule bind_spmf_cong[OF refl])
    fix cmd
    show "spmf_of_pmf (case cmd of Inr out \<Rightarrow> return_pmf out
            | Inl j \<Rightarrow> if j \<in> B then upd st j (Some (hd vs)) \<bind> lazy_cont (B - {j}) (tl vs) pick upd fin k
                                else upd st j None \<bind> lazy_cont B vs pick upd fin k)
        = (case cmd of Inr out \<Rightarrow> return_spmf out
            | Inl j \<Rightarrow> if j \<in> B
                then spmf_of_pmf (upd st j (Some (hd vs))) \<bind>
                     lazy_cont_spmf (B - {j}) (tl vs) (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k
                else spmf_of_pmf (upd st j None) \<bind>
                     lazy_cont_spmf B vs (\<lambda>a. spmf_of_pmf (pick a)) (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k)"
      by (cases cmd)
         (simp_all del: bind_spmf_of_pmf spmf_of_pmf_bind
                   add: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf ih)
  qed
qed

theorem exchangeable_sum_lazy_designation:
  assumes finA: "finite A" and kr: "k + r \<le> card A"
  shows "lazy_sim_dealers \<Phi> A r init pick upd fin k = real_adaptive_dealers \<Phi> A init pick upd fin k"
proof -
  have "spmf_of_pmf (lazy_sim_dealers \<Phi> A r init pick upd fin k)
      = lazy_sim_spmf \<Phi> A r (\<lambda>a. spmf_of_pmf (init a)) (\<lambda>a. spmf_of_pmf (pick a))
          (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k"
    by (simp only: lazy_sim_dealers_def lazy_sim_spmf_def spmf_of_pmf_bind_spmf spmf_of_pmf_lazy_cont)
  also have "\<dots> = real_adaptive_spmf \<Phi> A (\<lambda>a. spmf_of_pmf (init a)) (\<lambda>a. spmf_of_pmf (pick a))
                    (\<lambda>s j vo. spmf_of_pmf (upd s j vo)) (\<lambda>a. spmf_of_pmf (fin a)) k"
    by (rule exchangeable_sum_lazy_designation_spmf[OF finA kr])
  also have "\<dots> = spmf_of_pmf (real_adaptive_dealers \<Phi> A init pick upd fin k)"
    by (simp only: real_adaptive_dealers_def real_adaptive_spmf_def spmf_of_pmf_bind_spmf spmf_of_pmf_real_cont)
  finally have "spmf (spmf_of_pmf (lazy_sim_dealers \<Phi> A r init pick upd fin k)) x
              = spmf (spmf_of_pmf (real_adaptive_dealers \<Phi> A init pick upd fin k)) x" for x
    by simp
  then show ?thesis
    by (intro pmf_eqI) simp
qed

text \<open>Pool specialization (r = 1: at least f + 1 qualified dealings, at most f corrupt/corrupted)
  and key-generation specialization (r = m_h: at least n - f qualified dealings, at most f corrupt/corrupted,
  n - 2f \<ge> m_h).\<close>

corollary lemma_x_pool_r1:
  assumes "finite A" and "f + 1 \<le> card A + bad" and "k + bad \<le> f"
  shows "lazy_sim_dealers \<Phi> A 1 init pick upd fin k = real_adaptive_dealers \<Phi> A init pick upd fin k"
  by (rule exchangeable_sum_lazy_designation[OF assms(1)]) (use assms(2,3) in linarith)

corollary lemma_x_dkg_mh:
  assumes "finite A" and "n - f \<le> card A + bad" and "k + bad \<le> f" and "m_h + 2 * f \<le> n"
  shows "lazy_sim_dealers \<Phi> A m_h init pick upd fin k = real_adaptive_dealers \<Phi> A init pick upd fin k"
  by (rule exchangeable_sum_lazy_designation[OF assms(1)]) (use assms(2,3,4) in linarith)

end
