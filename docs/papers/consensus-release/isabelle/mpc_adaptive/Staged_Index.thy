theory Staged_Index
  imports Adaptive_Core
begin

text \<open>
  Corruption between the stages of a run.

  \<open>Adaptive_Core\<close> lifts an identity for every fixed corrupted set to the set an adversary
  reaches (\<open>adaptive_from_static\<close>). There the sample is fixed and the view of a set is a
  function of the set and the sample. If parties corrupted in the middle of a run deviate from
  then on, this is no longer so: what a set sees depends on which parties were corrupted
  before which stage, because those parties changed the run.

  The index that makes the views functions again is the schedule: the list of the sets that
  were corrupted when each finished stage was left, and the current set. A run has stages
  0, 1, ..., S. In the transition from stage t to stage t + 1 the set A corrupted at that
  moment deviates, by a deviation that a rule \<open>\<Delta>\<close> chooses from the view of A at stage t;
  \<open>tr t st A \<delta>\<close> is the state after the transition. The adversary moves between transitions:
  it corrupts a party, or lets the run take its next transition.

  \<open>staged_views\<close> asks two things of the views, both about one state: the view of a smaller
  set is a function of the view of a larger set at the same stage (\<open>vw_set\<close>), and the view of
  a set at a stage is a function of its view one stage later, whatever happened in the
  transition (\<open>vw_time\<close>: a party does not forget before the erasure). From these,
  \<open>sview_res\<close>: the view at a schedule is a function of the view at every schedule that extends
  it. That is the hypothesis \<open>res\<close> of \<open>adaptive_from_static\<close>, so the lift goes through
  (\<open>staged_from_static\<close>): an identity between two experiments for every fixed schedule gives
  the identity for the schedule the adversary reaches, with its view there.
\<close>

section \<open>Schedules as an index\<close>

datatype smove = SCorrupt nat | SNext

text \<open>\<open>(p, C)\<close>: the sets with which the transitions 0, ..., length p - 1 were made, and the
  set corrupted now, at stage \<open>length p\<close>.\<close>

type_synonym sched = "nat set list \<times> nat set"

definition sstep :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> sched \<Rightarrow> smove \<Rightarrow> sched option" where
  "sstep n d S \<iota> mv = (case mv of
       SCorrupt j \<Rightarrow> (if j < n \<and> j \<notin> snd \<iota> \<and> card (snd \<iota>) < d then Some (fst \<iota>, insert j (snd \<iota>)) else None)
     | SNext \<Rightarrow> (if length (fst \<iota>) < S then Some (fst \<iota> @ [snd \<iota>], snd \<iota>) else None))"

definition sle :: "sched \<Rightarrow> sched \<Rightarrow> bool" where
  "sle \<iota> \<iota>' \<longleftrightarrow> length (fst \<iota>) \<le> length (fst \<iota>') \<and> take (length (fst \<iota>)) (fst \<iota>') = fst \<iota> \<and> snd \<iota> \<subseteq> snd \<iota>'"

definition ssets :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> sched set" where
  "ssets n d S C0 = {\<iota>. length (fst \<iota>) \<le> S \<and> set (fst \<iota>) \<subseteq> {C. C0 \<subseteq> C \<and> C \<subseteq> {..<n} \<and> card C \<le> d}
       \<and> C0 \<subseteq> snd \<iota> \<and> snd \<iota> \<subseteq> {..<n} \<and> card (snd \<iota>) \<le> d}"

interpretation sidx: aindex sle "sstep n d S" for n d S
proof
  show "sle \<iota> \<iota>" for \<iota> by (simp add: sle_def)
  show "sle a c" if ab: "sle a b" and bc: "sle b c" for a b c
  proof -
    from ab have 1: "length (fst a) \<le> length (fst b)" and 2: "take (length (fst a)) (fst b) = fst a"
      and 3: "snd a \<subseteq> snd b" by (simp_all add: sle_def)
    from bc have 4: "length (fst b) \<le> length (fst c)" and 5: "take (length (fst b)) (fst c) = fst b"
      and 6: "snd b \<subseteq> snd c" by (simp_all add: sle_def)
    have "take (length (fst a)) (fst c) = take (length (fst a)) (take (length (fst b)) (fst c))"
      using 1 by (simp add: min_def)
    also have "\<dots> = take (length (fst a)) (fst b)" by (simp only: 5)
    also have "\<dots> = fst a" by (rule 2)
    finally have 7: "take (length (fst a)) (fst c) = fst a" .
    have 8: "length (fst a) \<le> length (fst c)" using 1 4 by simp
    have 9: "snd a \<subseteq> snd c" using 3 6 by blast
    show ?thesis unfolding sle_def using 7 8 9 by blast
  qed
  show "sle \<iota> \<iota>'" if "sstep n d S \<iota> x = Some \<iota>'" for \<iota> x \<iota>'
    using that by (cases x) (auto simp add: sstep_def sle_def split: if_split_asm)
qed

lemma finite_ssets: "finite (ssets n d S C0)"
proof -
  have "ssets n d S C0 \<subseteq> {p. set p \<subseteq> Pow {..<n} \<and> length p \<le> S} \<times> Pow {..<n}"
    by (auto simp add: ssets_def)
  moreover have "finite ({p :: nat set list. set p \<subseteq> Pow {..<n} \<and> length p \<le> S} \<times> Pow {..<n})"
    by (intro finite_cartesian_product finite_lists_length_le) simp_all
  ultimately show ?thesis by (rule finite_subset)
qed

lemma sstep_ssets:
  assumes "\<iota> \<in> ssets n d S C0" "sstep n d S \<iota> mv = Some \<iota>'"
  shows "\<iota>' \<in> ssets n d S C0"
proof (cases mv)
  case (SCorrupt j)
  with assms(2) have j: "j < n" "j \<notin> snd \<iota>" "card (snd \<iota>) < d" "\<iota>' = (fst \<iota>, insert j (snd \<iota>))"
    by (auto simp add: sstep_def split: if_split_asm)
  have "finite (snd \<iota>)" using assms(1) by (auto simp add: ssets_def intro: finite_subset)
  then have "card (insert j (snd \<iota>)) = Suc (card (snd \<iota>))" using j(2) by simp
  then show ?thesis using assms(1) j by (auto simp add: ssets_def)
next
  case SNext
  with assms(2) have "length (fst \<iota>) < S" "\<iota>' = (fst \<iota> @ [snd \<iota>], snd \<iota>)"
    by (auto simp add: sstep_def split: if_split_asm)
  then show ?thesis using assms(1) by (auto simp add: ssets_def)
qed

lemma arun_ssets: "\<iota> \<in> ssets n d S C0 \<Longrightarrow> arun \<sigma> (sstep n d S) m \<iota> vw \<in> ssets n d S C0"
proof (induction m arbitrary: \<iota>)
  case 0 then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "\<sigma> (vw \<iota>)")
    case None
    then show ?thesis using Suc.prems by simp
  next
    case sa: (Some a)
    show ?thesis
    proof (cases "sstep n d S \<iota> a")
      case None
      then show ?thesis using Suc.prems sa by simp
    next
      case st: (Some \<iota>')
      have "\<iota>' \<in> ssets n d S C0" by (rule sstep_ssets[OF Suc.prems st])
      then have "arun \<sigma> (sstep n d S) m \<iota>' vw \<in> ssets n d S C0" by (rule Suc.IH)
      then show ?thesis using sa st by simp
    qed
  qed
qed

lemma sched0_ssets: "C0 \<subseteq> {..<n} \<Longrightarrow> card C0 \<le> d \<Longrightarrow> ([], C0) \<in> ssets n d S C0"
  by (simp add: ssets_def)

section \<open>A run in stages\<close>

locale staged_views =
  fixes tr :: "nat \<Rightarrow> 'st \<Rightarrow> nat set \<Rightarrow> 'dv \<Rightarrow> 'st"
    and \<Delta> :: "nat \<Rightarrow> nat set \<Rightarrow> 'v \<Rightarrow> 'dv"
    and vw :: "nat \<Rightarrow> nat set \<Rightarrow> 'st \<Rightarrow> 'v"
    and rs :: "nat \<Rightarrow> nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and rt :: "nat \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes vw_set: "C \<subseteq> C' \<Longrightarrow> vw t C st = rs t C (vw t C' st)"
    and vw_time: "vw t C st = rt t (vw (Suc t) C (tr t st A \<delta>))"
begin

text \<open>Transition t with the set A deviating: its deviation is chosen from its own view.\<close>

definition nxt :: "nat \<Rightarrow> 'st \<Rightarrow> nat set \<Rightarrow> 'st" where
  "nxt t st A = tr t st A (\<Delta> t A (vw t A st))"

text \<open>The transitions t, t + 1, ... with the sets of a list.\<close>

primrec srun :: "nat \<Rightarrow> 'st \<Rightarrow> nat set list \<Rightarrow> 'st" where
  "srun t st [] = st"
| "srun t st (A # p) = srun (Suc t) (nxt t st A) p"

lemma srun_append: "srun t st (p @ p') = srun (t + length p) (srun t st p) p'"
  by (induction p arbitrary: t st) simp_all

text \<open>The state at a schedule, and what the current set sees there. A view carries its stage.\<close>

definition sstate :: "sched \<Rightarrow> 'st \<Rightarrow> 'st" where
  "sstate \<iota> st = srun 0 st (fst \<iota>)"

definition sview :: "sched \<Rightarrow> 'st \<Rightarrow> nat \<times> 'v" where
  "sview \<iota> st = (length (fst \<iota>), vw (length (fst \<iota>)) (snd \<iota>) (sstate \<iota> st))"

text \<open>The state moves with the adversary's moves as a run does: a corruption leaves it, and
  \<open>SNext\<close> makes one transition with the set corrupted at that moment.\<close>

lemma sstate_corrupt: "sstate (p, insert j C) st = sstate (p, C) st"
  by (simp add: sstate_def)

lemma sstate_next: "sstate (p @ [C], C) st = nxt (length p) (sstate (p, C) st) C"
  by (simp add: sstate_def srun_append)

text \<open>From a view at stage \<open>s + m\<close> back to stage s.\<close>

primrec backn :: "nat \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> 'v" where
  "backn s 0 v = v"
| "backn s (Suc m) v = backn s m (rt (s + m) v)"

lemma vw_back: "backn t (length p) (vw (t + length p) C (srun t st p)) = vw t C st"
proof (induction p rule: rev_induct)
  case Nil show ?case by simp
next
  case (snoc A p)
  have "srun t st (p @ [A]) = nxt (t + length p) (srun t st p) A" by (simp add: srun_append)
  then have "vw (Suc (t + length p)) C (srun t st (p @ [A]))
      = vw (Suc (t + length p)) C (tr (t + length p) (srun t st p) A (\<Delta> (t + length p) A (vw (t + length p) A (srun t st p))))"
    by (simp add: nxt_def)
  then have "rt (t + length p) (vw (Suc (t + length p)) C (srun t st (p @ [A]))) = vw (t + length p) C (srun t st p)"
    by (simp add: vw_time[symmetric])
  then show ?case using snoc.IH by simp
qed

definition sres :: "sched \<Rightarrow> nat \<times> 'v \<Rightarrow> nat \<times> 'v" where
  "sres \<iota> u = (length (fst \<iota>), rs (length (fst \<iota>)) (snd \<iota>) (backn (length (fst \<iota>)) (fst u - length (fst \<iota>)) (snd u)))"

text \<open>The view at a schedule is a function of the view at any schedule that extends it.\<close>

theorem sview_res:
  assumes le: "sle \<iota> \<iota>'"
  shows "sview \<iota> st = sres \<iota> (sview \<iota>' st)"
proof -
  define p where "p = fst \<iota>"
  define q where "q = drop (length p) (fst \<iota>')"
  have pq: "fst \<iota>' = p @ q" using le by (metis append_take_drop_id p_def q_def sle_def)
  have sub: "snd \<iota> \<subseteq> snd \<iota>'" using le by (simp add: sle_def)
  have st': "sstate \<iota>' st = srun (length p) (sstate \<iota> st) q"
    by (simp add: sstate_def pq srun_append p_def)
  have "backn (length p) (length q) (vw (length p + length q) (snd \<iota>') (sstate \<iota>' st)) = vw (length p) (snd \<iota>') (sstate \<iota> st)"
    unfolding st' by (rule vw_back)
  moreover have "rs (length p) (snd \<iota>) (vw (length p) (snd \<iota>') (sstate \<iota> st)) = vw (length p) (snd \<iota>) (sstate \<iota> st)"
    by (rule vw_set[OF sub, symmetric])
  ultimately show ?thesis by (simp add: sview_def sres_def pq p_def[symmetric])
qed

text \<open>The staged analogue of \<open>arun_coincide\<close>: the schedule an adversary reaches is decided by
  its view at that schedule.\<close>

theorem staged_coincide:
  assumes "arun \<sigma> (sstep n d S) m \<iota>0 (\<lambda>\<iota>. sview \<iota> st) = \<iota>s"
  shows "arun \<sigma> (sstep n d S) m \<iota>0 (\<lambda>\<iota>. sres \<iota> (sview \<iota>s st)) = \<iota>s"
  by (rule sidx.arun_coincide[where vw = "\<lambda>\<iota>. sview \<iota> st", OF _ assms]) (rule sview_res)

text \<open>
  The staged analogue of \<open>adaptive_from_static\<close>. \<open>\<mu>\<close> is the distribution of the initial state
  (everybody's randomness), \<open>post\<close> what the run hands on. The other experiment has its own
  sample space, views and outputs, and its views restrict in the same way. If the two agree
  for every fixed schedule, they agree for the schedule the adversary reaches. \<open>d + S\<close> moves
  are all an adversary can make: at most d corruptions and S transitions.
\<close>

theorem staged_from_static:
  fixes \<mu> :: "'st spmf" and \<mu>' :: "'q spmf" and view' :: "sched \<Rightarrow> 'q \<Rightarrow> nat \<times> 'v"
    and post :: "sched \<Rightarrow> 'st \<Rightarrow> 'p" and post' :: "sched \<Rightarrow> 'q \<Rightarrow> 'p"
    and \<sigma> :: "nat \<times> 'v \<Rightarrow> smove option"
  assumes C0: "C0 \<subseteq> {..<n}" "card C0 \<le> d"
    and res': "\<And>\<iota> \<iota>' q. sle \<iota> \<iota>' \<Longrightarrow> view' \<iota> q = sres \<iota> (view' \<iota>' q)"
    and static: "\<And>\<iota>. \<iota> \<in> ssets n d S C0 \<Longrightarrow>
        map_spmf (\<lambda>st. (sview \<iota> st, post \<iota> st)) \<mu> = map_spmf (\<lambda>q. (view' \<iota> q, post' \<iota> q)) \<mu>'"
  shows "map_spmf (\<lambda>st. let \<iota> = arun \<sigma> (sstep n d S) (d + S) ([], C0) (\<lambda>\<iota>. sview \<iota> st) in (\<iota>, sview \<iota> st, post \<iota> st)) \<mu>
       = map_spmf (\<lambda>q. let \<iota> = arun \<sigma> (sstep n d S) (d + S) ([], C0) (\<lambda>\<iota>. view' \<iota> q) in (\<iota>, view' \<iota> q, post' \<iota> q)) \<mu>'"
proof (rule sidx.adaptive_from_static[where J = "ssets n d S C0" and res = sres])
  show "finite (ssets n d S C0)" by (rule finite_ssets)
  show "arun \<sigma> (sstep n d S) (d + S) ([], C0) vw' \<in> ssets n d S C0" for vw' :: "sched \<Rightarrow> nat \<times> 'v"
    by (rule arun_ssets[OF sched0_ssets[OF C0]])
  show "sview \<iota> st = sres \<iota> (sview \<iota>' st)" if "sle \<iota> \<iota>'" for \<iota> \<iota>' st using that by (rule sview_res)
  show "view' \<iota> q = sres \<iota> (view' \<iota>' q)" if "sle \<iota> \<iota>'" for \<iota> \<iota>' q using that by (rule res')
  show "map_spmf (\<lambda>st. (sview \<iota> st, post \<iota> st)) \<mu> = map_spmf (\<lambda>q. (view' \<iota> q, post' \<iota> q)) \<mu>'"
    if "\<iota> \<in> ssets n d S C0" for \<iota> using that by (rule static)
qed

end

section \<open>An instance\<close>

text \<open>
  A state is the list of the deviations made so far, the view of a set is the set and that
  list, and the rule answers with the size of the set plus the number of earlier deviations.
  Three parties, one corruption, two transitions: the adversary lets the first transition
  happen with nobody corrupted, corrupts party 2 if it then sees the deviation 0, and lets
  the second transition happen. It reaches the schedule \<open>([{}, {2}], {2})\<close>, and its view there
  shows the two deviations 0 and 2: the second one was made by the party corrupted in between.
\<close>

interpretation toy_staged: staged_views "\<lambda>t st A \<delta>. st @ [\<delta>]" "\<lambda>t A v. card A + length (snd v)"
  "\<lambda>t C st. (C, st)" "\<lambda>t C v. (fst v \<inter> C, snd v)" "\<lambda>t v. (fst v, butlast (snd v))"
  by unfold_locales auto

definition toy_sigma :: "nat \<times> nat set \<times> nat list \<Rightarrow> smove option" where
  "toy_sigma u = (if fst u = 0 then Some SNext
     else if fst u = 1 \<and> fst (snd u) = {} \<and> snd (snd u) = [0] then Some (SCorrupt 2)
     else if fst u = 1 then Some SNext else None)"

lemma toy_staged_run:
  "arun toy_sigma (sstep 3 1 2) (1 + 2) ([], {}) (\<lambda>\<iota>. toy_staged.sview \<iota> []) = ([{}, {2}], {2})"
  "toy_staged.sview ([{}, {2}], {2}) [] = (2, {2}, [0, 2])"
  by (simp_all add: toy_sigma_def sstep_def toy_staged.sview_def toy_staged.sstate_def toy_staged.nxt_def numeral_3_eq_3)

end
