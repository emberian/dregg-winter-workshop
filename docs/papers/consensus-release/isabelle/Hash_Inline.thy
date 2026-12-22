theory Hash_Inline
  imports Leaf_Hiding_GGM Tickets_Multi
begin

text \<open>
  Tools for games in which the adversary queries a hash oracle beside the key-derivation oracle.

  A program with both oracles is a generative value whose queries are \<open>Inl x\<close> (the hash at x)
  and \<open>Inr w\<close> (the other oracle at w). \<open>hin F H\<close> is H with every hash query answered by the
  function F: a program for the other oracle alone. A game with a random-oracle hash is then
  "draw F uniformly, run the game on \<open>hin F\<close> of every stage".
\<close>

section \<open>A program with its hash queries answered by a function\<close>

definition hcal :: "('x \<Rightarrow> 'l) \<Rightarrow> unit \<Rightarrow> 'x + 'w \<Rightarrow> (('l + 'r) \<times> unit, 'w, 'r) gpv" where
  "hcal F u q = (case q of Inl x \<Rightarrow> Done (Inl (F x), ()) | Inr w \<Rightarrow> Pause w (\<lambda>r. Done (Inr r, ())))"

definition hin :: "('x \<Rightarrow> 'l) \<Rightarrow> ('a, 'x + 'w, 'l + 'r) gpv \<Rightarrow> ('a, 'w, 'r) gpv" where
  "hin F H = map_gpv fst id (inline (hcal F) H ())"

lemma hin_Done [simp]: "hin F (Done x) = Done x"
  by (simp add: hin_def)

lemma hin_Fail [simp]: "hin F Fail = Fail"
  by (simp add: hin_def)

lemma hin_lift [simp]: "hin F (lift_spmf p) = lift_spmf p"
  by (simp add: hin_def map_lift_spmf spmf.map_comp o_def)

lemma hin_bind: "hin F (bind_gpv H K) = bind_gpv (hin F H) (\<lambda>x. hin F (K x))"
  by (simp add: hin_def map_gpv_id_bind_gpv bind_map_gpv o_def split_def)

lemma hin_hash [simp]: "hin F (Pause (Inl x) K) = hin F (K (Inl (F x)))"
  by (simp add: hin_def hcal_def)

lemma hin_query [simp]: "hin F (Pause (Inr w) K) = Pause w (\<lambda>r. hin F (K (Inr r)))"
  by (simp add: hin_def hcal_def o_def)

lemma hin_if: "hin F (if c then H else H') = (if c then hin F H else hin F H')"
  by simp

text \<open>Running \<open>hin F H\<close> against an oracle is running H against the logging hash oracle of theory
  Leaf_Hiding beside that oracle, whatever the log holds at the start.\<close>

lemma exec_hin:
  "exec_gpv orc (hin F H) t = map_spmf (\<lambda>r. (fst r, snd (snd r))) (exec_gpv (por (hor F) orc) H (s, t))"
proof -
  let ?O1 = "\<lambda>(s' :: unit, s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv orc (hcal F s' y) s)"
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> snd s1' = snd s2')
      (exec_gpv ?O1 H ((), t)) (exec_gpv (por (hor F) orc) H (s, t))"
  proof (rule exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. snd s1 = snd s2"])
    show "snd ((), t) = snd (s, t)" by simp
  next
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> snd s1' = snd s2') (?O1 s1 q) (por (hor F) orc s2 q)"
      if X: "snd s1 = snd s2" for s1 s2 q
    proof (cases q)
      case (Inl x)
      then show ?thesis using X by (simp add: hcal_def por_def hor_def split_def)
    next
      case (Inr w)
      then show ?thesis using X
        by (simp add: hcal_def por_def split_def spmf_rel_map map_spmf_conv_bind_spmf[symmetric] spmf.map_comp o_def)
           (rule rel_spmf_reflI, simp)
    qed
  qed
  then have "rel_spmf (=) (map_spmf (\<lambda>(x, s', s). (x, s)) (exec_gpv ?O1 H ((), t)))
      (map_spmf (\<lambda>r. (fst r, snd (snd r))) (exec_gpv (por (hor F) orc) H (s, t)))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then have e: "map_spmf (\<lambda>(x, s', s). (x, s)) (exec_gpv ?O1 H ((), t))
      = map_spmf (\<lambda>r. (fst r, snd (snd r))) (exec_gpv (por (hor F) orc) H (s, t))"
    by (simp add: spmf_rel_eq)
  show ?thesis
    unfolding hin_def exec_gpv_map_gpv_id exec_gpv_inline e[symmetric]
    by (simp add: spmf.map_comp o_def split_def apfst_def map_prod_def)
qed

lemma lossless_hin:
  assumes "lossless_gpv \<I>_full H"
  shows "lossless_gpv \<I>_full (hin F H)"
  unfolding hin_def
  by (auto intro!: lossless_inline[where \<I> = \<I>_full] assms simp add: hcal_def split: sum.split)

section \<open>Asking the hash at a list of points\<close>

primrec mapG :: "('a \<Rightarrow> ('b, 'o, 'i) gpv) \<Rightarrow> 'a list \<Rightarrow> ('b list, 'o, 'i) gpv" where
  "mapG f [] = Done []"
| "mapG f (x # xs) = bind_gpv (f x) (\<lambda>y. bind_gpv (mapG f xs) (\<lambda>ys. Done (y # ys)))"

lemma hin_mapG:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> hin F (f x) = Done (g x)"
  shows "hin F (mapG f xs) = Done (map g xs)"
  using assms by (induction xs) (simp_all add: hin_bind)

lemma lossless_mapG:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> lossless_gpv \<I>_full (f x)"
  shows "lossless_gpv \<I>_full (mapG f xs)"
  using assms by (induction xs) simp_all

section \<open>How many hash points a program adds to the log\<close>

text \<open>\<open>hcnt orc c H\<close>: beside the oracle \<open>orc\<close>, with any hash function and from any state, a run of
  H leaves at most c more points in the hash log.\<close>

definition hcnt :: "('t \<Rightarrow> 'w \<Rightarrow> ('r \<times> 't) spmf) \<Rightarrow> nat \<Rightarrow> ('a, 'x::finite + 'w, 'l + 'r) gpv \<Rightarrow> bool" where
  "hcnt orc c H \<longleftrightarrow> (\<forall>F s t y. y \<in> set_spmf (exec_gpv (por (hor F) orc) H (s, t)) \<longrightarrow> card (fst (snd y)) \<le> card s + c)"

lemma hcntD:
  assumes "hcnt orc c H" "y \<in> set_spmf (exec_gpv (por (hor F) orc) H (s, t))"
  shows "card (fst (snd y)) \<le> card s + c"
  using assms unfolding hcnt_def by blast

lemma hcnt_Done [simp]: "hcnt orc c (Done x)"
  by (simp add: hcnt_def)

lemma hcnt_mono: "hcnt orc c H \<Longrightarrow> c \<le> d \<Longrightarrow> hcnt orc d H"
  unfolding hcnt_def by (meson add_left_mono order_trans)

lemma hcnt_lift [simp]: "hcnt orc c (lift_spmf p)"
  by (auto simp add: hcnt_def)

lemma hcnt_bind:
  assumes g: "hcnt orc c H" and f: "\<And>x. hcnt orc d (K x)"
  shows "hcnt orc (c + d) (bind_gpv H K)"
  unfolding hcnt_def
proof (intro allI impI)
  fix F s t y
  assume "y \<in> set_spmf (exec_gpv (por (hor F) orc) (bind_gpv H K) (s, t))"
  then obtain xs where xs: "xs \<in> set_spmf (exec_gpv (por (hor F) orc) H (s, t))"
    and y: "y \<in> set_spmf (exec_gpv (por (hor F) orc) (K (fst xs)) (snd xs))"
    by (auto simp add: exec_gpv_bind split_def)
  have 1: "card (fst (snd xs)) \<le> card s + c" by (rule hcntD[OF g xs])
  have "y \<in> set_spmf (exec_gpv (por (hor F) orc) (K (fst xs)) (fst (snd xs), snd (snd xs)))" using y by simp
  then have 2: "card (fst (snd y)) \<le> card (fst (snd xs)) + d" by (rule hcntD[OF f])
  show "card (fst (snd y)) \<le> card s + (c + d)" using 1 2 by linarith
qed

lemma hcnt_hash:
  assumes "\<And>r. hcnt orc c (K r)"
  shows "hcnt orc (Suc c) (Pause (Inl x) K)"
  unfolding hcnt_def
proof (intro allI impI)
  fix F s t y
  assume "y \<in> set_spmf (exec_gpv (por (hor F) orc) (Pause (Inl x) K) (s, t))"
  then have "y \<in> set_spmf (exec_gpv (por (hor F) orc) (K (Inl (F x))) (insert x s, t))"
    by (simp add: por_def hor_def)
  then have "card (fst (snd y)) \<le> card (insert x s) + c" by (rule hcntD[OF assms])
  moreover have "card (insert x s) \<le> Suc (card s)" by (simp add: card_insert_if)
  ultimately show "card (fst (snd y)) \<le> card s + Suc c" by linarith
qed

lemma hcnt_query:
  assumes "\<And>r. hcnt orc c (K r)"
  shows "hcnt orc c (Pause (Inr w) K)"
  unfolding hcnt_def
proof (intro allI impI)
  fix F s t y
  assume "y \<in> set_spmf (exec_gpv (por (hor F) orc) (Pause (Inr w) K) (s, t))"
  then obtain r t' where "y \<in> set_spmf (exec_gpv (por (hor F) orc) (K (Inr r)) (s, t'))"
    by (auto simp add: por_def)
  then show "card (fst (snd y)) \<le> card s + c" by (rule hcntD[OF assms])
qed

lemma hcnt_mapG:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> hcnt orc c (f x)"
  shows "hcnt orc (length xs * c) (mapG f xs)"
  using assms
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have a: "hcnt orc c (f x)" by (rule Cons.prems) simp
  have b: "hcnt orc (length xs * c) (mapG f xs)" by (rule Cons.IH) (simp add: Cons.prems)
  have "hcnt orc (c + (length xs * c + 0)) (bind_gpv (f x) (\<lambda>y. bind_gpv (mapG f xs) (\<lambda>ys. Done (y # ys))))"
    by (rule hcnt_bind[OF a], rule hcnt_bind[OF b]) simp
  then show ?case by simp
qed

text \<open>A program that asks at most c hash queries (CryptHOL's interaction bound on the queries
  \<open>Inl\<close>) adds at most c points, beside any oracle.\<close>

lemma hcnt_bounded:
  assumes "interaction_bounded_by' isl H c"
  shows "hcnt orc c H"
  unfolding hcnt_def
proof (intro allI impI)
  fix F s t y
  assume y: "y \<in> set_spmf (exec_gpv (por (hor F) orc) H (s, t))"
  have run: "(fst y, snd y) \<in> set_spmf (exec_gpv (por (hor F) orc) H (s, t))" using y by simp
  have "card (fst (snd y)) \<le> c + card (fst (s, t))"
  proof (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF assms run, where count = "\<lambda>st. card (fst st)"], goal_cases)
    case (1 st q r s')
    then show ?case by (cases q) (auto simp add: por_def hor_def card_insert_if)
  next
    case (2 st q r s')
    then show ?case by (cases q) (auto simp add: por_def)
  qed simp_all
  then show "card (fst (snd y)) \<le> card s + c" by simp
qed

end
