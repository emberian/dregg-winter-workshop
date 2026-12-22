theory Commit_Program
  imports Threshold_MLKEM_Release.Random_Function
begin

text \<open>
  The opening commitments of the packed session, with the hash as a random oracle that is
  programmed.

  In round \<open>Commit\<close> every party posts the hash of (tag, session, party, salt, blind share, its
  shares of the public vector); the salt is 22 field elements that the party draws. The values
  under the hash are shown later: at the opening, or before it when the party is corrupted.
  Here a point is such a hash input and \<open>pts\<close> lists the points of the parties, one per party;
  the party index is part of the point, so the points are distinct. \<open>cs\<close> are the posted
  strings.

  Two oracles answer three kinds of query: a query to the rest of the game (\<open>Q\<close>, with a
  state of its own), a hash query, and the request to open the commitment of party j, which
  returns its point.
  \<^item> \<open>creal\<close>: the table of the hash holds \<open>pts ! j \<mapsto> cs ! j\<close> for every party from the start
    (the parties hashed their points when they committed, lemma \<open>cq_fresh\<close>).
  \<^item> \<open>cprog\<close>: the table starts empty, the strings \<open>cs\<close> are independent draws, and the entry
    of party j is written when its commitment is opened. A hash query at the point of a party
    whose commitment is not open yet is answered with a fresh value and sets a flag.

  \<open>commit_program_step\<close>: for every adversary the two games differ by at most the probability
  of the flag in the programmed game plus the probability that the programmed game does not
  end. Nothing is assumed about the adversary or about \<open>Q\<close>.

  The flag is the event that the adversary hashes a point before it is shown. A point contains
  a salt that is uniform among \<open>3329 ^ 22\<close> values and that nothing shows before the opening,
  so for an adversary that makes q hash queries the probability is at most q / 3329 ^ 22. That
  bound is not proved here: it needs the salts drawn at the opening instead of at the start,
  which is a second game hop. The statement is for a classical adversary; against a quantum
  one this step is an adaptive reprogramming of the oracle, which is not treated.
\<close>

section \<open>The table of the commitments that are not open\<close>

definition is_unop :: "'x list \<Rightarrow> nat set \<Rightarrow> 'x \<Rightarrow> bool" where
  "is_unop pts R x \<longleftrightarrow> (\<exists>i<length pts. i \<notin> R \<and> pts ! i = x)"

definition unop :: "'x list \<Rightarrow> 'z list \<Rightarrow> nat set \<Rightarrow> ('x \<rightharpoonup> 'z)" where
  "unop pts cs R = (\<lambda>x. if is_unop pts R x then map_of (zip pts cs) x else None)"

lemma unop_empty:
  assumes "length cs = length pts"
  shows "unop pts cs {} = map_of (zip pts cs)"
proof (rule ext)
  fix x
  show "unop pts cs {} x = map_of (zip pts cs) x"
  proof (cases "x \<in> set pts")
    case True
    then have "is_unop pts {} x" by (auto simp add: is_unop_def in_set_conv_nth)
    then show ?thesis by (simp add: unop_def)
  next
    case False
    then have "map_of (zip pts cs) x = None" using assms by (simp add: map_of_zip_is_None)
    then show ?thesis by (simp add: unop_def)
  qed
qed

lemma unop_open:
  assumes "distinct pts" "length cs = length pts" "j < length pts" "j \<notin> R"
  shows "T(pts ! j \<mapsto> cs ! j) ++ unop pts cs (insert j R) = T ++ unop pts cs R"
proof (rule ext)
  fix x
  show "(T(pts ! j \<mapsto> cs ! j) ++ unop pts cs (insert j R)) x = (T ++ unop pts cs R) x"
  proof (cases "x = pts ! j")
    case True
    have a: "\<not> is_unop pts (insert j R) (pts ! j)"
      using assms(1,3) by (auto simp add: is_unop_def nth_eq_iff_index_eq)
    have b: "is_unop pts R (pts ! j)" using assms(3,4) by (auto simp add: is_unop_def)
    have c: "map_of (zip pts cs) (pts ! j) = Some (cs ! j)" using assms by (simp add: map_of_zip_nth)
    show ?thesis by (simp add: True map_add_def unop_def a b c)
  next
    case False
    have "is_unop pts (insert j R) x \<longleftrightarrow> is_unop pts R x" using False by (auto simp add: is_unop_def)
    then show ?thesis using False by (simp add: map_add_def unop_def split: option.split)
  qed
qed

lemma unop_same:
  assumes "\<not> (j < length pts \<and> j \<notin> R)"
  shows "unop pts cs (insert j R) = unop pts cs R"
proof -
  have "is_unop pts (insert j R) x \<longleftrightarrow> is_unop pts R x" for x
    using assms by (auto simp add: is_unop_def)
  then show ?thesis by (simp add: unop_def fun_eq_iff)
qed

lemma ro_add:
  assumes "M x = None"
  shows "ro zgen (T ++ M) x = map_spmf (\<lambda>(y, T'). (y, T' ++ M)) (ro zgen T x)"
proof (cases "T x")
  case None
  have nd: "x \<notin> dom M" using assms by (simp add: domIff)
  have a: "(T ++ M) x = None" using None assms by (simp add: map_add_def)
  show ?thesis by (simp add: ro_def a None spmf.map_comp o_def map_add_upd_left[OF nd])
next
  case (Some v)
  have a: "(T ++ M) x = Some v" using Some assms by (simp add: map_add_def)
  show ?thesis by (simp add: ro_def a Some)
qed

section \<open>The oracles\<close>

fun creal :: "'z spmf \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> 'x list
    \<Rightarrow> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<Rightarrow> 'q + 'x + nat
    \<Rightarrow> (('r + 'z + 'x option) \<times> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set) spmf" where
  "creal zgen Q pts (T, s, R) (Inl q) = map_spmf (\<lambda>(r, s'). (Inl r, T, s', R)) (Q s q)"
| "creal zgen Q pts (T, s, R) (Inr (Inl x)) = map_spmf (\<lambda>(y, T'). (Inr (Inl y), T', s, R)) (ro zgen T x)"
| "creal zgen Q pts (T, s, R) (Inr (Inr j))
     = return_spmf (Inr (Inr (if j < length pts then Some (pts ! j) else None)), T, s, insert j R)"

text \<open>The same, failing on a hash query at the point of a commitment that is not open.\<close>

fun cstop :: "'z spmf \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> 'x list
    \<Rightarrow> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<Rightarrow> 'q + 'x + nat
    \<Rightarrow> (('r + 'z + 'x option) \<times> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set) spmf" where
  "cstop zgen Q pts (T, s, R) (Inl q) = map_spmf (\<lambda>(r, s'). (Inl r, T, s', R)) (Q s q)"
| "cstop zgen Q pts (T, s, R) (Inr (Inl x))
     = (if is_unop pts R x then return_pmf None
        else map_spmf (\<lambda>(y, T'). (Inr (Inl y), T', s, R)) (ro zgen T x))"
| "cstop zgen Q pts (T, s, R) (Inr (Inr j))
     = return_spmf (Inr (Inr (if j < length pts then Some (pts ! j) else None)), T, s, insert j R)"

text \<open>The programmed oracle. Its state has the flag as last component.\<close>

fun cprog :: "'z spmf \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> 'x list \<Rightarrow> 'z list
    \<Rightarrow> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool \<Rightarrow> 'q + 'x + nat
    \<Rightarrow> (('r + 'z + 'x option) \<times> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool) spmf" where
  "cprog zgen Q pts cs (T, s, R, bad) (Inl q) = map_spmf (\<lambda>(r, s'). (Inl r, T, s', R, bad)) (Q s q)"
| "cprog zgen Q pts cs (T, s, R, bad) (Inr (Inl x))
     = map_spmf (\<lambda>(y, T'). (Inr (Inl y), T', s, R, bad \<or> is_unop pts R x)) (ro zgen T x)"
| "cprog zgen Q pts cs (T, s, R, bad) (Inr (Inr j))
     = return_spmf (Inr (Inr (if j < length pts then Some (pts ! j) else None)),
         (if j < length pts \<and> j \<notin> R then T(pts ! j \<mapsto> cs ! j) else T), s, insert j R, bad)"

definition cbad :: "('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool \<Rightarrow> bool" where
  "cbad t = snd (snd (snd t))"

text \<open>The state of the real oracle that corresponds to a state of the programmed one: the
  entries of the commitments that are not open are added to the table.\<close>

definition cproj :: "'x list \<Rightarrow> 'z list \<Rightarrow> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set \<times> bool \<Rightarrow> ('x \<rightharpoonup> 'z) \<times> 's \<times> nat set" where
  "cproj pts cs t = (fst t ++ unop pts cs (fst (snd (snd t))), fst (snd t), fst (snd (snd t)))"

lemma cstop_le: "ord_spmf (=) (cstop zgen Q pts st q) (creal zgen Q pts st q)"
proof -
  obtain T s R where st: "st = (T, s, R)" by (cases st)
  show ?thesis
  proof (cases q)
    case (Inl q') then show ?thesis by (simp add: st)
  next
    case q2: (Inr q2)
    show ?thesis by (cases q2) (simp_all add: st q2)
  qed
qed

lemma cprog_sticky:
  assumes "cbad t" "(a, t') \<in> set_spmf (cprog zgen Q pts cs t q)"
  shows "cbad t'"
proof -
  obtain T s R b where t: "t = (T, s, R, b)" by (cases t)
  show ?thesis
  proof (cases q)
    case (Inl q') then show ?thesis using assms by (auto simp add: t cbad_def)
  next
    case q2: (Inr q2)
    show ?thesis using assms by (cases q2) (auto simp add: t q2 cbad_def)
  qed
qed

text \<open>One step: the stopping oracle on the corresponding state is the programmed oracle with
  the flagged outcomes removed.\<close>

lemma cstep:
  assumes d: "distinct pts" and l: "length cs = length pts" and nb: "\<not> cbad t"
  shows "cstop zgen Q pts (cproj pts cs t) q
       = cprog zgen Q pts cs t q \<bind> (\<lambda>(a, t'). if cbad t' then return_pmf None else return_spmf (a, cproj pts cs t'))"
proof -
  obtain T s R where t: "t = (T, s, R, False)" using nb by (cases t) (auto simp add: cbad_def)
  show ?thesis
  proof (cases q)
    case (Inl q')
    show ?thesis unfolding Inl t
      by (simp add: cproj_def cbad_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  next
    case q2: (Inr q2)
    show ?thesis
    proof (cases q2)
      case x: (Inl x)
      show ?thesis
      proof (cases "is_unop pts R x")
        case True
        then show ?thesis unfolding q2 x t
          by (simp add: cproj_def cbad_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      next
        case False
        then have n: "unop pts cs R x = None" by (simp add: unop_def)
        show ?thesis unfolding q2 x t using False
          by (simp add: cproj_def cbad_def ro_add[where M="unop pts cs R" and x=x, OF n] map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      qed
    next
      case j: (Inr j)
      show ?thesis
      proof (cases "j < length pts \<and> j \<notin> R")
        case True
        then show ?thesis unfolding q2 j t using unop_open[OF d l, of j R T]
          by (simp add: cproj_def cbad_def)
      next
        case False
        then have "unop pts cs (insert j R) = unop pts cs R" by (rule unop_same)
        then show ?thesis unfolding q2 j t using False by (auto simp add: cproj_def cbad_def)
      qed
    qed
  qed
qed

lemma keep_le: "ord_spmf (=) (p \<bind> keep P) p"
proof -
  have "ord_spmf (=) (p \<bind> keep P) (p \<bind> return_spmf)"
    by (rule ord_spmf_bind_reflI) (simp add: keep_def)
  then show ?thesis by simp
qed

section \<open>The commitments as hash queries\<close>

text \<open>The parties hash their points one after the other. For distinct points that are not in
  the table this is: independent strings, and the table with those entries added.\<close>

primrec cq :: "'z spmf \<Rightarrow> 'x list \<Rightarrow> ('x \<rightharpoonup> 'z) \<Rightarrow> ('z list \<times> ('x \<rightharpoonup> 'z)) spmf" where
  "cq zgen [] T = return_spmf ([], T)"
| "cq zgen (x # xs) T = ro zgen T x \<bind> (\<lambda>(y, T'). cq zgen xs T' \<bind> (\<lambda>(ys, T''). return_spmf (y # ys, T'')))"

lemma cq_fresh:
  "distinct xs \<Longrightarrow> set xs \<inter> dom T = {}
   \<Longrightarrow> cq zgen xs T = map_spmf (\<lambda>ys. (ys, T ++ map_of (zip xs ys))) (iid (length xs) zgen)"
proof (induction xs arbitrary: T)
  case Nil show ?case by simp
next
  case (Cons x xs)
  have Tx: "T x = None" using Cons.prems(2) by (auto simp add: domIff)
  have dj: "set xs \<inter> dom (T(x \<mapsto> y)) = {}" for y
  proof -
    have "x \<notin> set xs" using Cons.prems(1) by simp
    moreover have "set xs \<inter> dom T = {}" using Cons.prems(2) by auto
    ultimately show ?thesis by auto
  qed
  have dx: "distinct xs" using Cons.prems(1) by simp
  have ih: "cq zgen xs (T(x \<mapsto> y)) = map_spmf (\<lambda>ys. (ys, T(x \<mapsto> y) ++ map_of (zip xs ys))) (iid (length xs) zgen)" for y
    by (rule Cons.IH[OF dx dj])
  have e: "T(x \<mapsto> y) ++ map_of (zip xs ys) = T ++ map_of (zip (x # xs) (y # ys))" if "length ys = length xs" for y ys
  proof -
    have "dom (map_of (zip xs ys)) = set xs" using that by (simp add: dom_map_of_zip)
    then have "x \<notin> dom (map_of (zip xs ys))" using Cons.prems(1) by simp
    then show ?thesis by (simp add: map_add_upd_left)
  qed
  have "cq zgen (x # xs) T
      = zgen \<bind> (\<lambda>y. iid (length xs) zgen \<bind> (\<lambda>ys. return_spmf (y # ys, T(x \<mapsto> y) ++ map_of (zip xs ys))))"
    using Tx by (simp add: ro_def ih map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = zgen \<bind> (\<lambda>y. iid (length xs) zgen \<bind> (\<lambda>ys. return_spmf (y # ys, T ++ map_of (zip (x # xs) (y # ys)))))"
    by (intro bind_spmf_cong refl) (drule set_iid_length, simp add: e)
  also have "\<dots> = map_spmf (\<lambda>ys. (ys, T ++ map_of (zip (x # xs) ys))) (iid (length (x # xs)) zgen)"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?case .
qed

section \<open>The two games and the step\<close>

text \<open>
  \<open>ini\<close> draws the points and the initial state of the rest of the game (the session up to
  the commitments, the salts included). The adversary is given the posted strings.
\<close>

locale commit_program =
  fixes zgen :: "'z spmf"
    and Q :: "'s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf"
    and ini :: "('x list \<times> 's) spmf"
  assumes ini_distinct: "(pts, s0) \<in> set_spmf ini \<Longrightarrow> distinct pts"
begin

definition commit_real :: "('z list \<Rightarrow> (bool, 'q + 'x + nat, 'r + 'z + 'x option) gpv) \<Rightarrow> bool spmf" where
  "commit_real \<A> = ini \<bind> (\<lambda>(pts, s0). iid (length pts) zgen \<bind> (\<lambda>cs.
     map_spmf fst (exec_gpv (creal zgen Q pts) (\<A> cs) (map_of (zip pts cs), s0, {}))))"

text \<open>The same game with the commitments made by hash queries.\<close>

definition commit_real_q :: "('z list \<Rightarrow> (bool, 'q + 'x + nat, 'r + 'z + 'x option) gpv) \<Rightarrow> bool spmf" where
  "commit_real_q \<A> = ini \<bind> (\<lambda>(pts, s0). cq zgen pts Map.empty \<bind> (\<lambda>(cs, T0).
     map_spmf fst (exec_gpv (creal zgen Q pts) (\<A> cs) (T0, s0, {}))))"

lemma commit_real_q: "commit_real_q \<A> = commit_real \<A>"
  unfolding commit_real_q_def commit_real_def
  by (rule bind_spmf_cong[OF refl])
     (auto simp add: cq_fresh[OF ini_distinct] bind_map_spmf o_def)

text \<open>The programmed game returns the adversary's output and the flag.\<close>

definition commit_prog :: "('z list \<Rightarrow> (bool, 'q + 'x + nat, 'r + 'z + 'x option) gpv) \<Rightarrow> (bool \<times> bool) spmf" where
  "commit_prog \<A> = ini \<bind> (\<lambda>(pts, s0). iid (length pts) zgen \<bind> (\<lambda>cs.
     map_spmf (\<lambda>(b, t). (b, cbad t)) (exec_gpv (cprog zgen Q pts cs) (\<A> cs) (Map.empty, s0, {}, False))))"

definition commit_hit :: "('z list \<Rightarrow> (bool, 'q + 'x + nat, 'r + 'z + 'x option) gpv) \<Rightarrow> real" where
  "commit_hit \<A> = measure (measure_spmf (commit_prog \<A>)) {x. snd x}"

theorem commit_program_step:
  "\<bar>spmf (commit_real \<A>) True - spmf (map_spmf fst (commit_prog \<A>)) True\<bar>
   \<le> commit_hit \<A> + (1 - weight_spmf (commit_prog \<A>))"
proof -
  define Rk where "Rk pts s0 cs = exec_gpv (creal zgen Q pts) (\<A> cs) (map_of (zip pts cs), s0, {})"
    for pts :: "'x list" and s0 :: 's and cs :: "'z list"
  define Sk where "Sk pts s0 cs = exec_gpv (cstop zgen Q pts) (\<A> cs) (map_of (zip pts cs), s0, {})"
    for pts :: "'x list" and s0 :: 's and cs :: "'z list"
  define Pk where "Pk pts s0 cs = exec_gpv (cprog zgen Q pts cs) (\<A> cs) (Map.empty, s0, {}, False)"
    for pts :: "'x list" and s0 :: 's and cs :: "'z list"
  define St where "St = ini \<bind> (\<lambda>(pts, s0). iid (length pts) zgen \<bind> (\<lambda>cs. map_spmf fst (Sk pts s0 cs)))"
  have r: "commit_real \<A> = ini \<bind> (\<lambda>(pts, s0). iid (length pts) zgen \<bind> (\<lambda>cs. map_spmf fst (Rk pts s0 cs)))"
    by (simp add: commit_real_def Rk_def)
  have p: "commit_prog \<A> = ini \<bind> (\<lambda>(pts, s0). iid (length pts) zgen \<bind> (\<lambda>cs.
      map_spmf (\<lambda>(b, t). (b, cbad t)) (Pk pts s0 cs)))"
    by (simp add: commit_prog_def Pk_def)
  have k1: "ord_spmf (=) (map_spmf fst (Sk pts s0 cs)) (map_spmf fst (Rk pts s0 cs))" for pts s0 cs
    unfolding Sk_def Rk_def by (rule ord_spmf_mapI) (rule ord_spmf_exec_gpv, rule cstop_le)
  have le_r: "ord_spmf (=) St (commit_real \<A>)"
    unfolding St_def r by (auto intro!: ord_spmf_bind_reflI k1)
  have pt: "map_spmf fst (Sk pts s0 cs)
      = map_spmf fst (map_spmf (\<lambda>(b, t). (b, cbad t)) (Pk pts s0 cs) \<bind> keep (\<lambda>x. \<not> snd x))"
    if i: "(pts, s0) \<in> set_spmf ini" and c: "cs \<in> set_spmf (iid (length pts) zgen)" for pts s0 cs
  proof -
    have l: "length cs = length pts" using c by (rule set_iid_length)
    have d: "distinct pts" using i by (rule ini_distinct)
    have e: "cproj pts cs (Map.empty, s0, {}, False) = (map_of (zip pts cs), s0, {})"
      by (simp add: cproj_def unop_empty[OF l])
    have "exec_gpv (cstop zgen Q pts) (\<A> cs) (cproj pts cs (Map.empty, s0, {}, False))
        = exec_gpv (cprog zgen Q pts cs) (\<A> cs) (Map.empty, s0, {}, False)
          \<bind> (\<lambda>(a, t'). if cbad t' then return_pmf None else return_spmf (a, cproj pts cs t'))"
      apply (rule exec_gpv_flag[where bad=cbad])
        apply (erule cstep[OF d l])
       apply (erule (1) cprog_sticky)
      apply (simp add: cbad_def)
      done
    then have sk: "Sk pts s0 cs = Pk pts s0 cs
        \<bind> (\<lambda>(a, t'). if cbad t' then return_pmf None else return_spmf (a, cproj pts cs t'))"
      by (simp add: Sk_def Pk_def e)
    show ?thesis
      unfolding sk map_spmf_conv_bind_spmf bind_spmf_assoc
      by (rule bind_spmf_cong[OF refl]) (auto simp add: keep_def)
  qed
  have St2: "St = map_spmf fst (commit_prog \<A> \<bind> keep (\<lambda>x. \<not> snd x))"
  proof -
    have "St = ini \<bind> (\<lambda>(pts, s0). iid (length pts) zgen \<bind> (\<lambda>cs.
        map_spmf fst (map_spmf (\<lambda>(b, t). (b, cbad t)) (Pk pts s0 cs) \<bind> keep (\<lambda>x. \<not> snd x))))"
      unfolding St_def by (rule bind_spmf_cong[OF refl]) (auto intro!: bind_spmf_cong[OF refl] simp add: pt)
    also have "\<dots> = map_spmf fst (commit_prog \<A> \<bind> keep (\<lambda>x. \<not> snd x))"
      unfolding p by (simp add: map_bind_spmf bind_spmf_assoc o_def split_def)
    finally show ?thesis .
  qed
  have le_p: "ord_spmf (=) St (map_spmf fst (commit_prog \<A>))"
    unfolding St2 by (rule ord_spmf_mapI) (rule keep_le)
  have wSt: "weight_spmf St = measure (measure_spmf (commit_prog \<A>)) {x. \<not> snd x}"
  proof -
    have "weight_spmf St = weight_spmf (commit_prog \<A> \<upharpoonleft> {x. \<not> snd x})"
      by (simp add: St2 restrict_conv_keep)
    also have "\<dots> = measure (measure_spmf (commit_prog \<A>)) {x. \<not> snd x}"
      by (simp add: weight_spmf_def)
    finally show ?thesis .
  qed
  have W: "weight_spmf (commit_prog \<A>) = commit_hit \<A> + measure (measure_spmf (commit_prog \<A>)) {x. \<not> snd x}"
    unfolding commit_hit_def using weight_split[of "commit_prog \<A>" snd] by simp
  have a1: "spmf St True \<le> spmf (commit_real \<A>) True" using le_r by (rule ord_spmf_eq_leD)
  have a2: "spmf (commit_real \<A>) True - spmf St True \<le> weight_spmf (commit_real \<A>) - weight_spmf St"
    using le_r by (rule ord_spmf_diff_weight)
  have b1: "spmf St True \<le> spmf (map_spmf fst (commit_prog \<A>)) True" using le_p by (rule ord_spmf_eq_leD)
  have b2: "spmf (map_spmf fst (commit_prog \<A>)) True - spmf St True
      \<le> weight_spmf (map_spmf fst (commit_prog \<A>)) - weight_spmf St"
    using le_p by (rule ord_spmf_diff_weight)
  have w0: "weight_spmf (map_spmf fst (commit_prog \<A>)) = weight_spmf (commit_prog \<A>)" by simp
  have w1: "weight_spmf (commit_real \<A>) \<le> 1" by (rule weight_spmf_le_1)
  have w2: "weight_spmf (commit_prog \<A>) \<le> 1" by (rule weight_spmf_le_1)
  show ?thesis using a1 a2 b1 b2 w0 w1 w2 wSt W by linarith
qed

end

text \<open>An instance: two parties whose points are their indices, strings that are fair bits, a
  rest of the game that answers nothing.\<close>

interpretation toy_commit: commit_program coin_spmf "\<lambda>(s :: unit) (q :: unit). return_spmf ((), s)"
  "return_spmf ([0, 1 :: nat], ())"
  by unfold_locales simp

end
