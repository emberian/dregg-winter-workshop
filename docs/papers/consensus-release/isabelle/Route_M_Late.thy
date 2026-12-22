theory Route_M_Late
  imports Route_M_CCA
begin

text \<open>
  Summed release with members corrupted after the keys exist. In \<open>rm_game\<close> the corrupted set is
  fixed before the keys. Here the adversary corrupts members one at a time, while it looks at
  the keys and while it looks at the sealed orders, up to the moment it fixes the batch. A
  corruption returns the member's seed, from which its decapsulation key is computed; a member
  corrupted in this way does not release, and the corrupted members stay below the threshold.
  Corruption after the release is not a query of this game: in the code a member has punctured
  the tag by then (\<open>Master::release_sum\<close>), and what it keeps is given to the adversary from the
  start in the game of theory Route_M_Code.

  The pad in this theory is the function G keyed by the KEM secret, as in theory Route_M: an
  assumption on G as a pseudorandom function, not a random oracle. A wrap then commits to its
  share, and a reduction cannot answer a corruption for a key in which it has embedded a
  challenge. What holds without a random oracle is the bound with the set of corrupted members
  guessed: \<open>late_split\<close> says that the adaptive game, cut by the set of members that are
  corrupted when the batch is fixed, is for each such set T exactly the static game with
  corrupted set T against an adversary that makes the keys of the late members itself. The
  adaptive advantage is then at most the sum over the admissible sets T of the static bound
  (\<open>late_secure\<close>, \<open>late_ind_cca\<close>). The sum has one term for every set of fewer than t members
  that contains the members corrupted from the start; no term is divided by anything, and each
  reduction runs the adversary once. A bound without the sum over sets needs the pad as a
  random oracle (in the code it is SHAKE256 over a label, the KEM secret, the order digest and
  the member's position) and is not proved here.
\<close>

section \<open>Generic steps\<close>

text \<open>Sampling a function on a list of points is sampling it on the points with a property and
  on the others, independently.\<close>

lemma sampf_split:
  "bind_spmf (sampf f xs) F
   = bind_spmf (sampf f (filter P xs)) (\<lambda>a. bind_spmf (sampf f (filter (\<lambda>x. \<not> P x) xs))
       (\<lambda>b. F (\<lambda>x. if P x then a x else b x)))"
proof (induction xs arbitrary: F)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have L: "bind_spmf (sampf f (x # xs)) F = bind_spmf (f x) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>g. F (g(x := y))))"
    by (simp add: bind_spmf_assoc)
  have IH: "bind_spmf (sampf f xs) (\<lambda>g. F (g(x := y)))
      = bind_spmf (sampf f (filter P xs)) (\<lambda>a. bind_spmf (sampf f (filter (\<lambda>x. \<not> P x) xs))
          (\<lambda>b. F ((\<lambda>z. if P z then a z else b z)(x := y))))" for y
    by (rule Cons.IH)
  show ?case
  proof (cases "P x")
    case True
    have u: "(\<lambda>z. if P z then a z else b z)(x := y) = (\<lambda>z. if P z then (a(x := y)) z else b z)" for a b y
      using True by (auto simp add: fun_eq_iff)
    show ?thesis unfolding L IH u using True by (simp add: bind_spmf_assoc)
  next
    case False
    have u: "(\<lambda>z. if P z then a z else b z)(x := y) = (\<lambda>z. if P z then a z else (b(x := y)) z)" for a b y
      using False by (auto simp add: fun_eq_iff)
    have c: "bind_spmf (f x) (\<lambda>y. bind_spmf (sampf f (filter P xs)) (\<lambda>a. bind_spmf (sampf f (filter (\<lambda>x. \<not> P x) xs))
          (\<lambda>b. F (\<lambda>z. if P z then a z else (b(x := y)) z))))
      = bind_spmf (sampf f (filter P xs)) (\<lambda>a. bind_spmf (f x) (\<lambda>y. bind_spmf (sampf f (filter (\<lambda>x. \<not> P x) xs))
          (\<lambda>b. F (\<lambda>z. if P z then a z else (b(x := y)) z))))"
      by (rule bind_commute_spmf)
    show ?thesis unfolding L IH u c using False by (simp add: bind_spmf_assoc)
  qed
qed

text \<open>A probability split by a finite index of the first sample.\<close>

lemma spmf_bind_split_set:
  assumes fin: "finite S" and mem: "\<And>z. z \<in> set_spmf p \<Longrightarrow> idx z \<in> S"
  shows "spmf (bind_spmf p F) y
       = (\<Sum>T\<in>S. spmf (bind_spmf p (\<lambda>z. if idx z = T then F z else return_pmf None)) y)"
proof -
  have i: "integrable (measure_spmf p) (\<lambda>x. spmf (if idx x = T then F x else return_pmf None) y)" for T
    by (rule measure_spmf.integrable_const_bound[where B=1]) (simp_all add: pmf_le_1)
  have "(\<Sum>T\<in>S. spmf (bind_spmf p (\<lambda>z. if idx z = T then F z else return_pmf None)) y)
      = (\<Sum>T\<in>S. \<integral>x. spmf (if idx x = T then F x else return_pmf None) y \<partial>measure_spmf p)"
    by (simp only: spmf_bind)
  also have "\<dots> = (\<integral>x. (\<Sum>T\<in>S. spmf (if idx x = T then F x else return_pmf None) y) \<partial>measure_spmf p)"
    by (rule Bochner_Integration.integral_sum[symmetric]) (rule i)
  also have "\<dots> = (\<integral>x. spmf (F x) y \<partial>measure_spmf p)"
  proof (rule Bochner_Integration.integral_cong_AE)
    show "AE x in measure_spmf p. (\<Sum>T\<in>S. spmf (if idx x = T then F x else return_pmf None) y) = spmf (F x) y"
    proof (rule AE_measure_spmf_iff[THEN iffD2], rule ballI)
      fix x assume "x \<in> set_spmf p"
      then have m: "idx x \<in> S" by (rule mem)
      have "(\<Sum>T\<in>S. spmf (if idx x = T then F x else return_pmf None) y)
          = (\<Sum>T\<in>S. if T = idx x then spmf (F x) y else 0)"
        by (rule sum.cong) auto
      also have "\<dots> = spmf (F x) y" using m fin by (simp add: sum.delta)
      finally show "(\<Sum>T\<in>S. spmf (if idx x = T then F x else return_pmf None) y) = spmf (F x) y" .
    qed
  qed simp_all
  finally show ?thesis by (simp only: spmf_bind)
qed

lemma pairs_filter:
  "filter Q (concat (map (\<lambda>i. map (Pair i) xs) ns)) = concat (map (\<lambda>i. map (Pair i) (filter (\<lambda>j. Q (i, j)) xs)) ns)"
  by (induction ns) (simp_all add: filter_map o_def)

lemma bind_keep_if:
  "bind_spmf (bind_spmf p (keep P)) f = bind_spmf p (\<lambda>x. if P x then f x else return_pmf None)"
  unfolding bind_spmf_assoc by (rule bind_spmf_cong[OF refl]) (simp add: keep_def)

lemma keep_bind: "bind_spmf (keep P x) f = (if P x then f x else return_pmf None)"
  by (simp add: keep_def)

lemma bind_if_ret:
  "bind_spmf (if c then return_spmf x else return_pmf None) f = (if c then f x else return_pmf None)"
  by simp

lemma bind_if_out:
  "bind_spmf p (\<lambda>x. if c then f x else return_pmf None) = (if c then bind_spmf p f else return_pmf None)"
  by simp

section \<open>The honest coins and the corrupted coins as one function\<close>

context route_m
begin

definition encc :: "(nat \<Rightarrow> 'pk) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'kc \<times> 'k" where
  "encc pk c i j = encaps_det (pk j) (c (i, j))"

definition allp :: "(nat \<times> nat) list" where
  "allp = concat (map (\<lambda>i. map (Pair i) [0..<n]) [0..<N])"

definition mrc :: "(nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> nat \<times> nat \<Rightarrow> 'coin" where
  "mrc cH cC = (\<lambda>p. if snd p \<in> C then cC p else cH p)"

lemma encf_encc: "encf ch \<sigma> cH cC i = encc (pkof ch \<sigma>) (mrc cH cC) i"
  by (rule ext) (simp add: encf_def encc_def mrc_def)

lemma coins_merge:
  "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. F (mrc cH cC)))
   = bind_spmf (sampf (\<lambda>_. coin_gen) allp) F"
proof -
  have f1: "filter (\<lambda>p. snd p \<in> C) allp = cp" by (simp add: allp_def cp_def cm_def pairs_filter)
  have f2: "filter (\<lambda>p. snd p \<notin> C) allp = hp" by (simp add: allp_def hp_def hm_def pairs_filter)
  have "bind_spmf (sampf (\<lambda>_. coin_gen) allp) F
      = bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>a. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>b. F (\<lambda>p. if snd p \<in> C then a p else b p)))"
    using sampf_split[of "\<lambda>_. coin_gen" allp F "\<lambda>p. snd p \<in> C"] by (simp only: f1 f2)
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>b. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>a. F (\<lambda>p. if snd p \<in> C then a p else b p)))"
    by (rule bind_commute_spmf)
  finally show ?thesis by (simp add: mrc_def)
qed

text \<open>The sealed orders from the members' keys and one coin function.\<close>

definition osb where
  "osb b ch pk c \<omega>s = map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encc pk c i) (share (\<omega>s ! i))) [0..<N]"

end

section \<open>The game\<close>

locale route_m_late =
  route_m pt n t seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen digest G C N
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and digest :: "('h \<times> ('m::finite \<Rightarrow> 'f)) \<times> 'kc list \<Rightarrow> 'd"
    and G :: "'k \<Rightarrow> 'd \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f"
    and C :: "nat set"
    and N :: nat
begin

text \<open>C is the set of members corrupted from the start; their keys are the adversary's. The
  admissible corrupted sets: C and fewer than t members in all.\<close>

definition adm :: "nat set set" where "adm = {X. C \<subseteq> X \<and> X \<subseteq> {..<n} \<and> card X < t}"

definition cl :: "nat set \<Rightarrow> nat set" where "cl X = (if X \<in> adm then X else C)"

lemma C_adm: "C \<in> adm" by (simp add: adm_def C_sub C_small)

lemma cl_adm: "cl X \<in> adm" by (simp add: cl_def C_adm)

lemma finite_adm: "finite adm"
  by (rule finite_subset[of _ "Pow {..<n}"]) (auto simp add: adm_def)

text \<open>The corruption oracle. The state is the set of corrupted members. A query for member j is
  answered with j's seed if j is a member with a key of its own and the corrupted members stay
  below t; otherwise it is refused.\<close>

definition cor :: "(nat \<Rightarrow> 'seed) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> ('seed option \<times> nat set) spmf" where
  "cor \<sigma> X j = (if j < n \<and> j \<notin> C \<and> card (insert j X) < t
     then return_spmf (Some (\<sigma> j), insert j X) else return_spmf (None, X))"

text \<open>What is released: the sum of every member that has a key of its own and is not corrupted,
  with the member's index.\<close>

definition rels :: "(nat \<Rightarrow> 'seed) \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat set \<Rightarrow> (nat \<times> ('m \<Rightarrow> 'f)) list" where
  "rels \<sigma> bt X = map (\<lambda>j. (j, B.member_sum (decaps (K.kem_sk (\<sigma> j))) j bt)) (filter (\<lambda>j. j \<notin> X) hm)"

text \<open>The game up to the batch: keys; stage 1 sees the keys and corrupts; the orders are sealed
  as in \<open>rm_game\<close>; stage 2 sees the orders, corrupts, and fixes the batch.\<close>

definition late_pre where
  "late_pre b A1 A2 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     ((ch, s1), X1) \<leftarrow> exec_gpv (cor \<sigma>) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) C;
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     let os = map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N];
     ((bt, s2), X) \<leftarrow> exec_gpv (cor \<sigma>) (A2 s1 os) X1;
     return_spmf (\<sigma>, ch, os, bt, s2, X)
   }"

text \<open>The release and the guess. The condition on the adversary's vectors is that of \<open>rm_game\<close>.\<close>

definition late_post where
  "late_post A3 = (\<lambda>(\<sigma>, ch, os, bt, s2, X). if valid ch os bt
     then A3 s2 (if B.accepts bt then Some (rels \<sigma> bt X) else None) else return_spmf False)"

definition late_game where
  "late_game b A1 A2 A3 = bind_spmf (late_pre b A1 A2) (late_post A3)"

definition late_adv where
  "late_adv A1 A2 A3 = \<bar>spmf (late_game True A1 A2 A3) True - spmf (late_game False A1 A2 A3) True\<bar>"

text \<open>An adversary that corrupts nobody plays the static game of theory Route_M.\<close>

lemma late_static:
  "late_game b (\<lambda>pks. lift_spmf (A1 pks)) (\<lambda>s os. lift_spmf (A2 s os)) (\<lambda>s2 r. A3 s2 (map_option (map snd) r))
   = rm_game b A1 A2 A3"
proof -
  have f: "filter (\<lambda>j. j \<notin> C) hm = hm" by (simp add: hm_def)
  have r: "map snd (rels \<sigma> bt C) = map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j bt) hm" for \<sigma> bt
    by (simp add: rels_def f o_def)
  show ?thesis unfolding late_game_def late_pre_def late_post_def rm_game_def fin_def
    by (simp add: split_def Let_def bind_spmf_assoc r if_distrib[of "map_option (map snd)"] cong: if_cong)
qed

section \<open>The corrupted set stays admissible and only grows\<close>

lemma cor_adm:
  assumes "z \<in> set_spmf (exec_gpv (cor \<sigma>) A X)" "X \<in> adm"
  shows "snd z \<in> adm"
proof -
  interpret I: callee_invariant_on "cor \<sigma>" "\<lambda>X. X \<in> adm" \<I>_full
    by unfold_locales (auto simp add: cor_def adm_def split: if_split_asm)
  have "(fst z, snd z) \<in> set_spmf (exec_gpv (cor \<sigma>) A X)" using assms(1) by simp
  then show ?thesis by (rule I.exec_gpv_invariant) (simp_all add: assms(2))
qed

lemma cor_adm': "(r, X') \<in> set_spmf (exec_gpv (cor \<sigma>) A X) \<Longrightarrow> X \<in> adm \<Longrightarrow> X' \<in> adm"
  using cor_adm[of "(r, X')" \<sigma> A X] by simp

lemma cor_grow:
  assumes "(r, X') \<in> set_spmf (exec_gpv (cor \<sigma>) A X)"
  shows "X \<subseteq> X'"
proof -
  interpret I: callee_invariant_on "cor \<sigma>" "\<lambda>Y. X \<subseteq> Y" \<I>_full
    by unfold_locales (auto simp add: cor_def split: if_split_asm)
  show ?thesis by (rule I.exec_gpv_invariant[OF assms]) simp_all
qed

lemma late_pre_adm:
  assumes "z \<in> set_spmf (late_pre b A1 A2)"
  shows "snd (snd (snd (snd (snd z)))) \<in> adm"
  using assms unfolding late_pre_def
  apply (auto simp add: split_def Let_def)
  apply (erule cor_adm', erule cor_adm', rule C_adm)
  done

section \<open>The oracle that stops outside a set T\<close>

definition corT :: "nat set \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> ('seed option \<times> nat set) spmf" where
  "corT T \<sigma> X j = bind_spmf (cor \<sigma> X j) (keep (\<lambda>(y, X'). X' \<subseteq> T))"

lemma corT_cong: "(\<And>j. j \<in> T \<Longrightarrow> \<sigma> j = \<sigma>' j) \<Longrightarrow> corT T \<sigma> = corT T \<sigma>'"
  by (auto simp add: corT_def cor_def keep_def fun_eq_iff)

lemma exec_T:
  "bind_spmf (exec_gpv (cor \<sigma>) A X) (\<lambda>z. if snd z \<subseteq> T then F z else return_pmf None)
   = (if X \<subseteq> T then bind_spmf (exec_gpv (corT T \<sigma>) A X) F else return_pmf None)"
proof (cases "X \<subseteq> T")
  case True
  have "exec_gpv (corT T \<sigma>) A X = exec_gpv (cor \<sigma>) A X \<bind> keep (\<lambda>(a, X'). \<not> \<not> X' \<subseteq> T)"
  proof (rule exec_gpv_stop[where bad = "\<lambda>X. \<not> X \<subseteq> T"])
    show "corT T \<sigma> s x = cor \<sigma> s x \<bind> keep (\<lambda>(y, s'). \<not> \<not> s' \<subseteq> T)" for s x by (simp add: corT_def)
    show "\<not> s' \<subseteq> T" if "\<not> s \<subseteq> T" "(y, s') \<in> set_spmf (cor \<sigma> s x)" for s x y s'
      using that by (auto simp add: cor_def split: if_split_asm)
    show "\<not> \<not> X \<subseteq> T" using True by simp
  qed
  then show ?thesis using True by (simp add: keep_bind split_def)
next
  case False
  have "bind_spmf (exec_gpv (cor \<sigma>) A X) (\<lambda>z. if snd z \<subseteq> T then F z else return_pmf None)
      = bind_spmf (exec_gpv (cor \<sigma>) A X) (\<lambda>_. return_pmf None)"
  proof (rule bind_spmf_cong[OF refl])
    fix x assume x: "x \<in> set_spmf (exec_gpv (cor \<sigma>) A X)"
    obtain a X' where xe: "x = (a, X')" by (cases x)
    have "X \<subseteq> X'" using x unfolding xe by (rule cor_grow)
    then have "\<not> X' \<subseteq> T" using False by auto
    then show "(if snd x \<subseteq> T then F x else return_pmf None) = return_pmf None" by (simp add: xe)
  qed
  then show ?thesis using False by simp
qed

lemma exec_T_eq:
  "bind_spmf (exec_gpv (cor \<sigma>) A X) (\<lambda>z. if snd z = T then F z else return_pmf None)
   = (if X \<subseteq> T then bind_spmf (exec_gpv (corT T \<sigma>) A X) (\<lambda>z. if snd z = T then F z else return_pmf None)
      else return_pmf None)"
proof -
  have "bind_spmf (exec_gpv (cor \<sigma>) A X) (\<lambda>z. if snd z = T then F z else return_pmf None)
      = bind_spmf (exec_gpv (cor \<sigma>) A X) (\<lambda>z. if snd z \<subseteq> T then (if snd z = T then F z else return_pmf None) else return_pmf None)"
    by (rule bind_spmf_cong[OF refl]) auto
  then show ?thesis by (simp only: exec_T)
qed

section \<open>The game cut by the final set, in a common form\<close>

text \<open>\<open>k2\<close>: from the sealed orders to the end, with the oracle that stops outside T, kept only
  when the corrupted set at the batch is T. \<open>mid\<close>: the game from the seeds on.\<close>

definition finT where
  "finT T A3 \<sigma> ch os = (\<lambda>(bt, s2). if valid ch os bt
     then A3 s2 (if B.accepts bt then Some (rels \<sigma> bt T) else None) else return_spmf False)"

definition k2 where
  "k2 T b A2 A3 \<sigma> ch s1 X1 c \<omega>s =
     bind_spmf (exec_gpv (corT T \<sigma>) (A2 s1 (osb b ch (pkof ch \<sigma>) c \<omega>s)) X1)
       (\<lambda>z. if snd z = T then finT T A3 \<sigma> ch (osb b ch (pkof ch \<sigma>) c \<omega>s) (fst z) else return_pmf None)"

definition mid where
  "mid T b A1 A2 A3 \<sigma> = bind_spmf (exec_gpv (corT T \<sigma>) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) C)
     (\<lambda>z. bind_spmf (sampf (\<lambda>_. coin_gen) allp) (\<lambda>c. bind_spmf (iid N (order_rand (t - 1)))
       (\<lambda>\<omega>s. k2 T b A2 A3 \<sigma> (fst (fst z)) (snd (fst z)) (snd z) c \<omega>s)))"

lemma late_T_mid:
  assumes T: "T \<in> adm"
  shows "bind_spmf (late_pre b A1 A2) (\<lambda>z. if snd (snd (snd (snd (snd z)))) = T then late_post A3 z else return_pmf None)
       = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (mid T b A1 A2 A3)"
proof -
  have CT: "C \<subseteq> T" using T by (simp add: adm_def)
  let ?R = "iid N (order_rand (t - 1)) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list spmf"
  define in2 where "in2 \<sigma> ch s1 X1 c \<omega>s = bind_spmf (exec_gpv (cor \<sigma>) (A2 s1 (osb b ch (pkof ch \<sigma>) c \<omega>s)) X1)
       (\<lambda>z. if snd z = T then finT T A3 \<sigma> ch (osb b ch (pkof ch \<sigma>) c \<omega>s) (fst z) else return_pmf None)"
    for \<sigma> ch s1 X1 c \<omega>s
  have a: "bind_spmf (late_pre b A1 A2) (\<lambda>z. if snd (snd (snd (snd (snd z)))) = T then late_post A3 z else return_pmf None)
      = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (exec_gpv (cor \<sigma>) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) C)
          (\<lambda>z. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf ?R
            (\<lambda>\<omega>s. in2 \<sigma> (fst (fst z)) (snd (fst z)) (snd z) (mrc cH cC) \<omega>s)))))"
    unfolding late_pre_def late_post_def in2_def finT_def osb_def encf_encc
    by (simp add: split_def Let_def bind_spmf_assoc cong: if_cong)
  have b: "in2 \<sigma> ch s1 X1 c \<omega>s = (if X1 \<subseteq> T then k2 T b A2 A3 \<sigma> ch s1 X1 c \<omega>s else return_pmf None)" for \<sigma> ch s1 X1 c \<omega>s
    unfolding in2_def k2_def by (rule exec_T_eq)
  have c: "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf ?R
            (\<lambda>\<omega>s. in2 \<sigma> ch s1 X1 (mrc cH cC) \<omega>s)))
      = (if X1 \<subseteq> T then bind_spmf (sampf (\<lambda>_. coin_gen) allp) (\<lambda>c. bind_spmf ?R (\<lambda>\<omega>s. k2 T b A2 A3 \<sigma> ch s1 X1 c \<omega>s))
         else return_pmf None)" for \<sigma> ch s1 X1
  proof (cases "X1 \<subseteq> T")
    case True
    show ?thesis unfolding b
      by (simp only: True if_True coins_merge[where F = "\<lambda>c. bind_spmf ?R (\<lambda>\<omega>s. k2 T b A2 A3 \<sigma> ch s1 X1 c \<omega>s)"])
  next
    case False
    show ?thesis unfolding b using False by simp
  qed
  have d: "bind_spmf (exec_gpv (cor \<sigma>) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) C)
          (\<lambda>z. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf ?R
            (\<lambda>\<omega>s. in2 \<sigma> (fst (fst z)) (snd (fst z)) (snd z) (mrc cH cC) \<omega>s))))
      = mid T b A1 A2 A3 \<sigma>" for \<sigma>
    unfolding c mid_def using exec_T[of \<sigma> "A1 (\<lambda>j. K.kem_pk (\<sigma> j))" C T
        "\<lambda>z. bind_spmf (sampf (\<lambda>_. coin_gen) allp) (\<lambda>c. bind_spmf ?R (\<lambda>\<omega>s. k2 T b A2 A3 \<sigma> (fst (fst z)) (snd (fst z)) (snd z) c \<omega>s))"] CT
    by simp
  show ?thesis unfolding a d ..
qed

end

section \<open>The static game for every final set\<close>

sublocale route_m_late \<subseteq> S: route_m pt n t seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen digest G "cl T" N
  for T
  by unfold_locales (use cl_adm[of T] in \<open>auto simp add: adm_def ll_seed ll_coin ll_key\<close>)

context route_m_late
begin

text \<open>The adversary for the static game with corrupted set T. Stage 1 makes the keys of the
  members of T that are not in C, answers corruption queries for them, and names their keys as
  corrupted members' keys. It stops when a member outside T is asked for. Stage 2 goes on in
  the same way and stops unless exactly the members of T are corrupted when the batch is fixed.
  Stage 3 puts the members' indices beside their sums.\<close>

definition ta :: "nat set \<Rightarrow> nat list" where "ta T = filter (\<lambda>j. j \<in> T) hm"

definition W1 where
  "W1 T A1 = (\<lambda>pks. do {
     \<sigma>a \<leftarrow> sampf (\<lambda>_. seed_gen) (ta T);
     z \<leftarrow> exec_gpv (corT T \<sigma>a) (A1 (\<lambda>j. if j \<in> T then K.kem_pk (\<sigma>a j) else pks j)) C;
     return_spmf ((fst (fst (fst z)), fst (snd (fst (fst z))), fst (snd (snd (fst (fst z)))),
         (\<lambda>j. if j \<in> C then snd (snd (snd (fst (fst z)))) j else K.kem_pk (\<sigma>a j))),
       (snd (fst z), snd z, \<sigma>a)) })"

definition W2 where
  "W2 T A2 = (\<lambda>st os. do {
     z \<leftarrow> exec_gpv (corT T (snd (snd st))) (A2 (fst st) os) (fst (snd st));
     if snd z = T then return_spmf (fst z) else return_pmf None })"

definition W3 where
  "W3 T A3 = (\<lambda>s2 r. A3 s2 (map_option (zip (S.hm T)) r))"

lemma hm_T: "T \<in> adm \<Longrightarrow> filter (\<lambda>j. j \<notin> T) hm = S.hm T"
  unfolding hm_def S.hm_def by (auto simp add: cl_def adm_def intro!: filter_cong)

lemma seeds_T:
  assumes T: "T \<in> adm"
  shows "bind_spmf (sampf (\<lambda>_. seed_gen) hm) F
     = bind_spmf (sampf (\<lambda>_. seed_gen) (S.hm T)) (\<lambda>\<sigma>h. bind_spmf (sampf (\<lambda>_. seed_gen) (ta T))
         (\<lambda>\<sigma>a. F (\<lambda>j. if j \<in> T then \<sigma>a j else \<sigma>h j)))"
proof -
  have "bind_spmf (sampf (\<lambda>_. seed_gen) hm) F
      = bind_spmf (sampf (\<lambda>_. seed_gen) (ta T)) (\<lambda>a. bind_spmf (sampf (\<lambda>_. seed_gen) (S.hm T)) (\<lambda>b. F (\<lambda>j. if j \<in> T then a j else b j)))"
    using sampf_split[of "\<lambda>_. seed_gen" hm F "\<lambda>j. j \<in> T"] by (simp only: ta_def hm_T[OF T])
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. seed_gen) (S.hm T)) (\<lambda>b. bind_spmf (sampf (\<lambda>_. seed_gen) (ta T)) (\<lambda>a. F (\<lambda>j. if j \<in> T then a j else b j)))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

text \<open>With the seeds put together, the static game's pieces are the adaptive game's.\<close>

lemma pkof_T:
  assumes T: "T \<in> adm"
  shows "S.pkof T (h, x0, x1, (\<lambda>j. if j \<in> C then pkC j else K.kem_pk (\<sigma>a j))) \<sigma>h
       = pkof (h, x0, x1, pkC) (\<lambda>j. if j \<in> T then \<sigma>a j else \<sigma>h j)"
proof
  fix j
  have CT: "C \<subseteq> T" and cl: "cl T = T" using T by (simp_all add: adm_def cl_def)
  show "S.pkof T (h, x0, x1, (\<lambda>j. if j \<in> C then pkC j else K.kem_pk (\<sigma>a j))) \<sigma>h j
      = pkof (h, x0, x1, pkC) (\<lambda>j. if j \<in> T then \<sigma>a j else \<sigma>h j) j"
    unfolding S.pkof_def pkof_def using CT by (auto simp add: cl)
qed

lemma osb_T:
  assumes T: "T \<in> adm"
  shows "map (\<lambda>i. B.seal_order (fst ch' i, masked (xsel b ch' i) (\<omega>s ! i)) (S.encf T ch' \<sigma>h cH cC i) (share (\<omega>s ! i))) [0..<N]
       = osb b ch' (S.pkof T ch' \<sigma>h) (S.mrc T cH cC) \<omega>s"
  by (simp add: osb_def S.encf_encc)

lemma rels_T:
  assumes T: "T \<in> adm"
  shows "zip (S.hm T) (map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma>h j))) j bt) (S.hm T))
       = rels (\<lambda>j. if j \<in> T then \<sigma>a j else \<sigma>h j) bt T"
proof -
  have cl: "cl T = T" using T by (simp add: cl_def)
  have "j \<notin> T" if "j \<in> set (S.hm T)" for j using that unfolding S.set_hm by (simp add: cl)
  then have "map (\<lambda>j. (j, B.member_sum (decaps (K.kem_sk (if j \<in> T then \<sigma>a j else \<sigma>h j))) j bt)) (S.hm T)
      = map (\<lambda>j. (j, B.member_sum (decaps (K.kem_sk (\<sigma>h j))) j bt)) (S.hm T)"
    by (intro map_cong[OF refl]) simp
  then show ?thesis unfolding rels_def hm_T[OF T] by (simp add: zip_map2 zip_same_conv_map o_def)
qed

lemma static_T_mid:
  assumes T: "T \<in> adm"
  shows "S.rm_game T b (W1 T A1) (W2 T A2) (W3 T A3) = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (mid T b A1 A2 A3)"
proof -
  let ?R = "iid N (order_rand (t - 1)) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list spmf"
  let ?mg = "\<lambda>\<sigma>a \<sigma>h j. if j \<in> T then \<sigma>a j else \<sigma>h j"
  have cT: "corT T \<sigma>a = corT T (?mg \<sigma>a \<sigma>h)" for \<sigma>a \<sigma>h by (rule corT_cong) simp
  have pk: "(\<lambda>j. if j \<in> T then K.kem_pk (\<sigma>a j) else K.kem_pk (\<sigma>h j)) = (\<lambda>j. K.kem_pk (?mg \<sigma>a \<sigma>h j))" for \<sigma>a \<sigma>h
    by (rule ext) simp
  define chT where "chT \<sigma>a ch = (fst ch, fst (snd ch), fst (snd (snd ch)),
      (\<lambda>j. if j \<in> C then snd (snd (snd ch)) j else K.kem_pk (\<sigma>a j)))" for \<sigma>a :: "nat \<Rightarrow> 'seed"
      and ch :: "(nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk)"
  have pkT: "S.pkof T (chT \<sigma>a ch) \<sigma>h = pkof ch (?mg \<sigma>a \<sigma>h)" for \<sigma>a \<sigma>h ch
    using pkof_T[OF T, of "fst ch" "fst (snd ch)" "fst (snd (snd ch))" "snd (snd (snd ch))" \<sigma>a \<sigma>h]
    by (simp add: chT_def)
  have osT: "osb b (chT \<sigma>a ch) pk c \<omega>s = osb b ch pk c \<omega>s" for \<sigma>a ch pk c \<omega>s
    by (simp add: osb_def chT_def xsel_def)
  have vT: "valid (chT \<sigma>a ch) os bt = valid ch os bt" for \<sigma>a ch os bt
    by (simp add: valid_def chT_def)
  have fT: "S.fin T (W3 T A3) (chT \<sigma>a ch) os bt s2 (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma>h j))) j bt)
      = finT T A3 (?mg \<sigma>a \<sigma>h) ch os (bt, s2)" for \<sigma>a \<sigma>h ch os bt s2
    by (simp add: S.fin_def W3_def finT_def vT rels_T[OF T, where \<sigma>a = \<sigma>a and \<sigma>h = \<sigma>h and bt = bt])
  define body where "body \<sigma>a \<sigma>h = bind_spmf (exec_gpv (corT T (?mg \<sigma>a \<sigma>h)) (A1 (\<lambda>j. K.kem_pk (?mg \<sigma>a \<sigma>h j))) C)
     (\<lambda>z. bind_spmf (sampf (\<lambda>_. coin_gen) (S.hp T)) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) (S.cp T)) (\<lambda>cC. bind_spmf ?R
       (\<lambda>\<omega>s. k2 T b A2 A3 (?mg \<sigma>a \<sigma>h) (fst (fst z)) (snd (fst z)) (snd z) (S.mrc T cH cC) \<omega>s))))" for \<sigma>a \<sigma>h
  have a: "S.rm_game T b (W1 T A1) (W2 T A2) (W3 T A3)
      = bind_spmf (sampf (\<lambda>_. seed_gen) (S.hm T)) (\<lambda>\<sigma>h. bind_spmf (sampf (\<lambda>_. seed_gen) (ta T)) (\<lambda>\<sigma>a. body \<sigma>a \<sigma>h))"
    unfolding S.rm_game_def W1_def W2_def body_def k2_def osb_T[OF T]
    by (simp add: split_def Let_def bind_spmf_assoc chT_def[symmetric] pkT osT fT
        cT[symmetric] pk bind_if_ret cong: if_cong)
  have b: "body \<sigma>a \<sigma>h = mid T b A1 A2 A3 (?mg \<sigma>a \<sigma>h)" for \<sigma>a \<sigma>h
    unfolding body_def mid_def
  proof (rule bind_spmf_cong[OF refl])
    fix z
    show "bind_spmf (sampf (\<lambda>_. coin_gen) (S.hp T)) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) (S.cp T)) (\<lambda>cC. bind_spmf ?R
          (\<lambda>\<omega>s. k2 T b A2 A3 (?mg \<sigma>a \<sigma>h) (fst (fst z)) (snd (fst z)) (snd z) (S.mrc T cH cC) \<omega>s)))
        = bind_spmf (sampf (\<lambda>_. coin_gen) allp) (\<lambda>c. bind_spmf ?R
          (\<lambda>\<omega>s. k2 T b A2 A3 (?mg \<sigma>a \<sigma>h) (fst (fst z)) (snd (fst z)) (snd z) c \<omega>s))"
      by (rule S.coins_merge[of T "\<lambda>c. bind_spmf ?R (\<lambda>\<omega>s. k2 T b A2 A3 (?mg \<sigma>a \<sigma>h) (fst (fst z)) (snd (fst z)) (snd z) c \<omega>s)"])
  qed
  show ?thesis unfolding a b by (rule seeds_T[OF T, symmetric])
qed

section \<open>The theorems\<close>

text \<open>The adaptive game is the sum, over the admissible sets T, of the static games with
  corrupted set T against the adversaries above.\<close>

theorem late_split:
  "spmf (late_game b A1 A2 A3) True = (\<Sum>T\<in>adm. spmf (S.rm_game T b (W1 T A1) (W2 T A2) (W3 T A3)) True)"
proof -
  have "spmf (late_game b A1 A2 A3) True
      = (\<Sum>T\<in>adm. spmf (bind_spmf (late_pre b A1 A2) (\<lambda>z. if snd (snd (snd (snd (snd z)))) = T then late_post A3 z else return_pmf None)) True)"
    unfolding late_game_def by (rule spmf_bind_split_set[OF finite_adm]) (rule late_pre_adm)
  also have "\<dots> = (\<Sum>T\<in>adm. spmf (S.rm_game T b (W1 T A1) (W2 T A2) (W3 T A3)) True)"
    by (rule sum.cong[OF refl]) (simp only: late_T_mid static_T_mid)
  finally show ?thesis .
qed

text \<open>
  Summed release against corruption up to the batch. The advantage is at most the sum, over the
  sets T of fewer than t members that contain C, of the static advantage with corrupted set T.
\<close>

theorem late_secure:
  "late_adv A1 A2 A3 \<le> (\<Sum>T\<in>adm. S.rm_adv T (W1 T A1) (W2 T A2) (W3 T A3))"
proof -
  have "late_adv A1 A2 A3 = \<bar>\<Sum>T\<in>adm. (spmf (S.rm_game T True (W1 T A1) (W2 T A2) (W3 T A3)) True
      - spmf (S.rm_game T False (W1 T A1) (W2 T A2) (W3 T A3)) True)\<bar>"
    by (simp add: late_adv_def late_split sum_subtractf)
  also have "\<dots> \<le> (\<Sum>T\<in>adm. \<bar>spmf (S.rm_game T True (W1 T A1) (W2 T A2) (W3 T A3)) True
      - spmf (S.rm_game T False (W1 T A1) (W2 T A2) (W3 T A3)) True\<bar>)"
    by (rule sum_abs)
  finally show ?thesis by (simp add: S.rm_adv_def)
qed

text \<open>With the static theorem of theory Route_M_CCA for every set.\<close>

theorem late_ind_cca:
  "late_adv A1 A2 A3 \<le> (\<Sum>T\<in>adm.
       2 * (real (length (S.hp T)) * fail_delta) + 2 * (real (length (S.tl3 T)) * coll_delta)
     + (\<Sum>h<length (S.hp T). K.pcca_adv (S.E1 T h (W1 T A1)) (S.E2 T h (S.rB2 T True (W2 T A2))) (S.E3 T h (S.rB3 T (W3 T A3))))
     + (\<Sum>h<length (S.hp T). K.pcca_adv (S.E1 T h (W1 T A1)) (S.E2 T h (S.rB2 T False (W2 T A2))) (S.E3 T h (S.rB3 T (W3 T A3))))
     + S.prf_adv T (S.rD1 T True (W1 T A1)) (S.rD2 T True (W2 T A2)) (S.rD3 T (W3 T A3))
     + S.prf_adv T (S.rD1 T False (W1 T A1)) (S.rD2 T False (W2 T A2)) (S.rD3 T (W3 T A3))
     + cr_adv digest (S.rR3 T True (W1 T A1) (W2 T A2)) + cr_adv digest (S.rR3 T False (W1 T A1) (W2 T A2)))"
  by (rule order_trans[OF late_secure sum_mono]) (rule S.route_m_ind_cca)

end

end
