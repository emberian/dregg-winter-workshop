theory Secrecy_Adaptive
  imports Secrecy_ROM
begin

text \<open>
  Secrecy of construction A against late corruption.

  The adversary sees the challenge ciphertext first and then decides, step by step, which atoms
  to open (a released seed, or the seeds a corrupted member still holds). The only restriction
  is the one that makes the question meaningful: the opened set never satisfies the formula,
  which the opening oracle enforces by refusing.

  Two hashes are random oracles here. The pad oracle maps (encapsulated key, digest, leaf) to
  the pad that masks the leaf's share (label \<open>pqtr/v2/wrap\<close> in the code). The derivation oracle
  maps (message key, digest) to the coefficients, the coins and the body key, as in theory
  \<open>Secrecy_ROM\<close>. The wrap of a leaf is the share plus the pad, in the share space (in the code
  the share space is sixteen elements of GF(2^16) and the pad is XORed in, which is that
  addition).

  The statement is for one ciphertext. Stage 0 of the adversary, which picks the context, the
  rogue keys and the two messages, sees the keys and what is known of the key material from
  the start, and may query both oracles. The sender takes its values from the oracles at the
  challenge, so a point that stage 0 asked keeps its answer.

  Key material is abstract in locale \<open>secrecy_adaptive\<close>: a key state, the seed of each atom as
  a function of it, opening queries that each cover a set of atoms and return a function of the
  key state, and for each atom a punctured view from which everything except that atom's seed
  can be computed. Locale \<open>secrecy_adaptive_ind\<close> is the instance with one independent seed
  per atom, where an opening query names one atom and returns its seed. Theory
  \<open>Secrecy_Adaptive_GGM\<close> is the instance with the members' puncturable trees.
\<close>

section \<open>Two experiments that agree until a bad state\<close>

lemma exec_gpv_until:
  fixes Q1 Q2 :: "'s \<Rightarrow> 'c \<Rightarrow> ('r \<times> 's) spmf" and bad :: "'s \<Rightarrow> bool"
  assumes step: "\<And>s x. \<not> bad s \<Longrightarrow> Q1 s x \<bind> keep (\<lambda>(y, s'). \<not> bad s') = Q2 s x \<bind> keep (\<lambda>(y, s'). \<not> bad s')"
    and st1: "\<And>s x y s'. bad s \<Longrightarrow> (y, s') \<in> set_spmf (Q1 s x) \<Longrightarrow> bad s'"
    and st2: "\<And>s x y s'. bad s \<Longrightarrow> (y, s') \<in> set_spmf (Q2 s x) \<Longrightarrow> bad s'"
    and good: "\<not> bad s"
  shows "exec_gpv Q1 A s \<bind> keep (\<lambda>(a, s'). \<not> bad s') = exec_gpv Q2 A s \<bind> keep (\<lambda>(a, s'). \<not> bad s')"
proof -
  define Q' where "Q' s x = Q1 s x \<bind> keep (\<lambda>(y, s'). \<not> bad s')" for s x
  have 1: "exec_gpv Q' A s = exec_gpv Q1 A s \<bind> keep (\<lambda>(a, s'). \<not> bad s')"
  proof (rule exec_gpv_stop[where bad=bad])
    show "Q' s x = Q1 s x \<bind> keep (\<lambda>(y, s'). \<not> bad s')" for s x by (simp add: Q'_def)
    show "bad s' " if "bad s" "(y, s') \<in> set_spmf (Q1 s x)" for s x y s' using that by (rule st1)
    show "\<not> bad s" by (rule good)
  qed
  have 2: "exec_gpv Q' A s = exec_gpv Q2 A s \<bind> keep (\<lambda>(a, s'). \<not> bad s')"
  proof (rule exec_gpv_stop[where bad=bad])
    show "Q' s x = Q2 s x \<bind> keep (\<lambda>(y, s'). \<not> bad s')" if "\<not> bad s" for s x
      using step[OF that] by (simp add: Q'_def)
    show "bad s' " if "bad s" "(y, s') \<in> set_spmf (Q2 s x)" for s x y s' using that by (rule st2)
    show "\<not> bad s" by (rule good)
  qed
  from 1 2 show ?thesis by simp
qed

lemma spmf_keep: "spmf (p \<bind> keep P) x = (if P x then spmf p x else 0)"
  unfolding restrict_conv_keep[symmetric] by simp

text \<open>Two distributions are equal if they are equal on every class of an index that their
  outcomes can take.\<close>

lemma spmf_eq_by_index:
  assumes "\<And>x. x \<in> set_spmf p \<union> set_spmf q \<Longrightarrow> p \<bind> keep (\<lambda>y. I y = I x) = q \<bind> keep (\<lambda>y. I y = I x)"
  shows "p = q"
proof (rule spmf_eqI)
  fix x
  show "spmf p x = spmf q x"
  proof (cases "x \<in> set_spmf p \<union> set_spmf q")
    case True
    from assms[OF True] have "spmf (p \<bind> keep (\<lambda>y. I y = I x)) x = spmf (q \<bind> keep (\<lambda>y. I y = I x)) x" by simp
    then show ?thesis by (simp add: spmf_keep)
  next
    case False
    then have "spmf p x = 0" "spmf q x = 0" by (simp_all add: spmf_eq_0_set_spmf)
    then show ?thesis by simp
  qed
qed

lemma keep_keep: "keep P x \<bind> keep Q = keep (\<lambda>x. P x \<and> Q x) x"
  by (simp add: keep_def)

section \<open>A uniform pad hides what it masks\<close>

definition onl :: "'x list \<Rightarrow> ('x \<Rightarrow> 'y::zero) \<Rightarrow> 'x \<Rightarrow> 'y" where
  "onl xs g = (\<lambda>x. if x \<in> set xs then g x else 0)"

lemma onl_in [simp]: "x \<in> set xs \<Longrightarrow> onl xs g x = g x"
  by (simp add: onl_def)

lemma sampf_shift:
  fixes sh :: "'x \<Rightarrow> 'y::{finite,ab_group_add}"
  shows "map_spmf (\<lambda>g. onl xs (\<lambda>x. sh x + g x)) (sampf (\<lambda>_. spmf_of_set UNIV) xs)
       = map_spmf (onl xs) (sampf (\<lambda>_. spmf_of_set UNIV) xs)"
proof (induction xs)
  case Nil
  show ?case by (simp add: onl_def)
next
  case (Cons x xs)
  let ?U = "spmf_of_set (UNIV :: 'y set)"
  let ?S = "sampf (\<lambda>_. ?U) xs"
  have a: "onl (x # xs) (\<lambda>z. sh z + (g(x := y)) z) = (onl xs (\<lambda>z. sh z + g z))(x := sh x + y)" for g y
    by (auto simp add: onl_def fun_eq_iff)
  have b: "onl (x # xs) (g(x := y)) = (onl xs g)(x := y)" for g y
    by (auto simp add: onl_def fun_eq_iff)
  have u: "map_spmf ((+) (sh x)) ?U = ?U"
    by (simp add: map_spmf_of_set_inj_on surj_plus)
  have sh_bind: "?U \<bind> (\<lambda>y. G (sh x + y)) = ?U \<bind> G" for G :: "'y \<Rightarrow> ('x \<Rightarrow> 'y) spmf"
  proof -
    have "?U \<bind> (\<lambda>y. G (sh x + y)) = map_spmf ((+) (sh x)) ?U \<bind> G" by (simp only: bind_map_spmf o_def)
    then show ?thesis by (simp only: u)
  qed
  have "map_spmf (\<lambda>g. onl (x # xs) (\<lambda>z. sh z + g z)) (sampf (\<lambda>_. ?U) (x # xs))
      = ?U \<bind> (\<lambda>y. map_spmf (\<lambda>g. onl xs (\<lambda>z. sh z + g z)) ?S \<bind> (\<lambda>w. return_spmf (w(x := sh x + y))))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc a del: fun_upd_apply)
  also have "\<dots> = ?U \<bind> (\<lambda>y. map_spmf (onl xs) ?S \<bind> (\<lambda>w. return_spmf (w(x := sh x + y))))"
    by (simp only: Cons.IH)
  also have "\<dots> = ?U \<bind> (\<lambda>y. map_spmf (onl xs) ?S \<bind> (\<lambda>w. return_spmf (w(x := y))))"
    by (rule sh_bind[of "\<lambda>y. map_spmf (onl xs) ?S \<bind> (\<lambda>w. return_spmf (w(x := y)))"])
  also have "\<dots> = map_spmf (onl (x # xs)) (sampf (\<lambda>_. ?U) (x # xs))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc b del: fun_upd_apply)
  finally show ?case .
qed

text \<open>Pads \<open>r\<close> and wraps \<open>sh + r\<close>, or wraps \<open>w\<close> and pads \<open>w - sh\<close>: the same experiment, as
  long as it reads both only at the listed points.\<close>

lemma sampf_shift_bind:
  fixes sh :: "'x \<Rightarrow> 'y::{finite,ab_group_add}"
  shows "sampf (\<lambda>_. spmf_of_set UNIV) xs \<bind> (\<lambda>r. F (onl xs (\<lambda>x. sh x + r x)) (onl xs r))
       = sampf (\<lambda>_. spmf_of_set UNIV) xs \<bind> (\<lambda>w. F (onl xs w) (onl xs (\<lambda>x. w x - sh x)))"
proof -
  let ?S = "sampf (\<lambda>_. spmf_of_set (UNIV :: 'y set)) xs"
  define F' where "F' w = F w (onl xs (\<lambda>x. w x - sh x))" for w
  have r: "onl xs r = onl xs (\<lambda>x. onl xs (\<lambda>x. sh x + r x) x - sh x)" for r
    by (auto simp add: onl_def fun_eq_iff)
  have w: "onl xs (\<lambda>x. w x - sh x) = onl xs (\<lambda>x. onl xs w x - sh x)" for w
    by (auto simp add: onl_def fun_eq_iff)
  have "?S \<bind> (\<lambda>r. F (onl xs (\<lambda>x. sh x + r x)) (onl xs r)) = ?S \<bind> (\<lambda>r. F' (onl xs (\<lambda>x. sh x + r x)))"
    unfolding F'_def by (subst r) (rule refl)
  also have "\<dots> = map_spmf (\<lambda>r. onl xs (\<lambda>x. sh x + r x)) ?S \<bind> F'" by (simp add: bind_map_spmf o_def)
  also have "\<dots> = map_spmf (onl xs) ?S \<bind> F'" by (simp only: sampf_shift)
  also have "\<dots> = ?S \<bind> (\<lambda>w. F (onl xs w) (onl xs (\<lambda>x. w x - sh x)))"
    unfolding F'_def by (simp add: bind_map_spmf o_def w[symmetric])
  finally show ?thesis .
qed

section \<open>Counting, points and complements\<close>

lemma prob_all:
  assumes "lossless_spmf p" "\<And>x. x \<in> set_spmf p \<Longrightarrow> Q x"
  shows "spmf (map_spmf Q p) True = 1"
proof -
  have "map_spmf Q p = map_spmf (\<lambda>_. True) p" by (rule map_spmf_cong[OF refl]) (simp add: assms(2))
  then show ?thesis by (simp add: lossless_true[OF assms(1)])
qed

lemma abs_diff_le_one:
  fixes p q :: "bool spmf"
  shows "\<bar>spmf p True - spmf q True\<bar> \<le> 1"
  using pmf_le_1[of p "Some True"] pmf_le_1[of q "Some True"] pmf_nonneg[of p "Some True"] pmf_nonneg[of q "Some True"]
  by linarith

text \<open>Two lossless experiments that agree where g holds give the failure of g the same
  probability.\<close>

lemma compl_eq:
  assumes eq: "bind_spmf p (keep g) = bind_spmf q (keep g)"
    and lp: "lossless_spmf p" and lq: "lossless_spmf q"
  shows "spmf (map_spmf (\<lambda>x. \<not> g x) p) True = spmf (map_spmf (\<lambda>x. \<not> g x) q) True"
proof -
  let ?G = "{x. g x}" and ?N = "{x. \<not> g x}"
  have r: "p \<upharpoonleft> ?G = q \<upharpoonleft> ?G" using eq by (simp add: restrict_conv_keep)
  have G: "measure (measure_spmf p) ?G = measure (measure_spmf q) ?G"
    using arg_cong[OF r, of "\<lambda>s. measure (measure_spmf s) UNIV"] by simp
  have tot: "measure (measure_spmf s) ?G + measure (measure_spmf s) ?N = 1" if "lossless_spmf s" for s :: "'a spmf"
  proof -
    have "measure (measure_spmf s) (?G \<union> ?N) = measure (measure_spmf s) ?G + measure (measure_spmf s) ?N"
      by (rule measure_spmf.finite_measure_Union) auto
    moreover have "?G \<union> ?N = UNIV" by auto
    moreover have "measure (measure_spmf s) UNIV = 1"
      using that by (simp add: lossless_weight_spmfD flip: weight_spmf_def space_measure_spmf)
    ultimately show ?thesis by simp
  qed
  have "measure (measure_spmf p) ?N = measure (measure_spmf q) ?N" using tot[OF lp] tot[OF lq] G by linarith
  then show ?thesis by (simp only: spmf_pred_conv_measure)
qed

text \<open>A sample from a distribution whose points have probability at most \<open>\<delta>\<close> lands in a set
  of at most q elements with probability at most q\<open>\<delta>\<close>.\<close>

lemma point_bound:
  fixes p :: "'k spmf"
  assumes "finite X" "card X \<le> q" "\<And>k. spmf p k \<le> \<delta>"
  shows "spmf (map_spmf (\<lambda>k. k \<in> X) p) True \<le> real q * \<delta>"
proof -
  have d0: "0 \<le> \<delta>" using assms(3)[of undefined] pmf_nonneg[of p "Some undefined"] by linarith
  have "measure (measure_spmf p) X \<le> real (card X) * \<delta>" using assms(1)
  proof (induction X rule: finite_induct)
    case empty
    show ?case by simp
  next
    case (insert x F)
    have "measure (measure_spmf p) (insert x F) \<le> measure (measure_spmf p) {x} + measure (measure_spmf p) F"
      using measure_Un_le[of "{x}" "measure_spmf p" F] by simp
    moreover have "measure (measure_spmf p) {x} = spmf p x" by (simp add: spmf_conv_measure_spmf)
    ultimately show ?case using insert assms(3)[of x] by (simp add: algebra_simps)
  qed
  also have "\<dots> \<le> real q * \<delta>" using assms(2) d0 by (simp add: mult_right_mono)
  finally show ?thesis by (simp add: spmf_pred_conv_measure)
qed

lemma bind_swap_le:
  assumes "\<And>x. x \<in> set_spmf q \<Longrightarrow> spmf (bind_spmf kg (\<lambda>k. f k x)) y \<le> c" and "0 \<le> c"
  shows "spmf (bind_spmf kg (\<lambda>k. bind_spmf q (f k))) y \<le> c"
proof -
  have "bind_spmf kg (\<lambda>k. bind_spmf q (f k)) = bind_spmf q (\<lambda>x. bind_spmf kg (\<lambda>k. f k x))"
    by (rule bind_commute_spmf)
  moreover have "spmf (bind_spmf q (\<lambda>x. bind_spmf kg (\<lambda>k. f k x))) y \<le> c"
    by (rule spmf_bind_le_const) (auto intro: assms)
  ultimately show ?thesis by simp
qed

lemma bind_rot3:
  "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F a b c)))
   = bind_spmf C (\<lambda>c. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. F a b c)))"
proof -
  have "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F a b c)))
      = bind_spmf A (\<lambda>a. bind_spmf C (\<lambda>c. bind_spmf B (\<lambda>b. F a b c)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf C (\<lambda>c. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. F a b c)))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

section \<open>Queries, answers and the oracles\<close>

datatype ('k, 'd, 's, 'a) aquery = QPad 'k 'd "nat list" | QDer 's 'd | QOpen 'a
datatype ('s, 'r, 'x) aresp = RPad 's | RDer 'r | ROpen "'x option"
datatype amode = Real | Ideal

fun is_pad :: "('k, 'd, 's, 'a) aquery \<Rightarrow> bool" where
  "is_pad (QPad k d l) = True" | "is_pad (QDer K d) = False" | "is_pad (QOpen a) = False"

fun is_der :: "('k, 'd, 's, 'a) aquery \<Rightarrow> bool" where
  "is_der (QPad k d l) = False" | "is_der (QDer K d) = True" | "is_der (QOpen a) = False"

definition rop :: "('x \<rightharpoonup> 'y::finite) \<Rightarrow> 'x \<Rightarrow> ('y \<times> ('x \<rightharpoonup> 'y)) spmf" where
  "rop tab x = (case tab x of Some y \<Rightarrow> return_spmf (y, tab)
     | None \<Rightarrow> map_spmf (\<lambda>y. (y, tab(x \<mapsto> y))) (spmf_of_set UNIV))"

lemma lossless_rop: "lossless_spmf (rop tab x)"
  by (simp add: rop_def split: option.split)

text \<open>The table's value at a point, or a given fresh value if the point was never asked.\<close>

definition tsel :: "('x \<rightharpoonup> 'y) \<Rightarrow> 'x \<Rightarrow> 'y \<Rightarrow> 'y" where
  "tsel tab x y = (case tab x of Some v \<Rightarrow> v | None \<Rightarrow> y)"

text \<open>The components of the oracle's state after the challenge: pad table, derivation table,
  opened set, flag log, name log.\<close>

definition sS :: "'p \<times> 'q \<times> 'a set \<times> 'l \<times> 'n \<Rightarrow> 'a set" where "sS = (\<lambda>(ptab, dtab, S, fl, nm). S)"
definition sD :: "'p \<times> 'q \<times> 'r \<times> 'l \<times> 'n \<Rightarrow> 'q" where "sD = (\<lambda>(ptab, dtab, S, fl, nm). dtab)"
definition sF :: "'p \<times> 'q \<times> 'r \<times> 'l \<times> 'n \<Rightarrow> 'l" where "sF = (\<lambda>(ptab, dtab, S, fl, nm). fl)"
definition sN :: "'p \<times> 'q \<times> 'r \<times> 'l \<times> 'n \<Rightarrow> 'n" where "sN = (\<lambda>(ptab, dtab, S, fl, nm). nm)"

lemma state_simps [simp]:
  "sS (p, d, S, l, n) = S" "sD (p, d, S, l, n) = d" "sF (p, d, S, l, n) = l" "sN (p, d, S, l, n) = n"
  by (simp_all add: sS_def sD_def sF_def sN_def)

text \<open>Wraps and pads in terms of uniform wrap values w, where the pad of a leaf is fixed in
  advance (\<open>qf l = Some v\<close>) or is w minus the share.\<close>

definition wq :: "('x \<Rightarrow> 'y option) \<Rightarrow> ('x \<Rightarrow> 'y::ab_group_add) \<Rightarrow> ('x \<Rightarrow> 'y) \<Rightarrow> 'x \<Rightarrow> 'y" where
  "wq qf sh w = (\<lambda>l. case qf l of Some v \<Rightarrow> sh l + v | None \<Rightarrow> w l)"

definition rq :: "('x \<Rightarrow> 'y option) \<Rightarrow> ('x \<Rightarrow> 'y::ab_group_add) \<Rightarrow> ('x \<Rightarrow> 'y) \<Rightarrow> 'x \<Rightarrow> 'y" where
  "rq qf sh w = (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> w l - sh l)"

section \<open>The game\<close>

locale secrecy_adaptive =
  secrecy_rom pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest "\<lambda>(_ :: 'k) (_ :: 'd) (_ :: nat list) (x :: 'm \<Rightarrow> 'f). x" aead_enc bk_gen valid_msgs
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
  +
  fixes kst_gen :: "'kst spmf"
    and sdf :: "'kst \<Rightarrow> 'a \<Rightarrow> 'seed"
    and lkf :: "'kst \<Rightarrow> 'lk"
    and cov :: "'q \<Rightarrow> 'a set"
    and rvf :: "'kst \<Rightarrow> 'q \<Rightarrow> 'x"
    and pv :: "'a \<Rightarrow> 'kst \<Rightarrow> 'pv"
    and pvi :: "'a \<Rightarrow> 'pv spmf"
    and sdp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'a \<Rightarrow> 'seed"
    and lkp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'lk"
    and rvp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'q \<Rightarrow> 'x"
  assumes pv_sd: "a \<notin> opened \<Longrightarrow> a' \<noteq> a \<Longrightarrow> sdf k a' = sdp a (pv a k) a'"
    and pv_lk: "a \<notin> opened \<Longrightarrow> lkf k = lkp a (pv a k)"
    and pv_rv: "a \<notin> opened \<Longrightarrow> a \<notin> cov q \<Longrightarrow> rvf k q = rvp a (pv a k) q"
begin

text \<open>
  The key material. \<open>kst_gen\<close> samples the key state k (every seed, or every member's master).
  The seed of atom a is \<open>sdf k a\<close>, and its key is generated from that seed. Stage 0 is given
  \<open>lkf k\<close> (the seeds of the opened set, and whatever else is public from the start). An
  opening query q covers the atoms \<open>cov q\<close> and returns \<open>rvf k q\<close>: a released seed covers one
  atom, a node of a member's tree covers the atoms below it.

  For an unopened atom a, \<open>pv a k\<close> is the key state without the seed of a: it determines
  every other seed, the initial leak, and the answer to every query that does not cover a.
  \<open>pvi a\<close> is its ideal distribution, next to which the seed of a is a fresh one;
  \<open>punc_adv\<close> below measures the distance.
\<close>

text \<open>
  Before the challenge both hashes are plain lazily sampled random oracles, and nothing is
  opened beyond the fixed set: stage 0 may ask them at any point, in any order. An opening
  query of stage 0 is answered if it covers only atoms of the fixed opened set (the state of a
  member corrupted before the challenge, a seed or node already released) and refused
  otherwise. \<open>rv\<close> is the answer function \<open>rvf k\<close>.
\<close>

definition orc0 where
  "orc0 rv = (\<lambda>(ptab, dtab) q. case q of
     QPad k d l \<Rightarrow> map_spmf (\<lambda>(y, t). (RPad y, (t, dtab))) (rop ptab (k, d, l))
   | QDer K' d \<Rightarrow> map_spmf (\<lambda>(y, t). (RDer y, (ptab, t))) (ro dtab (K', d))
   | QOpen q' \<Rightarrow> return_spmf (ROpen (if cov q' \<subseteq> opened then Some (rv q') else None), (ptab, dtab)))"

lemma orc0_cong:
  assumes "\<And>q. cov q \<subseteq> opened \<Longrightarrow> rv' q = rv q"
  shows "orc0 rv' = orc0 rv"
  using assms by (auto simp add: orc0_def fun_eq_iff split: aquery.split)

lemma orc0_step_der:
  assumes "(y, s') \<in> set_spmf (orc0 rv s x)" "finite (dom (snd s))"
  shows "finite (dom (snd s')) \<and> card (dom (snd s')) \<le> (if is_der x then Suc (card (dom (snd s))) else card (dom (snd s)))"
  using assms by (cases s; cases x) (auto simp add: orc0_def ro_def rop_def card_insert_if split: option.split_asm)

lemma orc0_step_pad:
  assumes "(y, s') \<in> set_spmf (orc0 rv s x)" "finite (dom (fst s))"
  shows "finite (dom (fst s')) \<and> card (dom (fst s')) \<le> (if is_pad x then Suc (card (dom (fst s))) else card (dom (fst s)))"
  using assms by (cases s; cases x) (auto simp add: orc0_def ro_def rop_def card_insert_if split: option.split_asm)

text \<open>Stage 0 leaves at most as many points in each table as it asked.\<close>

lemma exec0_count_der_gen:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (orc0 rv) A s0)"
    and d: "interaction_bounded_by' is_der A qd" and f0: "finite (dom (snd s0))"
  shows "finite (dom (snd t)) \<and> card (dom (snd t)) \<le> qd + card (dom (snd s0))"
proof -
  interpret ci: callee_invariant_on "orc0 rv" "\<lambda>s. finite (dom (snd s))" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using orc0_step_der[of y s' rv s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have fin: "finite (dom (snd t))"
    using ci.exec_gpv_invariant[OF run] f0 by simp
  have "card (dom (snd t)) \<le> qd + card (dom (snd s0))"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF d run, where count="\<lambda>s. card (dom (snd s))"], goal_cases)
    case (1 s x y s')
    then show ?case using orc0_step_der[of y s' rv s x] by simp
  next
    case (2 s x y s')
    then show ?case using orc0_step_der[of y s' rv s x] by simp
  qed (simp_all add: f0)
  with fin show ?thesis by simp
qed

lemma exec0_count_der:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (orc0 rv) A (Map.empty, Map.empty))"
    and d: "interaction_bounded_by' is_der A qd"
  shows "finite (dom (snd t)) \<and> card (dom (snd t)) \<le> qd"
  using exec0_count_der_gen[OF run d] by simp

lemma exec0_count_pad_gen:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (orc0 rv) A s0)"
    and p: "interaction_bounded_by' is_pad A qp" and f0: "finite (dom (fst s0))"
  shows "finite (dom (fst t)) \<and> card (dom (fst t)) \<le> qp + card (dom (fst s0))"
proof -
  interpret ci: callee_invariant_on "orc0 rv" "\<lambda>s. finite (dom (fst s))" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using orc0_step_pad[of y s' rv s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have fin: "finite (dom (fst t))"
    using ci.exec_gpv_invariant[OF run] f0 by simp
  have "card (dom (fst t)) \<le> qp + card (dom (fst s0))"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF p run, where count="\<lambda>s. card (dom (fst s))"], goal_cases)
    case (1 s x y s')
    then show ?case using orc0_step_pad[of y s' rv s x] by simp
  next
    case (2 s x y s')
    then show ?case using orc0_step_pad[of y s' rv s x] by simp
  qed (simp_all add: f0)
  with fin show ?thesis by simp
qed

lemma exec0_count_pad:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (orc0 rv) A (Map.empty, Map.empty))"
    and p: "interaction_bounded_by' is_pad A qp"
  shows "finite (dom (fst t)) \<and> card (dom (fst t)) \<le> qp"
  using exec0_count_pad_gen[OF run p] by simp

lemma exec0_pad_z:
  assumes "z \<in> set_spmf (exec_gpv (orc0 rv) A (Map.empty, Map.empty))" "interaction_bounded_by' is_pad A qp"
  shows "finite (dom (fst (snd z)))" "card (dom (fst (snd z))) \<le> qp"
  using exec0_count_pad[where z="fst z" and t="snd z" and A=A and qp=qp] assms by simp_all

text \<open>
  After the challenge. The oracle's state: the two tables, the opened set, and two logs that
  the adversary does not see. The name log holds every pad query at the challenge digest and a
  listed leaf, as (key asked, leaf); the flag log holds those asked while the leaf's atom was
  not opened.

  The parameters fixed with the challenge: the seeds, the digest h, the encapsulated key
  \<open>kk l\<close> and the pad \<open>pr l\<close> of each leaf, the message key K, and the derived tuple \<open>\<rho>\<close>.

  \<open>Real\<close> is the scheme with two lazily sampled random oracles: the pad oracle answers the
  point of leaf l with the pad the sender used, the derivation oracle answers (K, h) with the
  tuple the sender used. \<open>Ideal\<close> answers the point of leaf l with the sender's pad only once
  the leaf's atom is opened, and never looks at K. An opening query is refused if the atoms
  it covers would make the opened set satisfy the formula, and answered otherwise; \<open>sd\<close> is the
  answer function \<open>rvf k\<close>.
\<close>

definition flagged :: "(nat list \<Rightarrow> 'k option) \<Rightarrow> ('k \<times> nat list) set \<Rightarrow> bool" where
  "flagged kk fl \<longleftrightarrow> (\<exists>l\<in>set ls. \<exists>k. kk l = Some k \<and> (k, l) \<in> fl)"

definition orc where
  "orc md = (\<lambda>(sd, h, kk, pr, K, \<rho>) (ptab, dtab, S, fl, nm) q. case q of
     QPad k d l \<Rightarrow>
       (let fl' = (if d = h \<and> l \<in> set ls \<and> atom_at formula l \<notin> S then insert (k, l) fl else fl);
            nm' = (if d = h \<and> l \<in> set ls then insert (k, l) nm else nm) in
        if d = h \<and> l \<in> set ls \<and> kk l = Some k \<and> (md = Real \<or> atom_at formula l \<in> S)
        then return_spmf (RPad (pr l), (ptab, dtab, S, fl', nm'))
        else map_spmf (\<lambda>(y, t). (RPad y, (t, dtab, S, fl', nm'))) (rop ptab (k, d, l)))
   | QDer K' d \<Rightarrow>
       if md = Real \<and> K' = K \<and> d = h then return_spmf (RDer \<rho>, (ptab, dtab((K, h) \<mapsto> \<rho>), S, fl, nm))
       else map_spmf (\<lambda>(y, t). (RDer y, (ptab, t, S, fl, nm))) (ro dtab (K', d))
   | QOpen q \<Rightarrow>
       if \<not> sat (S \<union> cov q) formula \<and> \<not> (md = Ideal \<and> flagged kk fl)
       then return_spmf (ROpen (Some (sd q)), (ptab, dtab, S \<union> cov q, fl, nm))
       else return_spmf (ROpen None, (ptab, dtab, S, fl, nm)))"

text \<open>Bad: a pad query hit the encapsulated key of a leaf while its atom was not opened, or the
  derivation oracle was asked at (K, h). Both count queries made before the challenge.\<close>

definition abad where
  "abad = (\<lambda>(h, kk, K) s. flagged kk (sF s) \<or> (K, h) \<in> dom (sD s))"

lemma lossless_orc: "lossless_spmf (orc md par s q)"
  by (cases par; cases s; cases q)
     (auto simp add: orc_def Let_def lossless_rop lossless_ro split_def)

lemma orc_sticky:
  assumes "abad (h, kk, K) s" "(y, s') \<in> set_spmf (orc md (sd, h, kk, pr, K, \<rho>) s q)"
  shows "abad (h, kk, K) s'"
  using assms
  by (cases s; cases q)
     (auto simp add: orc_def abad_def flagged_def Let_def rop_def ro_def split: if_split_asm option.split_asm)

lemma orc_until:
  assumes "\<not> abad (h, kk, K) s"
  shows "orc Real (sd, h, kk, pr, K, \<rho>) s q \<bind> keep (\<lambda>(y, s'). \<not> abad (h, kk, K) s')
       = orc Ideal (sd, h, kk, pr, K, \<rho>) s q \<bind> keep (\<lambda>(y, s'). \<not> abad (h, kk, K) s')"
proof (cases s)
  case (fields ptab dtab S fl nm)
  from assms have nf: "\<not> flagged kk fl" and nd: "dtab (K, h) = None"
    by (auto simp add: abad_def fields)
  show ?thesis
  proof (cases q)
    case (QPad k d l)
    show ?thesis
    proof (cases "d = h \<and> l \<in> set ls \<and> kk l = Some k \<and> atom_at formula l \<notin> S")
      case True
      then have fl: "flagged kk (insert (k, l) fl)" by (auto simp add: flagged_def)
      show ?thesis using True fl
        by (simp add: orc_def fields QPad Let_def keep_def abad_def bind_map_spmf o_def split_def)
    next
      case False
      then show ?thesis by (auto simp add: orc_def fields QPad Let_def)
    qed
  next
    case (QDer K' d)
    show ?thesis
    proof (cases "K' = K \<and> d = h")
      case True
      then show ?thesis using nd
        by (simp add: orc_def fields QDer keep_def abad_def ro_def bind_map_spmf o_def split_def)
    next
      case False
      then show ?thesis by (auto simp add: orc_def fields QDer)
    qed
  next
    case (QOpen a)
    then show ?thesis using nf by (simp add: orc_def fields)
  qed
qed

lemma orc_step_der:
  assumes "(y, s') \<in> set_spmf (orc md par s x)" "finite (dom (sD s))"
  shows "finite (dom (sD s')) \<and> card (dom (sD s')) \<le> (if is_der x then Suc (card (dom (sD s))) else card (dom (sD s)))"
  using assms
  by (cases par; cases s; cases x)
     (auto simp add: orc_def Let_def ro_def rop_def card_insert_if split: if_split_asm option.split_asm)

lemma orc_step_pad:
  assumes "(y, s') \<in> set_spmf (orc md par s x)" "finite (sN s)"
  shows "finite (sN s') \<and> card (sN s') \<le> (if is_pad x then Suc (card (sN s)) else card (sN s))"
  using assms
  by (cases par; cases s; cases x)
     (auto simp add: orc_def Let_def ro_def rop_def card_insert_if split: if_split_asm option.split_asm)

text \<open>Stage 1 adds at most as many points to the derivation table, and names to the log, as
  it asked.\<close>

lemma exec1_count_der:
  assumes run: "(g, s) \<in> set_spmf (exec_gpv (orc md par) A s0)"
    and d: "interaction_bounded_by' is_der A qd"
    and fin: "finite (dom (sD s0))"
  shows "finite (dom (sD s)) \<and> card (dom (sD s)) \<le> qd + card (dom (sD s0))"
proof -
  interpret ci: callee_invariant_on "orc md par" "\<lambda>s. finite (dom (sD s))" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using orc_step_der[of y s' md par s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have f: "finite (dom (sD s))"
    using ci.exec_gpv_invariant[OF run] fin by simp
  have "card (dom (sD s)) \<le> qd + card (dom (sD s0))"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF d run, where count="\<lambda>s. card (dom (sD s))"], goal_cases)
    case (1 s x y s')
    then show ?case using orc_step_der[of y s' md par s x] by simp
  next
    case (2 s x y s')
    then show ?case using orc_step_der[of y s' md par s x] by simp
  qed (simp_all add: fin)
  with f show ?thesis by simp
qed

lemma exec1_count_pad:
  assumes run: "(g, s) \<in> set_spmf (exec_gpv (orc md par) A s0)"
    and p: "interaction_bounded_by' is_pad A qp"
    and fin: "finite (sN s0)"
  shows "finite (sN s) \<and> card (sN s) \<le> qp + card (sN s0)"
proof -
  interpret ci: callee_invariant_on "orc md par" "\<lambda>s. finite (sN s)" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using orc_step_pad[of y s' md par s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have f: "finite (sN s)"
    using ci.exec_gpv_invariant[OF run] fin by simp
  have "card (sN s) \<le> qp + card (sN s0)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF p run, where count="\<lambda>s. card (sN s)"], goal_cases)
    case (1 s x y s')
    then show ?case using orc_step_pad[of y s' md par s x] by simp
  next
    case (2 s x y s')
    then show ?case using orc_step_pad[of y s' md par s x] by simp
  qed (simp_all add: fin)
  with f show ?thesis by simp
qed

text \<open>
  The challenge. Stage 0 ends with the two tables \<open>t0\<close>. The challenger draws K and takes the
  derivation oracle's value at (K, h): the table's entry if stage 0 asked that point, a fresh
  tuple (coefficients, coins, body key) otherwise. It encapsulates with the coins and takes
  the pad oracle's value at each leaf's point, again the table's entry if the point was asked.
  That is \<open>Real\<close>. \<open>Ideal\<close> always uses the fresh tuple, and the fresh pad at every leaf whose
  atom is not opened; at a leaf whose atom is opened it reads the table as \<open>Real\<close> does (the
  adversary may know that leaf's encapsulated key in advance, for instance under a rogue key).

  The logs start with what stage 0 asked: every pad point at the challenge digest and a listed
  leaf is named, and flagged if the leaf's atom is not opened.
\<close>

definition nm0 :: "'d \<Rightarrow> ('k \<times> 'd \<times> nat list \<rightharpoonup> 'm \<Rightarrow> 'f) \<Rightarrow> ('k \<times> nat list) set" where
  "nm0 h ptab = {(k, l). l \<in> set ls \<and> (k, h, l) \<in> dom ptab}"

definition fl0 :: "'d \<Rightarrow> ('k \<times> 'd \<times> nat list \<rightharpoonup> 'm \<Rightarrow> 'f) \<Rightarrow> ('k \<times> nat list) set" where
  "fl0 h ptab = {(k, l). l \<in> set ls \<and> atom_at formula l \<notin> opened \<and> (k, h, l) \<in> dom ptab}"

definition pfix :: "amode \<Rightarrow> 'd \<Rightarrow> (nat list \<Rightarrow> 'k option) \<Rightarrow> ('k \<times> 'd \<times> nat list \<rightharpoonup> 'm \<Rightarrow> 'f)
    \<Rightarrow> (nat list \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> nat list \<Rightarrow> 'm \<Rightarrow> 'f" where
  "pfix md h kk ptab prs = (\<lambda>l. if l \<in> set ls \<and> (md = Real \<or> atom_at formula l \<in> opened)
     then (case kk l of Some k \<Rightarrow> tsel ptab (k, h, l) (prs l) | None \<Rightarrow> prs l) else prs l)"

definition ast0 where
  "ast0 h t0 = (fst t0, snd t0, opened, fl0 h (fst t0), nm0 h (fst t0))"

lemma pfix_eq:
  assumes "\<not> flagged kk (fl0 h ptab)"
  shows "pfix Real h kk ptab prs = pfix Ideal h kk ptab prs"
proof (rule ext)
  fix l
  show "pfix Real h kk ptab prs l = pfix Ideal h kk ptab prs l"
  proof (cases "l \<in> set ls \<and> atom_at formula l \<notin> opened")
    case True
    show ?thesis
    proof (cases "kk l")
      case None
      then show ?thesis by (simp add: pfix_def)
    next
      case (Some k)
      with assms True have "(k, h, l) \<notin> dom ptab" by (auto simp add: flagged_def fl0_def)
      then have "ptab (k, h, l) = None" by auto
      then show ?thesis using True Some by (simp add: pfix_def tsel_def)
    qed
  next
    case False
    then show ?thesis by (auto simp add: pfix_def)
  qed
qed

lemma pfix_blind:
  assumes "atom_at formula l \<notin> opened"
  shows "pfix Ideal h (kk(l := x)) ptab prs = pfix Ideal h kk ptab prs"
  using assms by (auto simp add: pfix_def fun_eq_iff)

lemma nm0_card:
  assumes "finite (dom ptab)"
  shows "finite (nm0 h ptab) \<and> card (nm0 h ptab) \<le> card (dom ptab)"
proof -
  have sub: "nm0 h ptab \<subseteq> (\<lambda>(k, d, l). (k, l)) ` dom ptab" by (force simp add: nm0_def)
  have f: "finite ((\<lambda>(k, d, l). (k, l)) ` dom ptab)" using assms by simp
  have "card (nm0 h ptab) \<le> card ((\<lambda>(k, d, l). (k, l)) ` dom ptab)" by (rule card_mono[OF f sub])
  also have "\<dots> \<le> card (dom ptab)" by (rule card_image_le[OF assms])
  finally show ?thesis using finite_subset[OF sub f] by simp
qed

definition awr :: "(nat list \<Rightarrow> 'kc \<times> 'k) \<Rightarrow> (nat list \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> ('kc \<times> ('m \<Rightarrow> 'f)) list" where
  "awr en w = map (\<lambda>l. (fst (en l), w l)) ls"

lemma awr_cong: "(\<And>l. l \<in> set ls \<Longrightarrow> w l = w' l) \<Longrightarrow> awr en w = awr en w'"
  by (simp add: awr_def)

lemma awr_fst: "(\<And>l. l \<in> set ls \<Longrightarrow> fst (en l) = fst (en' l)) \<Longrightarrow> awr en w = awr en' w"
  by (simp add: awr_def)

definition act where
  "act b bk hdr ws m0 m1 = (hdr, ws, aead_enc bk (hdr, ws) (if b then m0 else m1))"

definition aenc :: "(nat list \<Rightarrow> 'coin) \<Rightarrow> ('a \<Rightarrow> 'pk) \<Rightarrow> nat list \<Rightarrow> 'kc \<times> 'k" where
  "aenc cn P = (\<lambda>l. encaps_det (P (atom_at formula l)) (cn l))"

text \<open>Stage 1 on a challenge with given digest, encapsulations, encapsulated keys, pads,
  message key and derived tuple, from the state \<open>s0\<close>.\<close>

definition arunC where
  "arunC md b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0 =
     map_spmf (\<lambda>(g, s). (g, s, h, kk, K))
       (exec_gpv (orc md (sd, h, kk, pr, K, \<rho>))
          (\<A>1 st (act b (snd (snd \<rho>)) hdr (awr en (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1)) s0)"

definition rsel where
  "rsel md t0 K h \<rho>s = (if md = Real then tsel (snd t0) (K, h) \<rho>s else \<rho>s)"

text \<open>\<open>arunE\<close> is the challenge and stage 1 for given keys P and a map \<open>EN\<close> from coins to the
  leaves' encapsulations; the game uses the encapsulations made with the coins, a reduction
  replaces one of them.\<close>

definition arunE where
  "arunE md b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs =
     (if valid_msgs m0 m1 then
        (let hdr = header (formula, P) ctx; h = digest hdr; \<rho> = rsel md t0 K h (cf, cn, bk);
             en = EN (fst (snd \<rho>)); kk = (\<lambda>l. Some (snd (en l))) in
         arunC md b \<A>1 sd hdr h en kk (pfix md h kk (fst t0) prs) K \<rho> m0 m1 st (ast0 h t0))
      else return_pmf None)"

lemma arunE_Ideal:
  assumes "valid_msgs m0 m1"
  shows "arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs
     = arunC Ideal b \<A>1 sd (header (formula, P) ctx) (digest (header (formula, P) ctx)) (EN cn) (\<lambda>l. Some (snd (EN cn l)))
         (pfix Ideal (digest (header (formula, P) ctx)) (\<lambda>l. Some (snd (EN cn l))) (fst t0) prs) K (cf, cn, bk) m0 m1 st
         (ast0 (digest (header (formula, P) ctx)) t0)"
  using assms by (simp add: arunE_def rsel_def Let_def)

lemma arunE_Real_good:
  assumes "valid_msgs m0 m1" and "snd t0 (K, digest (header (formula, P) ctx)) = None"
    and "\<not> flagged (\<lambda>l. Some (snd (EN cn l))) (fl0 (digest (header (formula, P) ctx)) (fst t0))"
  shows "arunE Real b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs
     = arunC Real b \<A>1 sd (header (formula, P) ctx) (digest (header (formula, P) ctx)) (EN cn) (\<lambda>l. Some (snd (EN cn l)))
         (pfix Ideal (digest (header (formula, P) ctx)) (\<lambda>l. Some (snd (EN cn l))) (fst t0) prs) K (cf, cn, bk) m0 m1 st
         (ast0 (digest (header (formula, P) ctx)) t0)"
  using assms(1,2) pfix_eq[OF assms(3)] by (simp add: arunE_def rsel_def tsel_def Let_def)

text \<open>
  The game. The key state, then stage 0 with the two oracles and the opening queries inside the
  fixed opened set: it sees the keys and the initial leak and names the context (with it the
  rogue keys) and two messages. The fresh
  tuple (coefficients \<open>cf\<close>, coins \<open>cn\<close>, body key \<open>bk\<close>), the message key K and a fresh pad per
  leaf are drawn independently; the challenge uses them where the tables have no entry. Stage 1
  gets the ciphertext and the oracle.
\<close>

definition abody where
  "abody md b \<A>0 \<A>1 bk cn Pk EN lk sd =
     bind_spmf (exec_gpv (orc0 sd) (\<A>0 Pk lk) (Map.empty, Map.empty)) (\<lambda>((ctx, m0, m1, st), t0).
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (rcoef formula) (\<lambda>cf.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
       arunE md b \<A>1 bk cn (ek Pk ctx) (EN (ek Pk ctx)) sd ctx m0 m1 st t0 K cf prs))))"

definition agame where
  "agame md b \<A>0 \<A>1 =
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
       abody md b \<A>0 \<A>1 bk cn (pkf (sdf k)) (\<lambda>P cn. aenc cn P) (lkf k) (rvf k))))"

definition abadx where
  "abadx = (\<lambda>(g, s, h, kk, K). abad (h, kk, K) s)"

definition adaptive_adv where
  "adaptive_adv \<A>0 \<A>1 = \<bar>spmf (map_spmf fst (agame Real True \<A>0 \<A>1)) True - spmf (map_spmf fst (agame Real False \<A>0 \<A>1)) True\<bar>"

lemma lossless_exec_orc:
  assumes "lossless_gpv \<I>_full A"
  shows "lossless_spmf (exec_gpv (orc md par) A s)"
  by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: assms lossless_orc)

lemma exec_bad:
  assumes "(g, s) \<in> set_spmf (exec_gpv (orc md (sd, h, kk, pr, K, \<rho>)) A s0)" "abad (h, kk, K) s0"
  shows "abad (h, kk, K) s"
proof -
  have inv: "callee_invariant_on (orc md (sd, h, kk, pr, K, \<rho>)) (abad (h, kk, K)) \<I>_full"
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    show ?case by (rule orc_sticky[OF 1(2) 1(1)])
  next
    case 2
    show ?case by simp
  qed
  show ?thesis by (rule callee_invariant_on.exec_gpv_invariant[OF inv assms(1)]) (simp_all add: assms(2))
qed

lemma arunC_bad_all:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)" and bad: "abad (h, kk, K) s0"
  shows "spmf (map_spmf abadx (arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)) True = 1"
proof -
  define A where "A = \<A>1 st (act b (snd (snd \<rho>)) hdr (awr en (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1)"
  define q where "q = exec_gpv (orc Ideal (sd, h, kk, pr, K, \<rho>)) A s0"
  have lq: "lossless_spmf q" unfolding q_def A_def by (rule lossless_exec_orc[OF ll])
  have "abad (h, kk, K) (snd x)" if "x \<in> set_spmf q" for x
  proof -
    from that have "(fst x, snd x) \<in> set_spmf (exec_gpv (orc Ideal (sd, h, kk, pr, K, \<rho>)) A s0)" by (simp add: q_def)
    then show ?thesis by (rule exec_bad) (rule bad)
  qed
  then have "spmf (map_spmf (\<lambda>x. abad (h, kk, K) (snd x)) q) True = 1"
    by (intro prob_all lq) simp
  moreover have "map_spmf abadx (arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0) = map_spmf (\<lambda>x. abad (h, kk, K) (snd x)) q"
    by (simp add: arunC_def q_def A_def spmf.map_comp o_def split_def abadx_def)
  ultimately show ?thesis by simp
qed

lemma arunC_until_bad:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "\<bar>spmf (map_spmf fst (arunC Real b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)) True
          - spmf (map_spmf fst (arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)) True\<bar>
       \<le> spmf (map_spmf abadx (arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)) True"
proof -
  define A where "A = \<A>1 st (act b (snd (snd \<rho>)) hdr (awr en (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1)"
  let ?par = "(sd, h, kk, pr, K, \<rho>)"
  let ?g = "\<lambda>(a :: bool, s'). \<not> abad (h, kk, K) s'"
  define p where "p = exec_gpv (orc Real ?par) A s0"
  define q where "q = exec_gpv (orc Ideal ?par) A s0"
  have lp: "lossless_spmf p" unfolding p_def A_def by (rule lossless_exec_orc[OF ll])
  have lq: "lossless_spmf q" unfolding q_def A_def by (rule lossless_exec_orc[OF ll])
  have R: "arunC Real b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0 = map_spmf (\<lambda>(g, s). (g, s, h, kk, K)) p"
    by (simp add: arunC_def p_def A_def)
  have I: "arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0 = map_spmf (\<lambda>(g, s). (g, s, h, kk, K)) q"
    by (simp add: arunC_def q_def A_def)
  show ?thesis
  proof (cases "abad (h, kk, K) s0")
    case True
    have "spmf (map_spmf abadx (arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)) True = 1"
      by (rule arunC_bad_all[OF ll True])
    then show ?thesis using abs_diff_le_one[of "map_spmf fst (arunC Real b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)"
          "map_spmf fst (arunC Ideal b \<A>1 sd hdr h en kk pr K \<rho> m0 m1 st s0)"] by simp
  next
    case False
    have eq: "p \<bind> keep ?g = q \<bind> keep ?g"
      unfolding p_def q_def
    proof (rule exec_gpv_until[where bad="abad (h, kk, K)"])
      show "orc Real ?par s x \<bind> keep (\<lambda>(y, s'). \<not> abad (h, kk, K) s') = orc Ideal ?par s x \<bind> keep (\<lambda>(y, s'). \<not> abad (h, kk, K) s')"
        if "\<not> abad (h, kk, K) s" for s x using that by (rule orc_until)
      show "abad (h, kk, K) s'" if "abad (h, kk, K) s" "(y, s') \<in> set_spmf (orc Real ?par s x)" for s x y s'
        using that by (rule orc_sticky)
      show "abad (h, kk, K) s'" if "abad (h, kk, K) s" "(y, s') \<in> set_spmf (orc Ideal ?par s x)" for s x y s'
        using that by (rule orc_sticky)
      show "\<not> abad (h, kk, K) s0" by (rule False)
    qed
    have "\<bar>spmf (map_spmf fst p) True - spmf (map_spmf fst q) True\<bar> \<le> spmf (map_spmf (\<lambda>x. \<not> ?g x) q) True"
      by (rule until_bad[OF eq lp lq])
    then show ?thesis by (simp add: R I spmf.map_comp o_def split_def abadx_def)
  qed
qed

lemma arunE_until_bad:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "\<bar>spmf (map_spmf fst (arunE Real b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs)) True
          - spmf (map_spmf fst (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs)) True\<bar>
       \<le> spmf (map_spmf abadx (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs)) True"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis by (simp add: arunE_def)
next
  case True
  define hdr where "hdr = header (formula, P) ctx"
  define h where "h = digest hdr"
  define kk where "kk = (\<lambda>l. Some (snd (EN cn l)))"
  define pr where "pr = pfix Ideal h kk (fst t0) prs"
  define X where "X md = arunC md b \<A>1 sd hdr h (EN cn) kk pr K (cf, cn, bk) m0 m1 st (ast0 h t0)" for md
  have I: "arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs = X Ideal"
    unfolding X_def pr_def kk_def h_def hdr_def by (rule arunE_Ideal[OF True])
  show ?thesis
  proof (cases "abad (h, kk, K) (ast0 h t0)")
    case bad: True
    have "spmf (map_spmf abadx (X Ideal)) True = 1"
      unfolding X_def by (rule arunC_bad_all[OF ll bad])
    then show ?thesis unfolding I
      using abs_diff_le_one[of "map_spmf fst (arunE Real b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs)" "map_spmf fst (X Ideal)"]
      by simp
  next
    case good: False
    then have nd: "snd t0 (K, h) = None" and nf: "\<not> flagged kk (fl0 h (fst t0))"
      by (auto simp add: abad_def ast0_def)
    have R: "arunE Real b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs = X Real"
      unfolding X_def pr_def kk_def h_def hdr_def
      by (rule arunE_Real_good[where EN=EN and cn=cn and P=P and ctx=ctx and ?t0.0=t0 and K=K,
            OF True nd[unfolded h_def hdr_def] nf[unfolded kk_def h_def hdr_def]])
    show ?thesis unfolding R I X_def by (rule arunC_until_bad[OF ll])
  qed
qed

text \<open>The until-bad step: the real game and the ideal game differ, on the guess, by at most the
  probability of the bad event in the ideal game.\<close>

theorem adaptive_until_bad:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "\<bar>spmf (map_spmf fst (agame Real b \<A>0 \<A>1)) True - spmf (map_spmf fst (agame Ideal b \<A>0 \<A>1)) True\<bar>
       \<le> spmf (map_spmf abadx (agame Ideal b \<A>0 \<A>1)) True"
  unfolding agame_def abody_def map_bind_spmf o_def split_def
  by (intro abs_bind_le arunE_until_bad[OF ll])

section \<open>What the ideal oracle keeps invariant\<close>

text \<open>The ideal oracle reads neither the message key nor the derived tuple.\<close>

definition orcI where
  "orcI sd h kk pr = orc Ideal (sd, h, kk, pr, undefined, undefined)"

lemma orc_Ideal_norm: "orc Ideal (sd, h, kk, pr, K, \<rho>) = orcI sd h kk pr"
  unfolding orcI_def by (auto simp add: orc_def fun_eq_iff Let_def split: aquery.split)

lemma orcI_cong:
  assumes "\<And>l. l \<in> set ls \<Longrightarrow> pr l = pr' l"
  shows "orcI sd h kk pr = orcI sd h kk pr'"
  unfolding orcI_def using assms by (auto simp add: orc_def fun_eq_iff Let_def split: aquery.split)

lemma orc_mono: "(y, s') \<in> set_spmf (orc md par s q) \<Longrightarrow> sS s \<subseteq> sS s'"
  by (cases q) (auto simp add: orc_def Let_def split_def sS_def split: if_split_asm)

text \<open>The opened set contains the initial one and never satisfies the formula; a flagged pair
  is also named; a leaf whose encapsulated key was asked while its atom was unopened stays
  unopened (the ideal oracle opens nothing after such a query).\<close>

definition ainv where
  "ainv kk s \<longleftrightarrow> opened \<subseteq> sS s \<and> \<not> sat (sS s) formula \<and> sF s \<subseteq> sN s
     \<and> (\<forall>l\<in>set ls. \<forall>k. kk l = Some k \<longrightarrow> (k, l) \<in> sF s \<longrightarrow> atom_at formula l \<notin> sS s)"

lemma ainv_ast0: "ainv kk (ast0 h t0)"
  by (auto simp add: ainv_def ast0_def fl0_def nm0_def unauthorized)

lemma orc_ainv:
  assumes "(y, s') \<in> set_spmf (orc Ideal (sd, h, kk, pr, K, \<rho>) s q)" "ainv kk s"
  shows "ainv kk s'"
  using assms
  by (cases s; cases q)
     (auto simp add: orc_def ainv_def flagged_def Let_def split: if_split_asm)

lemma orc_invariant: "callee_invariant_on (orc Ideal (sd, h, kk, pr, K, \<rho>)) (ainv kk) \<I>_full"
  apply unfold_locales
  subgoal by (erule (1) orc_ainv)
  subgoal by simp
  done

lemma exec_ainv:
  assumes "(g, s) \<in> set_spmf (exec_gpv (orc Ideal (sd, h, kk, pr, K, \<rho>)) A s0)" "ainv kk s0"
  shows "ainv kk s"
  by (rule callee_invariant_on.exec_gpv_invariant[OF orc_invariant assms(1)]) (simp_all add: assms(2))

lemma arunE_inv:
  assumes "(g, s, h, kk, K) \<in> set_spmf (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K0 cf prs)"
  shows "ainv kk s"
proof (cases "valid_msgs m0 m1")
  case False
  with assms show ?thesis by (simp add: arunE_def)
next
  case True
  from assms show ?thesis unfolding arunE_Ideal[OF True] arunC_def
    by (auto dest: exec_ainv[OF _ ainv_ast0])
qed

lemma agame_inv:
  assumes "(g, s, h, kk, K) \<in> set_spmf (agame Ideal b \<A>0 \<A>1)"
  shows "ainv kk s"
  using assms by (auto simp add: agame_def abody_def split_def dest: arunE_inv)

section \<open>The message key is hidden in the ideal game\<close>

text \<open>In a state whose opened set lies in T, the ideal oracle reads the shares only at leaves
  of T.\<close>

lemma orcI_view:
  assumes "sS s \<subseteq> T"
  shows "orcI sd h kk (rq qf sh w) s q = orcI sd h kk (rq qf (view T formula sh) w) s q"
  using assms unfolding orcI_def
  by (cases s; cases q) (auto simp add: orc_def view_def rq_def Let_def split: option.split)

lemma wq_view:
  assumes "opened \<subseteq> T" and "\<And>l v. qf l = Some v \<Longrightarrow> l \<in> set ls \<and> atom_at formula l \<in> opened"
  shows "wq qf (view T formula sh) w = wq qf sh w"
proof (rule ext)
  fix l
  show "wq qf (view T formula sh) w l = wq qf sh w l"
  proof (cases "qf l")
    case None
    then show ?thesis by (simp add: wq_def)
  next
    case (Some v)
    from assms(2)[OF Some] assms(1) have "view T formula sh l = sh l" by (auto simp add: view_def)
    then show ?thesis using Some by (simp add: wq_def)
  qed
qed

lemma orcI_view_until:
  assumes T: "sS s0 \<subseteq> T"
  shows "exec_gpv (orcI sd h kk (rq qf sh w)) A s0 \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> T)
       = exec_gpv (orcI sd h kk (rq qf (view T formula sh) w)) A s0 \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> T)"
proof -
  let ?Q1 = "orcI sd h kk (rq qf sh w)" and ?Q2 = "orcI sd h kk (rq qf (view T formula sh) w)"
  have "exec_gpv ?Q1 A s0 \<bind> keep (\<lambda>(a, s'). \<not> \<not> sS s' \<subseteq> T)
      = exec_gpv ?Q2 A s0 \<bind> keep (\<lambda>(a, s'). \<not> \<not> sS s' \<subseteq> T)"
  proof (rule exec_gpv_until[where bad="\<lambda>s. \<not> sS s \<subseteq> T"])
    show "?Q1 s x \<bind> keep (\<lambda>(y, s'). \<not> \<not> sS s' \<subseteq> T) = ?Q2 s x \<bind> keep (\<lambda>(y, s'). \<not> \<not> sS s' \<subseteq> T)"
      if "\<not> \<not> sS s \<subseteq> T" for s x
    proof -
      from that have "sS s \<subseteq> T" by simp
      then have "?Q1 s x = ?Q2 s x" by (rule orcI_view)
      then show ?thesis by simp
    qed
    show "\<not> sS s' \<subseteq> T" if "\<not> sS s \<subseteq> T" "(y, s') \<in> set_spmf (?Q1 s x)" for s x y s'
      using that orc_mono[of y s' Ideal _ s x] unfolding orcI_def by blast
    show "\<not> sS s' \<subseteq> T" if "\<not> sS s \<subseteq> T" "(y, s') \<in> set_spmf (?Q2 s x)" for s x y s'
      using that orc_mono[of y s' Ideal _ s x] unfolding orcI_def by blast
    show "\<not> \<not> sS s0 \<subseteq> T" using T by simp
  qed
  then show ?thesis by simp
qed

text \<open>The ideal run for a stage-1 adversary that is given the wraps' second components, with
  everything but the message key, the coefficients and the fresh pads fixed. \<open>qf\<close> holds the
  pads that were fixed before the challenge.\<close>

definition irun where
  "irun sd h kk qf s0 A K = bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
     exec_gpv (orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> prs l))
       (A (\<lambda>l. FS.dist formula K cf l + (case qf l of Some v \<Rightarrow> v | None \<Rightarrow> prs l))) s0))"

lemma irun_shift:
  assumes Acong: "\<And>W W'. (\<And>l. l \<in> set ls \<Longrightarrow> W l = W' l) \<Longrightarrow> A W = A W'"
  shows "irun sd h kk qf s0 A K = bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>w.
     exec_gpv (orcI sd h kk (rq qf (FS.dist formula K cf) w)) (A (wq qf (FS.dist formula K cf) w)) s0))"
  unfolding irun_def
proof (rule bind_spmf_cong[OF refl])
  fix cf
  define sh where "sh = FS.dist formula K cf"
  define F where "F W R = exec_gpv (orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> R l))
      (A (\<lambda>l. case qf l of Some v \<Rightarrow> sh l + v | None \<Rightarrow> W l)) s0" for W R
  have 1: "F (onl ls (\<lambda>l. sh l + r l)) (onl ls r)
      = exec_gpv (orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> r l))
          (A (\<lambda>l. sh l + (case qf l of Some v \<Rightarrow> v | None \<Rightarrow> r l))) s0" for r
  proof -
    have a: "orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> onl ls r l) = orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> r l)"
      by (rule orcI_cong) (simp split: option.split)
    have b: "A (\<lambda>l. case qf l of Some v \<Rightarrow> sh l + v | None \<Rightarrow> onl ls (\<lambda>l. sh l + r l) l) = A (\<lambda>l. sh l + (case qf l of Some v \<Rightarrow> v | None \<Rightarrow> r l))"
      by (rule Acong) (simp split: option.split)
    show ?thesis unfolding F_def a b ..
  qed
  have 2: "F (onl ls w) (onl ls (\<lambda>l. w l - sh l)) = exec_gpv (orcI sd h kk (rq qf sh w)) (A (wq qf sh w)) s0" for w
  proof -
    have a: "orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> onl ls (\<lambda>l. w l - sh l) l) = orcI sd h kk (rq qf sh w)"
      by (rule orcI_cong) (simp add: rq_def split: option.split)
    have b: "A (\<lambda>l. case qf l of Some v \<Rightarrow> sh l + v | None \<Rightarrow> onl ls w l) = A (wq qf sh w)"
      by (rule Acong) (simp add: wq_def split: option.split)
    show ?thesis unfolding F_def a b ..
  qed
  have "sampf (\<lambda>_. spmf_of_set UNIV) ls \<bind> (\<lambda>r. exec_gpv (orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> r l))
          (A (\<lambda>l. sh l + (case qf l of Some v \<Rightarrow> v | None \<Rightarrow> r l))) s0)
      = sampf (\<lambda>_. spmf_of_set UNIV) ls \<bind> (\<lambda>w. exec_gpv (orcI sd h kk (rq qf sh w)) (A (wq qf sh w)) s0)"
    using sampf_shift_bind[where xs=ls and sh=sh and F=F] unfolding 1 2 .
  then show "sampf (\<lambda>_. spmf_of_set UNIV) ls \<bind> (\<lambda>prs. exec_gpv (orcI sd h kk (\<lambda>l. case qf l of Some v \<Rightarrow> v | None \<Rightarrow> prs l))
        (A (\<lambda>l. FS.dist formula K cf l + (case qf l of Some v \<Rightarrow> v | None \<Rightarrow> prs l))) s0)
      = sampf (\<lambda>_. spmf_of_set UNIV) ls \<bind> (\<lambda>w. exec_gpv (orcI sd h kk (rq qf (FS.dist formula K cf) w)) (A (wq qf (FS.dist formula K cf) w)) s0)"
    unfolding sh_def .
qed

text \<open>Adaptive privacy of the sharing. The ideal run has the same distribution for every
  message key: for each set T that the opened set can end in, the runs that end inside T read
  the shares only through the view of T, and T does not satisfy the formula. A pad fixed
  before the challenge belongs to a leaf of the initial opened set, which lies in every T.\<close>

lemma irun_indep:
  assumes Acong: "\<And>W W'. (\<And>l. l \<in> set ls \<Longrightarrow> W l = W' l) \<Longrightarrow> A W = A W'"
    and qf: "\<And>l v. qf l = Some v \<Longrightarrow> l \<in> set ls \<and> atom_at formula l \<in> opened"
    and s0: "ainv kk s0" "sS s0 = opened"
  shows "irun sd h kk qf s0 A K = irun sd h kk qf s0 A K'"
proof -
  define Y where "Y K = bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>w.
     exec_gpv (orcI sd h kk (rq qf (FS.dist formula K cf) w)) (A (wq qf (FS.dist formula K cf) w)) s0))" for K
  define Z where "Z T v = bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>w.
     exec_gpv (orcI sd h kk (rq qf v w)) (A (wq qf v w)) s0 \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> T))" for T v
  have step: "exec_gpv (orcI sd h kk (rq qf sh w)) (A (wq qf sh w)) s0 \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> T)
      = exec_gpv (orcI sd h kk (rq qf (view T formula sh) w)) (A (wq qf (view T formula sh) w)) s0 \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> T)"
    if "opened \<subseteq> T" for sh w T
  proof -
    have T: "sS s0 \<subseteq> T" by (simp add: s0(2) that)
    have w: "wq qf (view T formula sh) w = wq qf sh w" by (rule wq_view[OF that qf])
    show ?thesis unfolding w by (rule orcI_view_until[OF T])
  qed
  have sub: "Y K \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> T) = map_spmf (\<lambda>cf. view T formula (FS.dist formula K cf)) (rcoef formula) \<bind> Z T"
    if "opened \<subseteq> T" for K T
    unfolding Y_def Z_def bind_spmf_assoc bind_map_spmf o_def
    by (intro bind_spmf_cong refl step[OF that])
  have inv: "opened \<subseteq> sS (snd x) \<and> \<not> sat (sS (snd x)) formula" if "x \<in> set_spmf (Y K)" for x K
  proof -
    from that obtain cf w where "(fst x, snd x) \<in> set_spmf (exec_gpv (orcI sd h kk (rq qf (FS.dist formula K cf) w)) (A (wq qf (FS.dist formula K cf) w)) s0)"
      by (auto simp add: Y_def)
    then have "ainv kk (snd x)" unfolding orcI_def by (rule exec_ainv) (rule s0(1))
    then show ?thesis by (simp add: ainv_def)
  qed
  have "Y K = Y K'"
  proof (rule spmf_eq_by_index[where I="\<lambda>x. sS (snd x)"])
    fix x assume "x \<in> set_spmf (Y K) \<union> set_spmf (Y K')"
    then have T: "opened \<subseteq> sS (snd x)" "\<not> sat (sS (snd x)) formula" using inv by blast+
    have k: "p \<bind> keep (\<lambda>y. sS (snd y) = sS (snd x)) = (p \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> sS (snd x))) \<bind> keep (\<lambda>y. sS (snd y) = sS (snd x))"
      for p :: "(_ \<times> _ \<times> _ \<times> 'a set \<times> _ \<times> _) spmf"
      unfolding bind_spmf_assoc by (rule bind_spmf_cong[OF refl]) (auto simp add: keep_def split_def)
    have e: "Y K \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> sS (snd x)) = Y K' \<bind> keep (\<lambda>(a, s'). sS s' \<subseteq> sS (snd x))"
      unfolding sub[OF T(1)] by (simp only: FS.share_private[OF wf_formula T(2), of K K'])
    show "Y K \<bind> keep (\<lambda>y. sS (snd y) = sS (snd x)) = Y K' \<bind> keep (\<lambda>y. sS (snd y) = sS (snd x))"
      using k[of "Y K"] k[of "Y K'"] e by simp
  qed
  moreover have "irun sd h kk qf s0 A K = Y K" for K
    unfolding Y_def by (rule irun_shift[OF Acong])
  ultimately show ?thesis by simp
qed

section \<open>The two bad events in the ideal game\<close>

text \<open>The pads that the ideal challenge takes from the table: leaves of the opened set whose
  point stage 0 asked.\<close>

definition pq where
  "pq h kk ptab = (\<lambda>l. if l \<in> set ls \<and> atom_at formula l \<in> opened
     then (case kk l of Some k \<Rightarrow> ptab (k, h, l) | None \<Rightarrow> None) else None)"

lemma pfix_pq: "pfix Ideal h kk ptab prs = (\<lambda>l. case pq h kk ptab l of Some v \<Rightarrow> v | None \<Rightarrow> prs l)"
  by (auto simp add: pfix_def pq_def tsel_def fun_eq_iff split: option.split)

lemma pq_opened: "pq h kk ptab l = Some v \<Longrightarrow> l \<in> set ls \<and> atom_at formula l \<in> opened"
  by (simp add: pq_def split: if_split_asm)

definition flx where "flx l = (\<lambda>(g, s, h, kk, K). \<exists>k. kk l = Some k \<and> (k, l) \<in> sF s)"
definition bad2x where "bad2x = (\<lambda>(g, s, h, kk, K). (K, h) \<in> dom (sD s))"

lemma abadx_cases:
  assumes "abadx x"
  shows "bad2x x \<or> (\<exists>i<length ls. flx (ls ! i) x)"
proof -
  obtain g s h kk K where x: "x = (g, s, h, kk, K)" by (cases x) auto
  show ?thesis
  proof (cases "(K, h) \<in> dom (sD s)")
    case True
    then show ?thesis by (simp add: bad2x_def x)
  next
    case False
    with assms obtain l k where l: "l \<in> set ls" "kk l = Some k" "(k, l) \<in> sF s"
      by (auto simp add: abadx_def abad_def flagged_def x)
    from l(1) obtain i where "i < length ls" "ls ! i = l" by (auto simp add: in_set_conv_nth)
    with l(2,3) have "\<exists>i<length ls. flx (ls ! i) x" by (auto simp add: flx_def x)
    then show ?thesis ..
  qed
qed

text \<open>The derivation oracle is asked at (K, h), before or after the challenge, with
  probability at most q over the number of message keys, if the table ends with at most q
  points in any run.\<close>

lemma arunE_bad2:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes qb: "\<And>par st ct g s. (g, s) \<in> set_spmf (exec_gpv (orc Ideal par) (\<A>1 st ct) (ast0 (digest (header (formula, P) ctx)) t0))
      \<Longrightarrow> finite (dom (sD s)) \<and> card (dom (sD s)) \<le> q"
  shows "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf.
           bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
             map_spmf bad2x (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs))))) True
       \<le> real q / real CARD('m \<Rightarrow> 'f)"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis by (simp add: arunE_def)
next
  case True
  define hdr where "hdr = header (formula, P) ctx"
  define h where "h = digest hdr"
  define kk where "kk = (\<lambda>l. Some (snd (EN cn l)))"
  define qf where "qf = pq h kk (fst t0)"
  define s0 where "s0 = ast0 h t0"
  define A where "A w = \<A>1 st (act b bk hdr (awr (EN cn) w) m0 m1)" for w
  have Acong: "A W = A W'" if "\<And>l. l \<in> set ls \<Longrightarrow> W l = W' l" for W W'
    unfolding A_def by (simp add: awr_cong[OF that])
  have qfo: "l \<in> set ls \<and> atom_at formula l \<in> opened" if "qf l = Some v" for l v
    using that unfolding qf_def by (rule pq_opened)
  have s0i: "ainv kk s0" "sS s0 = opened" by (simp_all add: s0_def ainv_ast0) (simp add: ast0_def)
  have e: "bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
             map_spmf bad2x (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs)))
         = map_spmf (\<lambda>y. (K, h) \<in> dom (sD (snd y))) (irun sd h kk qf s0 A K)" for K
    unfolding arunE_Ideal[OF True]
    by (simp add: arunC_def irun_def A_def hdr_def h_def kk_def qf_def s0_def pfix_pq orc_Ideal_norm map_bind_spmf o_def
        spmf.map_comp split_def bad2x_def)
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf.
           bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
             map_spmf bad2x (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs))))
      = bind_spmf (spmf_of_set UNIV) (\<lambda>K. map_spmf (\<lambda>y. (K, h) \<in> dom (sD (snd y))) (irun sd h kk qf s0 A 0))"
    unfolding e
  proof (rule bind_spmf_cong[OF refl])
    fix K :: "'m \<Rightarrow> 'f"
    show "map_spmf (\<lambda>y. (K, h) \<in> dom (sD (snd y))) (irun sd h kk qf s0 A K) = map_spmf (\<lambda>y. (K, h) \<in> dom (sD (snd y))) (irun sd h kk qf s0 A 0)"
      using irun_indep[where A=A and K=K and K'=0 and sd=sd and h=h and kk=kk and qf=qf and ?s0.0=s0, OF Acong qfo s0i] by simp
  qed
  also have "\<dots> = bind_spmf (irun sd h kk qf s0 A 0) (\<lambda>y. map_spmf (\<lambda>K. (K, h) \<in> dom (sD (snd y))) (spmf_of_set UNIV))"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  finally have r: "bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf.
           bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
             map_spmf bad2x (arunE Ideal b \<A>1 bk cn P EN sd ctx m0 m1 st t0 K cf prs))))
      = bind_spmf (irun sd h kk qf s0 A 0) (\<lambda>y. map_spmf (\<lambda>K. (K, h) \<in> dom (sD (snd y))) (spmf_of_set UNIV))" .
  show ?thesis unfolding r
  proof (rule spmf_bind_le_const)
    fix y assume "y \<in> set_spmf (irun sd h kk qf s0 A 0)"
    from \<open>y \<in> set_spmf (irun sd h kk qf s0 A 0)\<close> obtain W R where "(fst y, snd y) \<in> set_spmf (exec_gpv (orcI sd h kk R) (A W) s0)"
      by (auto simp add: irun_def)
    then have "finite (dom (sD (snd y))) \<and> card (dom (sD (snd y))) \<le> q"
      unfolding orcI_def A_def s0_def h_def hdr_def by (rule qb)
    then show "spmf (map_spmf (\<lambda>K. (K, h) \<in> dom (sD (snd y))) (spmf_of_set UNIV)) True \<le> real q / real CARD('m \<Rightarrow> 'f)"
      by (intro guess_bound) simp_all
  qed simp
qed

lemma ideal_bad2:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
  shows "spmf (map_spmf bad2x (agame Ideal b \<A>0 \<A>1)) True \<le> real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f)"
proof -
  have body: "spmf (map_spmf bad2x (abody Ideal b \<A>0 \<A>1 bk cn Pk EN lk sd)) True \<le> real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f)"
    for bk cn Pk EN lk sd
    unfolding abody_def map_bind_spmf o_def split_def
  proof (rule spmf_bind_le_const, goal_cases)
    case (1 z)
    then have "(fst z, snd z) \<in> set_spmf (exec_gpv (orc0 sd) (\<A>0 Pk lk) (Map.empty, Map.empty))" by simp
    then have c0: "finite (dom (snd (snd z))) \<and> card (dom (snd (snd z))) \<le> qd0" by (rule exec0_count_der) (rule d0)
    show ?case
    proof (rule arunE_bad2, goal_cases)
      case (1 par st ct g s)
      from exec1_count_der[OF 1 d1] c0 show ?case by (simp add: ast0_def)
    qed
  qed simp
  show ?thesis unfolding agame_def map_bind_spmf o_def
    by (intro spmf_bind_le_const body) simp_all
qed

section \<open>The embedding reduction\<close>

lemma spmf_conj_keep: "spmf (map_spmf (\<lambda>x. E x \<and> G x) p) True = spmf (map_spmf E (p \<bind> keep G)) True"
proof -
  have "{x. E x \<and> G x} = {x. E x} \<inter> {x. G x}" by auto
  then show ?thesis by (simp add: spmf_pred_conv_measure restrict_conv_keep[symmetric])
qed

text \<open>Two ideal oracles whose answer functions agree on the queries that do not cover an
  atom agree until that atom is opened.\<close>

lemma orc_seed_until:
  assumes "a \<notin> sS s" and "\<And>q. a \<notin> cov q \<Longrightarrow> rv' q = rv q"
  shows "orc Ideal (rv', h, kk, pr, K, \<rho>) s q \<bind> keep (\<lambda>(y, s'). a \<notin> sS s')
       = orc Ideal (rv, h, kk, pr, K', \<rho>') s q \<bind> keep (\<lambda>(y, s'). a \<notin> sS s')"
proof (cases s)
  case (fields ptab dtab S fl nm)
  show ?thesis
  proof (cases q)
    case (QOpen q')
    then show ?thesis using assms by (auto simp add: orc_def fields keep_def)
  qed (simp_all add: orc_def fields)
qed

text \<open>The probability that leaf l is flagged does not go down when the answers to the queries
  that cover l's atom are replaced: a flagged leaf is never opened, and until its atom is
  opened the two runs are the same.\<close>

lemma arunE_leaf:
  assumes l: "l \<in> set ls" and a: "atom_at formula l \<notin> opened" and EN: "EN' cn' = EN cn"
    and rv: "\<And>q. atom_at formula l \<notin> cov q \<Longrightarrow> rv' q = rv q"
  shows "spmf (map_spmf (flx l) (arunE Ideal b \<A>1 bk cn' P EN' rv' ctx m0 m1 st t0 K cf prs)) True
       \<le> spmf (map_spmf (flx l) (arunE Ideal b \<A>1 bk cn P EN rv ctx m0 m1 st t0 K cf prs)) True"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis by (simp add: arunE_def)
next
  case True
  define a where "a = atom_at formula l"
  define hdr where "hdr = header (formula, P) ctx"
  define h where "h = digest hdr"
  define kk where "kk = (\<lambda>l. Some (snd (EN cn l)))"
  define pr where "pr = pfix Ideal h kk (fst t0) prs"
  define A where "A = \<A>1 st (act b bk hdr (awr (EN cn) (\<lambda>l. FS.dist formula K cf l + pr l)) m0 m1)"
  define p where "p = exec_gpv (orc Ideal (rv', h, kk, pr, K, (cf, cn', bk))) A (ast0 h t0)"
  define q where "q = exec_gpv (orc Ideal (rv, h, kk, pr, K, (cf, cn, bk))) A (ast0 h t0)"
  let ?E = "\<lambda>x. \<exists>k. kk l = Some k \<and> (k, l) \<in> sF (snd x)" and ?G = "\<lambda>(g, s'). a \<notin> sS s'"
  have rv': "rv' q = rv q" if "a \<notin> cov q" for q using that rv by (simp add: a_def)
  have eq: "p \<bind> keep (\<lambda>(g, s'). \<not> a \<in> sS s') = q \<bind> keep (\<lambda>(g, s'). \<not> a \<in> sS s')"
    unfolding p_def q_def
  proof (rule exec_gpv_until[where bad="\<lambda>s. a \<in> sS s"])
    show "orc Ideal (rv', h, kk, pr, K, (cf, cn', bk)) s x \<bind> keep (\<lambda>(y, s'). \<not> a \<in> sS s')
        = orc Ideal (rv, h, kk, pr, K, (cf, cn, bk)) s x \<bind> keep (\<lambda>(y, s'). \<not> a \<in> sS s')" if "\<not> a \<in> sS s" for s x
      using that rv' by (rule orc_seed_until)
    show "a \<in> sS s'" if "a \<in> sS s" "(y, s') \<in> set_spmf (orc Ideal (rv', h, kk, pr, K, (cf, cn', bk)) s x)" for s x y s'
      using that orc_mono by blast
    show "a \<in> sS s'" if "a \<in> sS s" "(y, s') \<in> set_spmf (orc Ideal (rv, h, kk, pr, K, (cf, cn, bk)) s x)" for s x y s'
      using that orc_mono by blast
    show "\<not> a \<in> sS (ast0 h t0)" using a by (simp add: a_def ast0_def)
  qed
  have inv: "?E x \<longrightarrow> ?G x" if "x \<in> set_spmf p" for x
  proof -
    from that have "(fst x, snd x) \<in> set_spmf p" by simp
    then have "ainv kk (snd x)" unfolding p_def by (rule exec_ainv) (rule ainv_ast0)
    then show ?thesis using l by (auto simp add: ainv_def a_def split_def)
  qed
  have "spmf (map_spmf ?E p) True = spmf (map_spmf (\<lambda>x. ?E x \<and> ?G x) p) True"
    by (rule arg_cong[where f="\<lambda>p. spmf p True"], rule map_spmf_cong[OF refl]) (use inv in blast)
  also have "\<dots> = spmf (map_spmf ?E (p \<bind> keep ?G)) True" by (rule spmf_conj_keep)
  also have "\<dots> = spmf (map_spmf ?E (q \<bind> keep ?G)) True" using eq by simp
  also have "\<dots> = spmf (map_spmf (\<lambda>x. ?E x \<and> ?G x) q) True" by (rule spmf_conj_keep[symmetric])
  also have "\<dots> \<le> spmf (map_spmf ?E q) True" by (rule spmf_map_pred_mono) simp
  finally have "spmf (map_spmf ?E p) True \<le> spmf (map_spmf ?E q) True" .
  moreover have "map_spmf (flx l) (arunE Ideal b \<A>1 bk cn' P EN' rv' ctx m0 m1 st t0 K cf prs) = map_spmf ?E p"
    unfolding arunE_Ideal[OF True] EN
    by (simp add: arunC_def p_def A_def pr_def kk_def h_def hdr_def a_def spmf.map_comp o_def split_def flx_def)
  moreover have "map_spmf (flx l) (arunE Ideal b \<A>1 bk cn P EN rv ctx m0 m1 st t0 K cf prs) = map_spmf ?E q"
    unfolding arunE_Ideal[OF True]
    by (simp add: arunC_def q_def A_def pr_def kk_def h_def hdr_def spmf.map_comp o_def split_def flx_def)
  ultimately show ?thesis by simp
qed

text \<open>
  The experiment behind a leaf's term, as a function of the punctured view p of the leaf's
  atom and a seed \<open>\<sigma>\<close> for that atom: the ideal game with every key but the atom's computed
  from p, the atom's key generated from \<open>\<sigma>\<close>, the initial leak and the answers to opening
  queries computed from p. Its output is whether the leaf was flagged.

  \<open>punc_adv a D\<close> is the advantage of D in telling the key state's punctured view of a
  together with the seed of a from the ideal punctured view together with a fresh seed. With
  independent seeds it is zero; with seeds from a puncturable tree it is the tree's bound for
  the path of a.
\<close>

definition DL where
  "DL l b \<A>0 \<A>1 p \<sigma> =
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
       map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn ((pkf (sdp (atom_at formula l) p))(atom_at formula l := K.kem_pk \<sigma>))
          (\<lambda>P cn. aenc cn P) (lkp (atom_at formula l) p) (rvp (atom_at formula l) p))))"

definition punc_adv :: "'a \<Rightarrow> ('pv \<Rightarrow> 'seed \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "punc_adv a D = \<bar>spmf (bind_spmf kst_gen (\<lambda>k. D (pv a k) (sdf k a))) True
     - spmf (bind_spmf (pvi a) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. D p \<sigma>))) True\<bar>"

text \<open>The IND-CPA adversary for leaf l. It receives a key, an encapsulation and a key that is
  the encapsulated one or random. It draws an ideal punctured view for l's atom and runs the
  ideal game, both stages, with the challenge key as the key of l's atom and the challenge
  encapsulation at leaf l, the challenge's key standing for the leaf's encapsulated key. It
  reports whether that key was asked at leaf l, before the challenge or after it while the
  atom was unopened. A query that covers l's atom it cannot answer; by then its output is
  settled.\<close>

definition cpa_redA where
  "cpa_redA l b \<A>0 \<A>1 pk c k =
     bind_spmf (pvi (atom_at formula l)) (\<lambda>p.
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
       map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn ((pkf (sdp (atom_at formula l) p))(atom_at formula l := pk))
          (\<lambda>P cn. (aenc cn P)(l := (c, k))) (lkp (atom_at formula l) p) (rvp (atom_at formula l) p)))))"

lemma abody_leaf:
  assumes l: "l \<in> set ls" "hon l" and Pk: "Pk (atom_at formula l) = pk"
    and rv: "\<And>q. atom_at formula l \<notin> cov q \<Longrightarrow> rv' q = rv q"
  shows "spmf (map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk (cn(l := r)) Pk (\<lambda>P cn. aenc cn P) lk rv')) True
       \<le> spmf (map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn Pk (\<lambda>P cn. (aenc cn P)(l := encaps_det pk r)) lk rv)) True"
proof -
  define a where "a = atom_at formula l"
  have ao: "a \<notin> opened" using l(2) by (simp add: hon_def a_def)
  then have ar: "a \<notin> rogue" using rogue_opened by blast
  have en: "aenc (cn(l := r)) (ek Pk ctx) = (aenc cn (ek Pk ctx))(l := encaps_det pk r)" for ctx :: 'ctx
    using ar Pk by (auto simp add: aenc_def fun_eq_iff ek_def a_def)
  have o0: "orc0 rv' = orc0 rv"
    by (rule orc0_cong, rule rv) (use ao in \<open>auto simp add: a_def\<close>)
  show ?thesis
    unfolding abody_def o0 map_bind_spmf o_def split_def
    by (intro spmf_bind_mono arunE_leaf[where l=l] l(1) ao[unfolded a_def] en rv)
qed

text \<open>In the ideal game, leaf l is flagged at most as often as in the experiment \<open>DL\<close> on the
  key state's punctured view and the seed of l's atom.\<close>

lemma leaf_view:
  assumes l: "l \<in> set ls" "hon l"
  shows "spmf (map_spmf (flx l) (agame Ideal b \<A>0 \<A>1)) True
       \<le> spmf (bind_spmf kst_gen (\<lambda>k. DL l b \<A>0 \<A>1 (pv (atom_at formula l) k) (sdf k (atom_at formula l)))) True"
proof -
  let ?a = "atom_at formula l"
  have ao: "?a \<notin> opened" using l(2) by (simp add: hon_def)
  have pk: "pkf (sdf k) = (pkf (sdp ?a (pv ?a k)))(?a := K.kem_pk (sdf k ?a))" for k
    using pv_sd[OF ao] by (auto simp add: pkf_def fun_eq_iff)
  have o0: "orc0 (rvf k) = orc0 (rvp ?a (pv ?a k))" for k
    by (rule orc0_cong, rule pv_rv[OF ao]) (use ao in auto)
  have step: "spmf (map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn (pkf (sdf k)) (\<lambda>P cn. aenc cn P) (lkf k) (rvf k))) True
      \<le> spmf (map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn ((pkf (sdp ?a (pv ?a k)))(?a := K.kem_pk (sdf k ?a)))
           (\<lambda>P cn. aenc cn P) (lkp ?a (pv ?a k)) (rvp ?a (pv ?a k)))) True" for bk cn k
    unfolding pk[symmetric] pv_lk[OF ao, symmetric] abody_def o0[symmetric] map_bind_spmf o_def split_def
    by (intro spmf_bind_mono arunE_leaf[where l=l] l(1) ao refl pv_rv[OF ao])
  have e: "map_spmf (flx l) (agame Ideal b \<A>0 \<A>1)
      = bind_spmf kst_gen (\<lambda>k. bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
          map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn (pkf (sdf k)) (\<lambda>P cn. aenc cn P) (lkf k) (rvf k)))))"
    unfolding agame_def map_bind_spmf o_def by (rule bind_rot3)
  show ?thesis unfolding e DL_def by (intro spmf_bind_mono step)
qed

text \<open>On an ideal punctured view and a fresh seed, \<open>DL\<close> outputs True at most as often as the
  reduction does when its challenge key is the encapsulated one.\<close>

lemma leaf_embed:
  assumes l: "l \<in> set ls" "hon l"
  shows "spmf (bind_spmf (pvi (atom_at formula l)) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. DL l b \<A>0 \<A>1 p \<sigma>))) True
       \<le> spmf (K.cpa_game True (cpa_redA l b \<A>0 \<A>1)) True"
proof -
  let ?a = "atom_at formula l"
  define G where "G p \<sigma> bk cn = map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn ((pkf (sdp ?a p))(?a := K.kem_pk \<sigma>))
      (\<lambda>P cn. aenc cn P) (lkp ?a p) (rvp ?a p))" for p \<sigma> bk cn
  define R where "R p \<sigma> r bk cn = map_spmf (flx l) (abody Ideal b \<A>0 \<A>1 bk cn ((pkf (sdp ?a p))(?a := K.kem_pk \<sigma>))
      (\<lambda>P cn. (aenc cn P)(l := encaps_det (K.kem_pk \<sigma>) r)) (lkp ?a p) (rvp ?a p))" for p \<sigma> r bk cn
  let ?C = "sampf (\<lambda>_. coin_gen) ls"
  have c: "bind_spmf ?C (\<lambda>cn. G p \<sigma> bk cn) = bind_spmf coin_gen (\<lambda>r. bind_spmf ?C (\<lambda>cn. G p \<sigma> bk (cn(l := r))))" for p \<sigma> bk
    using sampf_update_bind[where f="\<lambda>_. coin_gen" and j=l and xs=ls and G="\<lambda>cn. G p \<sigma> bk cn"] l(1)
    by (simp add: lossless_coin_gen)
  have "bind_spmf (pvi ?a) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. DL l b \<A>0 \<A>1 p \<sigma>))
      = bind_spmf (pvi ?a) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. G p \<sigma> bk cn))))"
    by (simp add: DL_def G_def)
  also have "\<dots> = bind_spmf (pvi ?a) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf bk_gen (\<lambda>bk.
        bind_spmf coin_gen (\<lambda>r. bind_spmf ?C (\<lambda>cn. G p \<sigma> bk (cn(l := r)))))))"
    by (simp only: c)
  also have "\<dots> = bind_spmf (pvi ?a) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf bk_gen (\<lambda>bk.
        bind_spmf ?C (\<lambda>cn. G p \<sigma> bk (cn(l := r)))))))"
    by (intro bind_spmf_cong refl) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf (pvi ?a) (\<lambda>p. bind_spmf bk_gen (\<lambda>bk.
        bind_spmf ?C (\<lambda>cn. G p \<sigma> bk (cn(l := r)))))))"
    by (rule bind_rot3[symmetric])
  finally have L: "bind_spmf (pvi ?a) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. DL l b \<A>0 \<A>1 p \<sigma>))
      = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf (pvi ?a) (\<lambda>p. bind_spmf bk_gen (\<lambda>bk.
        bind_spmf ?C (\<lambda>cn. G p \<sigma> bk (cn(l := r)))))))" .
  have Rr: "K.cpa_game True (cpa_redA l b \<A>0 \<A>1)
      = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf (pvi ?a) (\<lambda>p. bind_spmf bk_gen (\<lambda>bk.
        bind_spmf ?C (\<lambda>cn. R p \<sigma> r bk cn)))))"
    by (simp add: K.cpa_game_def K.encaps_def cpa_redA_def R_def bind_map_spmf o_def split_def
        bind_spmf_const lossless_kem_key_gen lossless_weight_spmfD)
  show ?thesis unfolding L Rr G_def R_def
    by (intro spmf_bind_mono abody_leaf[where l=l] l) simp_all
qed

lemma ideal_leaf:
  assumes l: "l \<in> set ls" "hon l"
  shows "spmf (map_spmf (flx l) (agame Ideal b \<A>0 \<A>1)) True
       \<le> spmf (K.cpa_game True (cpa_redA l b \<A>0 \<A>1)) True + punc_adv (atom_at formula l) (DL l b \<A>0 \<A>1)"
  using leaf_view[OF l, where b=b and ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1] leaf_embed[OF l, where b=b and ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1]
  unfolding punc_adv_def by linarith

text \<open>A leaf whose atom is in the initial opened set is never flagged.\<close>

lemma ideal_leaf_opened:
  assumes l: "l \<in> set ls" "\<not> hon l"
  shows "spmf (map_spmf (flx l) (agame Ideal b \<A>0 \<A>1)) True = 0"
proof -
  have "\<not> flx l x" if "x \<in> set_spmf (agame Ideal b \<A>0 \<A>1)" for x
  proof -
    obtain g s h kk K where x: "x = (g, s, h, kk, K)" by (cases x) auto
    from that have "ainv kk s" unfolding x by (rule agame_inv)
    then show ?thesis using l by (auto simp add: ainv_def flx_def x hon_def)
  qed
  then have "map_spmf (flx l) (agame Ideal b \<A>0 \<A>1) = map_spmf (\<lambda>_. False) (agame Ideal b \<A>0 \<A>1)"
    by (intro map_spmf_cong refl) simp
  then show ?thesis by (simp add: spmf_map vimage_def)
qed

section \<open>A key the adversary has no information about\<close>

text \<open>
  When the reduction's challenge key is random it stands for the encapsulated key of leaf l
  but is independent of everything the adversary sees. Until the adversary names it at leaf l,
  the oracle with that key and the oracle with no key at leaf l are the same; the second does
  not depend on the key, and a key from a distribution with point mass at most \<open>\<delta>\<close> lies
  among at most q names with probability at most q\<open>\<delta>\<close>.
\<close>

definition nmx where
  "nmx l k s \<longleftrightarrow> (k, l) \<in> sN s \<or> (k, l) \<in> sF s"

lemma orc_nm_sticky:
  assumes "nmx l k s" "(y, s') \<in> set_spmf (orc md par s q)"
  shows "nmx l k s'"
  using assms
  by (cases par; cases s; cases q)
     (auto simp add: orc_def nmx_def Let_def split: if_split_asm)

lemma exec_nm:
  assumes "(g, s) \<in> set_spmf (exec_gpv (orc md par) A s0)" "nmx l k s0"
  shows "nmx l k s"
proof -
  have inv: "callee_invariant_on (orc md par) (nmx l k) \<I>_full"
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    show ?case by (rule orc_nm_sticky[OF 1(2) 1(1)])
  next
    case 2
    show ?case by simp
  qed
  show ?thesis by (rule callee_invariant_on.exec_gpv_invariant[OF inv assms(1)]) (simp_all add: assms(2))
qed

lemma orc_blind_until:
  assumes "\<not> nmx l k s" "kkb l = None"
  shows "orc Ideal (sd, h, kkb(l := Some k), pr, K, \<rho>) s q \<bind> keep (\<lambda>(y, s'). \<not> nmx l k s')
       = orc Ideal (sd, h, kkb, pr, K, \<rho>) s q \<bind> keep (\<lambda>(y, s'). \<not> nmx l k s')"
proof (cases s)
  case (fields ptab dtab S fl nm)
  from assms have n: "(k, l) \<notin> nm" "(k, l) \<notin> fl" by (auto simp add: nmx_def fields)
  have fg: "flagged (kkb(l := Some k)) fl = flagged kkb fl"
  proof -
    have "(\<exists>k'. (kkb(l := Some k)) l' = Some k' \<and> (k', l') \<in> fl) = (\<exists>k'. kkb l' = Some k' \<and> (k', l') \<in> fl)" for l'
      using n(2) assms(2) by (cases "l' = l") auto
    then show ?thesis by (simp add: flagged_def)
  qed
  show ?thesis
  proof (cases q)
    case (QPad k' d l')
    show ?thesis
    proof (cases "d = h \<and> l' \<in> set ls \<and> l' = l \<and> k' = k")
      case True
      then show ?thesis using assms(2)
        by (simp add: orc_def fields QPad Let_def nmx_def keep_def bind_map_spmf o_def split_def)
    next
      case False
      then show ?thesis using assms(2) by (auto simp add: orc_def fields QPad Let_def)
    qed
  next
    case (QDer K' d)
    then show ?thesis by (simp add: orc_def fields)
  next
    case (QOpen a)
    then show ?thesis by (simp add: orc_def fields fg)
  qed
qed

lemma exec_random_key:
  assumes ll: "lossless_gpv \<I>_full A"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
    and kb: "kkb l = None"
    and s0: "ainv kkb s0"
    and cnt: "\<And>g s. (g, s) \<in> set_spmf (exec_gpv (orcI sd h kkb pr) A s0) \<Longrightarrow> finite (sN s) \<and> card (sN s) \<le> q"
  shows "spmf (bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>x. (k, l) \<in> sF (snd x)) (exec_gpv (orcI sd h (kkb(l := Some k)) pr) A s0))) True
       \<le> real q * \<delta>"
proof -
  define r where "r = exec_gpv (orcI sd h kkb pr) A s0"
  have lr: "lossless_spmf r" unfolding r_def orcI_def by (rule lossless_exec_orc[OF ll])
  have d0: "0 \<le> \<delta>" by (rule order_trans[OF pmf_nonneg \<delta>])
  have step: "spmf (map_spmf (\<lambda>x. (k, l) \<in> sF (snd x)) (exec_gpv (orcI sd h (kkb(l := Some k)) pr) A s0)) True
      \<le> spmf (map_spmf (\<lambda>x. (k, l) \<in> sN (snd x)) r) True" for k
  proof -
    define p where "p = exec_gpv (orcI sd h (kkb(l := Some k)) pr) A s0"
    have lp: "lossless_spmf p" unfolding p_def orcI_def by (rule lossless_exec_orc[OF ll])
    have N: "spmf (map_spmf (\<lambda>x. nmx l k (snd x)) p) True = spmf (map_spmf (\<lambda>x. nmx l k (snd x)) r) True"
    proof (cases "nmx l k s0")
      case True
      have "nmx l k (snd x)" if "x \<in> set_spmf p" for x
      proof -
        from that have "(fst x, snd x) \<in> set_spmf (exec_gpv (orc Ideal (sd, h, kkb(l := Some k), pr, undefined, undefined)) A s0)"
          by (simp add: p_def orcI_def)
        then show ?thesis by (rule exec_nm) (rule True)
      qed
      then have "spmf (map_spmf (\<lambda>x. nmx l k (snd x)) p) True = 1"
        by (intro prob_all lp) simp
      moreover have "nmx l k (snd x)" if "x \<in> set_spmf r" for x
      proof -
        from that have "(fst x, snd x) \<in> set_spmf (exec_gpv (orc Ideal (sd, h, kkb, pr, undefined, undefined)) A s0)"
          by (simp add: r_def orcI_def)
        then show ?thesis by (rule exec_nm) (rule True)
      qed
      then have "spmf (map_spmf (\<lambda>x. nmx l k (snd x)) r) True = 1"
        by (intro prob_all lr) simp
      ultimately show ?thesis by simp
    next
      case False
      have eq: "p \<bind> keep (\<lambda>(g, s'). \<not> nmx l k s') = r \<bind> keep (\<lambda>(g, s'). \<not> nmx l k s')"
        unfolding p_def r_def orcI_def
      proof (rule exec_gpv_until[where bad="nmx l k"])
        show "orc Ideal (sd, h, kkb(l := Some k), pr, undefined, undefined) s x \<bind> keep (\<lambda>(y, s'). \<not> nmx l k s')
            = orc Ideal (sd, h, kkb, pr, undefined, undefined) s x \<bind> keep (\<lambda>(y, s'). \<not> nmx l k s')" if "\<not> nmx l k s" for s x
          using that kb by (rule orc_blind_until)
        show "nmx l k s'" if "nmx l k s" "(y, s') \<in> set_spmf (orc Ideal (sd, h, kkb(l := Some k), pr, undefined, undefined) s x)" for s x y s'
          using that by (rule orc_nm_sticky)
        show "nmx l k s'" if "nmx l k s" "(y, s') \<in> set_spmf (orc Ideal (sd, h, kkb, pr, undefined, undefined) s x)" for s x y s'
          using that by (rule orc_nm_sticky)
        show "\<not> nmx l k s0" by (rule False)
      qed
      have "spmf (map_spmf (\<lambda>x. \<not> (case x of (g, s') \<Rightarrow> \<not> nmx l k s')) p) True
          = spmf (map_spmf (\<lambda>x. \<not> (case x of (g, s') \<Rightarrow> \<not> nmx l k s')) r) True"
        by (rule compl_eq[OF eq lp lr])
      then show ?thesis by (simp add: split_def)
    qed
    have "spmf (map_spmf (\<lambda>x. (k, l) \<in> sF (snd x)) p) True \<le> spmf (map_spmf (\<lambda>x. nmx l k (snd x)) p) True"
      by (rule spmf_map_pred_mono) (simp add: nmx_def)
    also have "\<dots> = spmf (map_spmf (\<lambda>x. nmx l k (snd x)) r) True" by (rule N)
    also have "\<dots> \<le> spmf (map_spmf (\<lambda>x. (k, l) \<in> sN (snd x)) r) True"
    proof (rule spmf_map_pred_mono)
      fix x assume x: "x \<in> set_spmf r" and n: "nmx l k (snd x)"
      from x have "(fst x, snd x) \<in> set_spmf (exec_gpv (orc Ideal (sd, h, kkb, pr, undefined, undefined)) A s0)"
        by (simp add: r_def orcI_def)
      then have "ainv kkb (snd x)" by (rule exec_ainv) (rule s0)
      with n show "(k, l) \<in> sN (snd x)" by (auto simp add: nmx_def ainv_def)
    qed
    finally show ?thesis unfolding p_def .
  qed
  have e: "bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>x. (k, l) \<in> sN (snd x)) r)
      = bind_spmf r (\<lambda>x. map_spmf (\<lambda>k. (k, l) \<in> sN (snd x)) kem_key_gen)"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  have "spmf (bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>x. (k, l) \<in> sF (snd x)) (exec_gpv (orcI sd h (kkb(l := Some k)) pr) A s0))) True
      \<le> spmf (bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>x. (k, l) \<in> sN (snd x)) r)) True"
    by (rule spmf_bind_mono) (rule step)
  also have "\<dots> = spmf (bind_spmf r (\<lambda>x. map_spmf (\<lambda>k. (k, l) \<in> sN (snd x)) kem_key_gen)) True"
    by (simp only: e)
  also have "\<dots> \<le> real q * \<delta>"
  proof (rule spmf_bind_le_const)
    fix x assume "x \<in> set_spmf r"
    then have "(fst x, snd x) \<in> set_spmf (exec_gpv (orcI sd h kkb pr) A s0)" by (simp add: r_def)
    from cnt[OF this] have f: "finite (sN (snd x))" "card (sN (snd x)) \<le> q" by simp_all
    have sub: "(\<lambda>k. (k, l)) ` {k. (k, l) \<in> sN (snd x)} \<subseteq> sN (snd x)" by auto
    have inj: "inj_on (\<lambda>k. (k, l)) {k. (k, l) \<in> sN (snd x)}" by (simp add: inj_on_def)
    have fin: "finite {k. (k, l) \<in> sN (snd x)}" by (rule finite_imageD[OF finite_subset[OF sub f(1)] inj])
    have "card {k. (k, l) \<in> sN (snd x)} \<le> card (sN (snd x))" by (rule card_inj_on_le[OF inj sub f(1)])
    then have c: "card {k. (k, l) \<in> sN (snd x)} \<le> q" using f(2) by simp
    show "spmf (map_spmf (\<lambda>k. (k, l) \<in> sN (snd x)) kem_key_gen) True \<le> real q * \<delta>"
      using point_bound[OF fin c \<delta>] by simp
  next
    show "0 \<le> real q * \<delta>" using d0 by simp
  qed
  finally show ?thesis .
qed

lemma arunE_random:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
    and l: "l \<in> set ls" "atom_at formula l \<notin> opened"
    and c0: "finite (dom (fst t0))" "card (dom (fst t0)) \<le> qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
  shows "spmf (bind_spmf kem_key_gen (\<lambda>k. map_spmf (flx l)
           (arunE Ideal b \<A>1 bk cn P (\<lambda>cn. (aenc cn P)(l := (c, k))) sd ctx m0 m1 st t0 K cf prs))) True
       \<le> real (qp0 + qp1) * \<delta>"
proof (cases "valid_msgs m0 m1")
  case False
  have d0: "0 \<le> \<delta>" by (rule order_trans[OF pmf_nonneg \<delta>])
  show ?thesis using False d0 by (simp add: arunE_def)
next
  case True
  define hdr where "hdr = header (formula, P) ctx"
  define h where "h = digest hdr"
  define kkb where "kkb = (\<lambda>l'. if l' = l then None else Some (snd (aenc cn P l')))"
  define pr where "pr = pfix Ideal h kkb (fst t0) prs"
  define A where "A = \<A>1 st (act b bk hdr (awr ((aenc cn P)(l := (c, undefined))) (\<lambda>l. FS.dist formula K cf l + pr l)) m0 m1)"
  have E: "map_spmf (flx l) (arunE Ideal b \<A>1 bk cn P (\<lambda>cn. (aenc cn P)(l := (c, k))) sd ctx m0 m1 st t0 K cf prs)
      = map_spmf (\<lambda>x. (k, l) \<in> sF (snd x)) (exec_gpv (orcI sd h (kkb(l := Some k)) pr) A (ast0 h t0))" for k
  proof -
    have kk: "(\<lambda>l'. Some (snd (((aenc cn P)(l := (c, k))) l'))) = kkb(l := Some k)"
      by (auto simp add: kkb_def fun_eq_iff)
    have aw: "awr ((aenc cn P)(l := (c, k))) W = awr ((aenc cn P)(l := (c, undefined))) W" for W
      by (rule awr_fst) simp
    have pf: "pfix Ideal h (kkb(l := Some k)) (fst t0) prs = pr" unfolding pr_def by (rule pfix_blind[OF l(2)])
    have "arunE Ideal b \<A>1 bk cn P (\<lambda>cn. (aenc cn P)(l := (c, k))) sd ctx m0 m1 st t0 K cf prs
        = arunC Ideal b \<A>1 sd hdr h ((aenc cn P)(l := (c, k))) (kkb(l := Some k)) pr K (cf, cn, bk) m0 m1 st (ast0 h t0)"
      unfolding arunE_Ideal[OF True] hdr_def[symmetric] h_def[symmetric] kk pf ..
    then show ?thesis
      by (simp add: arunC_def aw A_def orc_Ideal_norm spmf.map_comp o_def split_def flx_def)
  qed
  have "spmf (bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>x. (k, l) \<in> sF (snd x)) (exec_gpv (orcI sd h (kkb(l := Some k)) pr) A (ast0 h t0)))) True
      \<le> real (qp0 + qp1) * \<delta>"
  proof (rule exec_random_key)
    show "lossless_gpv \<I>_full A" unfolding A_def by (rule ll)
    show "spmf kem_key_gen k \<le> \<delta>" for k by (rule \<delta>)
    show "kkb l = None" by (simp add: kkb_def)
    show "ainv kkb (ast0 h t0)" by (rule ainv_ast0)
    show "finite (sN s) \<and> card (sN s) \<le> qp0 + qp1" if run: "(g, s) \<in> set_spmf (exec_gpv (orcI sd h kkb pr) A (ast0 h t0))" for g s
    proof -
      from nm0_card[OF c0(1), of h] have n: "finite (sN (ast0 h t0))" "card (sN (ast0 h t0)) \<le> card (dom (fst t0))"
        by (simp_all add: ast0_def)
      from exec1_count_pad[OF run[unfolded orcI_def A_def] p1 n(1)] n(2) c0(2) show ?thesis by simp
    qed
  qed
  then show ?thesis unfolding E .
qed

text \<open>The transfer: the reduction outputs True on a random key with probability at most the
  number of pad queries of the two stages times \<open>\<delta>\<close>.\<close>

lemma cpa_redA_random:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
    and l: "l \<in> set ls" "hon l"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
  shows "spmf (K.cpa_game False (cpa_redA l b \<A>0 \<A>1)) True \<le> real (qp0 + qp1) * \<delta>"
proof -
  have d0: "0 \<le> real (qp0 + qp1) * \<delta>" using order_trans[OF pmf_nonneg \<delta>] by simp
  have ao: "atom_at formula l \<notin> opened" using l(2) by (simp add: hon_def)
  define a where "a = atom_at formula l"
  have G: "K.cpa_game False (cpa_redA l b \<A>0 \<A>1)
      = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k.
        bind_spmf (pvi a) (\<lambda>p. bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
        bind_spmf (exec_gpv (orc0 (rvp a p)) (\<A>0 ((pkf (sdp a p))(a := K.kem_pk \<sigma>)) (lkp a p)) (Map.empty, Map.empty)) (\<lambda>z.
        bind_spmf (spmf_of_set UNIV) (\<lambda>Km. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
          map_spmf (flx l) (arunE Ideal b \<A>1 bk cn (ek ((pkf (sdp a p))(a := K.kem_pk \<sigma>)) (fst (fst z)))
            (\<lambda>cn. (aenc cn (ek ((pkf (sdp a p))(a := K.kem_pk \<sigma>)) (fst (fst z))))(l := (fst (encaps_det (K.kem_pk \<sigma>) r), k)))
            (rvp a p) (fst (fst z)) (fst (snd (fst z))) (fst (snd (snd (fst z)))) (snd (snd (snd (fst z)))) (snd z) Km cf prs)))))))))))"
    by (simp add: K.cpa_game_def K.encaps_def cpa_redA_def abody_def a_def bind_map_spmf map_bind_spmf o_def split_def)
  show ?thesis unfolding G
    apply (rule spmf_bind_le_const)
     apply (rule spmf_bind_le_const)
      apply (rule bind_swap_le)+
             apply (rule arunE_random[OF ll \<delta> l(1) ao _ _ p1])
              apply (erule exec0_pad_z(1)[OF _ p0])
             apply (erule exec0_pad_z(2)[OF _ p0])
            apply (rule d0)+
    done
qed

section \<open>The body\<close>

definition aead_redA1 where
  "aead_redA1 \<A>0 =
     bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
     bind_spmf (exec_gpv (orc0 (rvf k)) (\<A>0 (pkf (sdf k)) (lkf k)) (Map.empty, Map.empty)) (\<lambda>((ctx, m0, m1, st), t0).
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (rcoef formula) (\<lambda>cf.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
       let P = ek (pkf (sdf k)) ctx; hdr = header (formula, P) ctx; h = digest hdr; en = aenc cn P;
           kk = (\<lambda>l. Some (snd (en l))); pr = pfix Ideal h kk (fst t0) prs;
           ws = awr en (\<lambda>l. FS.dist formula K cf l + pr l)
       in return_spmf (((hdr, ws), m0, m1), (rvf k, h, kk, pr, st, hdr, ws, t0))))))))"

definition aead_redA2 where
  "aead_redA2 \<A>1 = (\<lambda>(sd, h, kk, pr, st, hdr, ws, t0) body.
     map_spmf fst (exec_gpv (orcI sd h kk pr) (\<A>1 st (hdr, ws, body)) (ast0 h t0)))"

lemma ideal_aead:
  "map_spmf fst (agame Ideal b \<A>0 \<A>1) = aead_game b (aead_redA1 \<A>0) (aead_redA2 \<A>1)"
  by (simp add: agame_def abody_def arunE_def rsel_def arunC_def aead_game_def aead_redA1_def aead_redA2_def act_def orc_Ideal_norm
      bind_spmf_assoc map_bind_spmf o_def split_def Let_def spmf.map_comp if_distrib[where f="map_spmf fst"] cong: if_cong)

section \<open>Secrecy against late corruption\<close>

text \<open>The term of leaf i for challenge bit b before the transfer: the IND-CPA advantage of the
  reduction for that leaf, the probability that the reduction outputs True on a random key,
  and the advantage against the punctured view. Leaves of the initial opened set cost
  nothing.\<close>

definition aleaf where
  "aleaf i b \<A>0 \<A>1 = (if hon (ls ! i) then
     K.cpa_adv (cpa_redA (ls ! i) b \<A>0 \<A>1) + spmf (K.cpa_game False (cpa_redA (ls ! i) b \<A>0 \<A>1)) True
     + punc_adv (atom_at formula (ls ! i)) (DL (ls ! i) b \<A>0 \<A>1) else 0)"

text \<open>The term of leaf i in the theorem: the two IND-CPA advantages, twice q\<open>\<delta>\<close>, and the two
  advantages against the punctured view of the leaf's atom.\<close>

definition aleafc where
  "aleafc q \<delta> i \<A>0 \<A>1 = (if hon (ls ! i) then
     K.cpa_adv (cpa_redA (ls ! i) True \<A>0 \<A>1) + K.cpa_adv (cpa_redA (ls ! i) False \<A>0 \<A>1) + 2 * (real q * \<delta>)
     + punc_adv (atom_at formula (ls ! i)) (DL (ls ! i) True \<A>0 \<A>1)
     + punc_adv (atom_at formula (ls ! i)) (DL (ls ! i) False \<A>0 \<A>1) else 0)"

lemma ideal_bad:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
  shows "spmf (map_spmf abadx (agame Ideal b \<A>0 \<A>1)) True
       \<le> real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f) + (\<Sum>i<length ls. aleaf i b \<A>0 \<A>1)"
proof -
  have "spmf (map_spmf abadx (agame Ideal b \<A>0 \<A>1)) True
      \<le> spmf (map_spmf bad2x (agame Ideal b \<A>0 \<A>1)) True + (\<Sum>i<length ls. spmf (map_spmf (flx (ls ! i)) (agame Ideal b \<A>0 \<A>1)) True)"
    by (rule spmf_map_pred_union) (rule abadx_cases)
  moreover have "spmf (map_spmf (flx (ls ! i)) (agame Ideal b \<A>0 \<A>1)) True \<le> aleaf i b \<A>0 \<A>1" if "i < length ls" for i
  proof (cases "hon (ls ! i)")
    case True
    have "spmf (map_spmf (flx (ls ! i)) (agame Ideal b \<A>0 \<A>1)) True
        \<le> spmf (K.cpa_game True (cpa_redA (ls ! i) b \<A>0 \<A>1)) True + punc_adv (atom_at formula (ls ! i)) (DL (ls ! i) b \<A>0 \<A>1)"
      by (rule ideal_leaf) (use that True in simp_all)
    then show ?thesis using True by (simp add: aleaf_def K.cpa_adv_def)
  next
    case False
    then show ?thesis using that by (simp add: aleaf_def ideal_leaf_opened)
  qed
  then have "(\<Sum>i<length ls. spmf (map_spmf (flx (ls ! i)) (agame Ideal b \<A>0 \<A>1)) True) \<le> (\<Sum>i<length ls. aleaf i b \<A>0 \<A>1)"
    by (intro sum_mono) simp
  moreover have "spmf (map_spmf bad2x (agame Ideal b \<A>0 \<A>1)) True \<le> real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f)"
    by (rule ideal_bad2) (rule d0 d1)+
  ultimately show ?thesis by linarith
qed

text \<open>
  Secrecy of construction A against late corruption, random-oracle model, one ciphertext.
  Both stages query the two oracles; stage 1 also makes opening queries after it has seen the
  ciphertext, and the oracle refuses only what would make the opened set satisfy the formula. Stage 1 is lossless. Stage 0 asks at most \<open>qd0\<close> derivation
  points and \<open>qp0\<close> pad points, stage 1 at most \<open>qd1\<close> and \<open>qp1\<close>, and no KEM key has probability
  above \<open>\<delta>\<close> under the uniform-key distribution of the IND-CPA game. Then the advantage is at
  most: for each leaf outside the initial opened set, the IND-CPA advantages of two explicit
  reductions, twice (qp0 + qp1)\<open>\<delta>\<close> and two advantages against the punctured view of the
  leaf's atom; twice (qd0 + qd1) over the number of message keys; and one one-time advantage
  against the body.
\<close>

theorem adaptive_secrecy:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length ls. aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + aead_adv (aead_redA1 \<A>0) (aead_redA2 \<A>1)"
proof -
  let ?r = "\<lambda>b. spmf (map_spmf fst (agame Real b \<A>0 \<A>1)) True"
  let ?i = "\<lambda>b. spmf (map_spmf fst (agame Ideal b \<A>0 \<A>1)) True"
  have u: "\<bar>?r b - ?i b\<bar> \<le> real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f) + (\<Sum>i<length ls. aleaf i b \<A>0 \<A>1)" for b
  proof -
    have "\<bar>?r b - ?i b\<bar> \<le> spmf (map_spmf abadx (agame Ideal b \<A>0 \<A>1)) True"
      by (rule adaptive_until_bad) (rule ll)
    moreover have "spmf (map_spmf abadx (agame Ideal b \<A>0 \<A>1)) True
        \<le> real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f) + (\<Sum>i<length ls. aleaf i b \<A>0 \<A>1)"
      by (rule ideal_bad) (rule d0 d1)+
    ultimately show ?thesis by linarith
  qed
  have t: "aleaf i True \<A>0 \<A>1 + aleaf i False \<A>0 \<A>1 \<le> aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1" if "i < length ls" for i
  proof (cases "hon (ls ! i)")
    case True
    have "spmf (K.cpa_game False (cpa_redA (ls ! i) b \<A>0 \<A>1)) True \<le> real (qp0 + qp1) * \<delta>" for b
      by (rule cpa_redA_random[OF ll \<delta> _ True p0 p1]) (use that in simp)
    from this[of True] this[of False] show ?thesis using True by (simp add: aleaf_def aleafc_def)
  next
    case False
    then show ?thesis by (simp add: aleaf_def aleafc_def)
  qed
  have s: "(\<Sum>i<length ls. aleaf i True \<A>0 \<A>1) + (\<Sum>i<length ls. aleaf i False \<A>0 \<A>1) \<le> (\<Sum>i<length ls. aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1)"
    unfolding sum.distrib[symmetric] by (rule sum_mono) (use t in simp)
  have a: "\<bar>?i True - ?i False\<bar> = aead_adv (aead_redA1 \<A>0) (aead_redA2 \<A>1)"
    by (simp add: ideal_aead aead_adv_def)
  show ?thesis unfolding adaptive_adv_def using u[of True] u[of False] a s by linarith
qed

end

section \<open>The challenge ciphertext is the scheme's\<close>

text \<open>
  The static theory writes the ciphertext as \<open>enc_with\<close> with a mask parameter, and theory
  \<open>Scheme\<close> shows that \<open>enc_with\<close> is \<open>Construction_A.seal\<close> for every mask. The adaptive game
  masks a share by adding the pad oracle's value. For any function \<open>pd\<close> in the place of the
  pad oracle, the ciphertext of the game is \<open>enc_with\<close> of the same setting with the mask
  \<open>x + pd k h l\<close>.
\<close>

context secrecy_adaptive
begin

context
  fixes pd :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> 'm \<Rightarrow> 'f"
begin

interpretation PM: secrecy_rom pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest "\<lambda>k d l x. x + pd k d l" aead_enc bk_gen valid_msgs
  by unfold_locales
     (rule wf_formula unauthorized atoms_cover lossless_seed_gen lossless_coin_gen lossless_kem_key_gen rogue_opened
        lossless_bk_gen | assumption)+

lemma act_is_enc_with:
  "act b bk (header (formula, P) ctx)
     (awr (aenc cn P) (\<lambda>l. FS.dist formula K cf l + pd (snd (aenc cn P l)) (digest (header (formula, P) ctx)) l)) m0 m1
   = PM.enc_with P ctx K (cf, cn, bk) (if b then m0 else m1)"
  by (simp add: PM.enc_with_explicit act_def awr_def aenc_def Let_def split_def)

end

end

section \<open>Independent seeds\<close>

text \<open>
  One independent seed per atom. The key state is the seed function, stage 0 is given the seeds
  of the opened set, and an opening query names an atom and returns its seed. The punctured
  view of an atom is the seed function without that atom's seed, and the advantage against it
  is zero.
\<close>

locale secrecy_adaptive_ind =
  secrecy_rom pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest "\<lambda>(_ :: 'k) (_ :: 'd) (_ :: nat list) (x :: 'm \<Rightarrow> 'f). x" aead_enc bk_gen valid_msgs
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
begin

sublocale A: secrecy_adaptive pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest aead_enc bk_gen valid_msgs
    "sampf (\<lambda>_. seed_gen) atoms" "\<lambda>sd. sd" osd "\<lambda>a. {a}" "\<lambda>sd a. sd a"
    "\<lambda>a sd. sd(a := undefined)" "\<lambda>a. map_spmf (\<lambda>sd. sd(a := undefined)) (sampf (\<lambda>_. seed_gen) atoms)"
    "\<lambda>a p. p" "\<lambda>a p. osd p" "\<lambda>a p q. p q"
  by unfold_locales (auto simp add: osd_def fun_eq_iff)

lemma punc_zero:
  assumes "a \<in> set atoms"
  shows "A.punc_adv a D = 0"
proof -
  let ?S = "sampf (\<lambda>_. seed_gen) atoms"
  have "bind_spmf ?S (\<lambda>k. D (k(a := undefined)) (k a))
      = bind_spmf seed_gen (\<lambda>y. bind_spmf ?S (\<lambda>g. D (g(a := undefined)) y))"
    using sampf_update_bind[where f="\<lambda>_. seed_gen" and j=a and xs=atoms and G="\<lambda>k. D (k(a := undefined)) (k a)"] assms
    by (simp add: lossless_seed_gen)
  also have "\<dots> = bind_spmf ?S (\<lambda>g. bind_spmf seed_gen (\<lambda>y. D (g(a := undefined)) y))" by (rule bind_commute_spmf)
  finally show ?thesis by (simp add: A.punc_adv_def bind_map_spmf o_def)
qed

text \<open>The term of leaf i with independent seeds.\<close>

definition ileaf where
  "ileaf q \<delta> i \<A>0 \<A>1 = (if hon (ls ! i) then
     K.cpa_adv (A.cpa_redA (ls ! i) True \<A>0 \<A>1) + K.cpa_adv (A.cpa_redA (ls ! i) False \<A>0 \<A>1) + 2 * (real q * \<delta>) else 0)"

text \<open>
  Secrecy against late corruption with one independent seed per atom: the bound of
  \<open>adaptive_secrecy\<close> without the terms for the punctured view. For each leaf outside the
  initial opened set, two IND-CPA advantages and twice (qp0 + qp1)\<open>\<delta>\<close>; twice (qd0 + qd1) over
  the number of message keys; one one-time advantage against the body.
\<close>

theorem adaptive_secrecy_ind:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "A.adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length ls. ileaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + aead_adv (A.aead_redA1 \<A>0) (A.aead_redA2 \<A>1)"
proof -
  have "A.aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1 = ileaf (qp0 + qp1) \<delta> i \<A>0 \<A>1" if "i < length ls" for i
    using that atoms_cover[of "ls ! i"] by (simp add: A.aleafc_def ileaf_def punc_zero)
  then have "(\<Sum>i<length ls. A.aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1) = (\<Sum>i<length ls. ileaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)"
    by (intro sum.cong refl) simp
  moreover have "A.adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length ls. A.aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + aead_adv (A.aead_redA1 \<A>0) (A.aead_redA2 \<A>1)"
    by (rule A.adaptive_secrecy) (rule ll d0 d1 p0 p1 \<delta>)+
  ultimately show ?thesis by linarith
qed

end

end
