theory Function_Release_Certificate
  imports Function_Release_Check Threshold_MLKEM_Release.GF3329
begin

text \<open>
  What an accepted certificate says about fills that came from a faulty preparation (clear.rs
  \<open>allocate\<close>, mode \<open>Bit\<close>; lib.rs \<open>weights_from\<close>). The terms \<open>es\<close> are the error of conservation and the
  orders' products a (at - a). They are fixed before the coins are opened. The certificate is
  their sum under weights from the extension field without 0.

  \<open>cert_uniform\<close>: with uniform weights, terms that are not all 0 pass with probability at most
  1 / (|E| - 1). The code expands the weights from the opened coins. \<open>cert_prg\<close>: for any expansion
  the bound grows by the advantage of one explicit distinguisher against it. \<open>cert_rom\<close>: if the
  expansion is a random oracle, the adversary asks it q times before it fixes the terms and the
  coins are uniform in S, the bound grows by q / |S|. \<open>limbs_sum\<close>: the limbs which the validators open
  are the coordinates of that sum, and \<open>acc_terms\<close>: the program's rows hold these limbs. \<open>cert_meaning\<close>: if the terms are all 0, the fills are an
  allocation in demand that sells the units offered.
\<close>

section \<open>Uniform weights\<close>

abbreviation wset :: "'e::{field,finite} set" where "wset \<equiv> UNIV - {0}"
abbreviation unif_w :: "nat \<Rightarrow> 'e::{field,finite} list spmf" where "unif_w m \<equiv> iid m (spmf_of_set wset)"

definition comb :: "'e::field list \<Rightarrow> 'e list \<Rightarrow> 'e" where "comb ws es = (\<Sum>we\<leftarrow>zip ws es. fst we * snd we)"
definition faulty :: "'e::field list \<Rightarrow> bool" where "faulty es \<longleftrightarrow> (\<exists>e\<in>set es. e \<noteq> 0)"
definition passes :: "'e::field list \<Rightarrow> 'e list \<Rightarrow> bool" where "passes ws es \<longleftrightarrow> faulty es \<and> comb ws es = 0"

lemma wset_card: "card (wset :: 'e::{field,finite} set) = CARD('e) - 1" by (simp add: card_Diff_singleton)
lemma wset_ne: "(wset :: 'e::{field,finite} set) \<noteq> {}" using one_neq_zero by blast
lemma wset_lossless: "lossless_spmf (spmf_of_set (wset :: 'e::{field,finite} set))"
  by (rule iffD2[OF lossless_spmf_of_set]) (use wset_ne in simp)

lemma bind_loss: "lossless_spmf p \<Longrightarrow> bind_spmf p (\<lambda>_. q) = q" by (simp add: bind_spmf_const lossless_weight_spmfD)

lemma spmf_bind_bound:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> b" "0 \<le> b"
  shows "spmf (bind_spmf p f) y \<le> b"
proof -
  have "spmf (bind_spmf p f) y = (\<integral>x. spmf (f x) y \<partial>measure_spmf p)" by (rule spmf_bind)
  also have "\<dots> \<le> (\<integral>x. b \<partial>measure_spmf p)"
    by (rule integral_mono_AE) (auto intro!: measure_spmf.integrable_const_bound[where B = 1] simp add: pmf_le_1 assms(1))
  also have "\<dots> = b * measure (measure_spmf p) UNIV" by (simp add: space_measure_spmf)
  also have "\<dots> \<le> b" using mult_left_mono[OF measure_spmf.subprob_measure_le_1[of p UNIV] assms(2)] by simp
  finally show ?thesis .
qed

lemma one_weight:
  fixes a t :: "'e::{field,finite}"
  assumes "a \<noteq> 0"
  shows "spmf (map_spmf (\<lambda>w. w * a + t = 0) (spmf_of_set wset)) True \<le> 1 / real (CARD('e) - 1)"
proof -
  have "{w. w * a + t = 0} \<subseteq> {- t / a}" using assms by (auto simp add: field_simps eq_neg_iff_add_eq_0)
  then have "card (wset \<inter> {w. w * a + t = 0}) \<le> card {- t / a}" by (intro card_mono) auto
  then have c: "real (card (wset \<inter> {w. w * a + t = 0})) \<le> 1" by simp
  have "spmf (map_spmf (\<lambda>w. w * a + t = 0) (spmf_of_set wset)) True = measure (measure_spmf (spmf_of_set wset)) {w. w * a + t = 0}"
    by (simp add: spmf_map vimage_def)
  also have "\<dots> = real (card (wset \<inter> {w. w * a + t = 0})) / real (CARD('e) - 1)" by (simp add: measure_spmf_of_set wset_card)
  also have "\<dots> \<le> 1 / real (CARD('e) - 1)" using c by (rule divide_right_mono) simp
  finally show ?thesis .
qed

theorem cert_uniform:
  fixes es :: "'e::{field,finite} list"
  assumes "faulty es"
  shows "spmf (map_spmf (\<lambda>ws. comb ws es = 0) (unif_w (length es))) True \<le> 1 / real (CARD('e) - 1)"
  using assms
proof (induction es)
  case Nil
  then show ?case by (simp add: faulty_def)
next
  case (Cons e es)
  let ?W = "spmf_of_set wset :: 'e spmf"
  have m: "map_spmf (\<lambda>ws. comb ws (e # es) = 0) (unif_w (length (e # es)))
      = bind_spmf (unif_w (length es)) (\<lambda>ws. map_spmf (\<lambda>w. w * e + comb ws es = 0) ?W)"
  proof -
    have "map_spmf (\<lambda>ws. comb ws (e # es) = 0) (unif_w (length (e # es)))
        = bind_spmf ?W (\<lambda>w. bind_spmf (unif_w (length es)) (\<lambda>ws. return_spmf (w * e + comb ws es = 0)))"
      by (simp add: map_spmf_bind_spmf spmf.map_comp o_def comb_def map_spmf_conv_bind_spmf)
    also have "\<dots> = bind_spmf (unif_w (length es)) (\<lambda>ws. bind_spmf ?W (\<lambda>w. return_spmf (w * e + comb ws es = 0)))"
      by (rule bind_commute_spmf)
    finally show ?thesis by (simp add: map_spmf_conv_bind_spmf)
  qed
  show ?case
  proof (cases "e = 0")
    case False
    show ?thesis unfolding m by (rule spmf_bind_bound) (rule one_weight[OF False], simp)
  next
    case True
    then have "faulty es" using Cons.prems by (simp add: faulty_def)
    note ih = Cons.IH[OF this]
    have c: "map_spmf (\<lambda>w. w * e + t = 0) ?W = return_spmf (t = 0)" for t
      unfolding True mult_zero_right add_0_left map_spmf_conv_bind_spmf by (rule bind_loss[OF wset_lossless])
    have "map_spmf (\<lambda>ws. comb ws (e # es) = 0) (unif_w (length (e # es))) = map_spmf (\<lambda>ws. comb ws es = 0) (unif_w (length es))"
      unfolding m c by (rule map_spmf_conv_bind_spmf[symmetric])
    then show ?thesis using ih by simp
  qed
qed

section \<open>Expanded weights\<close>

text \<open>\<open>A\<close> chooses the terms, in any randomized way; the seed is drawn after that. The game returns
  whether terms that are not all 0 pass.\<close>

definition cert_game :: "nat \<Rightarrow> 'e::{field,finite} list spmf \<Rightarrow> 'e list spmf \<Rightarrow> bool spmf" where
  "cert_game m A W = bind_spmf A (\<lambda>es. bind_spmf W (\<lambda>ws. return_spmf (length es = m \<and> passes ws es)))"

text \<open>The distinguisher against the expansion: draw the terms, look whether the weights pass them.\<close>

definition cert_dist :: "nat \<Rightarrow> 'e::{field,finite} list spmf \<Rightarrow> 'e list \<Rightarrow> bool spmf" where
  "cert_dist m A ws = bind_spmf A (\<lambda>es. return_spmf (length es = m \<and> passes ws es))"

definition prg_adv :: "nat \<Rightarrow> 's spmf \<Rightarrow> ('s \<Rightarrow> 'e::{field,finite} list) \<Rightarrow> ('e list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "prg_adv m S G D = \<bar>spmf (bind_spmf S (\<lambda>s. D (G s))) True - spmf (bind_spmf (unif_w m) D) True\<bar>"

lemma bnd: "0 \<le> 1 / real (CARD('e::{field,finite}) - 1)" by (intro divide_nonneg_nonneg zero_le_one of_nat_0_le_iff)

lemma cert_game_uniform:
  fixes A :: "'e::{field,finite} list spmf"
  shows "spmf (cert_game m A (unif_w m)) True \<le> 1 / real (CARD('e) - 1)"
  unfolding cert_game_def
proof (rule spmf_bind_bound)
  fix es :: "'e list"
  show "spmf (bind_spmf (unif_w m) (\<lambda>ws. return_spmf (length es = m \<and> passes ws es))) True \<le> 1 / real (CARD('e) - 1)"
  proof (cases "length es = m \<and> faulty es")
    case True
    then have "bind_spmf (unif_w m) (\<lambda>ws. return_spmf (length es = m \<and> passes ws es)) = map_spmf (\<lambda>ws. comb ws es = 0) (unif_w (length es))"
      by (auto simp add: map_spmf_conv_bind_spmf passes_def)
    then show ?thesis using cert_uniform[of es] True by simp
  next
    case False
    then have "spmf (bind_spmf (unif_w m) (\<lambda>ws. return_spmf (length es = m \<and> passes ws es))) True = 0"
      unfolding spmf_eq_0_set_spmf by (auto simp add: set_bind_spmf passes_def)
    then show ?thesis using bnd by simp
  qed
qed (rule bnd)

theorem cert_prg:
  fixes A :: "'e::{field,finite} list spmf" and G :: "'s \<Rightarrow> 'e list"
  shows "spmf (cert_game m A (map_spmf G S)) True \<le> 1 / real (CARD('e) - 1) + prg_adv m S G (cert_dist m A)"
proof -
  have a: "cert_game m A W = bind_spmf W (cert_dist m A)" for W
    unfolding cert_game_def cert_dist_def by (rule bind_commute_spmf)
  have "spmf (cert_game m A (map_spmf G S)) True = spmf (bind_spmf S (\<lambda>s. cert_dist m A (G s))) True"
    unfolding a by (simp add: bind_map_spmf o_def)
  also have "\<dots> \<le> spmf (bind_spmf (unif_w m) (cert_dist m A)) True + prg_adv m S G (cert_dist m A)"
    unfolding prg_adv_def by linarith
  also have "\<dots> \<le> 1 / real (CARD('e) - 1) + prg_adv m S G (cert_dist m A)"
    by (rule add_right_mono) (rule cert_game_uniform[of m A, unfolded a])
  finally show ?thesis .
qed

section \<open>The expansion as a random oracle\<close>

definition ro_w :: "nat \<Rightarrow> ('s \<rightharpoonup> 'e::{field,finite} list) \<Rightarrow> 's \<Rightarrow> ('e list \<times> ('s \<rightharpoonup> 'e list)) spmf" where
  "ro_w m T s = (case T s of Some ws \<Rightarrow> return_spmf (ws, T) | None \<Rightarrow> map_spmf (\<lambda>ws. (ws, T(s \<mapsto> ws))) (unif_w m))"

text \<open>The adversary asks the oracle, then names the terms; then the coins are opened, a uniform
  element of S, and the weights are the oracle's answer to them.\<close>

definition rom_game :: "nat \<Rightarrow> 's set \<Rightarrow> ('e list, 's, 'e::{field,finite} list) gpv \<Rightarrow> bool spmf" where
  "rom_game m S A = bind_spmf (exec_gpv (ro_w m) A Map.empty) (\<lambda>(es, T). bind_spmf (spmf_of_set S) (\<lambda>s.
     bind_spmf (ro_w m T s) (\<lambda>(ws, _). return_spmf (length es = m \<and> passes ws es))))"

lemma ro_w_dom:
  assumes "(ws, T') \<in> set_spmf (ro_w m T s)" "finite (dom T)"
  shows "finite (dom T') \<and> card (dom T') \<le> Suc (card (dom T))"
proof (cases "T s")
  case None
  then have "dom T' = insert s (dom T)" using assms(1) by (auto simp add: ro_w_def)
  then show ?thesis using assms(2) by (simp add: card_insert_if)
next
  case (Some y)
  then show ?thesis using assms by (simp add: ro_w_def)
qed

lemma sum_ind: "finite S \<Longrightarrow> (\<Sum>s\<in>S. indicator D s :: real) = real (card (S \<inter> D))"
  by (induction S rule: finite_induct) (auto simp add: indicator_def Int_insert_left)

theorem cert_rom:
  fixes A :: "('e::{field,finite} list, 's, 'e list) gpv"
  assumes q: "interaction_any_bounded_by A (enat q)" and S: "finite S" "S \<noteq> {}"
  shows "spmf (rom_game m S A) True \<le> real q / real (card S) + 1 / real (CARD('e) - 1)"
  unfolding rom_game_def
proof (rule spmf_bind_bound)
  let ?b = "1 / real (CARD('e) - 1)"
  fix r assume r: "r \<in> set_spmf (exec_gpv (ro_w m) A (Map.empty :: 's \<rightharpoonup> 'e list))"
  obtain es T where rT: "r = (es, T)" by (cases r)
  interpret ci: callee_invariant_on "ro_w m :: ('s \<rightharpoonup> 'e list) \<Rightarrow> _" "\<lambda>T. finite (dom T)" "\<I>_full"
    by unfold_locales (auto dest: ro_w_dom)
  have "card (dom T) \<le> q + card (dom (Map.empty :: 's \<rightharpoonup> 'e list))"
    by (rule ci.interaction_bounded_by'_exec_gpv_count[OF q r[unfolded rT], where count = "\<lambda>T. card (dom T)"])
       (auto dest: ro_w_dom)
  then have d: "card (dom T) \<le> q" by simp
  have f: "finite (dom T)" using ci.exec_gpv_invariant[OF r[unfolded rT]] by simp
  let ?g = "\<lambda>s. bind_spmf (ro_w m T s) (\<lambda>(ws, _). return_spmf (length es = m \<and> passes ws es))"
  have g: "spmf (?g s) True \<le> indicator (dom T) s + ?b" for s
  proof (cases "T s")
    case None
    then have "?g s = cert_game m (return_spmf es) (unif_w m)" by (simp add: ro_w_def cert_game_def bind_map_spmf o_def)
    then show ?thesis using cert_game_uniform[of m "return_spmf es"] None by (simp add: dom_def)
  next
    case (Some y)
    have "spmf (?g s) True \<le> 1" by (rule pmf_le_1)
    then show ?thesis using Some by (simp add: dom_def add_increasing2)
  qed
  have "spmf (bind_spmf (spmf_of_set S) ?g) True = (\<integral>s. spmf (?g s) True \<partial>measure_spmf (spmf_of_set S))" by (rule spmf_bind)
  also have "\<dots> = (\<Sum>s\<in>S. spmf (?g s) True) / real (card S)" using S by (simp add: integral_spmf_of_set)
  also have "\<dots> \<le> (\<Sum>s\<in>S. indicator (dom T) s + ?b) / real (card S)" by (intro divide_right_mono sum_mono g) simp
  also have "\<dots> = real (card (S \<inter> dom T)) / real (card S) + ?b"
  proof -
    have "0 < card S" using S by (simp add: card_gt_0_iff)
    then show ?thesis unfolding sum.distrib sum_ind[OF S(1)] by (simp add: add_divide_distrib)
  qed
  also have "\<dots> \<le> real q / real (card S) + ?b"
  proof -
    have "card (S \<inter> dom T) \<le> card (dom T)" by (rule card_mono[OF f]) simp
    then show ?thesis using d by (intro add_right_mono divide_right_mono) simp_all
  qed
  finally show "spmf (case r of (es, T) \<Rightarrow> bind_spmf (spmf_of_set S) (\<lambda>s. bind_spmf (ro_w m T s) (\<lambda>(ws, _). return_spmf (length es = m \<and> passes ws es)))) True
      \<le> real q / real (card S) + ?b" by (simp add: rT)
qed (intro add_nonneg_nonneg divide_nonneg_nonneg zero_le_one of_nat_0_le_iff)

section \<open>Limbs\<close>

text \<open>\<open>emb\<close> embeds the base field in the extension, \<open>bs\<close> are the elements whose multiples the limbs
  count (powers of the generator in the code), and \<open>w i\<close> are the limbs of the i-th weight. If every
  limb of the certificate is 0, so is the sum in the extension field.\<close>

theorem limbs_sum:
  fixes emb :: "'f::field \<Rightarrow> 'e::field" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'f"
  assumes add: "\<And>a b. emb (a + b) = emb a + emb b" and mult: "\<And>a b. emb (a * b) = emb a * emb b"
  shows "comb (map (\<lambda>i. \<Sum>l<d. emb (w i l) * bs l) [0..<m]) (map (\<lambda>i. emb (e i)) [0..<m])
       = (\<Sum>l<d. emb (\<Sum>i<m. w i l * e i) * bs l)"
proof -
  have "emb 0 + emb 0 = emb 0 + 0" using add[of 0 0] by (simp only: add_0_right)
  then have z: "emb 0 = 0" by (rule add_left_imp_eq)
  have s: "emb (sum h I) = (\<Sum>i\<in>I. emb (h i))" for h :: "nat \<Rightarrow> 'f" and I :: "nat set"
    by (induction I rule: infinite_finite_induct) (simp_all add: z add)
  have "comb (map (\<lambda>i. \<Sum>l<d. emb (w i l) * bs l) [0..<m]) (map (\<lambda>i. emb (e i)) [0..<m]) = (\<Sum>i<m. (\<Sum>l<d. emb (w i l) * bs l) * emb (e i))"
    unfolding comb_def by (simp add: zip_map_map zip_same_conv_map o_def sum_list_upt)
  also have "\<dots> = (\<Sum>i<m. \<Sum>l<d. emb (w i l * e i) * bs l)"
    unfolding sum_distrib_right by (intro sum.cong refl) (simp only: mult mult.assoc mult.commute[of _ "emb (e _)"])
  also have "\<dots> = (\<Sum>l<d. \<Sum>i<m. emb (w i l * e i) * bs l)" by (rule sum.swap)
  finally show ?thesis by (simp add: s sum_distrib_right)
qed

section \<open>What the terms say\<close>

text \<open>Unit orders. The terms of the certificate as elements of the base field, for fills y that may
  come from anywhere: all are 0 only if y is an allocation in demand at p that sells what is
  offered.\<close>

context rounds
begin

definition cterms :: "block list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> 'f list" where
  "cterms X p y = (\<Sum>i\<leftarrow>[0..<length X]. y i - of_nat (sup1 (X ! i))) #
     map (\<lambda>i. (y i - of_nat (ust 0 p (X ! i))) * (of_nat (uat 0 p (X ! i)) - (y i - of_nat (ust 0 p (X ! i))))) [0..<length X]"

text \<open>One limb of the certificate as the validators compute it (\<open>acc\<close> of \<open>Function_Release_Rounds\<close>) has as
  its secret the sum of these terms under that limb of the weights, whatever fills y the rows hold.\<close>

lemma acc_terms:
  assumes x: "\<And>i. i < length X \<Longrightarrow> rl (y i) (x i) (kx i)" and su: "\<And>i. i < length X \<Longrightarrow> rl (of_nat (sup1 (X ! i))) (su i) (ksu i)"
    and tm: "\<And>i. i < length X \<Longrightarrow> rl ((y i - of_nat (ust 0 p (X ! i))) * (of_nat (uat 0 p (X ! i)) - (y i - of_nat (ust 0 p (X ! i))))) (tm ! i) (ktm ! i)"
  shows "rl (\<Sum>i<Suc (length X). w i * cterms X p y ! i) (acc (length X) w x su tm) (acc (length X) w kx ksu ktm)"
proof (rule rl_eq)
  let ?B = "length X" and ?t = "\<lambda>i. (y i - of_nat (ust 0 p (X ! i))) * (of_nat (uat 0 p (X ! i)) - (y i - of_nat (ust 0 p (X ! i))))"
  show "rl (w 0 * (\<Sum>i\<leftarrow>[0..<?B]. y i - of_nat (sup1 (X ! i))) + (\<Sum>i\<leftarrow>[0..<?B]. w (Suc i) * ?t i)) (acc ?B w x su tm) (acc ?B w kx ksu ktm)"
    unfolding acc_def by (intro rl_add rl_smult rl_sum rl_diff) (use x su tm in auto)
  have "(\<Sum>i<?B. w (Suc i) * cterms X p y ! Suc i) = (\<Sum>i<?B. w (Suc i) * ?t i)" by (rule sum.cong) (simp_all add: cterms_def)
  then show "w 0 * (\<Sum>i\<leftarrow>[0..<?B]. y i - of_nat (sup1 (X ! i))) + (\<Sum>i\<leftarrow>[0..<?B]. w (Suc i) * ?t i) = (\<Sum>i<Suc ?B. w i * cterms X p y ! i)"
    unfolding sum.lessThan_Suc_shift by (simp add: cterms_def sum_list_upt)
qed

theorem cert_meaning:
  assumes u: "\<And>b. b \<in> set X \<Longrightarrow> fst (snd b) = 1" and P: "length X < P" and z: "\<not> faulty (cterms X p y)"
  shows "\<exists>ys. length ys = length X \<and> (\<forall>i<length X. y i = of_nat (ys ! i) \<and> demands (X ! i) p (ys ! i)) \<and> sum_list ys = offered X"
proof -
  let ?B = "length X"
  have t: "(y i - of_nat (ust 0 p (X ! i))) * (of_nat (uat 0 p (X ! i)) - (y i - of_nat (ust 0 p (X ! i)))) = 0" if "i < ?B" for i
    using z that by (simp add: faulty_def cterms_def)
  have s: "(\<Sum>i\<leftarrow>[0..<?B]. y i - of_nat (sup1 (X ! i))) = 0" using z by (simp add: faulty_def cterms_def)
  define g where "g i = (if y i = of_nat (ust 0 p (X ! i)) then ust 0 p (X ! i) else ust 0 p (X ! i) + uat 0 p (X ! i))" for i
  have y: "y i = of_nat (g i)" if "i < ?B" for i
  proof -
    have "y i - of_nat (ust 0 p (X ! i)) = 0 \<or> of_nat (uat 0 p (X ! i)) - (y i - of_nat (ust 0 p (X ! i))) = 0"
      using t[OF that] by (simp only: mult_eq_0_iff)
    then have "y i = of_nat (ust 0 p (X ! i)) \<or> y i = of_nat (ust 0 p (X ! i)) + of_nat (uat 0 p (X ! i))"
      by (auto simp add: algebra_simps)
    then show ?thesis by (auto simp add: g_def)
  qed
  have dm: "demands (X ! i) p (g i)" if "i < ?B" for i
    using u[OF nth_mem[OF that]] by (auto simp add: g_def demands_def ust_def uat_def)
  have g1: "g i \<le> 1" if "i < ?B" for i using u[OF nth_mem[OF that]] by (auto simp add: g_def ust_def uat_def)
  have o1: "offered X = (\<Sum>i<?B. sup1 (X ! i))" unfolding offered_def sum_list_map_nth by (simp add: sup1_def)
  have "(\<Sum>i<?B. sup1 (X ! i)) \<le> (\<Sum>i<?B. 1)" by (rule sum_mono) (use u in \<open>simp add: sup1_def\<close>)
  then have a: "(\<Sum>i<?B. sup1 (X ! i)) < P" using P by simp
  have "(\<Sum>i<?B. g i) \<le> (\<Sum>i<?B. 1)" by (rule sum_mono) (use g1 in simp)
  then have b: "(\<Sum>i<?B. g i) < P" using P by simp
  have "(\<Sum>i<?B. y i - of_nat (sup1 (X ! i))) = 0" using s by (simp only: sum_list_upt)
  then have "(of_nat (\<Sum>i<?B. g i) :: 'f) = of_nat (\<Sum>i<?B. sup1 (X ! i))" by (simp add: sum_subtractf y)
  then have e: "(\<Sum>i<?B. g i) = offered X" unfolding o1 by (rule num_inj[OF b a])
  show ?thesis
    by (rule exI[of _ "map g [0..<?B]"]) (use y dm e in \<open>simp add: sum_list_upt\<close>)
qed

end

section \<open>An instance\<close>

text \<open>Terms 0 and 1 over GF(3329), an adversary without queries, 3329 seeds.\<close>

lemma ex_cert_rom: "spmf (rom_game 2 (UNIV :: gf3329 set) (Generative_Probabilistic_Value.Done [0, 1 :: gf3329])) True \<le> 1 / 3328"
  using cert_rom[where A = "Generative_Probabilistic_Value.Done [0, 1 :: gf3329]" and q = 0 and S = "UNIV :: gf3329 set" and m = 2]
  by (simp add: zero_enat_def[symmetric] card_gf3329)

end
