theory Primitives
  imports
    "Threshold_MLKEM_Release.Shamir"
    "Threshold_MLKEM_Release.Exec_Stop"
begin

text \<open>
  Primitives used by construction A as built in pqtr-sched, each with its game.
  Advantages are exact reals; every bound below names its reduction explicitly.
\<close>

section \<open>Bounds on binds and events\<close>

lemma integrable_spmf_fun: "integrable (measure_spmf p) (\<lambda>x. spmf (h x) y)"
  by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: pmf_le_1)

lemma spmf_bind_mono:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> spmf (g x) y"
  shows "spmf (p \<bind> f) y \<le> spmf (p \<bind> g) y"
  unfolding spmf_bind
  by (rule integral_mono_AE) (auto simp add: AE_measure_spmf_iff integrable_spmf_fun assms)

lemma spmf_bind_le_add:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> spmf (g1 x) y + spmf (g2 x) y"
  shows "spmf (p \<bind> f) y \<le> spmf (p \<bind> g1) y + spmf (p \<bind> g2) y"
proof -
  have "spmf (p \<bind> f) y = (\<integral>x. spmf (f x) y \<partial>measure_spmf p)" by (simp add: spmf_bind)
  also have "\<dots> \<le> (\<integral>x. spmf (g1 x) y + spmf (g2 x) y \<partial>measure_spmf p)"
    by (rule integral_mono_AE)
       (auto simp add: AE_measure_spmf_iff integrable_spmf_fun assms intro!: Bochner_Integration.integrable_add)
  also have "\<dots> = spmf (p \<bind> g1) y + spmf (p \<bind> g2) y"
    by (simp add: spmf_bind integrable_spmf_fun)
  finally show ?thesis .
qed

lemma spmf_pred_conv_measure: "spmf (map_spmf S p) True = measure (measure_spmf p) {x. S x}"
  by (simp add: spmf_map vimage_def)

lemma spmf_map_pred_mono:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> P x \<Longrightarrow> Q x"
  shows "spmf (map_spmf P p) True \<le> spmf (map_spmf Q p) True"
proof -
  have "AE x in measure_spmf p. x \<in> {x. P x} \<longrightarrow> x \<in> {x. Q x}"
    unfolding AE_measure_spmf_iff using assms by blast
  then have "measure (measure_spmf p) {x. P x} \<le> measure (measure_spmf p) {x. Q x}"
    by (rule measure_spmf.finite_measure_mono_AE) simp
  then show ?thesis by (simp only: spmf_pred_conv_measure)
qed

lemma spmf_bind_le_const:
  assumes "\<And>y. y \<in> set_spmf p \<Longrightarrow> spmf (f y) x \<le> c" and "0 \<le> c"
  shows "spmf (p \<bind> f) x \<le> c"
proof -
  have "spmf (p \<bind> f) x = (\<integral>y. spmf (f y) x \<partial>measure_spmf p)" by (simp add: spmf_bind)
  also have "\<dots> \<le> (\<integral>y. c \<partial>measure_spmf p)"
    by (rule integral_mono_AE) (auto simp add: integrable_spmf_fun assms(1) AE_measure_spmf_iff)
  also have "\<dots> = weight_spmf p * c" by (simp add: weight_spmf_def)
  also have "\<dots> \<le> c" using assms(2) weight_spmf_le_1[of p] by (simp add: mult_left_le_one_le)
  finally show ?thesis .
qed

text \<open>If the event Q always lets g compute a witness that passes W, then Q is at most as
  likely as the reduction \<open>p \<bind> g\<close> passing W.\<close>

lemma spmf_map_pred_le_bind_option:
  assumes "\<And>z. z \<in> set_spmf p \<Longrightarrow> Q z \<Longrightarrow> \<exists>y. g z = Some y \<and> W y"
  shows "spmf (map_spmf Q p) True \<le> spmf (map_spmf W (p \<bind> (\<lambda>z. return_pmf (g z)))) True"
proof -
  have ineq: "spmf (p \<bind> (\<lambda>z. return_spmf (Q z))) True \<le> spmf (p \<bind> (\<lambda>z. map_spmf W (return_pmf (g z)))) True"
  proof (rule spmf_bind_mono)
    fix z assume z: "z \<in> set_spmf p"
    show "spmf (return_spmf (Q z)) True \<le> spmf (map_spmf W (return_pmf (g z))) True"
    proof (cases "Q z")
      case True
      from assms[OF z True] obtain y where "g z = Some y" "W y" by blast
      then show ?thesis by simp
    next
      case False
      then show ?thesis by simp
    qed
  qed
  have e1: "map_spmf Q p = p \<bind> (\<lambda>z. return_spmf (Q z))" by (simp add: map_spmf_conv_bind_spmf)
  have e2: "map_spmf W (p \<bind> (\<lambda>z. return_pmf (g z))) = p \<bind> (\<lambda>z. map_spmf W (return_pmf (g z)))"
    unfolding map_bind_spmf o_def ..
  show ?thesis unfolding e1 e2 by (rule ineq)
qed

text \<open>Union bound: if the event P implies Q or one of R 0, ..., R (n-1).\<close>

lemma spmf_map_pred_union:
  fixes n :: nat
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> P x \<Longrightarrow> Q x \<or> (\<exists>i<n. R i x)"
  shows "spmf (map_spmf P p) True \<le> spmf (map_spmf Q p) True + (\<Sum>i<n. spmf (map_spmf (R i) p) True)"
proof -
  let ?M = "measure_spmf p"
  have "AE x in ?M. x \<in> {x. P x} \<longrightarrow> x \<in> {x. Q x} \<union> (\<Union>i\<in>{..<n}. {x. R i x})"
    unfolding AE_measure_spmf_iff using assms by blast
  then have 1: "measure ?M {x. P x} \<le> measure ?M ({x. Q x} \<union> (\<Union>i\<in>{..<n}. {x. R i x}))"
    by (rule measure_spmf.finite_measure_mono_AE) simp
  have 2: "measure ?M ({x. Q x} \<union> (\<Union>i\<in>{..<n}. {x. R i x}))
      \<le> measure ?M {x. Q x} + measure ?M (\<Union>i\<in>{..<n}. {x. R i x})"
    by (rule measure_Un_le) simp_all
  have 3: "measure ?M (\<Union>i\<in>{..<n}. {x. R i x}) \<le> (\<Sum>i<n. measure ?M {x. R i x})"
    by (rule measure_UNION_le) simp_all
  show ?thesis unfolding spmf_pred_conv_measure using 1 2 3 by linarith
qed

section \<open>Sampling a function point by point\<close>

text \<open>\<open>sampf f xs\<close> samples a value from \<open>f x\<close> for each listed point x, independently.\<close>

primrec sampf :: "('x \<Rightarrow> 'y spmf) \<Rightarrow> 'x list \<Rightarrow> ('x \<Rightarrow> 'y) spmf" where
  "sampf f [] = return_spmf (\<lambda>_. undefined)"
| "sampf f (x # xs) = do { y \<leftarrow> f x; g \<leftarrow> sampf f xs; return_spmf (g(x := y)) }"

lemma lossless_sampf: "(\<And>x. x \<in> set xs \<Longrightarrow> lossless_spmf (f x)) \<Longrightarrow> lossless_spmf (sampf f xs)"
  by (induction xs) auto

text \<open>Resampling one listed point with a fresh independent sample changes nothing.\<close>

lemma sampf_update:
  assumes "lossless_spmf (f j)"
  shows "j \<in> set xs \<Longrightarrow> sampf f xs = f j \<bind> (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f xs))"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "x = j")
    case True
    have L: "sampf f (x # xs) = f j \<bind> (\<lambda>y. sampf f xs \<bind> (\<lambda>g. return_spmf (g(j := y))))"
      using True by simp
    have "f j \<bind> (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f (x # xs)))
        = bind_spmf (f j) (\<lambda>y. bind_spmf (f j) (\<lambda>y'. bind_spmf (sampf f xs) (\<lambda>g. return_spmf (g(j := y)))))"
      using True by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = f j \<bind> (\<lambda>y. sampf f xs \<bind> (\<lambda>g. return_spmf (g(j := y))))"
      using assms by (simp add: bind_spmf_const lossless_weight_spmfD)
    finally have R: "f j \<bind> (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f (x # xs)))
        = f j \<bind> (\<lambda>y. sampf f xs \<bind> (\<lambda>g. return_spmf (g(j := y))))" .
    show ?thesis by (rule trans[OF L R[symmetric]])
  next
    case False
    with Cons.prems have "j \<in> set xs" by simp
    then have IH: "sampf f xs = f j \<bind> (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f xs))" by (rule Cons.IH)
    have tw: "g(j := y, x := a) = g(x := a, j := y)" for g a y
      using False by (auto simp add: fun_eq_iff)
    have "sampf f (x # xs)
        = f x \<bind> (\<lambda>a. (f j \<bind> (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f xs))) \<bind> (\<lambda>g. return_spmf (g(x := a))))"
      apply (simp only: sampf.simps)
      apply (subst IH)
      apply (rule refl)
      done
    also have "\<dots> = f x \<bind> (\<lambda>a. f j \<bind> (\<lambda>y. sampf f xs \<bind> (\<lambda>g. return_spmf (g(j := y, x := a)))))"
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = f j \<bind> (\<lambda>y. f x \<bind> (\<lambda>a. sampf f xs \<bind> (\<lambda>g. return_spmf (g(x := a, j := y)))))"
      by (subst bind_commute_spmf) (simp add: tw)
    also have "\<dots> = f j \<bind> (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f (x # xs)))"
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    finally show ?thesis .
  qed
qed

lemma sampf_update_bind:
  assumes "lossless_spmf (f j)" "j \<in> set xs"
  shows "bind_spmf (sampf f xs) G = bind_spmf (f j) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>g. G (g(j := y))))"
proof -
  have "bind_spmf (sampf f xs) G = bind_spmf (bind_spmf (f j) (\<lambda>y. map_spmf (\<lambda>g. g(j := y)) (sampf f xs))) G"
    by (rule arg_cong[where f="\<lambda>p. bind_spmf p G"]) (rule sampf_update[where f=f and j=j, OF assms])
  also have "\<dots> = bind_spmf (f j) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>g. G (g(j := y))))"
    by (simp add: bind_spmf_assoc bind_map_spmf o_def)
  finally show ?thesis .
qed

section \<open>KEM with seeded key generation and explicit encapsulation coins\<close>

text \<open>
  ML-KEM as the code uses it: key generation is a deterministic function of a 64-byte seed,
  encapsulation is a deterministic function of the public key and 32 coins, and decapsulation
  is total (implicit rejection).
\<close>

locale kem =
  fixes seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
begin

definition kem_pk :: "'seed \<Rightarrow> 'pk" where "kem_pk \<sigma> = fst (kem_keygen \<sigma>)"
definition kem_sk :: "'seed \<Rightarrow> 'sk" where "kem_sk \<sigma> = snd (kem_keygen \<sigma>)"

definition encaps :: "'pk \<Rightarrow> ('kc \<times> 'k) spmf" where
  "encaps pk = map_spmf (encaps_det pk) coin_gen"

text \<open>IND-CPA, real-or-random encapsulated key, key pair from a fresh seed, fresh coins.\<close>

definition cpa_game :: "bool \<Rightarrow> ('pk \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "cpa_game b \<A> = do {
     \<sigma> \<leftarrow> seed_gen;
     (c, k0) \<leftarrow> encaps (kem_pk \<sigma>);
     k1 \<leftarrow> kem_key_gen;
     \<A> (kem_pk \<sigma>) c (if b then k0 else k1)
   }"

definition cpa_adv :: "('pk \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "cpa_adv \<A> = \<bar>spmf (cpa_game True \<A>) True - spmf (cpa_game False \<A>) True\<bar>"

text \<open>A decapsulation failure: the key pair of seed \<open>\<sigma>\<close> does not decapsulate the encapsulation
  made to its own public key with coins r.\<close>

definition fails :: "'seed \<Rightarrow> 'coin \<Rightarrow> bool" where
  "fails \<sigma> r \<longleftrightarrow> (case encaps_det (kem_pk \<sigma>) r of (c, k) \<Rightarrow> decaps (kem_sk \<sigma>) c \<noteq> k)"

end

section \<open>Collision resistance of a fixed hash function\<close>

text \<open>The adversary is a closed sampler of a pair; bounds are stated for explicit reductions.\<close>

definition cr_game :: "('x \<Rightarrow> 'd) \<Rightarrow> ('x \<times> 'x) spmf \<Rightarrow> bool spmf" where
  "cr_game H \<A> = map_spmf (\<lambda>(x, y). x \<noteq> y \<and> H x = H y) \<A>"

definition cr_adv :: "('x \<Rightarrow> 'd) \<Rightarrow> ('x \<times> 'x) spmf \<Rightarrow> real" where
  "cr_adv H \<A> = spmf (cr_game H \<A>) True"

end
