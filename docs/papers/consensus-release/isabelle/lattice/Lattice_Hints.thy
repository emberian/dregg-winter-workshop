theory Lattice_Hints
  imports Lattice_Assumptions
begin

text \<open>
  Two steps around the Hint-MLWE game of \<open>Lattice_Assumptions\<close>.

  1. The game with a redraw of (M, y) against the game without one. pqtr-tske before commit
     8d88df8 had the redraw; since that commit an honest dealer cannot redraw (the projection
     matrix is drawn after it has committed), so the code's game is the one without. The relation
     is a statistical term: if every (s, e) is accepted with probability at least 1 - \<epsilon>, the
     advantage with the redraw is at most the advantage without it, of the adversary that
     answers False on a rejected hint, plus 2 \<epsilon>.

  Not here: a projection matrix chosen among N candidates (the matrix comes from a hash of the
  board and a beacon; without an unpredictable beacon the last poster can try several seeds).
  For the norm bound that choice is a union bound, \<open>TSKE_Signs.selected_key_short_tries\<close>.
\<close>

section \<open>Conditioning as scaling\<close>

lemma restrict_as_scaled_cond:
  "p \<upharpoonleft> A = scale_spmf (measure (measure_spmf p) A) (cond_spmf p A)"
proof (rule spmf_eqI)
  fix x
  let ?m = "measure (measure_spmf p) A"
  have m1: "?m \<le> 1" by (rule measure_spmf.subprob_measure_le_1)
  have le: "spmf p x \<le> ?m" if "x \<in> A"
  proof -
    have "spmf p x = measure (measure_spmf p) {x}" by (simp add: spmf_conv_measure_spmf)
    also have "\<dots> \<le> ?m" by (rule measure_spmf.finite_measure_mono) (use that in auto)
    finally show ?thesis .
  qed
  show "spmf (p \<upharpoonleft> A) x = spmf (scale_spmf ?m (cond_spmf p A)) x"
  proof (cases "x \<in> A")
    case True
    show ?thesis
    proof (cases "?m = 0")
      case z: True
      have "spmf p x \<le> 0" using le[OF True] z by simp
      then have "spmf p x = 0" using pmf_nonneg[of p "Some x"] by linarith
      then show ?thesis using True z by (simp add: spmf_scale_spmf'[OF m1])
    next
      case False
      then show ?thesis using True by (simp add: spmf_scale_spmf'[OF m1] max_def)
    qed
  next
    case False
    then show ?thesis by (simp add: spmf_scale_spmf'[OF m1])
  qed
qed

lemma spmf_scaled_bind:
  fixes r :: real and p :: "'a spmf" and f :: "'a \<Rightarrow> 'b spmf"
  assumes r1: "r \<le> 1" and r0: "0 \<le> r"
  shows "spmf (bind_spmf (scale_spmf r p) f) y = r * spmf (bind_spmf p f) y"
proof -
  have "bind_spmf (scale_spmf r p) f = scale_spmf r (bind_spmf p f)"
    by (simp add: bind_scale_spmf[OF r1] scale_bind_spmf[OF r1])
  then show ?thesis using r0 by (simp add: spmf_scale_spmf'[OF r1] max_def)
qed

text \<open>Running f on a sample conditioned on A, against running it on an unconditioned sample and
  answering False outside A: the probabilities of True differ by at most the mass outside A.\<close>

lemma cond_vs_gate:
  fixes p :: "'a spmf" and f :: "'a \<Rightarrow> bool spmf"
  shows "\<bar>spmf (cond_spmf p A \<bind> f) True - spmf (p \<bind> (\<lambda>x. if x \<in> A then f x else return_spmf False)) True\<bar>
       \<le> 1 - measure (measure_spmf p) A"
proof -
  let ?m = "measure (measure_spmf p) A"
  let ?c = "spmf (cond_spmf p A \<bind> f) True"
  have m1: "?m \<le> 1" by (rule measure_spmf.subprob_measure_le_1)
  have m0: "0 \<le> ?m" by simp
  have c1: "?c \<le> 1" by (rule pmf_le_1)
  have c0: "0 \<le> ?c" by simp
  have g: "spmf (p \<bind> (\<lambda>x. if x \<in> A then f x else return_spmf False)) True
      = spmf (p \<bind> (\<lambda>x. if x \<in> A then f x else return_pmf None)) True"
    unfolding spmf_bind by (rule Bochner_Integration.integral_cong) auto
  have "spmf (p \<bind> (\<lambda>x. if x \<in> A then f x else return_pmf None)) True = spmf ((p \<upharpoonleft> A) \<bind> f) True"
    by (simp add: bind_restrict_spmf)
  also have "\<dots> = ?m * ?c"
    unfolding restrict_as_scaled_cond[of p A] by (rule spmf_scaled_bind[OF m1 m0])
  finally have e: "spmf (p \<bind> (\<lambda>x. if x \<in> A then f x else return_spmf False)) True = ?m * ?c"
    using g by simp
  have d: "?c - ?m * ?c = (1 - ?m) * ?c" by (simp add: algebra_simps)
  have "0 \<le> (1 - ?m) * ?c" by (rule mult_nonneg_nonneg) (use m1 c0 in simp_all)
  then have "\<bar>?c - ?m * ?c\<bar> = (1 - ?m) * ?c" unfolding d by (rule abs_of_nonneg)
  also have "\<dots> \<le> (1 - ?m) * 1" by (rule mult_left_mono[OF c1]) (use m1 in simp)
  finally show ?thesis unfolding e by simp
qed

section \<open>Hint-MLWE with the redraw against Hint-MLWE without\<close>

context hint_mlwe
begin

text \<open>The game without a redraw: (M, y) is drawn once. (ENP24 section 6 and 2023/623
  Definition 7 have no redraw either.)\<close>

definition plain :: "bool \<Rightarrow> ((('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "plain b \<A> = do {
     A \<leftarrow> spmf_of_set UNIV;
     s \<leftarrow> spmf_of_pmf sec;
     e \<leftarrow> spmf_of_pmf err;
     u \<leftarrow> spmf_of_set UNIV;
     (M, y) \<leftarrow> spmf_of_pmf (pair_pmf proj_gen mask);
     \<A> A (if b then A *v s + e else u) M (hint M s e y) }"

definition plain_adv :: "((('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "plain_adv \<A> = \<bar>spmf (plain True \<A>) True - spmf (plain False \<A>) True\<bar>"

text \<open>The adversary that answers False when the hint would have been redrawn.\<close>

definition gate :: "((('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf)
    \<Rightarrow> ((('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf)" where
  "gate \<A> A t M v = (if ok v then \<A> A t M v else return_spmf False)"

text \<open>The probability that the first draw of (M, y) is accepted, for a given (s, e).\<close>

definition acc :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> real" where
  "acc s e = measure_pmf.prob (pair_pmf proj_gen mask) {(M, y). ok (hint M s e y)}"

lemma game_vs_plain:
  assumes acc: "\<And>s e. s \<in> set_pmf sec \<Longrightarrow> e \<in> set_pmf err \<Longrightarrow> 1 - \<epsilon> \<le> acc s e"
  shows "\<bar>spmf (game b \<A>) True - spmf (plain b (gate \<A>)) True\<bar> \<le> \<epsilon>"
proof -
  let ?P = "spmf_of_pmf (pair_pmf proj_gen mask)"
  define S where "S s e = {(M, y). ok (hint M s e y)}" for s e
  define F where "F A s e u = (\<lambda>(M, y). \<A> A (if b then A *v s + e else u) M (hint M s e y))" for A s e u
  define X where "X A s e u = spmf (cond_spmf ?P (S s e) \<bind> F A s e u) True" for A s e u
  define Y where "Y A s e u = spmf (?P \<bind> (\<lambda>x. if x \<in> S s e then F A s e u x else return_spmf False)) True" for A s e u
  have g: "spmf (game b \<A>) True
      = (\<integral>A. \<integral>s. \<integral>e. \<integral>u. X A s e u \<partial>measure_spmf (spmf_of_set UNIV) \<partial>measure_spmf (spmf_of_pmf err)
           \<partial>measure_spmf (spmf_of_pmf sec) \<partial>measure_spmf (spmf_of_set UNIV))"
    unfolding game_def accepted_def X_def F_def S_def by (simp add: spmf_bind del: bind_spmf_of_pmf)
  have pl: "plain b (gate \<A>) = do {
     A \<leftarrow> spmf_of_set UNIV; s \<leftarrow> spmf_of_pmf sec; e \<leftarrow> spmf_of_pmf err; u \<leftarrow> spmf_of_set UNIV;
     ?P \<bind> (\<lambda>x. if x \<in> S s e then F A s e u x else return_spmf False) }"
    unfolding plain_def gate_def F_def S_def
    by (intro bind_spmf_cong refl) (auto simp add: split_def)
  have p: "spmf (plain b (gate \<A>)) True
      = (\<integral>A. \<integral>s. \<integral>e. \<integral>u. Y A s e u \<partial>measure_spmf (spmf_of_set UNIV) \<partial>measure_spmf (spmf_of_pmf err)
           \<partial>measure_spmf (spmf_of_pmf sec) \<partial>measure_spmf (spmf_of_set UNIV))"
    unfolding pl Y_def by (simp add: spmf_bind del: bind_spmf_of_pmf)
  have pt: "\<bar>X A s e u - Y A s e u\<bar> \<le> \<epsilon>" if "s \<in> set_pmf sec" "e \<in> set_pmf err" for A s e u
  proof -
    have "\<bar>X A s e u - Y A s e u\<bar> \<le> 1 - measure (measure_spmf ?P) (S s e)"
      unfolding X_def Y_def by (rule cond_vs_gate)
    also have "measure (measure_spmf ?P) (S s e) = acc s e"
      by (simp add: acc_def S_def measure_spmf_spmf_of_pmf)
    finally show ?thesis using acc[OF that] by linarith
  qed
  have X01: "0 \<le> X A s e u" "X A s e u \<le> 1" for A s e u by (simp_all add: X_def pmf_le_1)
  have Y01: "0 \<le> Y A s e u" "Y A s e u \<le> 1" for A s e u by (simp_all add: Y_def pmf_le_1)
  have ib: "integrable (measure_spmf q) h" if "\<And>x. 0 \<le> h x" "\<And>x. h x \<le> 1" for q :: "'z spmf" and h :: "'z \<Rightarrow> real"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (use that in \<open>auto simp add: abs_of_nonneg\<close>)
  have ii: "0 \<le> (\<integral>x. h x \<partial>measure_spmf q)" "(\<integral>x. h x \<partial>measure_spmf q) \<le> 1"
    if "\<And>x. 0 \<le> h x" "\<And>x. h x \<le> 1" for q :: "'z spmf" and h :: "'z \<Rightarrow> real"
  proof -
    show "0 \<le> (\<integral>x. h x \<partial>measure_spmf q)" by (rule integral_nonneg_AE) (use that in simp)
    have "(\<integral>x. h x \<partial>measure_spmf q) \<le> (\<integral>x. 1 \<partial>measure_spmf q)"
      by (rule integral_mono[OF ib[OF that]]) (use that in simp_all)
    also have "\<dots> \<le> 1" by (simp add: measure_spmf.subprob_measure_le_1)
    finally show "(\<integral>x. h x \<partial>measure_spmf q) \<le> 1" .
  qed
  have step: "\<bar>(\<integral>x. h x \<partial>measure_spmf q) - (\<integral>x. k x \<partial>measure_spmf q)\<bar> \<le> \<epsilon>"
    if h: "\<And>x. 0 \<le> h x" "\<And>x. h x \<le> 1" and k: "\<And>x. 0 \<le> k x" "\<And>x. k x \<le> 1"
      and d: "\<And>x. x \<in> set_spmf q \<Longrightarrow> \<bar>h x - k x\<bar> \<le> \<epsilon>" and e0: "0 \<le> \<epsilon>"
    for q :: "'z spmf" and h k :: "'z \<Rightarrow> real"
  proof -
    have "\<bar>(\<integral>x. h x \<partial>measure_spmf q) - (\<integral>x. k x \<partial>measure_spmf q)\<bar> = \<bar>\<integral>x. h x - k x \<partial>measure_spmf q\<bar>"
      by (simp add: Bochner_Integration.integral_diff[OF ib[OF h] ib[OF k]])
    also have "\<dots> \<le> (\<integral>x. \<bar>h x - k x\<bar> \<partial>measure_spmf q)" by (rule integral_abs_bound)
    also have "\<dots> \<le> (\<integral>x. \<epsilon> \<partial>measure_spmf q)"
    proof (rule integral_mono_AE)
      have b1: "\<bar>h x - k x\<bar> \<le> 1" for x using h(1)[of x] h(2)[of x] k(1)[of x] k(2)[of x] by linarith
      show "integrable (measure_spmf q) (\<lambda>x. \<bar>h x - k x\<bar>)"
        by (rule measure_spmf.integrable_const_bound[where B=1]) (use b1 in auto)
      show "integrable (measure_spmf q) (\<lambda>x. \<epsilon>)" by simp
      show "AE x in measure_spmf q. \<bar>h x - k x\<bar> \<le> \<epsilon>" using d by (simp add: AE_measure_spmf_iff)
    qed
    also have "\<dots> = measure (measure_spmf q) (space (measure_spmf q)) * \<epsilon>"
      by (simp only: lebesgue_integral_const real_scaleR_def)
    also have "\<dots> \<le> 1 * \<epsilon>"
      by (rule mult_right_mono[OF measure_spmf.subprob_measure_le_1 e0])
    finally show ?thesis by simp
  qed
  have e0: "0 \<le> \<epsilon>"
  proof -
    obtain s where s: "s \<in> set_pmf sec" using set_pmf_not_empty[of sec] by blast
    obtain e where e: "e \<in> set_pmf err" using set_pmf_not_empty[of err] by blast
    have "acc s e \<le> 1" by (simp add: acc_def)
    then show ?thesis using acc[OF s e] by linarith
  qed
  show ?thesis
    unfolding g p
    by (intro step ii X01 Y01 e0 pt) (simp_all add: set_spmf_spmf_of_pmf)
qed

text \<open>The advantage with the redraw is at most the advantage without it plus twice the largest
  rejection probability.\<close>

theorem redraw_vs_plain:
  assumes acc: "\<And>s e. s \<in> set_pmf sec \<Longrightarrow> e \<in> set_pmf err \<Longrightarrow> 1 - \<epsilon> \<le> acc s e"
  shows "adv \<A> \<le> plain_adv (gate \<A>) + 2 * \<epsilon>"
  using game_vs_plain[OF acc, of True \<A>] game_vs_plain[OF acc, of False \<A>]
  unfolding adv_def plain_adv_def by linarith

text \<open>With no check there is nothing to redraw: the two games are the same.\<close>

lemma no_check_plain:
  assumes "\<And>v. ok v"
  shows "game b \<A> = plain b \<A>"
proof -
  have u: "cond_spmf (spmf_of_pmf p) UNIV = spmf_of_pmf p" for p :: "('M \<times> 'y) pmf"
    by (rule spmf_eqI) (simp add: measure_spmf_spmf_of_pmf)
  have "{(M, y). ok (hint M s e y)} = UNIV" for s e using assms by auto
  then show ?thesis by (simp add: game_def plain_def accepted_def u del: bind_spmf_of_pmf)
qed

end

end
