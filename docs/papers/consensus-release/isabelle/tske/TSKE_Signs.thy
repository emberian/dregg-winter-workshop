theory TSKE_Signs
  imports Lattice_Assumptions.Lattice_Assumptions
begin

text \<open>
  The generation of pqtr-tske since commit 8d88df8 (dkg.rs; report section "Signs chosen against a
  projection of the sum"), as far as it decides the key.

    \<^item> Every dealer j of the closed dealer set (seats below D here) has committed a contribution
      \<open>x j\<close> (the coefficients of its s and e) and a mask \<open>y j\<close>. Nothing is assumed about them:
      a corrupt dealer's are arbitrary.
    \<^item> Then one seed gives a projection matrix M, the same for every dealer, and N candidate sign
      vectors \<open>eps c\<close> (N = 128 in the code).
    \<^item> Each dealer publishes \<open>proj M (x j) (y j)\<close> (R x + y mod q).
    \<^item> A candidate c passes if the signed sum of the published projections is \<open>small\<close>; the slot
      takes the first candidate that passes. Its key is the signed sum of the contributions.

  The projection is additive, so the signed sum of the published projections is the projection
  of the signed sums: everyone can test the key itself. With the detection lemma (locale
  \<open>projection_proof\<close>: a commitment that is not short is accepted with probability at most \<open>\<epsilon>\<close>
  over M) a key that is not short is taken with probability at most N \<epsilon>. The theorem needs the
  contributions, the masks and the sign vectors to be fixed before M is drawn. In the protocol
  that is the order of the phases: the dealer set closes after phase 4, a dealer that is silent
  afterwards stays in, and M comes from a hash of the posts up to then. That a dealer's
  committed pair is well defined (binding of its phase-1 roots, the degree test) is taken as the
  model here.
\<close>

section \<open>Signed sums\<close>

definition sg :: "bool \<Rightarrow> 'a::ab_group_add \<Rightarrow> 'a" where
  "sg b x = (if b then x else - x)"

definition ssum :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'a::ab_group_add) \<Rightarrow> 'a" where
  "ssum D eps x = (\<Sum>j<D. sg (eps j) (x j))"

lemma ssum_0 [simp]: "ssum 0 eps x = 0"
  by (simp add: ssum_def)

lemma ssum_Suc: "ssum (Suc D) eps x = ssum D eps x + sg (eps D) (x D)"
  by (simp add: ssum_def)

lemma ssum_add: "ssum D eps (\<lambda>j. a j + b j) = ssum D eps a + ssum D eps b"
  by (induction D) (simp_all add: ssum_Suc sg_def algebra_simps)

text \<open>A map that respects sums and negation respects signed sums.\<close>

lemma ssum_linear:
  fixes F :: "'a::ab_group_add \<Rightarrow> 'b::ab_group_add"
  assumes add: "\<And>a b. F (a + b) = F a + F b" and neg: "\<And>a. F (- a) = - F a"
  shows "F (ssum D eps x) = ssum D eps (\<lambda>j. F (x j))"
proof -
  have "F 0 = F 0 + F 0" using add[of 0 0] by simp
  then have z: "F 0 = 0" by simp
  show ?thesis by (induction D) (simp_all add: ssum_Suc sg_def add neg z)
qed

text \<open>The slot's public key is the key equation of the signed sums: with \<open>t j = A s j + e j\<close> for
  every dealer, the signed sum of the \<open>t j\<close> is A times the signed sum of the \<open>s j\<close> plus the
  signed sum of the \<open>e j\<close>.\<close>

lemma signed_public_key:
  fixes A :: "(('r::comm_ring_1,'k::finite) vec,'m::finite) vec"
  shows "ssum D eps (\<lambda>j. A *v s j + e j) = A *v ssum D eps s + ssum D eps e"
proof -
  have n: "A *v (- a) = - (A *v a)" for a :: "('r,'k) vec"
    using matrix_vector_mult_diff_distrib[of A 0 a] by simp
  have "A *v ssum D eps s = ssum D eps (\<lambda>j. A *v s j)"
    by (rule ssum_linear) (simp_all add: matrix_vector_right_distrib n)
  then show ?thesis by (simp add: ssum_add)
qed

section \<open>The choice of signs\<close>

locale signed_generation =
  P: projection_proof proj_gen accept short \<epsilon>
  for proj_gen :: "'M pmf"
    and accept :: "'M \<Rightarrow> 'x::ab_group_add \<times> 'y::ab_group_add \<Rightarrow> bool"
    and short :: "'x \<times> 'y \<Rightarrow> bool"
    and \<epsilon> :: real +
  fixes proj :: "'M \<Rightarrow> 'x \<Rightarrow> 'y \<Rightarrow> 'v::ab_group_add"
    and small :: "'v \<Rightarrow> bool"
  assumes proj_add: "proj M (a + b) (c + d) = proj M a c + proj M b d"
    and proj_neg: "proj M (- a) (- c) = - proj M a c"
    and accept_proj: "accept M xy = small (proj M (fst xy) (snd xy))"
begin

lemma proj_zero: "proj M 0 0 = 0"
proof -
  have "proj M 0 0 = proj M 0 0 + proj M 0 0" using proj_add[of M 0 0 0 0] by simp
  then show ?thesis by simp
qed

text \<open>The signed sum of the published projections is the projection of the signed sums.\<close>

lemma signed_projection:
  "ssum D eps (\<lambda>j. proj M (x j) (y j)) = proj M (ssum D eps x) (ssum D eps y)"
proof (induction D)
  case 0 show ?case by (simp add: proj_zero)
next
  case (Suc D)
  have "sg (eps D) (proj M (x D) (y D)) = proj M (sg (eps D) (x D)) (sg (eps D) (y D))"
    by (simp add: sg_def proj_neg)
  then show ?case by (simp add: ssum_Suc Suc.IH proj_add)
qed

text \<open>Candidate c passes: the test the code runs on public data.\<close>

definition passes :: "'M \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'x) \<Rightarrow> (nat \<Rightarrow> 'y) \<Rightarrow> nat \<Rightarrow> bool" where
  "passes M D eps x y c \<longleftrightarrow> small (ssum D (eps c) (\<lambda>j. proj M (x j) (y j)))"

text \<open>The first of the N candidates that passes, if there is one. With none, generation ends
  without a pool.\<close>

definition chosen :: "'M \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'x) \<Rightarrow> (nat \<Rightarrow> 'y) \<Rightarrow> nat option" where
  "chosen M D N eps x y = (if \<exists>c<N. passes M D eps x y c then Some (LEAST c. c < N \<and> passes M D eps x y c) else None)"

text \<open>The key and the mask sum under candidate c.\<close>

abbreviation key :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'x) \<Rightarrow> (nat \<Rightarrow> 'y) \<Rightarrow> nat \<Rightarrow> 'x \<times> 'y" where
  "key D eps x y c \<equiv> (ssum D (eps c) x, ssum D (eps c) y)"

lemma passes_accept: "passes M D eps x y c \<longleftrightarrow> accept M (key D eps x y c)"
  by (simp add: passes_def accept_proj signed_projection)

lemma chosen_passes:
  assumes "chosen M D N eps x y = Some c"
  shows "c < N" and "passes M D eps x y c"
proof -
  have ex: "\<exists>c. c < N \<and> passes M D eps x y c" and c: "c = (LEAST c. c < N \<and> passes M D eps x y c)"
    using assms by (auto simp add: chosen_def split: if_split_asm)
  have "c < N \<and> passes M D eps x y c" unfolding c using ex by (rule LeastI_ex)
  then show "c < N" and "passes M D eps x y c" by simp_all
qed

text \<open>Some candidate passes although its key is not short: at most N \<epsilon>, whatever the dealers
  committed and whatever the sign vectors are.\<close>

theorem long_key_passes_bound:
  fixes N D :: nat
  shows "measure_pmf.prob proj_gen {M. \<exists>c<N. passes M D eps x y c \<and> \<not> short (key D eps x y c)} \<le> real N * \<epsilon>"
proof -
  define B :: "nat \<Rightarrow> 'M set" where "B c = {M. accept M (key D eps x y c) \<and> \<not> short (key D eps x y c)}" for c
  have each: "measure_pmf.prob proj_gen (B c) \<le> \<epsilon>" for c
  proof (cases "short (key D eps x y c)")
    case True
    then show ?thesis using P.eps_nonneg by (simp add: B_def)
  next
    case False
    have "measure_pmf.prob proj_gen (B c) \<le> measure_pmf.prob proj_gen {M. accept M (key D eps x y c)}"
      by (rule measure_pmf.finite_measure_mono) (auto simp add: B_def)
    also have "\<dots> \<le> \<epsilon>" by (rule P.sound[OF False])
    finally show ?thesis .
  qed
  have sub: "{M. \<exists>c<N. passes M D eps x y c \<and> \<not> short (key D eps x y c)} \<subseteq> (\<Union>c\<in>{..<N}. B c)"
    by (auto simp add: passes_accept B_def)
  have "measure_pmf.prob proj_gen {M. \<exists>c<N. passes M D eps x y c \<and> \<not> short (key D eps x y c)}
      \<le> measure_pmf.prob proj_gen (\<Union>c\<in>{..<N}. B c)"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> (\<Sum>c\<in>{..<N}. measure_pmf.prob proj_gen (B c))"
    by (rule measure_UNION_le) auto
  also have "\<dots> \<le> (\<Sum>c\<in>{..<N}. \<epsilon>)" by (rule sum_mono) (rule each)
  finally show ?thesis by simp
qed

text \<open>The key the slot takes is short, except with probability N \<epsilon>.\<close>

corollary selected_key_short:
  fixes N D :: nat
  shows "measure_pmf.prob proj_gen {M. \<exists>c. chosen M D N eps x y = Some c \<and> \<not> short (key D eps x y c)} \<le> real N * \<epsilon>"
proof -
  have "measure_pmf.prob proj_gen {M. \<exists>c. chosen M D N eps x y = Some c \<and> \<not> short (key D eps x y c)}
      \<le> measure_pmf.prob proj_gen {M. \<exists>c<N. passes M D eps x y c \<and> \<not> short (key D eps x y c)}"
    by (rule measure_pmf.finite_measure_mono) (auto dest: chosen_passes)
  also have "\<dots> \<le> real N * \<epsilon>" by (rule long_key_passes_bound)
  finally show ?thesis .
qed

text \<open>A seed that can be tried T times. Try i gives its own matrix \<open>F i\<close>, drawn independently, and
  its own sign vectors \<open>eps i\<close>; the contributions are the same for every try. Some try has a
  passing candidate with a key that is not short: at most T N \<epsilon>. So a last poster who picks the
  best of T seeds multiplies the bound by T, and no more.\<close>

theorem selected_key_short_tries:
  fixes N D T :: nat and eps :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
  shows "measure_pmf.prob (Pi_pmf {..<T} dflt (\<lambda>_. proj_gen))
     {F. \<exists>i<T. \<exists>c<N. passes (F i) D (eps i) x y c \<and> \<not> short (key D (eps i) x y c)} \<le> real T * (real N * \<epsilon>)"
proof -
  define Pi where "Pi = Pi_pmf {..<T} dflt (\<lambda>_. proj_gen)"
  define bad :: "nat \<Rightarrow> 'M set" where
    "bad i = {M. \<exists>c<N. passes M D (eps i) x y c \<and> \<not> short (key D (eps i) x y c)}" for i
  have each: "measure_pmf.prob Pi {F. F i \<in> bad i} \<le> real N * \<epsilon>" if "i < T" for i
  proof -
    have m: "map_pmf (\<lambda>F. F i) Pi = proj_gen"
      unfolding Pi_def using that by (simp add: Pi_pmf_component)
    have "measure_pmf.prob Pi {F. F i \<in> bad i} = measure_pmf.prob (map_pmf (\<lambda>F. F i) Pi) (bad i)"
      by (simp add: vimage_def)
    also have "\<dots> \<le> real N * \<epsilon>" unfolding m bad_def by (rule long_key_passes_bound)
    finally show ?thesis .
  qed
  have sub: "{F. \<exists>i<T. \<exists>c<N. passes (F i) D (eps i) x y c \<and> \<not> short (key D (eps i) x y c)}
      \<subseteq> (\<Union>i\<in>{..<T}. {F. F i \<in> bad i})"
    by (auto simp add: bad_def)
  have "measure_pmf.prob Pi {F. \<exists>i<T. \<exists>c<N. passes (F i) D (eps i) x y c \<and> \<not> short (key D (eps i) x y c)}
      \<le> measure_pmf.prob Pi (\<Union>i\<in>{..<T}. {F. F i \<in> bad i})"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> (\<Sum>i\<in>{..<T}. measure_pmf.prob Pi {F. F i \<in> bad i})"
    by (rule measure_UNION_le) auto
  also have "\<dots> \<le> (\<Sum>i\<in>{..<T}. real N * \<epsilon>)" by (rule sum_mono) (use each in auto)
  finally show ?thesis unfolding Pi_def by simp
qed

end

section \<open>The locale has an instance\<close>

text \<open>Integers, a projection that returns the vector itself, and a test that accepts exactly the
  short ones (error 0).\<close>

interpretation toy_signs: signed_generation "return_pmf ()" "\<lambda>_ (xy :: int \<times> int). \<bar>fst xy\<bar> \<le> 1"
  "\<lambda>xy. \<bar>fst xy\<bar> \<le> 1" 0 "\<lambda>_ x y. x" "\<lambda>v. \<bar>v\<bar> \<le> 1"
  by unfold_locales simp_all

end
