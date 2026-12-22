theory Lattice_Sampling
  imports Lattice_Assumptions
begin

text \<open>
  Additions to theory \<open>Lattice_Assumptions\<close> for the C1 proof, in the same session so that
  the TSKE proof can use them too:
  \<^item> the calculus of \<open>close\<close> (triangle inequality, post-processing, a common prefix);
  \<^item> the games A2 (decisional NTRU) and A3 (Module-SIS) of the survey
    lanes/L4-crypthol-games/lattice-formalizations.md, section 3.1;
  \<^item> the preimage sampler as an abstract algorithm with a specification and an explicit
    error (statement G6 of the survey, with the regularity statement G2 folded in).

  Normalization is that of \<open>Lattice_Assumptions\<close>: standard-deviation units. 2026/021 prints a
  smoothing-parameter definition that disagrees with its own bound by a factor sqrt(2 pi);
  \<open>eta_Z\<close> there matches the bound and pqtr docs/c1/v2/scripts/v2.py (survey section 4.2).

  Concrete hardness is claimed only at stated parameters. Decisional NTRU in rank 1 at key norm
  near sqrt q sits next to the November 2026 quasi-polynomial quantum result for module
  lattices (survey section 4.1); nothing here says "negligible".
\<close>

text \<open>
  A second source for the convolution statement G4 of \<open>lattice_facts\<close>: ePrint 2026/2180
  (Duzlu, Gargava, Tairi, "Gaussian Kernel Lattices and Smoothing Bounds from Theta Integrals").
  Its Lemma 3.4 is the Gaussian pushforward (GMPW20 Theorem 3.1): for a surjective integer
  matrix X and a Gaussian with parameter matrix S on the domain, if the least singular value of
  S is at least eta_eps of the kernel of X, then X applied to the Gaussian is within
  eps / (1 - eps) of the Gaussian with the pushed-forward parameter. The sum of two independent
  Gaussians on Z^n is the case X = (I I), whose kernel is {(v, -v)}, that is sqrt 2 times Z^n.
  So, read in our units, the convolution holds with error eps / (1 - eps) (at most 2 eps, against
  the 8 eps of G4) when min(sigma0, sigma1) is at least sqrt 2 * eta_Z n eps; G4 asks for the
  harmonic combination of the two widths to be at least eta_Z n eps, which is weaker when the
  widths differ. This reading is inferred from the statement and not checked line by line.
  The paper is pi-normalized (rho_s(x) = exp(-pi |x|^2 / s^2)), so its widths are ours times
  sqrt(2 pi). The paper states that its Sections 3 to 5 and 6.1 are formalized in Lean 4 with
  no added axioms, which would make its pushforward lemma the first machine-checked form of
  the linear-image theorem; the Lean code was not read here.

  Its main theorems bound the smoothing parameter of the kernel of a matrix with discrete
  Gaussian entries. They do not apply to G1 or G5 (the lattice there is Z^n), nor to the
  identity block [1 | h] of C1, where h is a quotient f / g and regularity comes from the
  Gram-Schmidt norm of the trapdoor basis.
\<close>

section \<open>The calculus of closeness\<close>

lemma closeI:
  fixes p q :: "'a spmf"
  shows "(\<And>D :: 'a \<Rightarrow> bool spmf. \<bar>spmf (bind_spmf p D) True - spmf (bind_spmf q D) True\<bar> \<le> \<epsilon>) \<Longrightarrow> close \<epsilon> p q"
  by (simp add: close_def)

lemma closeD:
  fixes p q :: "'a spmf" and D :: "'a \<Rightarrow> bool spmf"
  shows "close \<epsilon> p q \<Longrightarrow> \<bar>spmf (bind_spmf p D) True - spmf (bind_spmf q D) True\<bar> \<le> \<epsilon>"
  by (simp add: close_def)

lemma close_refl: "0 \<le> \<epsilon> \<Longrightarrow> close \<epsilon> p p"
  by (simp add: close_def)

lemma close_eq: "0 \<le> \<epsilon> \<Longrightarrow> p = q \<Longrightarrow> close \<epsilon> p q"
  by (simp add: close_def)

lemma close_sym: "close \<epsilon> p q \<Longrightarrow> close \<epsilon> q p"
  by (simp add: close_def abs_minus_commute)

lemma close_mono: "close \<epsilon> p q \<Longrightarrow> \<epsilon> \<le> \<epsilon>' \<Longrightarrow> close \<epsilon>' p q"
  by (auto simp add: close_def intro: order_trans)

lemma close_trans:
  fixes p q r :: "'a spmf"
  assumes "close \<epsilon>1 p q" "close \<epsilon>2 q r"
  shows "close (\<epsilon>1 + \<epsilon>2) p r"
proof (rule closeI)
  fix D :: "'a \<Rightarrow> bool spmf"
  from closeD[OF assms(1), of D] closeD[OF assms(2), of D]
  show "\<bar>spmf (bind_spmf p D) True - spmf (bind_spmf r D) True\<bar> \<le> \<epsilon>1 + \<epsilon>2" by linarith
qed

text \<open>Post-processing.\<close>

lemma close_bind_post:
  fixes p q :: "'a spmf" and f :: "'a \<Rightarrow> 'b spmf"
  shows "close \<epsilon> p q \<Longrightarrow> close \<epsilon> (bind_spmf p f) (bind_spmf q f)"
  by (simp add: close_def bind_spmf_assoc)

lemma close_map: "close \<epsilon> p q \<Longrightarrow> close \<epsilon> (map_spmf f p) (map_spmf f q)"
  by (simp add: map_spmf_conv_bind_spmf close_bind_post)

text \<open>A common prefix.\<close>

lemma close_bind_pre:
  fixes r :: "'a spmf" and f g :: "'a \<Rightarrow> 'b spmf"
  assumes eps: "0 \<le> \<epsilon>"
    and cl: "\<And>x. x \<in> set_spmf r \<Longrightarrow> close \<epsilon> (f x) (g x)"
  shows "close \<epsilon> (bind_spmf r f) (bind_spmf r g)"
proof (rule closeI)
  fix D :: "'b \<Rightarrow> bool spmf"
  let ?F = "\<lambda>x. spmf (bind_spmf (f x) D) True" and ?G = "\<lambda>x. spmf (bind_spmf (g x) D) True"
  have intF: "integrable (measure_spmf r) ?F"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) (auto simp add: pmf_le_1)
  have intG: "integrable (measure_spmf r) ?G"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) (auto simp add: pmf_le_1)
  have intE: "integrable (measure_spmf r) (\<lambda>_. \<epsilon>)" by simp
  have "spmf (bind_spmf (bind_spmf r f) D) True - spmf (bind_spmf (bind_spmf r g) D) True
      = (\<integral>x. ?F x \<partial>measure_spmf r) - (\<integral>x. ?G x \<partial>measure_spmf r)"
    by (simp add: bind_spmf_assoc spmf_bind)
  also have "\<dots> = (\<integral>x. (?F x - ?G x) \<partial>measure_spmf r)"
    by (simp add: Bochner_Integration.integral_diff[OF intF intG])
  finally have "\<bar>spmf (bind_spmf (bind_spmf r f) D) True - spmf (bind_spmf (bind_spmf r g) D) True\<bar>
      = \<bar>\<integral>x. (?F x - ?G x) \<partial>measure_spmf r\<bar>" by simp
  also have "\<dots> \<le> (\<integral>x. \<bar>?F x - ?G x\<bar> \<partial>measure_spmf r)" by (rule integral_abs_bound)
  also have "\<dots> \<le> (\<integral>x. \<epsilon> \<partial>measure_spmf r)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf r) (\<lambda>x. \<bar>?F x - ?G x\<bar>)"
      by (intro integrable_abs Bochner_Integration.integrable_diff intF intG)
    show "integrable (measure_spmf r) (\<lambda>_. \<epsilon>)" by (rule intE)
    show "AE x in measure_spmf r. \<bar>?F x - ?G x\<bar> \<le> \<epsilon>"
      using cl by (simp add: AE_measure_spmf_iff close_def)
  qed
  also have "\<dots> = measure (measure_spmf r) (space (measure_spmf r)) * \<epsilon>" by simp
  also have "\<dots> \<le> 1 * \<epsilon>"
    by (rule mult_right_mono[OF measure_spmf.subprob_measure_le_1 eps])
  also have "\<dots> = \<epsilon>" by simp
  finally show "\<bar>spmf (bind_spmf (bind_spmf r f) D) True - spmf (bind_spmf (bind_spmf r g) D) True\<bar> \<le> \<epsilon>" .
qed

text \<open>Uniform elements of a finite group: a shift changes nothing.\<close>

lemma uniform_shift:
  fixes c :: "'a::{ab_group_add,finite}"
  shows "bind_spmf (spmf_of_set UNIV) F = bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (c - u))"
proof -
  have inj: "inj (\<lambda>u. c - u)" by (rule injI) simp
  have surj: "range (\<lambda>u. c - u) = (UNIV :: 'a set)"
    using inj by (rule finite_UNIV_inj_surj[OF finite])
  have m: "map_spmf (\<lambda>u. c - u) (spmf_of_set (UNIV :: 'a set)) = spmf_of_set (UNIV :: 'a set)"
    by (simp only: map_spmf_of_set_inj_on[OF inj] surj)
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (c - u))
      = bind_spmf (map_spmf (\<lambda>u. c - u) (spmf_of_set (UNIV :: 'a set))) F"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) F" by (simp only: m)
  finally show ?thesis by (rule sym)
qed

section \<open>Computational assumptions: two more games\<close>

subsection \<open>A2. Decisional NTRU (2026/021 Def. 1)\<close>

text \<open>Distinguish f / g from uniform, for (f, g) of law \<open>chi\<close> x \<open>chi\<close> conditioned on a set
  \<open>acc\<close>. Def. 1 is \<open>acc = {(f, g). g dvd 1}\<close> (constant \<open>ntru_adv\<close>). A scheme whose keys come from
  a trapdoor generator with a quality check uses the generator's acceptance set; reducing that
  to Def. 1 loses the factor 1 / Pr[check passes], which 2026/021 Lemma 6 does not state.\<close>

definition ntru_real :: "'r::{comm_ring_1,finite} pmf \<Rightarrow> ('r \<times> 'r) set \<Rightarrow> ('r \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "ntru_real chi acc \<A> = do {
     (f, g) \<leftarrow> spmf_of_pmf (cond_pmf (pair_pmf chi chi) acc);
     \<A> (f * (THE g'. g * g' = 1)) }"

definition ntru_rand :: "('r::finite \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "ntru_rand \<A> = do { h \<leftarrow> spmf_of_set UNIV; \<A> h }"

definition ntru_adv_on :: "'r::{comm_ring_1,finite} pmf \<Rightarrow> ('r \<times> 'r) set \<Rightarrow> ('r \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "ntru_adv_on chi acc \<A> = \<bar>spmf (ntru_real chi acc \<A>) True - spmf (ntru_rand \<A>) True\<bar>"

definition ntru_adv :: "'r::{comm_ring_1,finite} pmf \<Rightarrow> ('r \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "ntru_adv chi \<A> = ntru_adv_on chi {(f, g). g dvd 1} \<A>"

text \<open>The form a proof with an abstract trapdoor generator uses: the public part of the
  generator's output against uniform. For a generator that outputs f / g for an accepted
  (f, g), this is \<open>ntru_adv_on\<close> with the acceptance set.\<close>

definition trapdoor_ntru_adv :: "('r::finite \<times> 'tr) spmf \<Rightarrow> ('r \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "trapdoor_ntru_adv gen \<A> = \<bar>spmf (do { (h, T) \<leftarrow> gen; \<A> h }) True - spmf (ntru_rand \<A>) True\<bar>"

subsection \<open>A3. Module-SIS in Hermite normal form (C1 Theorem 2')\<close>

text \<open>Find a nonzero z of norm at most \<open>bound\<close> with [1 | a] z = 0. \<open>nrm\<close> must be the l2 norm of
  centred coefficient vectors over all coordinates; it is a parameter because the coefficient
  embedding of the ring is not fixed here.\<close>

definition msis_game :: "(('r, 'm option) vec \<Rightarrow> real) \<Rightarrow> real
    \<Rightarrow> (('r::{comm_ring_1,finite}, 'm::finite) vec \<Rightarrow> ('r, 'm option) vec spmf) \<Rightarrow> bool spmf" where
  "msis_game nrm bound \<A> = do {
     a \<leftarrow> spmf_of_set UNIV;
     z \<leftarrow> \<A> a;
     return_spmf (z \<noteq> 0 \<and> z $ None + (\<Sum>j\<in>UNIV. a $ j * z $ Some j) = 0 \<and> nrm z \<le> bound) }"

definition msis_adv :: "(('r, 'm option) vec \<Rightarrow> real) \<Rightarrow> real
    \<Rightarrow> (('r::{comm_ring_1,finite}, 'm::finite) vec \<Rightarrow> ('r, 'm option) vec spmf) \<Rightarrow> real" where
  "msis_adv nrm bound \<A> = spmf (msis_game nrm bound \<A>) True"

section \<open>The preimage sampler: an abstract algorithm with a specification\<close>

text \<open>
  For the rank-one identity block [1 | h] of C1. \<open>gen\<close> outputs a public h with a trapdoor;
  \<open>samplepre h T y\<close> outputs (x, p) with x + h p = y. The specification G6 is the
  preimage-sampleable-function property with an explicit error: for a generated (h, T),
  a uniform target with a sampled preimage is \<open>\<epsilon>_smp\<close>-close to a preimage of law D x D with its
  image. It contains
  \<^item> regularity (2026/021 Lemmas 1 and 3; GPV08 Lemma 3.1 and Cor. 2.8): x + h p is nearly
    uniform when the width is at least the Gram-Schmidt norm of the trapdoor times eta
    (Lean: formal-math \<open>eta_le_maxGramSchmidtNorm\<close>, \<open>pr_cosetLaw_coset\<close>; falcon-proof
    \<open>gpv08_lemma31\<close>, \<open>cor2\<close>);
  \<^item> the sampler's correctness (GPV08 Thm 4.1; 2026/021 Lemma 4): given the image, the
    preimage has the coset law (Lean: formal-math \<open>GPV08.theorem_4_1\<close>; falcon-proof \<open>klein\<close>,
    \<open>ffSampling\<close>).
  D is the law of one block: for C1, the image in R_q of the centred Gaussian of width
  sigma'_{p'}. Which generator and sampler meet this with which \<open>\<epsilon>_smp\<close> (Falcon, Mitaka) is a
  paper obligation; ePrint 2026/3113 warns that the specified Falcon sampler already
  approximates the analysed one.
\<close>

locale preimage_sampler =
  fixes gen :: "('r::{comm_ring_1,finite} \<times> 'tr) spmf"
    and samplepre :: "'r \<Rightarrow> 'tr \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) spmf"
    and D :: "'r pmf"
    and \<epsilon>_smp :: real
  assumes eps_smp_nonneg: "0 \<le> \<epsilon>_smp"
    and G6_sample_pre: "(h, T) \<in> set_spmf gen \<Longrightarrow>
      close \<epsilon>_smp
        (do { x \<leftarrow> spmf_of_pmf D; p \<leftarrow> spmf_of_pmf D; return_spmf (x + h * p, x, p) })
        (do { y \<leftarrow> spmf_of_set UNIV; (x, p) \<leftarrow> samplepre h T y; return_spmf (y, x, p) })"


end
