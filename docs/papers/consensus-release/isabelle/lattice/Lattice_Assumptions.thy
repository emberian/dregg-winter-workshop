theory Lattice_Assumptions
  imports
    CryptHOL.CryptHOL
    "HOL-Analysis.Finite_Cartesian_Product"
    "HOL-Analysis.Infinite_Sum"
    "HOL-Probability.Product_PMF"
begin

text \<open>
  The lattice assumptions of the consensus-release proofs, in one place, shared by the C1 and
  TSKE sessions. Source of the statements: lanes/L4-crypthol-games/lattice-formalizations.md,
  section 3 (drafts A1, A4, G1, G4, G5), kept as close to those drafts as type checking allows.
  Changes made for type checking are listed at each statement.

    \<^item> Computational assumptions are games. There is no \<open>assumes\<close>: the advantage is a term on
      the right-hand side of a bound.
    \<^item> Statistical facts are closed propositions about defined distributions, collected in the
      locale \<open>lattice_facts\<close>. It can be interpreted exactly when the facts are proved.
    \<^item> The soundness of a projection proof of shortness (ENP24 Lemma 2) is a named assumption
      with an explicit error \<open>\<epsilon>\<close>, locale \<open>projection_proof\<close>.

  Nothing here is proved about lattices.
\<close>

section \<open>Conventions\<close>

text \<open>Statistical distance at most \<open>\<epsilon>\<close>, in the form game hops use.\<close>

definition close :: "real \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool" where
  "close \<epsilon> p q \<longleftrightarrow> (\<forall>D :: 'a \<Rightarrow> bool spmf. \<bar>spmf (p \<bind> D) True - spmf (q \<bind> D) True\<bar> \<le> \<epsilon>)"

text \<open>Standard-deviation normalization: \<open>\<rho>_{\<sigma>,c}(z) = exp(-(z - c)^2 / (2 \<sigma>^2))\<close>.\<close>

definition rho :: "real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real" where
  "rho \<sigma> c z = exp (- (of_int z - c)\<^sup>2 / (2 * \<sigma>\<^sup>2))"

text \<open>\<open>D_{Z,\<sigma>,c}\<close> and \<open>D_{Z^n,\<sigma>}\<close>.\<close>

definition dgauss :: "real \<Rightarrow> real \<Rightarrow> int pmf" where
  "dgauss \<sigma> c = embed_pmf (\<lambda>z. rho \<sigma> c z / (\<Sum>\<^sub>\<infinity>z. rho \<sigma> c z))"

definition dgauss_vec :: "real \<Rightarrow> (int, 'n::finite) vec pmf" where
  "dgauss_vec \<sigma> = map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. dgauss \<sigma> 0))"

text \<open>\<open>\<eta>_\<epsilon>(Z^n)\<close> in units of \<open>\<sigma>\<close>: the least s with \<open>\<rho>_{1/(2 \<pi> s)}(Z^n \ 0) \<le> \<epsilon>\<close>.\<close>

definition eta_Z :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "eta_Z n \<epsilon> = Inf {s. 0 < s \<and>
     (\<Sum>\<^sub>\<infinity>w\<in>{w::int list. length w = n \<and> w \<noteq> replicate n 0}.
        exp (- 2 * pi\<^sup>2 * s\<^sup>2 * (\<Sum>x\<leftarrow>w. (of_int x)\<^sup>2))) \<le> \<epsilon>}"

section \<open>Computational assumptions: the games\<close>

subsection \<open>A1. Module-LWE (decision)\<close>

text \<open>
  Paper (2026/1585 Def. 2; 2026/021 Def. 11 at Q1 = Q2 = 0): distinguish (A, A s + e) from
  (A, u), with A uniform in \<open>R_q^{m \<times> k}\<close>, s from \<open>\<chi>^k\<close>, e from \<open>\<chi>^m\<close>, u uniform.
  \<open>chi\<close> is the law of one ring element, already reduced mod q.
  Change from the draft: the parameter is named \<open>chi\<close> (\<open>\<chi>\<close> is the vector binder).
\<close>

locale mlwe =
  fixes chi :: "'r::{comm_ring_1,finite} pmf"
begin

abbreviation "vecs \<equiv> map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))"

definition real_game :: "((('r,'k::finite) vec,'m::finite) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "real_game \<A> = do { A \<leftarrow> spmf_of_set UNIV; s \<leftarrow> spmf_of_pmf vecs; e \<leftarrow> spmf_of_pmf vecs; \<A> A (A *v s + e) }"

definition rand_game :: "((('r,'k::finite) vec,'m::finite) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "rand_game \<A> = do { A \<leftarrow> spmf_of_set UNIV; u \<leftarrow> spmf_of_set UNIV; \<A> A u }"

definition adv :: "((('r,'k::finite) vec,'m::finite) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "adv \<A> = \<bar>spmf (real_game \<A>) True - spmf (rand_game \<A>) True\<bar>"

end

subsection \<open>A4. Hint-RLWE (the form C1 uses)\<close>

text \<open>
  Paper (2026/021 Def. 11 with Q2 = 0; KLSS23 Def. 7 with d = 1): (a, b, {(c_i, z_i)}_{i<Q}) with
  b = a s_0 + (s_1, ..., s_m) against b uniform, where s is from \<open>D_{\<sigma>_s}^{m+1}\<close>, c_i from the
  challenge law, z_i = c_i s + y_i, y_i from \<open>D_{\<sigma>_1}^{m+1}\<close>. In both worlds the hints are about
  the same s. Change from the draft: the bit is named b (\<open>real\<close> is a constant).
\<close>

locale hint_rlwe =
  fixes D_s D_1 :: "'r::{comm_ring_1,finite} pmf"
    and \<C> :: "'r pmf"
    and Q :: nat
begin

definition hints :: "('r,'m::finite option) vec \<Rightarrow> ('r \<times> ('r,'m option) vec) list spmf" where
  "hints s = spmf_of_pmf (replicate_pmf Q (do {
     c \<leftarrow> \<C>; y \<leftarrow> map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. D_1));
     return_pmf (c, (\<chi> j. c * s $ j) + y) }))"

definition game :: "bool \<Rightarrow> (('r,'m::finite) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> ('r \<times> ('r,'m option) vec) list \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "game b \<A> = do {
     a \<leftarrow> spmf_of_set UNIV;
     s \<leftarrow> spmf_of_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. D_s)));
     u \<leftarrow> spmf_of_set UNIV;
     hs \<leftarrow> hints s;
     \<A> a (if b then (\<chi> j. a $ j * s $ None + s $ Some j) else u) hs }"

definition adv :: "(('r,'m::finite) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> ('r \<times> ('r,'m option) vec) list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "adv \<A> = \<bar>spmf (game True \<A>) True - spmf (game False \<A>) True\<bar>"

end

subsection \<open>Hint-MLWE with a projection hint (the form TSKE uses)\<close>

text \<open>
  Paper statement: ENP24 (2024/959) Definition 3, MatrixHint-MLWE, with Q = 1: distinguish
  (A, [I A] s, M, z) from (A, u, M, z) where s is from D_sk, M from the challenge law, y from
  D_p and z = M s + y with s read as a vector of integers. The paper's s is the pair (s, e)
  here and its [I A] s is A s + e. 2023/623 Definition 7 (Hint-MLWE) is the case where M is
  multiplication by a ring element. The redraw below is in neither paper; the paper's game is
  \<open>plain\<close> in theory \<open>Lattice_Hints\<close>. Not among the drafts of the survey.

  One honest dealer publishes t = A s + e and a projection v = M (s, e) + y, where M is a
  random matrix with entries in {0, 1, -1} acting on the coefficients of (s, e), and y is a
  mask. The game: (A, t, M, v) against (A, u, M, v) with u uniform. In both worlds the hint v
  is about the same (s, e).

  \<open>sec\<close> and \<open>err\<close> are the laws of the vectors s and e. They are arbitrary laws on vectors, so
  each coordinate may have its own width (a product of per-coordinate laws), and so may the
  mask, whose law \<open>mask\<close> is on an arbitrary type. For pqtr-tske both are products of one
  centred binomial. \<open>proj_gen\<close> is the law of M; in the code M is derived by a hash from the
  dealer's own commitment to its shares, so the game sampling it independently is a
  random-oracle step. \<open>hint M s e y\<close> stands for M (s, e) + y. The coefficient embedding is not
  fixed here: \<open>hint\<close> is a parameter. With one column, \<open>M\<close> a list of challenges and \<open>y\<close> a list
  of masks, this is also the shape of A4 with per-coordinate widths.

  The redraw (pqtr-tske before commit 8d88df8; since then the projection matrix is common to
  all dealers and drawn after they commit, a dealer cannot redraw, and the code's game is
  \<open>Lattice_Hints.plain\<close>; \<open>redraw_vs_plain\<close> there relates the two). The code's dealer checked its own projection against the verifier's norm bound and,
  if it fails, commits again with a fresh mask (about 1.2 percent of slots by the crate's own
  estimate). A new commitment gives a new M, so the pair (M, y) is redrawn until \<open>ok v\<close> holds for
  v = \<open>hint M s e y\<close>. The published (M, v) therefore has the law of (M, y) conditioned on
  acceptance, and that law depends on (s, e). The game samples exactly this: \<open>cond_spmf\<close> of the
  product law on the accepting pairs (no output if no pair is accepting for this (s, e)).
  With \<open>ok = (\<lambda>_. True)\<close> it is the game without a redraw. Relating the two games costs a factor
  one over the acceptance probability, or a divergence term; that step is not done here.

  Not modelled: the code stops redrawing after a fixed number of attempts and publishes the last
  one.
\<close>

locale hint_mlwe =
  fixes sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool"
begin

text \<open>The projection matrix and the mask as published: redrawn until the hint is accepted.\<close>

definition accepted :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> ('M \<times> 'y) spmf" where
  "accepted s e = cond_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) {(M, y). ok (hint M s e y)}"

definition game :: "bool \<Rightarrow> ((('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "game b \<A> = do {
     A \<leftarrow> spmf_of_set UNIV;
     s \<leftarrow> spmf_of_pmf sec;
     e \<leftarrow> spmf_of_pmf err;
     u \<leftarrow> spmf_of_set UNIV;
     (M, y) \<leftarrow> accepted s e;
     \<A> A (if b then A *v s + e else u) M (hint M s e y) }"

definition adv :: "((('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "adv \<A> = \<bar>spmf (game True \<A>) True - spmf (game False \<A>) True\<bar>"

end

section \<open>Soundness of a projection proof of shortness\<close>

text \<open>
  Paper statement: ENP24 (2024/959) Lemma 2, "Large Norm Detection" (Lemma 3.2.5 of Nguyen's
  thesis; LNP22 Lemma 2.8/2.9): for a vector s of norm at
  least b and any y, over a random M with 256 rows, the probability that M s + y mod q has norm
  below (1/2) b sqrt(26) is below 2^-128. The lemma is stated there for b at most q / (82 n).

  For pqtr-tske the statement used is the crate's own detection lemma (crate report, section
  "The detection lemma"; research/lemma.py): rows with entries 0 with probability 1/2 and +1,
  -1 with probability 1/4 each, any shift y, reduction mod q with q at least 40 b, and
  Pr[ ||R x + y mod q||^2 <= rho b^2 ] <= 2^-136 at 256 rows and rho = 25.46. Its proof is
  analytic with a numerical supremum; it is not formalized.

  As an assumption: \<open>x\<close> is what the prover committed to before M was drawn (the vector and the
  mask), \<open>short x\<close> says its vector is within the bound to be proved, \<open>accept M x\<close> is the
  verifier's check of the projection, and a commitment that is not short is accepted with
  probability at most \<open>\<epsilon>\<close>.
\<close>

locale projection_proof =
  fixes proj_gen :: "'M pmf"
    and accept :: "'M \<Rightarrow> 'x \<Rightarrow> bool"
    and short :: "'x \<Rightarrow> bool"
    and \<epsilon> :: real
  assumes sound: "\<not> short x \<Longrightarrow> measure_pmf.prob proj_gen {M. accept M x} \<le> \<epsilon>"
    and eps_nonneg: "0 \<le> \<epsilon>"
begin

text \<open>Several commitments, each checked under its own independent projection: is one that is
  not short accepted?\<close>

primrec long_accepted :: "'x list \<Rightarrow> bool pmf" where
  "long_accepted [] = return_pmf False"
| "long_accepted (x # xs) = do {
     M \<leftarrow> proj_gen;
     b \<leftarrow> long_accepted xs;
     return_pmf ((\<not> short x \<and> accept M x) \<or> b) }"

theorem long_accepted_bound: "pmf (long_accepted xs) True \<le> length xs * \<epsilon>"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  let ?P = "pair_pmf proj_gen (long_accepted xs)"
  let ?A = "{M. \<not> short x \<and> accept M x}"
  have e: "long_accepted (x # xs) = map_pmf (\<lambda>(M, b). (\<not> short x \<and> accept M x) \<or> b) ?P"
    by (simp add: pair_pmf_def map_pmf_def bind_assoc_pmf bind_return_pmf)
  have "pmf (long_accepted (x # xs)) True
      = measure_pmf.prob ?P ((\<lambda>(M, b). (\<not> short x \<and> accept M x) \<or> b) -` {True})"
    unfolding e by (rule pmf_map)
  also have "\<dots> \<le> measure_pmf.prob ?P (fst -` ?A \<union> snd -` {True})"
  proof (rule measure_pmf.finite_measure_mono)
    show "(\<lambda>(M, b). (\<not> short x \<and> accept M x) \<or> b) -` {True} \<subseteq> fst -` ?A \<union> snd -` {True}"
    proof
      fix z assume z: "z \<in> (\<lambda>(M, b). (\<not> short x \<and> accept M x) \<or> b) -` {True}"
      obtain M b where e: "z = (M, b)" by (cases z)
      from z have "(\<not> short x \<and> accept M x) \<or> b" unfolding e by simp
      then show "z \<in> fst -` ?A \<union> snd -` {True}" unfolding e by simp
    qed
    show "fst -` ?A \<union> snd -` {True} \<in> sets (measure_pmf ?P)" by simp
  qed
  also have "\<dots> \<le> measure_pmf.prob ?P (fst -` ?A) + measure_pmf.prob ?P (snd -` {True})"
    by (rule measure_Un_le) simp_all
  also have "measure_pmf.prob ?P (fst -` ?A) = measure_pmf.prob proj_gen ?A"
    using measure_map_pmf[of fst ?P ?A] by (simp add: map_fst_pair_pmf)
  also have "measure_pmf.prob ?P (snd -` {True}) = pmf (long_accepted xs) True"
    using measure_map_pmf[of snd ?P "{True}"] by (simp add: map_snd_pair_pmf measure_pmf_single)
  also have "measure_pmf.prob proj_gen ?A \<le> \<epsilon>"
  proof (cases "short x")
    case True
    then show ?thesis using eps_nonneg by simp
  next
    case False
    then show ?thesis using sound[of x] by simp
  qed
  finally have "pmf (long_accepted (x # xs)) True \<le> \<epsilon> + pmf (long_accepted xs) True" by simp
  then show ?case using Cons.IH by (simp add: algebra_simps)
qed

end

text \<open>The assumption is satisfiable: a check that accepts exactly the short commitments.\<close>

interpretation exact_check: projection_proof "return_pmf ()" "\<lambda>_ x. x" "\<lambda>x. x" 0
  by unfold_locales simp_all

section \<open>Statistical facts\<close>

text \<open>
  Closed propositions about the distributions defined above, for one dimension type. The
  parameter \<open>dim\<close> only carries that type. G2, G3 and G6 of the survey (q-ary lattice with a
  trapdoor basis; the sampler's specification) are left to the C1 lane, which fixes the vector
  representation they need.

  Changes from the drafts: \<open>real\<close> coercions written out in G1 and G5.
\<close>

locale lattice_facts =
  fixes dim :: "'n::finite itself"
  assumes G1_eta_bound:  \<comment> \<open>MR07 Lemma 3.3 for \<open>Z^n\<close>\<close>
    "\<And>n \<epsilon>. \<lbrakk>0 < n; 0 < \<epsilon>\<rbrakk> \<Longrightarrow> eta_Z n \<epsilon> \<le> sqrt (ln (2 * real n * (1 + 1/\<epsilon>)) / pi) / sqrt (2 * pi)"
  and G4_convolution:  \<comment> \<open>2026/021 Lemma 5, spherical, on \<open>Z^n\<close>\<close>
    "\<And>(\<sigma>0::real) \<sigma>1 \<epsilon>. \<lbrakk>0 < \<epsilon>; \<epsilon> \<le> 1/2; \<sigma>0 \<ge> eta_Z CARD('n) \<epsilon>;
        sqrt (1 / (1/\<sigma>0\<^sup>2 + 1/\<sigma>1\<^sup>2)) \<ge> eta_Z CARD('n) \<epsilon>\<rbrakk> \<Longrightarrow>
      close (8 * \<epsilon>)
        (spmf_of_pmf (do { x0 \<leftarrow> dgauss_vec \<sigma>0; x1 \<leftarrow> dgauss_vec \<sigma>1; return_pmf (x0 + x1) }))
        (spmf_of_pmf (dgauss_vec (sqrt (\<sigma>0\<^sup>2 + \<sigma>1\<^sup>2)) :: (int,'n) vec pmf))"
  and G5_tail:  \<comment> \<open>2023/623 Lemma 1 = Lyubashevsky 2012 Lemma 4.4, in units of \<open>\<sigma>\<close>\<close>
    "\<And>(\<sigma>::real) t. \<lbrakk>0 < \<sigma>; 0 < t\<rbrakk> \<Longrightarrow>
      measure_pmf.prob (dgauss_vec \<sigma> :: (int,'n) vec pmf) {x. \<exists>i. \<bar>real_of_int (x $ i)\<bar> \<ge> t}
        \<le> 2 * real CARD('n) * exp (- t\<^sup>2 / (2 * \<sigma>\<^sup>2))"

end
