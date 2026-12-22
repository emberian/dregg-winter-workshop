theory C1_Hybrid
  imports Lattice_Assumptions.Lattice_Sampling C1_Algebra
begin

text \<open>
  The hybrid Hyb3 -> Hyb4 of the restated Theorem 1 (pqtr docs/c1/v2/theorem.md): the order
  change. In Hyb3 a release samples the pool masks and derives the syndrome from them. In Hyb4
  it samples the syndrome first, uniformly, then the two hint masks, and obtains the identity
  block last, from the preimage sampler of the trapdoored identity.

  Level of the model. The game is at the level of aggregates, which is what the Shamir
  simulation leaves (theory \<open>C1_Shamir_Sim\<close>): the adversary sees the syndrome w and the release
  (z0, z1, z3) of each pool, and supplies the parts dealt by corrupt dealers. V3S is an ideal
  functionality here: the corrupt dealers' secrets are inputs of the adversary (extraction),
  and the honest dealers' fresh parts have fixed laws and leak nothing else. Each release uses
  a fresh pool and a fresh trapdoored identity; that is the one-release rule of theory
  \<open>C1_Pool\<close> together with the height being part of the identity.

  The adversary is a round machine: \<open>ask\<close> produces the next query from its state, \<open>upd\<close> absorbs
  the answer, for a fixed number of rounds. A release query is the known part
  (p0k, p1k, p3k) of the pool; the answer is (h, w, z0, z1, z3).

  Assumptions, all named and with explicit errors:
  \<^item> \<open>G6_sample_pre\<close> (locale \<open>preimage_sampler\<close>): the sampler's specification, error \<open>\<epsilon>_smp\<close>;
  \<^item> \<open>conv\<close>: the sum of a hint mask (law \<open>D_1\<close>, width sigma~_p) and an identity-block element
    (law \<open>D_x\<close>, width sigma'_{p'}) is \<open>\<epsilon>_conv\<close>-close to a mask (law \<open>D_p\<close>, width sigma'_p). For
    Gaussian laws this is \<open>lattice_facts.G4_convolution\<close> with \<open>\<epsilon>_conv = 8 \<epsilon>\<close> under condition
    (C3), pushed through the coefficient embedding; that derivation is not done here.

  The convolution is used for both masks p0 and p1. theorem.md splits only p0 and passes p1,
  at the larger width sigma'_p, as a Hint-RLWE mask; the Hint-RLWE game (2026/021 Def. 11, and
  \<open>hint_rlwe\<close> in \<open>Lattice_Assumptions\<close>) has one mask law for all coordinates, so p1 is split
  too and the bound has one more \<open>\<epsilon>_conv\<close> per release.
\<close>

section \<open>Round games\<close>

primrec rounds :: "('s \<Rightarrow> 'q spmf) \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> 'r \<Rightarrow> 's) \<Rightarrow> ('q \<Rightarrow> 'r spmf) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's spmf" where
  "rounds ask upd orc 0 \<sigma> = return_spmf \<sigma>"
| "rounds ask upd orc (Suc n) \<sigma> = do { q \<leftarrow> ask \<sigma>; r \<leftarrow> orc q; rounds ask upd orc n (upd \<sigma> q r) }"

text \<open>If every answer of one oracle is \<epsilon>-close to the answer of the other, n rounds are
  n \<epsilon>-close, for every adversary.\<close>

lemma rounds_close:
  assumes eps: "0 \<le> \<epsilon>" and cl: "\<And>q. close \<epsilon> (orc1 q) (orc2 q)"
  shows "close (real n * \<epsilon>) (rounds ask upd orc1 n \<sigma>) (rounds ask upd orc2 n \<sigma>)"
proof (induction n arbitrary: \<sigma>)
  case 0
  show ?case by (simp add: close_refl)
next
  case (Suc n)
  have ne: "0 \<le> real n * \<epsilon>" using eps by simp
  have "close (real n * \<epsilon> + \<epsilon>)
      (ask \<sigma> \<bind> (\<lambda>q. orc1 q \<bind> (\<lambda>r. rounds ask upd orc1 n (upd \<sigma> q r))))
      (ask \<sigma> \<bind> (\<lambda>q. orc2 q \<bind> (\<lambda>r. rounds ask upd orc2 n (upd \<sigma> q r))))"
  proof (rule close_bind_pre)
    show "0 \<le> real n * \<epsilon> + \<epsilon>" using ne eps by simp
    fix q
    have a: "close (real n * \<epsilon>) (orc1 q \<bind> (\<lambda>r. rounds ask upd orc1 n (upd \<sigma> q r)))
        (orc1 q \<bind> (\<lambda>r. rounds ask upd orc2 n (upd \<sigma> q r)))"
      by (rule close_bind_pre[OF ne]) (rule Suc.IH)
    have b: "close \<epsilon> (orc1 q \<bind> (\<lambda>r. rounds ask upd orc2 n (upd \<sigma> q r)))
        (orc2 q \<bind> (\<lambda>r. rounds ask upd orc2 n (upd \<sigma> q r)))"
      by (rule close_bind_post[OF cl])
    show "close (real n * \<epsilon> + \<epsilon>) (orc1 q \<bind> (\<lambda>r. rounds ask upd orc1 n (upd \<sigma> q r)))
        (orc2 q \<bind> (\<lambda>r. rounds ask upd orc2 n (upd \<sigma> q r)))"
      by (rule close_trans[OF a b])
  qed
  then show ?case by (simp add: algebra_simps)
qed

lemma cancel_shift: "(k :: 'a::ab_group_add) + (t - k - u) = t - u"
  by (simp add: algebra_simps)

section \<open>The release oracle, in both orders\<close>

locale c1_core = preimage_sampler gen samplepre D_x \<epsilon>_smp
  for gen :: "('r::{comm_ring_1,finite} \<times> 'tr) spmf"
    and samplepre :: "'r \<Rightarrow> 'tr \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) spmf"
    and D_x :: "'r pmf" and \<epsilon>_smp :: real +
  fixes \<beta> :: 'r and dec0 :: "'r \<Rightarrow> 'r"
    and D_s D_1 D_p :: "'r pmf"
    and \<epsilon>_conv :: real
  assumes eps_conv_nonneg: "0 \<le> \<epsilon>_conv"
    and conv: "close \<epsilon>_conv (spmf_of_pmf (do { y \<leftarrow> D_1; x \<leftarrow> D_x; return_pmf (y + x) })) (spmf_of_pmf D_p)"
begin

text \<open>Hyb3: the masks first; the syndrome is kn + p0 + a p1 + h p3, where kn is the syndrome
  of the known part.\<close>

definition masks_real :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "masks_real a h kn =
     spmf_of_pmf D_p \<bind> (\<lambda>p1. spmf_of_pmf D_p \<bind> (\<lambda>p0. spmf_of_pmf D_x \<bind> (\<lambda>p3.
       return_spmf (kn + (p0 + a * p1) + h * p3, p0, p1, p3))))"

text \<open>Hyb4: the hint masks y0, y1 and the split-off x1; the syndrome t - u for a uniform u that
  nothing else depends on; then the identity block (x, p3) from the preimage sampler, with
  target t - u - (kn + y0 + a (y1 + x1)).\<close>

definition masks_sim :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'tr \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "masks_sim a t h T kn =
     spmf_of_pmf D_1 \<bind> (\<lambda>y1. spmf_of_pmf D_x \<bind> (\<lambda>x1. spmf_of_pmf D_1 \<bind> (\<lambda>y0.
       spmf_of_set UNIV \<bind> (\<lambda>u.
         samplepre h T (t - (kn + (y0 + a * (y1 + x1))) - u) \<bind> (\<lambda>(x, p3).
           return_spmf (t - u, y0 + x, y1 + x1, p3))))))"

text \<open>What the adversary receives, from the syndrome and the masks: S and S' are the long-term
  secrets, known plus honest parts; q is the known part of the pool.\<close>

definition release :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r" where
  "release t S S' q h m = (case q of (p0k, p1k, p3k) \<Rightarrow> case m of (w, p0, p1, p3) \<Rightarrow>
     (h, w, p0k + p0 + S' * dec0 (t - w), p1k + p1 + S * dec0 (t - w), p3k + p3))"

definition known :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r" where
  "known a h q = (case q of (p0k, p1k, p3k) \<Rightarrow> p0k + a * p1k + h * p3k)"

definition rel_real :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "rel_real a t S S' q = gen \<bind> (\<lambda>(h, T). map_spmf (release t S S' q h) (masks_real a h (known a h q)))"

definition rel_sim :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "rel_sim a t S S' q = gen \<bind> (\<lambda>(h, T). map_spmf (release t S S' q h) (masks_sim a t h T (known a h q)))"

text \<open>The released key of the real order satisfies F_id z = t once c1 is added to the first
  block (theorem \<open>key_relation\<close> of \<open>C1_Algebra\<close>), and the same holds in the simulated order,
  because both go through \<open>release\<close> with a syndrome that is consistent with the masks.\<close>

section \<open>The order change for one release\<close>

lemma masks_close:
  assumes hT: "(h, T) \<in> set_spmf gen"
  shows "close (2 * \<epsilon>_conv + \<epsilon>_smp) (masks_real a h kn) (masks_sim a t h T kn)"
proof -
  let ?P = "spmf_of_pmf D_p" and ?X = "spmf_of_pmf D_x" and ?Y = "spmf_of_pmf D_1"
  define CV where "CV = spmf_of_pmf (do { y \<leftarrow> D_1; x \<leftarrow> D_x; return_pmf (y + x) })"
  define R where "R = (\<lambda>p1 p0 p3. return_spmf (kn + (p0 + a * p1) + h * p3, p0, p1, p3))"
  define PSFr where "PSFr = do { x \<leftarrow> ?X; p \<leftarrow> ?X; return_spmf (x + h * p, x, p) }"
  define PSFs where "PSFs = do { y \<leftarrow> spmf_of_set UNIV; (x, p) \<leftarrow> samplepre h T y; return_spmf (y, x, p) }"
  define R2 where "R2 = (\<lambda>y1 x1 y0 (z :: 'r \<times> 'r \<times> 'r). case z of (yy, x, p3) \<Rightarrow>
      return_spmf (kn + (y0 + a * (y1 + x1)) + yy, y0 + x, y1 + x1, p3))"
  have cv: "close \<epsilon>_conv ?P CV" unfolding CV_def by (rule close_sym[OF conv])
  have smp: "close \<epsilon>_smp PSFr PSFs" unfolding PSFr_def PSFs_def by (rule G6_sample_pre[OF hT])
  have M0: "masks_real a h kn = ?P \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3)))"
    by (simp add: masks_real_def R_def)
  have s1: "close \<epsilon>_conv (?P \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))
      (CV \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))"
    by (rule close_bind_post[OF cv])
  have s2: "close \<epsilon>_conv (CV \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))
      (CV \<bind> (\<lambda>p1. CV \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))"
    by (rule close_bind_pre[OF eps_conv_nonneg]) (rule close_bind_post[OF cv])
  have e3: "CV \<bind> (\<lambda>p1. CV \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3)))
      = ?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFr \<bind> R2 y1 x1 y0)))"
  proof -
    have CVb: "CV = ?Y \<bind> (\<lambda>y. ?X \<bind> (\<lambda>x. return_spmf (y + x)))"
      unfolding CV_def by (simp only: spmf_of_pmf_bind spmf_of_pmf_return_pmf bind_spmf_of_pmf)
    show ?thesis
      unfolding CVb R_def R2_def PSFr_def
      by (simp only: bind_spmf_assoc return_bind_spmf prod.case ac_simps)
  qed
  have s2': "close \<epsilon>_conv (CV \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))
      (?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFr \<bind> R2 y1 x1 y0))))"
    using s2 by (simp only: e3)
  have s4: "close \<epsilon>_smp (?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFr \<bind> R2 y1 x1 y0))))
      (?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFs \<bind> R2 y1 x1 y0))))"
    by (intro close_bind_pre[OF eps_smp_nonneg] close_bind_post[OF smp])
  have inner: "PSFs \<bind> R2 y1 x1 y0 = spmf_of_set UNIV \<bind> (\<lambda>u.
      samplepre h T (t - (kn + (y0 + a * (y1 + x1))) - u) \<bind> (\<lambda>(x, p3).
        return_spmf (t - u, y0 + x, y1 + x1, p3)))" for y1 x1 y0
  proof -
    have "PSFs \<bind> R2 y1 x1 y0 = spmf_of_set UNIV \<bind> (\<lambda>yy. samplepre h T yy \<bind> (\<lambda>(x, p3).
        return_spmf (kn + (y0 + a * (y1 + x1)) + yy, y0 + x, y1 + x1, p3)))"
      by (simp add: PSFs_def R2_def split_def)
    also have "\<dots> = spmf_of_set UNIV \<bind> (\<lambda>u.
        samplepre h T (t - (kn + (y0 + a * (y1 + x1))) - u) \<bind> (\<lambda>(x, p3).
          return_spmf (kn + (y0 + a * (y1 + x1)) + (t - (kn + (y0 + a * (y1 + x1))) - u), y0 + x, y1 + x1, p3)))"
      by (rule uniform_shift[where c = "t - (kn + (y0 + a * (y1 + x1)))"])
    also have "\<dots> = spmf_of_set UNIV \<bind> (\<lambda>u.
        samplepre h T (t - (kn + (y0 + a * (y1 + x1))) - u) \<bind> (\<lambda>(x, p3).
          return_spmf (t - u, y0 + x, y1 + x1, p3)))"
      by (simp only: cancel_shift)
    finally show ?thesis .
  qed
  have e5: "?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFs \<bind> R2 y1 x1 y0))) = masks_sim a t h T kn"
    unfolding masks_sim_def by (simp only: inner)
  have s12: "close (\<epsilon>_conv + \<epsilon>_conv) (?P \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))
      (?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFr \<bind> R2 y1 x1 y0))))"
    by (rule close_trans[OF s1 s2'])
  have s124: "close (\<epsilon>_conv + \<epsilon>_conv + \<epsilon>_smp) (?P \<bind> (\<lambda>p1. ?P \<bind> (\<lambda>p0. ?X \<bind> (\<lambda>p3. R p1 p0 p3))))
      (?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. PSFs \<bind> R2 y1 x1 y0))))"
    by (rule close_trans[OF s12 s4])
  have "close (\<epsilon>_conv + \<epsilon>_conv + \<epsilon>_smp) (masks_real a h kn) (masks_sim a t h T kn)"
    using s124 by (simp only: M0 e5)
  then have "close (2 * \<epsilon>_conv + \<epsilon>_smp) (masks_real a h kn) (masks_sim a t h T kn)"
    by (simp only: mult_2)
  then show ?thesis .
qed

theorem release_close: "close (2 * \<epsilon>_conv + \<epsilon>_smp) (rel_real a t S S' q) (rel_sim a t S S' q)"
  unfolding rel_real_def rel_sim_def
proof (rule close_bind_pre)
  show "0 \<le> 2 * \<epsilon>_conv + \<epsilon>_smp" using eps_conv_nonneg eps_smp_nonneg by simp
  fix hT assume "hT \<in> set_spmf gen"
  then show "close (2 * \<epsilon>_conv + \<epsilon>_smp)
      (case hT of (h, T) \<Rightarrow> map_spmf (release t S S' q h) (masks_real a h (known a h q)))
      (case hT of (h, T) \<Rightarrow> map_spmf (release t S S' q h) (masks_sim a t h T (known a h q)))"
    by (cases hT) (auto intro!: close_map masks_close)
qed

section \<open>Hyb3 to Hyb4, for any number of releases\<close>

theorem rounds_hyb4:
  "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
     (rounds ask upd (rel_real a t S S') n \<sigma>) (rounds ask upd (rel_sim a t S S') n \<sigma>)"
proof (rule rounds_close)
  show "0 \<le> 2 * \<epsilon>_conv + \<epsilon>_smp" using eps_conv_nonneg eps_smp_nonneg by simp
  show "close (2 * \<epsilon>_conv + \<epsilon>_smp) (rel_real a t S S' q) (rel_sim a t S S' q)" for q
    by (rule release_close)
qed

text \<open>
  The game around the releases. Public a, t and the challenge identity block hstar are
  uniform. The adversary, given them, names the parts (sk, s'k) of the long-term secret dealt
  by corrupt dealers; the honest parts s, s' have law \<open>D_s\<close>; b = \<beta> - (a (sk + s) + (s'k + s')).
  \<open>chal a b hstar t\<close> is the challenge (for the theorem any function: the real ciphertext or a
  random one), which the adversary receives with b before its first release query; then n
  rounds of releases; then its guess.
\<close>

definition core_game :: "('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'c spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "core_game rel A1 chal absorb ask upd fin n =
     spmf_of_set UNIV \<bind> (\<lambda>a. spmf_of_set UNIV \<bind> (\<lambda>t. spmf_of_set UNIV \<bind> (\<lambda>hstar.
     A1 a t hstar \<bind> (\<lambda>k. spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'.
     chal a (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) hstar t \<bind> (\<lambda>ch.
     rounds ask upd (rel a t (fst (fst k) + s) (snd (fst k) + s')) n
        (absorb (snd k) (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) ch) \<bind> fin)))))))"

theorem core_hyb4:
  "\<bar>spmf (core_game rel_real A1 chal absorb ask upd fin n) True
    - spmf (core_game rel_sim A1 chal absorb ask upd fin n) True\<bar>
   \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)"
proof -
  have nn: "0 \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)" using eps_conv_nonneg eps_smp_nonneg by simp
  have "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
      (core_game rel_real A1 chal absorb ask upd fin n) (core_game rel_sim A1 chal absorb ask upd fin n)"
    unfolding core_game_def
    by (intro close_bind_pre[OF nn] close_bind_post[OF rounds_hyb4])
  from closeD[OF this, of return_spmf] show ?thesis by simp
qed

end

section \<open>The convolution assumption from the closed proposition G4\<close>

text \<open>If the laws are images of centred Gaussians on Z^n under an additive map (the coefficient
  embedding followed by reduction modulo q), assumption \<open>conv\<close> of \<open>c1_core\<close> with
  \<open>\<epsilon>_conv = 8 \<epsilon>\<close> is \<open>lattice_facts.G4_convolution\<close> pushed through the map. The side conditions
  are condition (C3) of theorem.md in the units of \<open>eta_Z\<close>.\<close>

lemma (in lattice_facts) conv_from_G4:
  fixes emb :: "(int, 'n) vec \<Rightarrow> 'r::comm_ring_1" and \<sigma>0 \<sigma>1 \<epsilon> :: real
  assumes add: "\<And>x y. emb (x + y) = emb x + emb y"
    and c: "0 < \<epsilon>" "\<epsilon> \<le> 1/2" "\<sigma>0 \<ge> eta_Z CARD('n) \<epsilon>"
      "sqrt (1 / (1/\<sigma>0\<^sup>2 + 1/\<sigma>1\<^sup>2)) \<ge> eta_Z CARD('n) \<epsilon>"
  shows "close (8 * \<epsilon>)
      (spmf_of_pmf (do { y \<leftarrow> map_pmf emb (dgauss_vec \<sigma>0); x \<leftarrow> map_pmf emb (dgauss_vec \<sigma>1); return_pmf (y + x) }))
      (spmf_of_pmf (map_pmf emb (dgauss_vec (sqrt (\<sigma>0\<^sup>2 + \<sigma>1\<^sup>2)))))"
proof -
  have "close (8 * \<epsilon>)
      (map_spmf emb (spmf_of_pmf (do { x0 \<leftarrow> dgauss_vec \<sigma>0; x1 \<leftarrow> dgauss_vec \<sigma>1; return_pmf (x0 + x1) })))
      (map_spmf emb (spmf_of_pmf (dgauss_vec (sqrt (\<sigma>0\<^sup>2 + \<sigma>1\<^sup>2)) :: (int, 'n) vec pmf)))"
    by (rule close_map[OF G4_convolution[OF c]])
  then show ?thesis by (simp add: map_spmf_of_pmf map_bind_pmf bind_map_pmf add)
qed

end
