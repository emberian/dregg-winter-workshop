theory C1_Algebra
  imports Main
begin

text \<open>
  The ring identities of C1 v2 (pqtr docs/c1/v2/spec.md, sections 2, 7, 8, 9, 10), over an
  arbitrary commutative ring, and Decomp on centred integer representatives.

  Notation of the specification: A = [1 | a | b] with b = \<beta> - (a s + s'), the identity matrix
  F_id = [1 | a | b | h], the pool masks (p0, p1, p3) with syndrome w = p0 + a p1 + h p3, the
  release (z0, z1, z3) = (p0 + s' c0, p1 + s c0, p3) for (c0, c1) = Decomp(t - w), and the key
  (z0 + c1, z1, c0, z3).
\<close>

section \<open>Decomp on centred representatives\<close>

text \<open>c0 = sgn(c) * floor(|c| / \<beta> + 1/2), c1 = c - \<beta> c0 (ties round away from zero).\<close>

definition decomp0 :: "int \<Rightarrow> int \<Rightarrow> int" where
  "decomp0 \<beta> c = sgn c * ((2 * \<bar>c\<bar> + \<beta>) div (2 * \<beta>))"

definition decomp1 :: "int \<Rightarrow> int \<Rightarrow> int" where
  "decomp1 \<beta> c = c - \<beta> * decomp0 \<beta> c"

text \<open>The bound on c0: the ceiling of (q - 1) / (2 \<beta>), written with integer division.\<close>

definition M_decomp :: "int \<Rightarrow> int \<Rightarrow> int" where
  "M_decomp q \<beta> = (q - 1 + (2 * \<beta> - 1)) div (2 * \<beta>)"

lemma decomp_recompose: "\<beta> * decomp0 \<beta> c + decomp1 \<beta> c = c"
  by (simp add: decomp1_def)

lemma decomp0_cases:
  assumes "0 < \<beta>"
  shows "decomp0 \<beta> c = (if c < 0 then - ((2 * \<bar>c\<bar> + \<beta>) div (2 * \<beta>)) else (2 * \<bar>c\<bar> + \<beta>) div (2 * \<beta>))"
proof (cases "c = 0")
  case True
  have "\<beta> div (2 * \<beta>) = 0" using assms by (simp add: div_pos_pos_trivial)
  then show ?thesis using True by (simp add: decomp0_def)
next
  case False
  then show ?thesis by (auto simp add: decomp0_def sgn_if)
qed

lemma decomp1_bound:
  assumes "0 < \<beta>"
  shows "2 * \<bar>decomp1 \<beta> c\<bar> \<le> \<beta>"
proof -
  define k where "k = (2 * \<bar>c\<bar> + \<beta>) div (2 * \<beta>)"
  define r where "r = (2 * \<bar>c\<bar> + \<beta>) mod (2 * \<beta>)"
  define bk where "bk = \<beta> * k"
  have r: "0 \<le> r" "r < 2 * \<beta>" using assms by (simp_all add: r_def)
  have "2 * \<beta> * k + r = 2 * \<bar>c\<bar> + \<beta>" unfolding k_def r_def by (rule mult_div_mod_eq)
  then have eq: "2 * \<bar>c\<bar> + \<beta> = 2 * bk + r" by (simp add: bk_def mult.assoc)
  have d0: "decomp0 \<beta> c = (if c < 0 then - k else k)"
    using decomp0_cases[OF assms, of c] by (simp add: k_def)
  show ?thesis
  proof (cases "c < 0")
    case True
    then have "decomp1 \<beta> c = c + bk" using d0 by (simp add: decomp1_def bk_def)
    then show ?thesis using eq r True by arith
  next
    case False
    then have "decomp1 \<beta> c = c - bk" using d0 by (simp add: decomp1_def bk_def)
    then show ?thesis using eq r False by arith
  qed
qed

lemma decomp0_bound:
  assumes "0 < \<beta>" and "2 * \<bar>c\<bar> \<le> q - 1"
  shows "\<bar>decomp0 \<beta> c\<bar> \<le> M_decomp q \<beta>"
proof -
  define k where "k = (2 * \<bar>c\<bar> + \<beta>) div (2 * \<beta>)"
  have k0: "0 \<le> k" using assms(1) by (simp add: k_def pos_imp_zdiv_nonneg_iff)
  have "2 * \<bar>c\<bar> + \<beta> \<le> q - 1 + (2 * \<beta> - 1)" using assms by linarith
  then have kM: "k \<le> M_decomp q \<beta>" unfolding k_def M_decomp_def
    by (rule zdiv_mono1) (use assms(1) in simp)
  have "\<bar>decomp0 \<beta> c\<bar> = k" using decomp0_cases[OF assms(1), of c] k0 by (auto simp add: k_def)
  then show ?thesis using kM by simp
qed

text \<open>Ties round away from zero (2026/021 Algorithm 1): at c = \<plusminus>\<beta>/2 the high part is \<plusminus>1.\<close>

lemma decomp0_tie:
  assumes "0 < m"
  shows "decomp0 (2 * m) m = 1" and "decomp0 (2 * m) (- m) = - 1"
proof -
  have a: "\<bar>m\<bar> = m" "\<bar>- m\<bar> = m" using assms by simp_all
  have d: "(2 * m + 2 * m) div (2 * (2 * m)) = 1" using assms by simp
  show "decomp0 (2 * m) m = 1" using assms d by (simp add: decomp0_def a)
  show "decomp0 (2 * m) (- m) = - 1" using assms d by (simp add: decomp0_def a)
qed

section \<open>The key relation\<close>

definition Fid :: "'r::comm_ring_1 \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r" where
  "Fid a b h z = (case z of (z0, z1, c0, z3) \<Rightarrow> z0 + a * z1 + b * c0 + h * z3)"

lemma Fid_simp [simp]: "Fid a b h (z0, z1, c0, z3) = z0 + a * z1 + b * c0 + h * z3"
  by (simp add: Fid_def)

definition pk_b :: "'r::comm_ring_1 \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r" where
  "pk_b \<beta> a s s' = \<beta> - (a * s + s')"

definition syn :: "'r::comm_ring_1 \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r" where
  "syn a h p0 p1 p3 = p0 + a * p1 + h * p3"

text \<open>A (s', s, 1) = \<beta>: the trapdoor relation of 2026/021 Eq. (6).\<close>

lemma trapdoor_relation: "s' + a * s + pk_b \<beta> a s s' = \<beta>"
  by (simp add: pk_b_def algebra_simps)

text \<open>F_id z = t exactly, for the key whose first block absorbs the low part c1.\<close>

theorem key_relation:
  fixes \<beta> a h t s s' p0 p1 p3 c0 c1 :: "'r::comm_ring_1"
  assumes dec: "\<beta> * c0 + c1 = t - syn a h p0 p1 p3"
  shows "Fid a (pk_b \<beta> a s s') h (p0 + s' * c0 + c1, p1 + s * c0, c0, p3) = t"
proof -
  have t: "t = \<beta> * c0 + c1 + syn a h p0 p1 p3" using dec by (simp add: algebra_simps)
  show ?thesis unfolding t by (simp add: pk_b_def syn_def algebra_simps)
qed

text \<open>The combiner recovers the first block from t and the other blocks (spec section 9 step 4):
  it is the combined z0 plus c1, so only (z1, z3) need to be sent.\<close>

theorem first_block_recovered:
  fixes \<beta> a h t s s' p0 p1 p3 c0 c1 :: "'r::comm_ring_1"
  assumes dec: "\<beta> * c0 + c1 = t - syn a h p0 p1 p3"
  shows "t - a * (p1 + s * c0) - pk_b \<beta> a s s' * c0 - h * p3 = (p0 + s' * c0) + c1"
proof -
  have t: "t = \<beta> * c0 + c1 + syn a h p0 p1 p3" using dec by (simp add: algebra_simps)
  show ?thesis unfolding t by (simp add: pk_b_def syn_def algebra_simps)
qed

text \<open>The invariant of the hybrids: if Decomp was applied to t - (w + \<Delta>w) for a wrong
  syndrome w + \<Delta>w, the key of the honest shape satisfies F_id z = t - \<Delta>w, and the recovered
  first block is off by \<Delta>w. In v2 the W-certificate forces \<Delta>w = 0.\<close>

theorem crucial_invariant:
  fixes \<beta> a h t s s' p0 p1 p3 c0 c1 dw :: "'r::comm_ring_1"
  assumes dec: "\<beta> * c0 + c1 = t - (syn a h p0 p1 p3 + dw)"
  shows "Fid a (pk_b \<beta> a s s') h (p0 + s' * c0 + c1, p1 + s * c0, c0, p3) = t - dw"
    and "t - a * (p1 + s * c0) - pk_b \<beta> a s s' * c0 - h * p3 = (p0 + s' * c0) + c1 + dw"
proof -
  have t: "t = \<beta> * c0 + c1 + syn a h p0 p1 p3 + dw" using dec by (simp add: algebra_simps)
  show "Fid a (pk_b \<beta> a s s') h (p0 + s' * c0 + c1, p1 + s * c0, c0, p3) = t - dw"
    unfolding t by (simp add: pk_b_def syn_def algebra_simps)
  show "t - a * (p1 + s * c0) - pk_b \<beta> a s s' * c0 - h * p3 = (p0 + s' * c0) + c1 + dw"
    unfolding t by (simp add: pk_b_def syn_def algebra_simps)
qed

section \<open>Share-level identities\<close>

text \<open>VerParity: with vk_i = s'_i + a s_i and \<omega>_i = p0_i + a p1_i + h p3_i, every honest release
  share satisfies z0_i + a z1_i + h z3_i = \<omega>_i + vk_i c0.\<close>

lemma ver_parity:
  fixes a h c0 :: "'r::comm_ring_1"
  shows "(p0i + s'i * c0) + a * (p1i + si * c0) + h * p3i = syn a h p0i p1i p3i + (s'i + a * si) * c0"
  by (simp add: syn_def algebra_simps)

text \<open>VerParity is not a robustness check: a share shifted by (-a d, d, 0) passes it.\<close>

lemma ver_parity_kernel_shift:
  fixes a h :: "'r::comm_ring_1"
  shows "(z0 - a * d) + a * (z1 + d) + h * z3 = z0 + a * z1 + h * z3"
  by (simp add: algebra_simps)

section \<open>Two releases on one pool (Attack 3) and a pool of known masks\<close>

text \<open>Two releases on the same masks with high parts c0 and c0' differ by the trapdoor times
  c0 - c0'.\<close>

theorem two_releases_leak:
  fixes s s' p0 p1 c0 c0' :: "'r::comm_ring_1"
  shows "(p1 + s * c0) - (p1 + s * c0') = s * (c0 - c0')"
    and "(p0 + s' * c0) - (p0 + s' * c0') = s' * (c0 - c0')"
  by (simp_all add: algebra_simps)

text \<open>When c0 - c0' is a unit, which holds for all but a negligible fraction of pairs over a
  fully splitting ring, the two releases give the whole trapdoor.\<close>

theorem two_releases_give_trapdoor:
  fixes s s' p0 p1 c0 c0' e :: "'r::comm_ring_1"
  assumes unit: "(c0 - c0') * e = 1"
  shows "s = ((p1 + s * c0) - (p1 + s * c0')) * e"
    and "s' = ((p0 + s' * c0) - (p0 + s' * c0')) * e"
proof -
  have "((p1 + s * c0) - (p1 + s * c0')) * e = s * ((c0 - c0') * e)" by (simp add: algebra_simps)
  then show "s = ((p1 + s * c0) - (p1 + s * c0')) * e" using unit by simp
  have "((p0 + s' * c0) - (p0 + s' * c0')) * e = s' * ((c0 - c0') * e)" by (simp add: algebra_simps)
  then show "s' = ((p0 + s' * c0) - (p0 + s' * c0')) * e" using unit by simp
qed

text \<open>The audited defect of the first v2 implementation (cold audit P0-1): if every qualified
  dealer of a pool is corrupt, the adversary knows the mask p1, and one release gives s when c0
  is a unit; s' then follows from the public key.\<close>

theorem known_pool_gives_trapdoor:
  fixes \<beta> a s s' p1 c0 e :: "'r::comm_ring_1"
  assumes unit: "c0 * e = 1"
  shows "s = ((p1 + s * c0) - p1) * e"
    and "s' = \<beta> - pk_b \<beta> a s s' - a * s"
proof -
  have "((p1 + s * c0) - p1) * e = s * (c0 * e)" by (simp add: algebra_simps)
  then show "s = ((p1 + s * c0) - p1) * e" using unit by simp
  show "s' = \<beta> - pk_b \<beta> a s s' - a * s" by (simp add: pk_b_def algebra_simps)
qed

section \<open>The relation behind Theorem 2 (one-message C1')\<close>

text \<open>(*) : the release (z0, z1) and c0 satisfy a relation with the identity-independent
  syndrome w01 = p0 + a p1.\<close>

theorem star_relation:
  fixes \<beta> a s s' p0 p1 c0 :: "'r::comm_ring_1"
  shows "(p0 + s' * c0) + a * (p1 + s * c0) + (pk_b \<beta> a s s' - \<beta>) * c0 = p0 + a * p1"
  by (simp add: pk_b_def algebra_simps)

text \<open>Two openings of one pool with different high parts give a nonzero vector in the kernel of
  [1 | a | b - \<beta>].\<close>

theorem two_openings_kernel:
  fixes \<beta> a s s' p0 p1 c0 c0' :: "'r::comm_ring_1"
  defines "b \<equiv> pk_b \<beta> a s s'"
  shows "((p0 + s' * c0) - (p0 + s' * c0')) + a * ((p1 + s * c0) - (p1 + s * c0')) + (b - \<beta>) * (c0 - c0') = 0"
    and "c0 \<noteq> c0' \<Longrightarrow> c0 - c0' \<noteq> 0"
  by (simp_all add: b_def pk_b_def algebra_simps)

section \<open>Decryption and the simulator's preimage target\<close>

text \<open>For a key with F_id z = t, the decoder's input is the message plus a noise term that is
  bilinear in the encryption randomness and the key.\<close>

theorem dec_noise:
  fixes a b h t r e0 e1 e2 e' m z0 z1 c0 z3 :: "'r::comm_ring_1"
  assumes key: "Fid a b h (z0, z1, c0, z3) = t"
  shows "(t * r + e' + m) - ((a * r + e0) * z1 + (b * r + e1) * c0 + (h * r + e2) * z3)
       = m + (r * z0 + e' - e0 * z1 - e1 * c0 - e2 * z3)"
proof -
  have t: "t = z0 + a * z1 + b * c0 + h * z3" using key by simp
  show ?thesis unfolding t by (simp add: algebra_simps)
qed

text \<open>The preimage target of Hyb4, computed from the Hint-RLWE hints (pt0 + s' c0, p1 + s c0)
  and public values only, equals the target computed from the masks.\<close>

theorem preimage_target_from_hints:
  fixes \<beta> a b bk s s' wf pt0 p1 c0 :: "'r::comm_ring_1"
  assumes b: "b = \<beta> - bk - (a * s + s')"
  shows "wf - ((pt0 + s' * c0) + a * (p1 + s * c0) - (\<beta> - b - bk) * c0) = wf - (pt0 + a * p1)"
  unfolding b by (simp add: algebra_simps)

end
