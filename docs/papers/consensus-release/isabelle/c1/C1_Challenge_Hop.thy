theory C1_Challenge_Hop
  imports C1_Hint_Hop
begin

text \<open>
  The hybrid Hyb5 -> Hyb6 of the secrecy theorem of C1 (pqtr docs/c1/v2/theorem.md): the
  challenge becomes independent of the encrypted value, by RLWE with four samples.

  In \<open>g5 False\<close> the values (a, b, hstar, t) are uniform when the challenge identity block
  hstar is, and nothing but the hints depends on the honest secret. The challenge has this
  shape: a value mu of law \<open>M\<close> (a seed, or the message), encryption randomness r and four
  errors of law \<open>chi\<close>, and the adversary receives
  \<open>post mu (a r + e0, b r + e1, hstar r + e2, t r + e3 + enc mu)\<close>. \<open>post\<close> is any function:
  rounding and compression of the four elements, and anything derived from mu, such as a
  symmetric ciphertext under a key derived from mu. The final predicate sees mu.

  The four elements are an instance of \<open>mlwe\<close> of theory \<open>Lattice_Assumptions\<close> at rank one with
  four samples: one secret r, the rows a, b, hstar, t (theorem.md Hyb6, "RLWE with 4
  samples"; the corresponding term of 2026/021 Theorem 2 is its RLWE advantage with 3
  samples). The secret and the errors have one law \<open>chi\<close>, as in \<open>mlwe\<close>. With uniform elements in
  their place the term \<open>enc mu\<close> is absorbed (one-time pad), and the adversary's input is
  \<open>post mu\<close> of four uniform elements.
\<close>

section \<open>The two challenges\<close>

definition chal_real :: "'w pmf \<Rightarrow> 'r pmf \<Rightarrow> ('w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c) \<Rightarrow> ('w \<Rightarrow> 'r)
    \<Rightarrow> 'r::comm_ring_1 \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf" where
  "chal_real M chi post enc a b hstar t =
     spmf_of_pmf M \<bind> (\<lambda>mu. spmf_of_pmf chi \<bind> (\<lambda>r.
     spmf_of_pmf chi \<bind> (\<lambda>e0. spmf_of_pmf chi \<bind> (\<lambda>e1. spmf_of_pmf chi \<bind> (\<lambda>e2. spmf_of_pmf chi \<bind> (\<lambda>e3.
       return_spmf (mu, post mu (a * r + e0, b * r + e1, hstar * r + e2, t * r + e3 + enc mu))))))))"

definition chal_unif :: "'w pmf \<Rightarrow> ('w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c)
    \<Rightarrow> 'r::finite \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf" where
  "chal_unif M post a b hstar t =
     spmf_of_pmf M \<bind> (\<lambda>mu. spmf_of_set UNIV \<bind> (\<lambda>u0. spmf_of_set UNIV \<bind> (\<lambda>u1.
     spmf_of_set UNIV \<bind> (\<lambda>u2. spmf_of_set UNIV \<bind> (\<lambda>u3.
       return_spmf (mu, post mu (u0, u1, u2, u3)))))))"

section \<open>Reordering independent draws\<close>

lemma chal_reorder_real:
  "bind_spmf Ut (\<lambda>t. bind_spmf Uh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf S1 (\<lambda>s. bind_spmf S2 (\<lambda>s'.
     bind_spmf Ub (\<lambda>b. bind_spmf Mm (\<lambda>mu. bind_spmf R (\<lambda>r. bind_spmf E0 (\<lambda>e0. bind_spmf E1 (\<lambda>e1.
     bind_spmf E2 (\<lambda>e2. bind_spmf E3 (\<lambda>e3. F t h k s s' b mu r e0 e1 e2 e3))))))))))))
   = bind_spmf Ub (\<lambda>b. bind_spmf Uh (\<lambda>h. bind_spmf Ut (\<lambda>t. bind_spmf R (\<lambda>r. bind_spmf E0 (\<lambda>e0.
     bind_spmf E1 (\<lambda>e1. bind_spmf E2 (\<lambda>e2. bind_spmf E3 (\<lambda>e3. bind_spmf (A t h) (\<lambda>k. bind_spmf S1 (\<lambda>s.
     bind_spmf S2 (\<lambda>s'. bind_spmf Mm (\<lambda>mu. F t h k s s' b mu r e0 e1 e2 e3))))))))))))"
  by (simp only: bind_commute_spmf[where q = E3], simp only: bind_commute_spmf[where q = E2],
      simp only: bind_commute_spmf[where q = E1], simp only: bind_commute_spmf[where q = E0],
      simp only: bind_commute_spmf[where q = R], simp only: bind_commute_spmf[where q = Ut],
      simp only: bind_commute_spmf[where q = Uh], simp only: bind_commute_spmf[where q = Ub])

lemma chal_reorder_rand:
  "bind_spmf Ut (\<lambda>t. bind_spmf Uh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf S1 (\<lambda>s. bind_spmf S2 (\<lambda>s'.
     bind_spmf Ub (\<lambda>b. bind_spmf Mm (\<lambda>mu. bind_spmf W0 (\<lambda>w0. bind_spmf W1 (\<lambda>w1.
     bind_spmf W2 (\<lambda>w2. bind_spmf W3 (\<lambda>w3. F t h k s s' b mu w0 w1 w2 w3)))))))))))
   = bind_spmf Ub (\<lambda>b. bind_spmf Uh (\<lambda>h. bind_spmf Ut (\<lambda>t. bind_spmf W0 (\<lambda>w0.
     bind_spmf W1 (\<lambda>w1. bind_spmf W2 (\<lambda>w2. bind_spmf W3 (\<lambda>w3. bind_spmf (A t h) (\<lambda>k. bind_spmf S1 (\<lambda>s.
     bind_spmf S2 (\<lambda>s'. bind_spmf Mm (\<lambda>mu. F t h k s s' b mu w0 w1 w2 w3)))))))))))"
  by (simp only: bind_commute_spmf[where q = W3], simp only: bind_commute_spmf[where q = W2],
      simp only: bind_commute_spmf[where q = W1], simp only: bind_commute_spmf[where q = W0],
      simp only: bind_commute_spmf[where q = Ut],
      simp only: bind_commute_spmf[where q = Uh], simp only: bind_commute_spmf[where q = Ub])

section \<open>The reduction to RLWE with four samples\<close>

context c1_core
begin

text \<open>
  \<open>B6\<close> receives a 4 x 1 matrix and a vector of four elements, which are the matrix times r plus
  errors, or uniform. The rows are a, b, hstar, t. It runs the adversary and the releases from
  hints with these, itself drawing the honest secret (which only the hints use), and forms the
  challenge from the vector.
\<close>

definition B6 :: "('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> 'w pmf \<Rightarrow> ('w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c) \<Rightarrow> ('w \<Rightarrow> 'r)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat
    \<Rightarrow> (('r, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf" where
  "B6 A1 M post enc absorb ask upd fin n Am y =
     A1 (Am $ Quad0 $ ()) (Am $ Quad3 $ ()) (Am $ Quad2 $ ()) \<bind> (\<lambda>k.
     spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
     rounds ask upd (rel_hint (Am $ Quad0 $ ()) (Am $ Quad3 $ ()) (fst k) (Am $ Quad1 $ ()) s s') n
        (absorb (snd k) (Am $ Quad1 $ ()) (post mu (y $ Quad0, y $ Quad1, y $ Quad2, y $ Quad3 + enc mu)))
       \<bind> (\<lambda>\<sigma>. fin \<sigma> mu)))))"

theorem g5_chal_real:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c"
  shows "g5 False (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n
     = mlwe.real_game chi (B6 A1 M post enc absorb ask upd fin n)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?S = "spmf_of_pmf D_s" and ?E = "spmf_of_pmf chi"
  define BODY where "BODY = (\<lambda>a t (h :: 'r) k s s' b mu y.
      rounds ask upd (rel_hint a t (fst k) b s s') n (absorb (snd k) b (post mu y)) \<bind> (\<lambda>\<sigma>. fin \<sigma> mu))"
  define T1 where "T1 = (\<lambda>a t h k s s' b. spmf_of_pmf M \<bind> (\<lambda>mu. ?E \<bind> (\<lambda>r.
      ?E \<bind> (\<lambda>e0. ?E \<bind> (\<lambda>e1. ?E \<bind> (\<lambda>e2. ?E \<bind> (\<lambda>e3.
        BODY a t h k s s' b mu (a * r + e0, b * r + e1, h * r + e2, t * r + e3 + enc mu))))))))"
  have L: "g5 False ?U A1 (chal_real M chi post enc) absorb ask upd fin n
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'.
          ?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v))))))))"
    unfolding g5_def chal_real_def
    by (simp only: if_False bind_spmf_assoc return_bind_spmf fst_conv snd_conv T1_def BODY_def)
  have sh: "?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v)) = ?U \<bind> (\<lambda>b. T1 a t h k s s' b)"
    for a t h k s s'
    by (rule uniform_shift[where c = "\<beta> - (a * fst (fst k) + snd (fst k))", symmetric])
  have R: "mlwe.real_game chi (B6 A1 M post enc absorb ask upd fin n)
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?E \<bind> (\<lambda>r.
          ?E \<bind> (\<lambda>e0. ?E \<bind> (\<lambda>e1. ?E \<bind> (\<lambda>e2. ?E \<bind> (\<lambda>e3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (a * r + e0, b * r + e1, h * r + e2, t * r + e3 + enc mu))))))))))))))"
    by (simp only: mlwe.real_game_quad B6_def vec4_nth vec1_nth BODY_def)
  have "?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>b. T1 a t h k s s' b))))))
      = ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?E \<bind> (\<lambda>r.
          ?E \<bind> (\<lambda>e0. ?E \<bind> (\<lambda>e1. ?E \<bind> (\<lambda>e2. ?E \<bind> (\<lambda>e3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (a * r + e0, b * r + e1, h * r + e2, t * r + e3 + enc mu)))))))))))))" for a
    unfolding T1_def by (rule chal_reorder_real)
  then show ?thesis by (simp only: L sh R)
qed

theorem g5_chal_unif:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n
     = mlwe.rand_game (B6 A1 M post enc absorb ask upd fin n)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?S = "spmf_of_pmf D_s"
  define BODY where "BODY = (\<lambda>a t (h :: 'r) k s s' b mu y.
      rounds ask upd (rel_hint a t (fst k) b s s') n (absorb (snd k) b (post mu y)) \<bind> (\<lambda>\<sigma>. fin \<sigma> mu))"
  define T1 where "T1 = (\<lambda>a t h k s s' b. spmf_of_pmf M \<bind> (\<lambda>mu. ?U \<bind> (\<lambda>w0.
      ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3. BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu)))))))"
  have otp: "?U \<bind> (\<lambda>w3. BODY a t h k s s' b mu (w0, w1, w2, w3))
      = ?U \<bind> (\<lambda>w3. BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu))" for a t h k s s' b mu w0 w1 w2
    by (rule uniform_plus[where F = "\<lambda>w. BODY a t h k s s' b mu (w0, w1, w2, w)" and c = "enc mu", symmetric])
  have L: "g5 False ?U A1 (chal_unif M post) absorb ask upd fin n
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'.
          ?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v))))))))"
  proof -
    have "g5 False ?U A1 (chal_unif M post) absorb ask upd fin n
        = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'.
            ?U \<bind> (\<lambda>v. spmf_of_pmf M \<bind> (\<lambda>mu. ?U \<bind> (\<lambda>w0. ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3.
              BODY a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v) mu (w0, w1, w2, w3)))))))))))))"
      unfolding g5_def chal_unif_def
      by (simp only: if_False bind_spmf_assoc return_bind_spmf fst_conv snd_conv BODY_def)
    then show ?thesis by (simp only: otp T1_def)
  qed
  have sh: "?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v)) = ?U \<bind> (\<lambda>b. T1 a t h k s s' b)"
    for a t h k s s'
    by (rule uniform_shift[where c = "\<beta> - (a * fst (fst k) + snd (fst k))", symmetric])
  have R: "mlwe.rand_game (B6 A1 M post enc absorb ask upd fin n)
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>w0.
          ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu)))))))))))))"
    by (simp only: mlwe.rand_game_quad B6_def vec4_nth vec1_nth BODY_def)
  have "?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>b. T1 a t h k s s' b))))))
      = ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>w0.
          ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu))))))))))))" for a
    unfolding T1_def by (rule chal_reorder_rand)
  then show ?thesis by (simp only: L sh R)
qed

text \<open>Hyb5 to Hyb6: the real challenge against the uniform one, in which \<open>enc\<close> does not occur.\<close>

theorem hyb6:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (g5 False (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n) True
    - spmf (g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n) True\<bar>
   = mlwe.adv chi (B6 A1 M post enc absorb ask upd fin n)"
  by (simp only: g5_chal_real g5_chal_unif[where enc = enc] mlwe.adv_def)

section \<open>Hyb3 to Hyb6\<close>

text \<open>
  From the real order of the releases with the real challenge to releases from hints, a
  uniform public-key element and a challenge of four uniform elements, for a uniform
  challenge identity block.
\<close>

theorem hyb4_hyb5_hyb6:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (wide_game rel_real (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n) True
    - spmf (g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n) True\<bar>
   \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + hint_rlwe.adv D_s D_1 chal_law n (B5 (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin)
     + mlwe.adv chi (B6 A1 M post enc absorb ask upd fin n)"
  using hyb4_hyb5[of "spmf_of_set UNIV" A1 "chal_real M chi post enc" absorb ask upd fin n]
    hyb6[of A1 M chi post enc absorb ask upd fin n]
  by linarith

end

end
