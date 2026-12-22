theory C1_Secrecy
  imports C1_Challenge_Hop C1_NTRU_Hop
begin

text \<open>
  The hops of the secrecy theorem of C1 from the scheme's releases to Hyb6 in one bound, and
  the same with RLWE advantages only: the hardness of Hint-RLWE from RLWE enters as one named
  assumption.
\<close>

section \<open>From the scheme's releases to the uniform challenge\<close>

text \<open>
  Left: every identity block uniform (random-oracle outputs), releases in the real order, the
  real challenge. Right: releases from hints, a uniform public-key element, a challenge of
  four uniform elements. In between, in this order: the challenge identity block becomes a
  generated key; the identity blocks of the n releases become generated keys; the order
  change; Hint-RLWE; the challenge identity block becomes uniform again; RLWE.
\<close>

theorem (in c1_core) scheme_to_hyb6:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (wide_game rel_ro (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n) True
    - spmf (g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n) True\<bar>
   \<le> trapdoor_ntru_adv gen (\<lambda>h. wide_game rel_ro (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin n)
     + (\<Sum>i<n. trapdoor_ntru_adv gen (wide_ntru_red (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin n i))
     + real n * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + hint_rlwe.adv D_s D_1 chal_law n (B5 (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin)
     + trapdoor_ntru_adv gen (\<lambda>h. g5 False (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin n)
     + mlwe.adv chi (B6 A1 M post enc absorb ask upd fin n)"
  using wide_hstar_ntru[of rel_ro A1 "chal_real M chi post enc" absorb ask upd fin n]
    wide_ntru[of "map_spmf fst gen" A1 "chal_real M chi post enc" absorb ask upd fin n]
    hyb4_hyb5[of "map_spmf fst gen" A1 "chal_real M chi post enc" absorb ask upd fin n]
    g5_hstar_ntru[of False A1 "chal_real M chi post enc" absorb ask upd fin n]
    hyb6[of A1 M chi post enc absorb ask upd fin n]
  by linarith

section \<open>Hint-RLWE from RLWE, as an assumption\<close>

text \<open>
  \<open>Qn\<close> is the number of hints, which is the number of releases. \<open>chi0\<close> is the law of the secret
  and of the error of the RLWE instance (width \<open>\<sigma>_0\<close>), \<open>K\<close> the reduction, which turns a
  Hint-RLWE distinguisher into a distinguisher of one RLWE sample (a, a s + e): \<open>mlwe\<close> of
  theory \<open>Lattice_Assumptions\<close> at rank one with one sample.
\<close>

locale c1_hint_hard = c1_core gen samplepre D_x \<epsilon>_smp \<beta> dec0 D_s D_1 D_p \<epsilon>_conv
  for gen :: "('r::{comm_ring_1,finite} \<times> 'tr) spmf"
    and samplepre :: "'r \<Rightarrow> 'tr \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) spmf"
    and D_x :: "'r pmf" and \<epsilon>_smp :: real
    and \<beta> :: 'r and dec0 :: "'r \<Rightarrow> 'r"
    and D_s D_1 D_p :: "'r pmf"
    and \<epsilon>_conv :: real +
  fixes Qn :: nat
    and chi0 :: "'r pmf"
    and K :: "(('r, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf)
      \<Rightarrow> (('r, unit) vec, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> bool spmf"
    and \<epsilon>_hint \<delta>_hint :: real
  assumes hint_rlwe_hard:
    \<comment> \<open>ePrint 2023/623 Theorem 1 with d = m = 1 (its proof uses the bound B only through
        the spectral norm, as ePrint 2024/959 Theorem 1 states); theorem.md Lemma H.
        Hypothesis sigma_0 >= sqrt 2 * eta_eps(Z^d) and
        1/sigma_0^2 = 2 (1/sigma_s^2 + B_hint/sigma_1^2); eps_hint is that eps, and delta_hint
        is the probability that the spectral bound B_hint fails\<close>
    "\<And>\<A>. hint_rlwe.adv D_s D_1 (map_pmf dec0 (pmf_of_set UNIV)) Qn \<A>
       \<le> mlwe.adv chi0 (K \<A>) + 4 * \<epsilon>_hint + 2 * \<delta>_hint"
begin

text \<open>Real order to releases from hints with a uniform public-key element, for every law of
  the challenge identity block.\<close>

theorem hyb4_hyb5_rlwe:
  "\<bar>spmf (wide_game rel_real Hs A1 chal absorb ask upd fin Qn) True
    - spmf (g5 False Hs A1 chal absorb ask upd fin Qn) True\<bar>
   \<le> real Qn * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + mlwe.adv chi0 (K (B5 Hs A1 chal absorb ask upd fin)) + 4 * \<epsilon>_hint + 2 * \<delta>_hint"
  using hyb4_hyb5[of Hs A1 chal absorb ask upd fin Qn]
    hint_rlwe_hard[of "B5 Hs A1 chal absorb ask upd fin"]
  by linarith

text \<open>With the challenge hop, for a uniform challenge identity block.\<close>

theorem hyb4_hyb5_hyb6_rlwe:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (wide_game rel_real (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin Qn) True
    - spmf (g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin Qn) True\<bar>
   \<le> real Qn * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + mlwe.adv chi0 (K (B5 (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin))
     + 4 * \<epsilon>_hint + 2 * \<delta>_hint
     + mlwe.adv chi (B6 A1 M post enc absorb ask upd fin Qn)"
  using hyb4_hyb5_hyb6[of A1 M chi post enc absorb ask upd fin Qn]
    hint_rlwe_hard[of "B5 (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin"]
  by linarith

text \<open>From the scheme's releases, as \<open>scheme_to_hyb6\<close>.\<close>

theorem scheme_to_hyb6_rlwe:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (wide_game rel_ro (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin Qn) True
    - spmf (g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin Qn) True\<bar>
   \<le> trapdoor_ntru_adv gen (\<lambda>h. wide_game rel_ro (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin Qn)
     + (\<Sum>i<Qn. trapdoor_ntru_adv gen (wide_ntru_red (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin Qn i))
     + real Qn * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + mlwe.adv chi0 (K (B5 (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin))
     + 4 * \<epsilon>_hint + 2 * \<delta>_hint
     + trapdoor_ntru_adv gen (\<lambda>h. g5 False (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin Qn)
     + mlwe.adv chi (B6 A1 M post enc absorb ask upd fin Qn)"
  using scheme_to_hyb6[of A1 M chi post enc absorb ask upd fin Qn]
    hint_rlwe_hard[of "B5 (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin"]
  by linarith

end

section \<open>An instance: uniform laws\<close>

text \<open>
  Over any finite commutative ring, with the secret and the hint masks uniform: a hint
  c s' + y0 with a uniform mask y0 does not depend on s', so a s + s' is uniform given the
  hints, and every Hint-RLWE advantage is 0. Together with the uniform instance of \<open>c1_core\<close>
  (as in theory \<open>C1_Instances\<close>) this interprets \<open>c1_hint_hard\<close> with both errors 0 and any
  reduction, so its assumption is consistent. It is not the scheme: uniform secrets are not
  short.
\<close>

lemma uniform_pmf_spmf: "spmf_of_pmf (pmf_of_set (UNIV :: 'a::finite set)) = spmf_of_set UNIV"
  by simp

lemma spmf_of_pmf_eqD:
  assumes "spmf_of_pmf p = spmf_of_pmf q"
  shows "p = q"
proof (rule pmf_eqI)
  fix x
  have "spmf (spmf_of_pmf p) x = spmf (spmf_of_pmf q) x" by (simp only: assms)
  then show "pmf p x = pmf q x" by simp
qed

lemma hint1_uniform_mask:
  fixes s s' :: "'r::{comm_ring_1,finite}"
  shows "hint_rlwe.hint1 (pmf_of_set UNIV) \<C> s s' = hint_rlwe.hint1 (pmf_of_set UNIV) \<C> s 0"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)"
  have E: "spmf_of_pmf (hint_rlwe.hint1 (pmf_of_set UNIV) \<C> s x)
      = spmf_of_pmf \<C> \<bind> (\<lambda>c. ?U \<bind> (\<lambda>y1. ?U \<bind> (\<lambda>y0. return_spmf (c, vec2 (c * s + y1) (c * x + y0)))))"
    for x :: 'r
    unfolding hint_rlwe.hint1_def
    by (simp only: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf uniform_pmf_spmf)
  have sh: "?U \<bind> (\<lambda>y0. return_spmf (c, vec2 (c * s + y1) (c * x + y0)))
      = ?U \<bind> (\<lambda>y0. return_spmf (c, vec2 (c * s + y1) y0))" for c y1 x :: 'r
  proof -
    have "?U \<bind> (\<lambda>y0. return_spmf (c, vec2 (c * s + y1) (y0 + c * x)))
        = ?U \<bind> (\<lambda>y0. return_spmf (c, vec2 (c * s + y1) y0))"
      by (rule uniform_plus[where F = "\<lambda>w. return_spmf (c, vec2 (c * s + y1) w)" and c = "c * x"])
    then show ?thesis by (simp only: add.commute[of "c * x"])
  qed
  have "spmf_of_pmf (hint_rlwe.hint1 (pmf_of_set UNIV) \<C> s s')
      = spmf_of_pmf (hint_rlwe.hint1 (pmf_of_set UNIV) \<C> s 0)"
    by (simp only: E sh)
  then show ?thesis by (rule spmf_of_pmf_eqD)
qed

lemma hint_rlwe_uniform_adv:
  fixes \<A> :: "('r::{comm_ring_1,finite}, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf"
  shows "hint_rlwe.adv (pmf_of_set UNIV) (pmf_of_set UNIV) \<C> Q \<A> = 0"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)"
  define HL where "HL = (\<lambda>s :: 'r. spmf_of_pmf (replicate_pmf Q (hint_rlwe.hint1 (pmf_of_set (UNIV :: 'r set)) \<C> s 0)))"
  define G where "G = (\<lambda>(a :: 'r) (s :: 'r) (w :: 'r). HL s \<bind> (\<lambda>hs. \<A> (vec1 a) (vec1 w) hs))"
  have HLeq: "spmf_of_pmf (replicate_pmf Q (hint_rlwe.hint1 (pmf_of_set (UNIV :: 'r set)) \<C> s s')) = HL s" for s s'
    unfolding HL_def by (simp only: hint1_uniform_mask[where s = s and s' = s'])
  have T: "hint_rlwe.game (pmf_of_set UNIV) (pmf_of_set UNIV) \<C> Q True \<A>
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>u :: 'r. G a s (a * s + s')))))"
    by (simp only: hint_rlwe.game_unit uniform_pmf_spmf if_True HLeq G_def)
  have F: "hint_rlwe.game (pmf_of_set UNIV) (pmf_of_set UNIV) \<C> Q False \<A>
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>s' :: 'r. ?U \<bind> (\<lambda>u. G a s u))))"
    by (simp only: hint_rlwe.game_unit uniform_pmf_spmf if_False HLeq G_def)
  have sh: "?U \<bind> (\<lambda>s'. G a s (a * s + s')) = ?U \<bind> (\<lambda>w. G a s w)" for a s
  proof -
    have "?U \<bind> (\<lambda>s'. G a s (s' + a * s)) = ?U \<bind> (\<lambda>w. G a s w)"
      by (rule uniform_plus[where F = "\<lambda>w. G a s w" and c = "a * s"])
    then show ?thesis by (simp only: add.commute[of "a * s"])
  qed
  have "hint_rlwe.game (pmf_of_set UNIV) (pmf_of_set UNIV) \<C> Q True \<A>
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>w. G a s w)))"
    by (simp only: T bind_uniform_const sh)
  also have "\<dots> = hint_rlwe.game (pmf_of_set UNIV) (pmf_of_set UNIV) \<C> Q False \<A>"
    by (simp only: F bind_uniform_const)
  finally show ?thesis by (simp add: hint_rlwe.adv_def)
qed

context
  fixes \<beta> :: "'r::{comm_ring_1,finite}" and dec0 :: "'r \<Rightarrow> 'r"
    and Qn :: nat and chi0 :: "'r pmf"
    and K :: "(('r, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf)
      \<Rightarrow> (('r, unit) vec, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> bool spmf"
begin

interpretation uniform_hard: c1_hint_hard
  "map_spmf (\<lambda>h. (h, ())) (spmf_of_set (UNIV :: 'r set))"
  "\<lambda>h (T :: unit) y. map_spmf (\<lambda>p. (y - h * p, p)) (spmf_of_set (UNIV :: 'r set))"
  "pmf_of_set (UNIV :: 'r set)" 0 \<beta> dec0 "pmf_of_set (UNIV :: 'r set)" "pmf_of_set (UNIV :: 'r set)"
  "pmf_of_set (UNIV :: 'r set)" 0 Qn chi0 K 0 0
proof (unfold_locales, goal_cases)
  case 1
  show ?case by simp
next
  case (2 h T)
  let ?U = "spmf_of_set (UNIV :: 'r set)"
  have "?U \<bind> (\<lambda>x. ?U \<bind> (\<lambda>p. return_spmf (x + h * p, x, p)))
      = ?U \<bind> (\<lambda>p. ?U \<bind> (\<lambda>x. return_spmf (x + h * p, x, p)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = ?U \<bind> (\<lambda>p. ?U \<bind> (\<lambda>y. return_spmf (y, y - h * p, p)))"
  proof (rule bind_spmf_cong[OF refl])
    fix p :: 'r
    have "?U \<bind> (\<lambda>x. return_spmf (x + h * p, x + h * p - h * p, p)) = ?U \<bind> (\<lambda>y. return_spmf (y, y - h * p, p))"
      by (rule uniform_plus[where F = "\<lambda>y. return_spmf (y, y - h * p, p)" and c = "h * p"])
    then show "?U \<bind> (\<lambda>x. return_spmf (x + h * p, x, p)) = ?U \<bind> (\<lambda>y. return_spmf (y, y - h * p, p))"
      by simp
  qed
  also have "\<dots> = ?U \<bind> (\<lambda>y. ?U \<bind> (\<lambda>p. return_spmf (y, y - h * p, p)))"
    by (rule bind_commute_spmf)
  finally have E: "?U \<bind> (\<lambda>x. ?U \<bind> (\<lambda>p. return_spmf (x + h * p, x, p)))
      = ?U \<bind> (\<lambda>y. ?U \<bind> (\<lambda>p. return_spmf (y, y - h * p, p)))" .
  show ?case unfolding uniform_pmf_spmf
    by (rule close_eq) (simp_all add: E map_spmf_conv_bind_spmf)
next
  case 3
  let ?U = "spmf_of_set (UNIV :: 'r set)"
  have "?U \<bind> (\<lambda>y. ?U \<bind> (\<lambda>x. return_spmf (y + x))) = ?U \<bind> (\<lambda>y :: 'r. ?U)"
  proof (rule bind_spmf_cong[OF refl])
    fix y :: 'r
    have "?U \<bind> (\<lambda>x. return_spmf (x + y)) = ?U \<bind> return_spmf"
      by (rule uniform_plus[where F = return_spmf and c = y])
    then show "?U \<bind> (\<lambda>x. return_spmf (y + x)) = ?U" by (simp add: add.commute)
  qed
  then have F: "?U \<bind> (\<lambda>y. ?U \<bind> (\<lambda>x. return_spmf (y + x))) = ?U" by (simp add: bind_spmf_const)
  have G: "spmf_of_pmf (pmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>y. pmf_of_set (UNIV :: 'r set) \<bind> (\<lambda>x. return_pmf (y + x))))
      = ?U \<bind> (\<lambda>y. ?U \<bind> (\<lambda>x. return_spmf (y + x)))"
    by (simp only: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf uniform_pmf_spmf)
  show ?case
    by (rule close_eq) (simp_all only: G F uniform_pmf_spmf order_refl)
next
  case (4 \<A>)
  show ?case by (simp add: hint_rlwe_uniform_adv mlwe.adv_def)
qed

text \<open>So the composed bound there is the two RLWE advantages.\<close>

lemma uniform_hard_bound:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (uniform_hard.wide_game uniform_hard.rel_real (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin Qn) True
    - spmf (uniform_hard.g5 False (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin Qn) True\<bar>
   \<le> mlwe.adv chi0 (K (uniform_hard.B5 (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin))
     + mlwe.adv chi (uniform_hard.B6 A1 M post enc absorb ask upd fin Qn)"
  using uniform_hard.hyb4_hyb5_hyb6_rlwe[of A1 M chi post enc absorb ask upd fin]
  by simp

end

end
