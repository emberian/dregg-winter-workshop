theory C1_Hint_Hop
  imports Lattice_Assumptions.Lattice_Rank1 C1_Hybrid
begin

text \<open>
  The hybrid Hyb4 -> Hyb5 of the secrecy theorem of C1 (pqtr docs/c1/v2/theorem.md): the
  public-key element becomes uniform, by Hint-RLWE.

  The game is \<open>wide_game\<close>, which is \<open>core_game\<close> of theory \<open>C1_Hybrid\<close> with three more degrees
  of freedom: the law \<open>Hs\<close> of the challenge identity block is a parameter (uniform in
  \<open>core_game\<close>; a trapdoored key while the challenge identity is not yet guessed), the challenge
  comes with a value \<open>mu\<close> that the adversary does not see, and the final predicate sees \<open>mu\<close>.
  The order change of \<open>C1_Hybrid\<close> carries over (\<open>wide_hyb4\<close>).

  In the simulated order \<open>rel_sim\<close> the honest parts (s, s') of the long-term secret enter a
  release only through the two hint values c s + y1 and c s' + y0, for c the high part of the
  uniform u, and through the preimage target, which \<open>preimage_target_from_hints\<close> computes from
  the hint values and the public-key element b. Game \<open>g5 False\<close> answers every release that way
  and has b = \<beta> - (a sk + s'k) - v for a uniform v; \<open>g5 True\<close> has v = a s + s' and is
  \<open>wide_game rel_sim\<close>. Their difference is the advantage of the reduction \<open>B5\<close> in the game
  \<open>hint_rlwe.game\<close> of theory \<open>Lattice_Assumptions\<close> with one sample, as many hints as there are
  releases, and the challenge law "high part of a uniform element" (2026/021 Definition 11
  and Fig. 3 with Q2 = 0, m = 1). That game hands out c and not u; the reduction draws u
  uniformly from the fibre of c. It hands out all hints at once; the reduction uses the i-th
  hint for the i-th release.
\<close>

section \<open>Rounds that consume a list\<close>

primrec rounds_list :: "('s \<Rightarrow> 'q spmf) \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> 'r \<Rightarrow> 's) \<Rightarrow> ('q \<Rightarrow> 'h \<Rightarrow> 'r spmf) \<Rightarrow> 'h list \<Rightarrow> 's \<Rightarrow> 's spmf" where
  "rounds_list ask upd ans [] \<sigma> = return_spmf \<sigma>"
| "rounds_list ask upd ans (h # hs) \<sigma> =
     bind_spmf (ask \<sigma>) (\<lambda>q. bind_spmf (ans q h) (\<lambda>r. rounds_list ask upd ans hs (upd \<sigma> q r)))"

text \<open>An oracle that draws a value of a fixed law at each call and answers from it, for n
  rounds, is the same as drawing the n values first.\<close>

lemma rounds_lazy_list:
  "rounds ask upd (\<lambda>q. bind_spmf (spmf_of_pmf P) (\<lambda>h. ans q h)) n \<sigma>
     = bind_spmf (spmf_of_pmf (replicate_pmf n P)) (\<lambda>hs. rounds_list ask upd ans hs \<sigma>)"
proof (induction n arbitrary: \<sigma>)
  case 0
  show ?case by (simp only: rounds.simps replicate_pmf.simps spmf_of_pmf_return_pmf return_bind_spmf rounds_list.simps)
next
  case (Suc n)
  let ?P = "spmf_of_pmf P" and ?L = "spmf_of_pmf (replicate_pmf n P)"
  have rep: "spmf_of_pmf (replicate_pmf (Suc n) P)
      = bind_spmf ?P (\<lambda>h. bind_spmf ?L (\<lambda>hs. return_spmf (h # hs)))"
    by (simp only: replicate_pmf.simps spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf)
  have "rounds ask upd (\<lambda>q. bind_spmf ?P (\<lambda>h. ans q h)) (Suc n) \<sigma>
      = bind_spmf (ask \<sigma>) (\<lambda>q. bind_spmf ?P (\<lambda>h. bind_spmf (ans q h) (\<lambda>r.
          bind_spmf ?L (\<lambda>hs. rounds_list ask upd ans hs (upd \<sigma> q r)))))"
    by (simp only: rounds.simps bind_spmf_assoc Suc.IH)
  also have "\<dots> = bind_spmf ?P (\<lambda>h. bind_spmf ?L (\<lambda>hs. bind_spmf (ask \<sigma>) (\<lambda>q.
          bind_spmf (ans q h) (\<lambda>r. rounds_list ask upd ans hs (upd \<sigma> q r)))))"
    by (simp only: bind_commute_spmf[where q = "?L"], simp only: bind_commute_spmf[where q = "?P"])
  also have "\<dots> = bind_spmf (spmf_of_pmf (replicate_pmf (Suc n) P)) (\<lambda>hs. rounds_list ask upd ans hs \<sigma>)"
    by (simp only: rep bind_spmf_assoc return_bind_spmf rounds_list.simps)
  finally show ?case .
qed

section \<open>Reordering independent draws\<close>

lemma bind_uniform_const: "bind_spmf (spmf_of_set (UNIV :: 'a::finite set)) (\<lambda>_. X) = X"
  by (simp add: bind_spmf_const)

lemma bind_commute4:
  "bind_spmf p (\<lambda>a. bind_spmf q (\<lambda>b. bind_spmf r (\<lambda>c. bind_spmf s (\<lambda>d. F a b c d))))
     = bind_spmf s (\<lambda>d. bind_spmf p (\<lambda>a. bind_spmf r (\<lambda>c. bind_spmf q (\<lambda>b. F a b c d))))"
  by (simp only: bind_commute_spmf[where q = r], simp only: bind_commute_spmf[where q = p],
      simp only: bind_commute_spmf[where q = s])

lemma bind_rotate3:
  "bind_spmf p (\<lambda>a. bind_spmf q (\<lambda>b. bind_spmf r (\<lambda>c. F a b c)))
     = bind_spmf r (\<lambda>c. bind_spmf p (\<lambda>a. bind_spmf q (\<lambda>b. F a b c)))"
  by (simp only: bind_commute_spmf[where q = r])

lemma g5_reorder:
  "bind_spmf Ut (\<lambda>t. bind_spmf Hh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf S1 (\<lambda>s. bind_spmf S2 (\<lambda>s'.
     bind_spmf V (\<lambda>v. bind_spmf (C t h k s s' v) (\<lambda>mc. bind_spmf (HL s s') (\<lambda>hs. F t h k s s' v mc hs))))))))
   = bind_spmf S1 (\<lambda>s. bind_spmf S2 (\<lambda>s'. bind_spmf V (\<lambda>v. bind_spmf (HL s s') (\<lambda>hs.
     bind_spmf Ut (\<lambda>t. bind_spmf Hh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf (C t h k s s' v) (\<lambda>mc.
       F t h k s s' v mc hs))))))))"
proof -
  have inner: "bind_spmf Ut (\<lambda>t. bind_spmf Hh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf (C' t h k) (\<lambda>mc.
        bind_spmf HH (\<lambda>hs. F' t h k mc hs)))))
      = bind_spmf HH (\<lambda>hs. bind_spmf Ut (\<lambda>t. bind_spmf Hh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf (C' t h k) (\<lambda>mc.
          F' t h k mc hs)))))" for C' HH F'
    by (simp only: bind_commute_spmf[where q = HH])
  have "bind_spmf Ut (\<lambda>t. bind_spmf Hh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf S1 (\<lambda>s. bind_spmf S2 (\<lambda>s'.
       bind_spmf V (\<lambda>v. bind_spmf (C t h k s s' v) (\<lambda>mc. bind_spmf (HL s s') (\<lambda>hs. F t h k s s' v mc hs))))))))
     = bind_spmf S1 (\<lambda>s. bind_spmf S2 (\<lambda>s'. bind_spmf V (\<lambda>v.
       bind_spmf Ut (\<lambda>t. bind_spmf Hh (\<lambda>h. bind_spmf (A t h) (\<lambda>k. bind_spmf (C t h k s s' v) (\<lambda>mc.
         bind_spmf (HL s s') (\<lambda>hs. F t h k s s' v mc hs))))))))"
    by (simp only: bind_commute_spmf[where q = V], simp only: bind_commute_spmf[where q = S2],
        simp only: bind_commute_spmf[where q = S1])
  then show ?thesis by (simp only: inner)
qed

section \<open>The wider game\<close>

context c1_core
begin

text \<open>
  As \<open>core_game\<close>, except: the challenge identity block has law \<open>Hs\<close>; \<open>chal\<close> returns a pair
  (mu, ch) of which the adversary absorbs ch; \<open>fin\<close> receives the adversary's final state and
  mu.
\<close>

definition wide_game :: "('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> 'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "wide_game rel Hs A1 chal absorb ask upd fin n =
     spmf_of_set UNIV \<bind> (\<lambda>a. spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar.
     A1 a t hstar \<bind> (\<lambda>k. spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'.
     chal a (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) hstar t \<bind> (\<lambda>mc.
     rounds ask upd (rel a t (fst (fst k) + s) (snd (fst k) + s')) n
        (absorb (snd k) (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) (snd mc)) \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc)))))))))"

lemma core_game_wide:
  "core_game rel A1 chal absorb ask upd fin n
     = wide_game rel (spmf_of_set UNIV) A1 (\<lambda>a b h t. map_spmf (Pair ()) (chal a b h t)) absorb ask upd (\<lambda>\<sigma> _. fin \<sigma>) n"
  unfolding core_game_def wide_game_def
  by (simp only: bind_map_spmf o_def fst_conv snd_conv)

theorem wide_hyb4:
  "\<bar>spmf (wide_game rel_real Hs A1 chal absorb ask upd fin n) True
    - spmf (wide_game rel_sim Hs A1 chal absorb ask upd fin n) True\<bar>
   \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)"
proof -
  have nn: "0 \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)" using eps_conv_nonneg eps_smp_nonneg by simp
  have "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
      (wide_game rel_real Hs A1 chal absorb ask upd fin n) (wide_game rel_sim Hs A1 chal absorb ask upd fin n)"
    unfolding wide_game_def
    by (intro close_bind_pre[OF nn] close_bind_post[OF rounds_hyb4])
  from closeD[OF this, of return_spmf] show ?thesis by simp
qed

section \<open>Releases from hints\<close>

text \<open>The challenge law of the hints: the high part of a uniform element.\<close>

abbreviation chal_law :: "'r pmf" where
  "chal_law \<equiv> map_pmf dec0 (pmf_of_set UNIV)"

text \<open>What one release uses of the honest secret (s, s'): the uniform u, whose high part is
  the challenge c, and the two hint values c s + y1 and c s' + y0.\<close>

definition hint_law :: "'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf" where
  "hint_law s s' = spmf_of_set UNIV \<bind> (\<lambda>u. spmf_of_pmf D_1 \<bind> (\<lambda>y1. spmf_of_pmf D_1 \<bind> (\<lambda>y0.
     return_spmf (u, dec0 u * s + y1, dec0 u * s' + y0))))"

text \<open>
  The answer to a release query q = (p0k, p1k, p3k) from a hint (u, z1, z0), the public-key
  element b and the known parts k = (sk, s'k), for the identity block h with trapdoor T. The
  preimage target is that of \<open>preimage_target_from_hints\<close>, with \<beta> - b - (a sk + s'k) in the
  place of a s + s'. Neither s nor s' occurs.
\<close>

definition ans_at :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'tr \<Rightarrow> 'r \<times> 'r \<times> 'r
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "ans_at a t k b q h T hint =
     spmf_of_pmf D_x \<bind> (\<lambda>x1.
       samplepre h T (t - (known a h q + (snd (snd hint) + a * (fst (snd hint) + x1)
           - (\<beta> - b - (a * fst k + snd k)) * dec0 (fst hint))) - fst hint) \<bind> (\<lambda>xp.
         return_spmf (h, t - fst hint,
           fst q + (snd (snd hint) + fst xp) + snd k * dec0 (fst hint),
           fst (snd q) + (fst (snd hint) + x1) + fst k * dec0 (fst hint),
           snd (snd q) + snd xp)))"

definition ans_hint :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "ans_hint a t k b q hint = gen \<bind> (\<lambda>hT. ans_at a t k b q (fst hT) (snd hT) hint)"

definition rel_hint :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "rel_hint a t k b s s' q = hint_law s s' \<bind> ans_hint a t k b q"

text \<open>With the real public-key element, a release from hints is the simulated release.\<close>

lemma masks_sim_hint:
  assumes b: "b = \<beta> - (a * sk + s'k) - (a * s + s')"
  shows "map_spmf (release t (sk + s) (s'k + s') q h) (masks_sim a t h T (known a h q))
     = hint_law s s' \<bind> ans_at a t (sk, s'k) b q h T"
proof -
  obtain p0k p1k p3k where q: "q = (p0k, p1k, p3k)" by (cases q)
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?Y = "spmf_of_pmf D_1" and ?X = "spmf_of_pmf D_x"
  define kn where "kn = known a h q"
  define B where "B = (\<lambda>u y1 y0 x1.
      samplepre h T (t - (kn + (y0 + a * (y1 + x1))) - u) \<bind> (\<lambda>xp.
        return_spmf (h, t - u, p0k + (y0 + fst xp) + (s'k + s') * dec0 (t - (t - u)),
          p1k + (y1 + x1) + (sk + s) * dec0 (t - (t - u)), p3k + snd xp)))"
  define B' where "B' = (\<lambda>u y1 y0 x1.
      samplepre h T (t - (kn + ((dec0 u * s' + y0) + a * ((dec0 u * s + y1) + x1)
          - (\<beta> - b - (a * sk + s'k)) * dec0 u)) - u) \<bind> (\<lambda>xp.
        return_spmf (h, t - u, p0k + ((dec0 u * s' + y0) + fst xp) + s'k * dec0 u,
          p1k + ((dec0 u * s + y1) + x1) + sk * dec0 u, p3k + snd xp)))"
  have L: "map_spmf (release t (sk + s) (s'k + s') q h) (masks_sim a t h T (known a h q))
      = ?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. ?U \<bind> (\<lambda>u. B u y1 y0 x1))))"
    by (simp add: masks_sim_def B_def kn_def q release_def map_spmf_conv_bind_spmf split_def
        del: bind_spmf_of_pmf)
  have R: "hint_law s s' \<bind> ans_at a t (sk, s'k) b q h T
      = ?U \<bind> (\<lambda>u. ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0. ?X \<bind> (\<lambda>x1. B' u y1 y0 x1))))"
    by (simp add: hint_law_def ans_at_def B'_def kn_def q del: bind_spmf_of_pmf)
  have BB: "B u y1 y0 x1 = B' u y1 y0 x1" for u y1 y0 x1
  proof -
    have tg: "t - (kn + (y0 + a * (y1 + x1))) - u
        = t - (kn + ((dec0 u * s' + y0) + a * ((dec0 u * s + y1) + x1) - (\<beta> - b - (a * sk + s'k)) * dec0 u)) - u"
      unfolding b by (simp add: algebra_simps)
    have o0: "p0k + (y0 + x) + (s'k + s') * dec0 u = p0k + ((dec0 u * s' + y0) + x) + s'k * dec0 u" for x
      by (simp add: algebra_simps)
    have o1: "p1k + (y1 + x1) + (sk + s) * dec0 u = p1k + ((dec0 u * s + y1) + x1) + sk * dec0 u"
      by (simp add: algebra_simps)
    have c: "t - (t - u) = u" by simp
    show ?thesis unfolding B_def B'_def c by (simp only: tg o0 o1)
  qed
  have "?Y \<bind> (\<lambda>y1. ?X \<bind> (\<lambda>x1. ?Y \<bind> (\<lambda>y0. ?U \<bind> (\<lambda>u. B u y1 y0 x1))))
      = ?U \<bind> (\<lambda>u. ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0. ?X \<bind> (\<lambda>x1. B u y1 y0 x1))))"
    by (rule bind_commute4)
  then show ?thesis by (simp only: L R BB)
qed

lemma rel_sim_hint:
  assumes b: "b = \<beta> - (a * sk + s'k) - (a * s + s')"
  shows "rel_sim a t (sk + s) (s'k + s') q = rel_hint a t (sk, s'k) b s s' q"
proof -
  have "rel_sim a t (sk + s) (s'k + s') q
      = gen \<bind> (\<lambda>hT. hint_law s s' \<bind> (\<lambda>hint. ans_at a t (sk, s'k) b q (fst hT) (snd hT) hint))"
    unfolding rel_sim_def
    by (rule bind_spmf_cong[OF refl]) (simp add: split_def masks_sim_hint[OF b])
  also have "\<dots> = hint_law s s' \<bind> (\<lambda>hint. gen \<bind> (\<lambda>hT. ans_at a t (sk, s'k) b q (fst hT) (snd hT) hint))"
    by (rule bind_commute_spmf)
  finally show ?thesis unfolding rel_hint_def ans_hint_def[abs_def] .
qed

section \<open>The game with releases from hints\<close>

text \<open>
  \<open>g5 rl\<close>: the public-key element is b = \<beta> - (a sk + s'k) - v, where v = a s + s' if \<open>rl\<close>
  and v is uniform otherwise; the challenge and the adversary receive that b, and every
  release is \<open>rel_hint\<close> with that b. \<open>g5 True\<close> is \<open>wide_game rel_sim\<close> (lemma \<open>wide_sim_g5\<close>);
  \<open>g5 False\<close> is Hyb5.
\<close>

definition g5 :: "bool \<Rightarrow> 'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "g5 rl Hs A1 chal absorb ask upd fin n =
     spmf_of_set UNIV \<bind> (\<lambda>a. spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar.
     A1 a t hstar \<bind> (\<lambda>k. spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'. spmf_of_set UNIV \<bind> (\<lambda>v.
     chal a (\<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v)) hstar t \<bind> (\<lambda>mc.
     rounds ask upd (rel_hint a t (fst k) (\<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v)) s s') n
        (absorb (snd k) (\<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v)) (snd mc))
       \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc))))))))))"

lemma wide_sim_g5:
  "wide_game rel_sim Hs A1 chal absorb ask upd fin n = g5 True Hs A1 chal absorb ask upd fin n"
proof -
  have pk: "\<beta> - (a * sk + s'k) - (a * s + s') = \<beta> - (a * (sk + s) + (s'k + s'))" for a sk s'k s s' :: 'r
    by (simp add: algebra_simps)
  have rel: "rel_hint a t k (\<beta> - (a * (fst k + s) + (snd k + s'))) s s' = rel_sim a t (fst k + s) (snd k + s')"
    for a t k s s'
  proof (rule ext)
    fix q
    have "rel_sim a t (fst k + s) (snd k + s') q
        = rel_hint a t (fst k, snd k) (\<beta> - (a * (fst k + s) + (snd k + s'))) s s' q"
      by (rule rel_sim_hint) (simp only: pk)
    then show "rel_hint a t k (\<beta> - (a * (fst k + s) + (snd k + s'))) s s' q = rel_sim a t (fst k + s) (snd k + s') q"
      by simp
  qed
  show ?thesis
    unfolding g5_def wide_game_def
    by (simp only: if_True pk rel bind_uniform_const)
qed

section \<open>The reduction to Hint-RLWE\<close>

text \<open>A release from one hint (c, z) of the game: u is redrawn from the fibre of c.\<close>

definition ans_list :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> ('r, unit option) vec
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "ans_list a t k b q cz = spmf_of_set {u. dec0 u = fst cz} \<bind> (\<lambda>u.
     ans_hint a t k b q (u, snd cz $ None, snd cz $ Some ()))"

text \<open>
  \<open>B5\<close> receives (a, v, hints) from the Hint-RLWE game with one sample, where v is a s + s' or
  uniform. It samples t and the challenge identity block, runs the adversary, sets
  b = \<beta> - (a sk + s'k) - v, and answers the i-th release from the i-th hint.
\<close>

definition B5 :: "'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> ('r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf)
    \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf" where
  "B5 Hs A1 chal absorb ask upd fin av vv hs =
     spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 (av $ ()) t hstar \<bind> (\<lambda>k.
     chal (av $ ()) (\<beta> - (av $ () * fst (fst k) + snd (fst k)) - vv $ ()) hstar t \<bind> (\<lambda>mc.
     rounds_list ask upd (ans_list (av $ ()) t (fst k) (\<beta> - (av $ () * fst (fst k) + snd (fst k)) - vv $ ())) hs
        (absorb (snd k) (\<beta> - (av $ () * fst (fst k) + snd (fst k)) - vv $ ()) (snd mc))
       \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc))))))"

text \<open>The pair (high part of u, u) for uniform u, as the game's challenge and a fibre element.\<close>

lemma rel_hint_list:
  "rel_hint a t k b s s' q = spmf_of_pmf (hint_rlwe.hint1 D_1 chal_law s s') \<bind> ans_list a t k b q"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?Y = "spmf_of_pmf D_1"
  define G where "G = ans_hint a t k b q"
  have "spmf_of_pmf (hint_rlwe.hint1 D_1 chal_law s s') \<bind> ans_list a t k b q
      = spmf_of_pmf chal_law \<bind> (\<lambda>c. ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0.
          spmf_of_set {u. dec0 u = c} \<bind> (\<lambda>u. G (u, c * s + y1, c * s' + y0)))))"
    unfolding hint_rlwe.hint1_def ans_list_def G_def[symmetric]
    by (simp only: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf
        fst_conv snd_conv vec2_nth)
  also have "\<dots> = spmf_of_pmf chal_law \<bind> (\<lambda>c. spmf_of_set {u. dec0 u = c} \<bind> (\<lambda>u.
          ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0. G (u, c * s + y1, c * s' + y0)))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_rotate3)
  also have "\<dots> = ?U \<bind> (\<lambda>u. ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0. G (u, dec0 u * s + y1, dec0 u * s' + y0))))"
    by (rule uniform_fibre)
  also have "\<dots> = rel_hint a t k b s s' q"
    unfolding rel_hint_def hint_law_def G_def
    by (simp only: bind_spmf_assoc return_bind_spmf)
  finally show ?thesis by (rule sym)
qed

theorem g5_is_hint_game:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
  shows "g5 rl Hs A1 chal absorb ask upd fin n
     = hint_rlwe.game D_s D_1 chal_law n rl (B5 Hs A1 chal absorb ask upd fin)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?S = "spmf_of_pmf D_s"
  define pk where "pk = (\<lambda>(a :: 'r) (k :: ('r \<times> 'r) \<times> 's) (s :: 'r) (s' :: 'r) (v :: 'r).
      \<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v))"
  define TAIL where "TAIL = (\<lambda>a t (hstar :: 'r) k s s' v mc hs.
      rounds_list ask upd (ans_list a t (fst k) (pk a k s s' v)) hs (absorb (snd k) (pk a k s s' v) (snd mc))
        \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc)))"
  define HL where "HL = (\<lambda>s s'. spmf_of_pmf (replicate_pmf n (hint_rlwe.hint1 D_1 chal_law s s')))"
  have rel: "rel_hint a t k b s s' = (\<lambda>q. spmf_of_pmf (hint_rlwe.hint1 D_1 chal_law s s') \<bind> (\<lambda>h. ans_list a t k b q h))"
    for a t k b s s'
    by (rule ext) (rule rel_hint_list)
  have L: "g5 rl Hs A1 chal absorb ask upd fin n
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. HL s s' \<bind> (\<lambda>hs. TAIL a t hstar k s s' v mc hs)))))))))"
    unfolding g5_def
    by (simp only: rel rounds_lazy_list bind_spmf_assoc TAIL_def HL_def pk_def)
  have R: "hint_rlwe.game D_s D_1 chal_law n rl (B5 Hs A1 chal absorb ask upd fin)
      = ?U \<bind> (\<lambda>a. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v. HL s s' \<bind> (\<lambda>hs.
          ?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. TAIL a t hstar k s s' v mc hs)))))))))"
    by (simp only: hint_rlwe.game_unit B5_def vec1_nth TAIL_def HL_def pk_def)
  have "?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. HL s s' \<bind> (\<lambda>hs. TAIL a t hstar k s s' v mc hs))))))))
      = ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v. HL s s' \<bind> (\<lambda>hs.
          ?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. TAIL a t hstar k s s' v mc hs))))))))" for a
    by (rule g5_reorder)
  then show ?thesis by (simp only: L R)
qed

text \<open>Hyb4 to Hyb5: the two games differ by exactly the Hint-RLWE advantage of \<open>B5\<close>, for every
  law of the challenge identity block.\<close>

theorem hyb5:
  "\<bar>spmf (wide_game rel_sim Hs A1 chal absorb ask upd fin n) True
    - spmf (g5 False Hs A1 chal absorb ask upd fin n) True\<bar>
   = hint_rlwe.adv D_s D_1 chal_law n (B5 Hs A1 chal absorb ask upd fin)"
  by (simp only: wide_sim_g5 g5_is_hint_game hint_rlwe.adv_def)

text \<open>The two hops together: real order to releases from hints with a uniform public-key
  element, for every law of the challenge identity block.\<close>

theorem hyb4_hyb5:
  "\<bar>spmf (wide_game rel_real Hs A1 chal absorb ask upd fin n) True
    - spmf (g5 False Hs A1 chal absorb ask upd fin n) True\<bar>
   \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp) + hint_rlwe.adv D_s D_1 chal_law n (B5 Hs A1 chal absorb ask upd fin)"
  using wide_hyb4[of Hs A1 chal absorb ask upd fin n] hyb5[of Hs A1 chal absorb ask upd fin n]
  by linarith

end

end
