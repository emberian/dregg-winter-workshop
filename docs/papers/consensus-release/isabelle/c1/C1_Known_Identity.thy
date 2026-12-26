theory C1_Known_Identity
  imports C1_Secrecy
begin

text \<open>
  The hops of the secrecy theorem of C1 for identities that are known in advance.

  In the games of theories \<open>C1_Hybrid\<close> to \<open>C1_Secrecy\<close> a release query is the part of a pool
  that corrupt dealers dealt, and the oracle draws the identity block of the release after the
  query. That is an identity whose hash nobody has evaluated when the pool is dealt. An
  identity that is a function of a height, or any identity string that the adversary fixed and
  hashed beforehand, is not of that kind: its block is known when the long-term key is
  generated and when every pool is dealt, and the corrupt dealers may choose their parts with
  the block in view.

  Here the order is the other one. A table of N identity blocks is drawn first and given to
  the adversary before it names its part of the long-term key. A release query is a pair: the
  index of a table entry and the part of the pool dealt by corrupt dealers. Any entry may be
  named, in any order and more than once (an identity that is given a second pool). The
  challenge identity block is, as before, known to the adversary from the start.

  The chain is the one of \<open>C1_Secrecy.scheme_to_hyb6\<close>, with the same assumptions and the same
  statistical term. Only the count of NTRU advantages changes: one per table entry in place of
  one per release. No term is added for the advance knowledge:
  \<^item> the order change holds for every fixed generated block and every known part
    (\<open>C1_Hybrid.masks_close\<close>), so a known part that depends on the block costs nothing;
  \<^item> the reductions to Hint-RLWE and to RLWE generate the table themselves;
  \<^item> the hybrid over the identity blocks runs over the entries of the table.
\<close>

section \<open>A table of independent draws\<close>

primrec tab :: "'x spmf \<Rightarrow> nat \<Rightarrow> 'x list spmf" where
  "tab P 0 = return_spmf []"
| "tab P (Suc n) = bind_spmf P (\<lambda>x. bind_spmf (tab P n) (\<lambda>xs. return_spmf (x # xs)))"

lemma tab_support:
  assumes "xs \<in> set_spmf (tab P n)"
  shows "length xs = n \<and> set xs \<subseteq> set_spmf P"
  using assms
proof (induction n arbitrary: xs)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain x ys where x: "x \<in> set_spmf P" and ys: "ys \<in> set_spmf (tab P n)"
    and xs: "xs = x # ys"
    by (auto simp add: set_bind_spmf)
  from Suc.IH[OF ys] x show ?case by (auto simp add: xs)
qed

lemma tab_map: "map_spmf (map f) (tab P n) = tab (map_spmf f P) n"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case by (simp add: Suc.IH[symmetric] map_spmf_bind_spmf o_def bind_map_spmf)
qed

text \<open>The last entry instead of the first.\<close>

lemma tab_snoc:
  "bind_spmf (tab P (Suc n)) G = bind_spmf (tab P n) (\<lambda>xs. bind_spmf P (\<lambda>x. G (xs @ [x])))"
proof (induction n arbitrary: G)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "bind_spmf (tab P (Suc (Suc n))) G
      = bind_spmf P (\<lambda>x0. bind_spmf (tab P (Suc n)) (\<lambda>xs. G (x0 # xs)))"
    by (simp only: tab.simps(2)[of P "Suc n"] bind_spmf_assoc return_bind_spmf)
  also have "\<dots> = bind_spmf P (\<lambda>x0. bind_spmf (tab P n) (\<lambda>xs. bind_spmf P (\<lambda>x. G (x0 # (xs @ [x])))))"
    by (simp only: Suc.IH)
  also have "\<dots> = bind_spmf (tab P (Suc n)) (\<lambda>xs. bind_spmf P (\<lambda>x. G (xs @ [x])))"
    by (simp only: tab.simps(2)[of P n] bind_spmf_assoc return_bind_spmf append_Cons)
  finally show ?case .
qed

text \<open>
  A hybrid over the entries. Hybrid i has its first i entries from \<open>PA\<close> and the others from
  \<open>PB\<close>. \<open>tab_red\<close> is the distinguisher for entry i: given x, it draws the entries before i from
  \<open>PA\<close> and the later ones from \<open>PB\<close>.
\<close>

definition tab_hyb :: "'x spmf \<Rightarrow> 'x spmf \<Rightarrow> ('x list \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "tab_hyb PA PB F n i = bind_spmf (tab PA i) (\<lambda>xs. bind_spmf (tab PB (n - i)) (\<lambda>ys. F (xs @ ys)))"

definition tab_red :: "'x spmf \<Rightarrow> 'x spmf \<Rightarrow> ('x list \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'x \<Rightarrow> bool spmf" where
  "tab_red PA PB F n i x =
     bind_spmf (tab PA i) (\<lambda>xs. bind_spmf (tab PB (n - Suc i)) (\<lambda>ys. F (xs @ x # ys)))"

lemma tab_red_A: "bind_spmf PA (tab_red PA PB F n i) = tab_hyb PA PB F n (Suc i)"
proof -
  have "tab_hyb PA PB F n (Suc i)
      = bind_spmf (tab PA i) (\<lambda>xs. bind_spmf PA (\<lambda>x. bind_spmf (tab PB (n - Suc i)) (\<lambda>ys. F ((xs @ [x]) @ ys))))"
    unfolding tab_hyb_def by (rule tab_snoc)
  also have "\<dots> = bind_spmf (tab PA i) (\<lambda>xs. bind_spmf PA (\<lambda>x. bind_spmf (tab PB (n - Suc i)) (\<lambda>ys. F (xs @ x # ys))))"
    by (simp only: append_assoc append_Cons append_Nil)
  also have "\<dots> = bind_spmf PA (\<lambda>x. bind_spmf (tab PA i) (\<lambda>xs. bind_spmf (tab PB (n - Suc i)) (\<lambda>ys. F (xs @ x # ys))))"
    by (rule bind_commute_spmf)
  finally show ?thesis unfolding tab_red_def[abs_def] by (rule sym)
qed

lemma tab_red_B:
  assumes "i < n"
  shows "bind_spmf PB (tab_red PA PB F n i) = tab_hyb PA PB F n i"
proof -
  have e: "n - i = Suc (n - Suc i)" using assms by simp
  have "tab_hyb PA PB F n i
      = bind_spmf (tab PA i) (\<lambda>xs. bind_spmf PB (\<lambda>x. bind_spmf (tab PB (n - Suc i)) (\<lambda>ys. F (xs @ x # ys))))"
    unfolding tab_hyb_def e
    by (simp only: tab.simps(2)[of PB "n - Suc i"] bind_spmf_assoc return_bind_spmf)
  also have "\<dots> = bind_spmf PB (\<lambda>x. bind_spmf (tab PA i) (\<lambda>xs. bind_spmf (tab PB (n - Suc i)) (\<lambda>ys. F (xs @ x # ys))))"
    by (rule bind_commute_spmf)
  finally show ?thesis unfolding tab_red_def[abs_def] by (rule sym)
qed

theorem tab_hybrid:
  "\<bar>spmf (bind_spmf (tab PA n) F) True - spmf (bind_spmf (tab PB n) F) True\<bar>
    \<le> (\<Sum>i<n. \<bar>spmf (bind_spmf PA (tab_red PA PB F n i)) True
              - spmf (bind_spmf PB (tab_red PA PB F n i)) True\<bar>)"
proof -
  define f where "f = (\<lambda>i. spmf (tab_hyb PA PB F n i) True)"
  have fn: "f n = spmf (bind_spmf (tab PA n) F) True"
    unfolding f_def tab_hyb_def
    by (simp only: diff_self_eq_0 tab.simps(1) return_bind_spmf append_Nil2)
  have f0: "f 0 = spmf (bind_spmf (tab PB n) F) True"
    unfolding f_def tab_hyb_def
    by (simp only: diff_zero tab.simps(1) return_bind_spmf append_Nil)
  have step: "\<bar>f (Suc i) - f i\<bar> = \<bar>spmf (bind_spmf PA (tab_red PA PB F n i)) True
      - spmf (bind_spmf PB (tab_red PA PB F n i)) True\<bar>" if "i < n" for i
    by (simp only: f_def tab_red_A tab_red_B[OF that])
  have "\<bar>f n - f 0\<bar> \<le> (\<Sum>i<n. \<bar>f (Suc i) - f i\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>i<n. \<bar>spmf (bind_spmf PA (tab_red PA PB F n i)) True
      - spmf (bind_spmf PB (tab_red PA PB F n i)) True\<bar>)"
    by (rule sum.cong[OF refl]) (simp add: step)
  finally show ?thesis by (simp only: fn f0)
qed

section \<open>An oracle that looks an entry up\<close>

text \<open>A query names an entry of the table by its index. An index outside the table has no
  answer: the game stops there.\<close>

definition on_tab :: "'x list \<Rightarrow> ('q \<Rightarrow> 'x \<Rightarrow> 'y spmf) \<Rightarrow> nat \<times> 'q \<Rightarrow> 'y spmf" where
  "on_tab xs R jq = (if fst jq < length xs then R (snd jq) (xs ! fst jq) else return_pmf None)"

lemma on_tab_map: "on_tab (map f xs) R = on_tab xs (\<lambda>q x. R q (f x))"
  by (rule ext) (simp add: on_tab_def)

lemma on_tab_close:
  assumes "0 \<le> \<epsilon>" and "\<And>x q. x \<in> set xs \<Longrightarrow> close \<epsilon> (R1 q x) (R2 q x)"
  shows "close \<epsilon> (on_tab xs R1 jq) (on_tab xs R2 jq)"
  using assms by (simp add: on_tab_def close_refl)

lemma on_tab_bind:
  "on_tab xs (\<lambda>q x. bind_spmf P (F q x)) jq = bind_spmf P (\<lambda>y. on_tab xs (\<lambda>q x. F q x y) jq)"
  by (simp add: on_tab_def bind_spmf_const)

text \<open>An entry of the table is answered: the oracle stops only outside the table.\<close>

lemma on_tab_entry: "j < length xs \<Longrightarrow> on_tab xs R (j, q) = R q (xs ! j)"
  by (simp add: on_tab_def)

lemma lossless_tab: "lossless_spmf P \<Longrightarrow> lossless_spmf (tab P n)"
  by (induction n) simp_all

section \<open>Reductions that draw a value of their own\<close>

text \<open>A distinguisher that first draws x and then runs \<open>R x\<close> is the mixture over x of the
  distinguishers \<open>R x\<close>, in each of the games used below.\<close>

lemma hint_game_mix:
  fixes R :: "'x \<Rightarrow> ('r::{comm_ring_1,finite}, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf"
  shows "bind_spmf P (\<lambda>x. hint_rlwe.game Ds D1 C Q rl (R x))
     = hint_rlwe.game Ds D1 C Q rl (\<lambda>av vv hs. bind_spmf P (\<lambda>x. R x av vv hs))"
  by (simp only: hint_rlwe.game_unit bind_commute_spmf[where p = P])

lemma mlwe_real_mix:
  fixes R :: "'x \<Rightarrow> (('r::{comm_ring_1,finite}, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf"
  shows "bind_spmf P (\<lambda>x. mlwe.real_game chi (R x)) = mlwe.real_game chi (\<lambda>Am y. bind_spmf P (\<lambda>x. R x Am y))"
  by (simp only: mlwe.real_game_quad bind_commute_spmf[where p = P])

lemma mlwe_rand_mix:
  fixes R :: "'x \<Rightarrow> (('r::{comm_ring_1,finite}, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf"
  shows "bind_spmf P (\<lambda>x. mlwe.rand_game (R x)) = mlwe.rand_game (\<lambda>Am y. bind_spmf P (\<lambda>x. R x Am y))"
  by (simp only: mlwe.rand_game_quad bind_commute_spmf[where p = P])

section \<open>The game\<close>

context c1_core
begin

text \<open>\<open>wide_game\<close> of theory \<open>C1_Hint_Hop\<close> for an oracle with any type of queries and answers.\<close>

definition kn_game :: "('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'q \<Rightarrow> 'y spmf)
    \<Rightarrow> 'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'q spmf)
    \<Rightarrow> ('s \<Rightarrow> 'q \<Rightarrow> 'y \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "kn_game rel Hs A1 chal absorb ask upd fin n =
     spmf_of_set UNIV \<bind> (\<lambda>a. spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar.
     A1 a t hstar \<bind> (\<lambda>k. spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'.
     chal a (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) hstar t \<bind> (\<lambda>mc.
     rounds ask upd (rel a t (fst (fst k) + s) (snd (fst k) + s')) n
        (absorb (snd k) (\<beta> - (a * (fst (fst k) + s) + (snd (fst k) + s'))) (snd mc)) \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc)))))))))"

lemma wide_game_kn: "wide_game rel Hs A1 chal absorb ask upd fin n = kn_game rel Hs A1 chal absorb ask upd fin n"
  by (simp only: wide_game_def kn_game_def)

text \<open>The three release oracles on a table. Real order: the entry is an identity block, and no
  trapdoor is used. Simulated order and releases from hints: the entry is a block with its
  trapdoor.\<close>

definition kn_real :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "kn_real hs a t S S' = on_tab hs (rel_at a t S S')"

definition sim_at :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'tr \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "sim_at a t S S' q hT =
     map_spmf (release t S S' q (fst hT)) (masks_sim a t (fst hT) (snd hT) (known a (fst hT) q))"

definition kn_sim :: "('r \<times> 'tr) list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "kn_sim hTs a t S S' = on_tab hTs (sim_at a t S S')"

definition ansk_at :: "('r \<times> 'tr) list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "ansk_at hTs a t k b jq hint = on_tab hTs (\<lambda>q hT. ans_at a t k b q (fst hT) (snd hT) hint) jq"

definition kn_hint :: "('r \<times> 'tr) list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "kn_hint hTs a t k b s s' jq = hint_law s s' \<bind> ansk_at hTs a t k b jq"

text \<open>
  The game in the real order, for a law \<open>B\<close> of the identity blocks: the uniform law is the
  scheme, in which the blocks are random-oracle outputs. The first stage of the adversary
  receives the whole table together with a, t and the challenge identity block, and names its
  part of the long-term secret after that.
\<close>

definition known_real :: "'r spmf \<Rightarrow> nat \<Rightarrow> 'r spmf \<Rightarrow> ('r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf) \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "known_real B N Hs A1 chal absorb ask upd fin n =
     tab B N \<bind> (\<lambda>hs. kn_game (kn_real hs) Hs (A1 hs) chal absorb ask upd fin n)"

text \<open>For an entry of the table the release is the scheme's release \<open>rel_at\<close> for that block,
  the one of theory \<open>C1_NTRU_Hop\<close>: masks first, syndrome derived from them and from the block.\<close>

lemma kn_real_entry: "j < length hs \<Longrightarrow> kn_real hs a t S S' (j, q) = rel_at a t S S' q (hs ! j)"
  by (simp only: kn_real_def on_tab_entry)

section \<open>The order change\<close>

lemma kn_rounds_hyb4:
  assumes sub: "set hTs \<subseteq> set_spmf gen"
  shows "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
     (rounds ask upd (kn_real (map fst hTs) a t S S') n \<sigma>) (rounds ask upd (kn_sim hTs a t S S') n \<sigma>)"
proof (rule rounds_close)
  show nn: "0 \<le> 2 * \<epsilon>_conv + \<epsilon>_smp" using eps_conv_nonneg eps_smp_nonneg by simp
  fix jq :: "nat \<times> 'r \<times> 'r \<times> 'r"
  have "close (2 * \<epsilon>_conv + \<epsilon>_smp) (on_tab hTs (\<lambda>q hT. rel_at a t S S' q (fst hT)) jq) (on_tab hTs (sim_at a t S S') jq)"
  proof (rule on_tab_close[OF nn])
    fix hT :: "'r \<times> 'tr" and q :: "'r \<times> 'r \<times> 'r"
    assume "hT \<in> set hTs"
    then have "(fst hT, snd hT) \<in> set_spmf gen" using sub by auto
    then show "close (2 * \<epsilon>_conv + \<epsilon>_smp) (rel_at a t S S' q (fst hT)) (sim_at a t S S' q hT)"
      unfolding rel_at_def sim_at_def by (intro close_map masks_close)
  qed
  then show "close (2 * \<epsilon>_conv + \<epsilon>_smp) (kn_real (map fst hTs) a t S S' jq) (kn_sim hTs a t S S' jq)"
    by (simp only: kn_real_def kn_sim_def on_tab_map)
qed

lemma kn_hyb4_close:
  assumes sub: "set hTs \<subseteq> set_spmf gen"
  shows "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
     (kn_game (kn_real (map fst hTs)) Hs A1 chal absorb ask upd fin n)
     (kn_game (kn_sim hTs) Hs A1 chal absorb ask upd fin n)"
proof -
  have nn: "0 \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)" using eps_conv_nonneg eps_smp_nonneg by simp
  show ?thesis
    unfolding kn_game_def
    by (intro close_bind_pre[OF nn] close_bind_post[OF kn_rounds_hyb4[OF sub]])
qed

section \<open>Releases from hints\<close>

lemma kn_sim_hint:
  assumes b: "b = \<beta> - (a * sk + s'k) - (a * s + s')"
  shows "kn_sim hTs a t (sk + s) (s'k + s') = kn_hint hTs a t (sk, s'k) b s s'"
proof (rule ext)
  fix jq :: "nat \<times> 'r \<times> 'r \<times> 'r"
  have e: "sim_at a t (sk + s) (s'k + s') = (\<lambda>q hT. hint_law s s' \<bind> ans_at a t (sk, s'k) b q (fst hT) (snd hT))"
    by (intro ext) (simp only: sim_at_def masks_sim_hint[OF b])
  have "kn_sim hTs a t (sk + s) (s'k + s') jq
      = on_tab hTs (\<lambda>q hT. hint_law s s' \<bind> ans_at a t (sk, s'k) b q (fst hT) (snd hT)) jq"
    by (simp only: kn_sim_def e)
  also have "\<dots> = hint_law s s' \<bind> (\<lambda>hint. on_tab hTs (\<lambda>q hT. ans_at a t (sk, s'k) b q (fst hT) (snd hT) hint) jq)"
    by (rule on_tab_bind)
  also have "\<dots> = kn_hint hTs a t (sk, s'k) b s s' jq"
    by (simp only: kn_hint_def ansk_at_def[abs_def])
  finally show "kn_sim hTs a t (sk + s) (s'k + s') jq = kn_hint hTs a t (sk, s'k) b s s' jq" .
qed

text \<open>\<open>k5 rl\<close> on a table: as \<open>g5\<close> of theory \<open>C1_Hint_Hop\<close>, every release from a hint.\<close>

definition k5 :: "bool \<Rightarrow> ('r \<times> 'tr) list \<Rightarrow> 'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf) \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "k5 rl hTs Hs A1 chal absorb ask upd fin n =
     spmf_of_set UNIV \<bind> (\<lambda>a. spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar.
     A1 a t hstar \<bind> (\<lambda>k. spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'. spmf_of_set UNIV \<bind> (\<lambda>v.
     chal a (\<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v)) hstar t \<bind> (\<lambda>mc.
     rounds ask upd (kn_hint hTs a t (fst k) (\<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v)) s s') n
        (absorb (snd k) (\<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v)) (snd mc))
       \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc))))))))))"

lemma kn_sim_k5:
  "kn_game (kn_sim hTs) Hs A1 chal absorb ask upd fin n = k5 True hTs Hs A1 chal absorb ask upd fin n"
proof -
  have pk: "\<beta> - (a * sk + s'k) - (a * s + s') = \<beta> - (a * (sk + s) + (s'k + s'))" for a sk s'k s s' :: 'r
    by (simp add: algebra_simps)
  have rel: "kn_hint hTs a t k (\<beta> - (a * (fst k + s) + (snd k + s'))) s s' = kn_sim hTs a t (fst k + s) (snd k + s')"
    for a t k s s'
  proof -
    have "kn_sim hTs a t (fst k + s) (snd k + s')
        = kn_hint hTs a t (fst k, snd k) (\<beta> - (a * (fst k + s) + (snd k + s'))) s s'"
      by (rule kn_sim_hint) (simp only: pk)
    then show ?thesis by simp
  qed
  show ?thesis
    unfolding k5_def kn_game_def
    by (simp only: if_True pk rel bind_uniform_const)
qed

text \<open>The game with releases from hints, the table generated with trapdoors.\<close>

definition known5 :: "bool \<Rightarrow> nat \<Rightarrow> 'r spmf \<Rightarrow> ('r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf) \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "known5 rl N Hs A1 chal absorb ask upd fin n =
     tab gen N \<bind> (\<lambda>hTs. k5 rl hTs Hs (A1 (map fst hTs)) chal absorb ask upd fin n)"

text \<open>Real order with generated blocks to releases from hints with the real public-key
  element: the order change, for a table that the adversary has seen.\<close>

theorem known_hyb4:
  "\<bar>spmf (known_real (map_spmf fst gen) N Hs A1 chal absorb ask upd fin n) True
    - spmf (known5 True N Hs A1 chal absorb ask upd fin n) True\<bar>
   \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)"
proof -
  have nn: "0 \<le> real n * (2 * \<epsilon>_conv + \<epsilon>_smp)" using eps_conv_nonneg eps_smp_nonneg by simp
  have L: "known_real (map_spmf fst gen) N Hs A1 chal absorb ask upd fin n
      = tab gen N \<bind> (\<lambda>hTs. kn_game (kn_real (map fst hTs)) Hs (A1 (map fst hTs)) chal absorb ask upd fin n)"
    unfolding known_real_def by (simp only: tab_map[symmetric] bind_map_spmf o_def)
  have R: "known5 True N Hs A1 chal absorb ask upd fin n
      = tab gen N \<bind> (\<lambda>hTs. kn_game (kn_sim hTs) Hs (A1 (map fst hTs)) chal absorb ask upd fin n)"
    unfolding known5_def by (simp only: kn_sim_k5)
  have "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
      (known_real (map_spmf fst gen) N Hs A1 chal absorb ask upd fin n)
      (known5 True N Hs A1 chal absorb ask upd fin n)"
    unfolding L R
  proof (rule close_bind_pre[OF nn])
    fix hTs assume "hTs \<in> set_spmf (tab gen N)"
    then have "set hTs \<subseteq> set_spmf gen" using tab_support by blast
    then show "close (real n * (2 * \<epsilon>_conv + \<epsilon>_smp))
        (kn_game (kn_real (map fst hTs)) Hs (A1 (map fst hTs)) chal absorb ask upd fin n)
        (kn_game (kn_sim hTs) Hs (A1 (map fst hTs)) chal absorb ask upd fin n)"
      by (rule kn_hyb4_close)
  qed
  from closeD[OF this, of return_spmf] show ?thesis by simp
qed

section \<open>The reduction to Hint-RLWE\<close>

definition ansk_list :: "('r \<times> 'tr) list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> ('r, unit option) vec
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) spmf" where
  "ansk_list hTs a t k b jq cz = spmf_of_set {u. dec0 u = fst cz} \<bind> (\<lambda>u.
     ansk_at hTs a t k b jq (u, snd cz $ None, snd cz $ Some ()))"

text \<open>\<open>B5k\<close> is \<open>B5\<close> of theory \<open>C1_Hint_Hop\<close> for a given table; \<open>B5K\<close> generates the table, with
  its trapdoors, before it runs the adversary on the blocks.\<close>

definition B5k :: "('r \<times> 'tr) list \<Rightarrow> 'r spmf \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf) \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf)
    \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf" where
  "B5k hTs Hs A1 chal absorb ask upd fin av vv hs =
     spmf_of_set UNIV \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 (av $ ()) t hstar \<bind> (\<lambda>k.
     chal (av $ ()) (\<beta> - (av $ () * fst (fst k) + snd (fst k)) - vv $ ()) hstar t \<bind> (\<lambda>mc.
     rounds_list ask upd (ansk_list hTs (av $ ()) t (fst k) (\<beta> - (av $ () * fst (fst k) + snd (fst k)) - vv $ ())) hs
        (absorb (snd k) (\<beta> - (av $ () * fst (fst k) + snd (fst k)) - vv $ ()) (snd mc))
       \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc))))))"

definition B5K :: "nat \<Rightarrow> 'r spmf \<Rightarrow> ('r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf) \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf)
    \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf" where
  "B5K N Hs A1 chal absorb ask upd fin av vv hs =
     tab gen N \<bind> (\<lambda>hTs. B5k hTs Hs (A1 (map fst hTs)) chal absorb ask upd fin av vv hs)"

lemma kn_hint_list:
  "kn_hint hTs a t k b s s' jq = spmf_of_pmf (hint_rlwe.hint1 D_1 chal_law s s') \<bind> ansk_list hTs a t k b jq"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?Y = "spmf_of_pmf D_1"
  define G where "G = ansk_at hTs a t k b jq"
  have "spmf_of_pmf (hint_rlwe.hint1 D_1 chal_law s s') \<bind> ansk_list hTs a t k b jq
      = spmf_of_pmf chal_law \<bind> (\<lambda>c. ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0.
          spmf_of_set {u. dec0 u = c} \<bind> (\<lambda>u. G (u, c * s + y1, c * s' + y0)))))"
    unfolding hint_rlwe.hint1_def ansk_list_def G_def[symmetric]
    by (simp only: spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf
        fst_conv snd_conv vec2_nth)
  also have "\<dots> = spmf_of_pmf chal_law \<bind> (\<lambda>c. spmf_of_set {u. dec0 u = c} \<bind> (\<lambda>u.
          ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0. G (u, c * s + y1, c * s' + y0)))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_rotate3)
  also have "\<dots> = ?U \<bind> (\<lambda>u. ?Y \<bind> (\<lambda>y1. ?Y \<bind> (\<lambda>y0. G (u, dec0 u * s + y1, dec0 u * s' + y0))))"
    by (rule uniform_fibre)
  also have "\<dots> = kn_hint hTs a t k b s s' jq"
    unfolding kn_hint_def hint_law_def G_def
    by (simp only: bind_spmf_assoc return_bind_spmf)
  finally show ?thesis by (rule sym)
qed

theorem k5_is_hint_game:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
  shows "k5 rl hTs Hs A1 chal absorb ask upd fin n
     = hint_rlwe.game D_s D_1 chal_law n rl (B5k hTs Hs A1 chal absorb ask upd fin)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?S = "spmf_of_pmf D_s"
  define pk where "pk = (\<lambda>(a :: 'r) (k :: ('r \<times> 'r) \<times> 's) (s :: 'r) (s' :: 'r) (v :: 'r).
      \<beta> - (a * fst (fst k) + snd (fst k)) - (if rl then a * s + s' else v))"
  define TAIL where "TAIL = (\<lambda>a t (hstar :: 'r) k s s' v mc hs.
      rounds_list ask upd (ansk_list hTs a t (fst k) (pk a k s s' v)) hs (absorb (snd k) (pk a k s s' v) (snd mc))
        \<bind> (\<lambda>\<sigma>. fin \<sigma> (fst mc)))"
  define HL where "HL = (\<lambda>s s'. spmf_of_pmf (replicate_pmf n (hint_rlwe.hint1 D_1 chal_law s s')))"
  have rel: "kn_hint hTs a t k b s s' = (\<lambda>jq. spmf_of_pmf (hint_rlwe.hint1 D_1 chal_law s s') \<bind> (\<lambda>h. ansk_list hTs a t k b jq h))"
    for a t k b s s'
    by (rule ext) (rule kn_hint_list)
  have L: "k5 rl hTs Hs A1 chal absorb ask upd fin n
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. HL s s' \<bind> (\<lambda>hs. TAIL a t hstar k s s' v mc hs)))))))))"
    unfolding k5_def
    by (simp only: rel rounds_lazy_list bind_spmf_assoc TAIL_def HL_def pk_def)
  have R: "hint_rlwe.game D_s D_1 chal_law n rl (B5k hTs Hs A1 chal absorb ask upd fin)
      = ?U \<bind> (\<lambda>a. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v. HL s s' \<bind> (\<lambda>hs.
          ?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. TAIL a t hstar k s s' v mc hs)))))))))"
    by (simp only: hint_rlwe.game_unit B5k_def vec1_nth TAIL_def HL_def pk_def)
  have "?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. HL s s' \<bind> (\<lambda>hs. TAIL a t hstar k s s' v mc hs))))))))
      = ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>v. HL s s' \<bind> (\<lambda>hs.
          ?U \<bind> (\<lambda>t. Hs \<bind> (\<lambda>hstar. A1 a t hstar \<bind> (\<lambda>k.
          chal a (pk a k s s' v) hstar t \<bind> (\<lambda>mc. TAIL a t hstar k s s' v mc hs))))))))" for a
    by (rule g5_reorder)
  then show ?thesis by (simp only: L R)
qed

theorem known5_is_hint_game:
  fixes A1 :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
  shows "known5 rl N Hs A1 chal absorb ask upd fin n
     = hint_rlwe.game D_s D_1 chal_law n rl (B5K N Hs A1 chal absorb ask upd fin)"
proof -
  have "known5 rl N Hs A1 chal absorb ask upd fin n
      = tab gen N \<bind> (\<lambda>hTs. hint_rlwe.game D_s D_1 chal_law n rl
          (B5k hTs Hs (A1 (map fst hTs)) chal absorb ask upd fin))"
    unfolding known5_def by (simp only: k5_is_hint_game)
  also have "\<dots> = hint_rlwe.game D_s D_1 chal_law n rl
      (\<lambda>av vv hs. tab gen N \<bind> (\<lambda>hTs. B5k hTs Hs (A1 (map fst hTs)) chal absorb ask upd fin av vv hs))"
    by (rule hint_game_mix)
  finally show ?thesis by (simp only: B5K_def[abs_def])
qed

text \<open>The public-key element becomes uniform: exactly the Hint-RLWE advantage of \<open>B5K\<close>.\<close>

theorem known_hyb5:
  fixes A1 :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
  shows "\<bar>spmf (known5 True N Hs A1 chal absorb ask upd fin n) True
    - spmf (known5 False N Hs A1 chal absorb ask upd fin n) True\<bar>
   = hint_rlwe.adv D_s D_1 chal_law n (B5K N Hs A1 chal absorb ask upd fin)"
  by (simp only: known5_is_hint_game hint_rlwe.adv_def)

section \<open>The reduction to RLWE with four samples\<close>

definition B6k :: "('r \<times> 'tr) list \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> 'w pmf \<Rightarrow> ('w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c) \<Rightarrow> ('w \<Rightarrow> 'r)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat
    \<Rightarrow> (('r, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf" where
  "B6k hTs A1 M post enc absorb ask upd fin n Am y =
     A1 (Am $ Quad0 $ ()) (Am $ Quad3 $ ()) (Am $ Quad2 $ ()) \<bind> (\<lambda>k.
     spmf_of_pmf D_s \<bind> (\<lambda>s. spmf_of_pmf D_s \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
     rounds ask upd (kn_hint hTs (Am $ Quad0 $ ()) (Am $ Quad3 $ ()) (fst k) (Am $ Quad1 $ ()) s s') n
        (absorb (snd k) (Am $ Quad1 $ ()) (post mu (y $ Quad0, y $ Quad1, y $ Quad2, y $ Quad3 + enc mu)))
       \<bind> (\<lambda>\<sigma>. fin \<sigma> mu)))))"

definition B6K :: "nat \<Rightarrow> ('r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf) \<Rightarrow> 'w pmf \<Rightarrow> ('w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c) \<Rightarrow> ('w \<Rightarrow> 'r)
    \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat
    \<Rightarrow> (('r, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf" where
  "B6K N A1 M post enc absorb ask upd fin n Am y =
     tab gen N \<bind> (\<lambda>hTs. B6k hTs (A1 (map fst hTs)) M post enc absorb ask upd fin n Am y)"

theorem k5_chal_real:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c"
  shows "k5 False hTs (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n
     = mlwe.real_game chi (B6k hTs A1 M post enc absorb ask upd fin n)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?S = "spmf_of_pmf D_s" and ?E = "spmf_of_pmf chi"
  define BODY where "BODY = (\<lambda>a t (h :: 'r) k s s' b mu y.
      rounds ask upd (kn_hint hTs a t (fst k) b s s') n (absorb (snd k) b (post mu y)) \<bind> (\<lambda>\<sigma>. fin \<sigma> mu))"
  define T1 where "T1 = (\<lambda>a t h k s s' b. spmf_of_pmf M \<bind> (\<lambda>mu. ?E \<bind> (\<lambda>r.
      ?E \<bind> (\<lambda>e0. ?E \<bind> (\<lambda>e1. ?E \<bind> (\<lambda>e2. ?E \<bind> (\<lambda>e3.
        BODY a t h k s s' b mu (a * r + e0, b * r + e1, h * r + e2, t * r + e3 + enc mu))))))))"
  have L: "k5 False hTs ?U A1 (chal_real M chi post enc) absorb ask upd fin n
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'.
          ?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v))))))))"
    unfolding k5_def chal_real_def
    by (simp only: if_False bind_spmf_assoc return_bind_spmf fst_conv snd_conv T1_def BODY_def)
  have sh: "?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v)) = ?U \<bind> (\<lambda>b. T1 a t h k s s' b)"
    for a t h k s s'
    by (rule uniform_shift[where c = "\<beta> - (a * fst (fst k) + snd (fst k))", symmetric])
  have R: "mlwe.real_game chi (B6k hTs A1 M post enc absorb ask upd fin n)
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?E \<bind> (\<lambda>r.
          ?E \<bind> (\<lambda>e0. ?E \<bind> (\<lambda>e1. ?E \<bind> (\<lambda>e2. ?E \<bind> (\<lambda>e3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (a * r + e0, b * r + e1, h * r + e2, t * r + e3 + enc mu))))))))))))))"
    by (simp only: mlwe.real_game_quad B6k_def vec4_nth vec1_nth BODY_def)
  have "?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>b. T1 a t h k s s' b))))))
      = ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?E \<bind> (\<lambda>r.
          ?E \<bind> (\<lambda>e0. ?E \<bind> (\<lambda>e1. ?E \<bind> (\<lambda>e2. ?E \<bind> (\<lambda>e3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (a * r + e0, b * r + e1, h * r + e2, t * r + e3 + enc mu)))))))))))))" for a
    unfolding T1_def by (rule chal_reorder_real)
  then show ?thesis by (simp only: L sh R)
qed

theorem k5_chal_unif:
  fixes A1 :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "k5 False hTs (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n
     = mlwe.rand_game (B6k hTs A1 M post enc absorb ask upd fin n)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'r set)" and ?S = "spmf_of_pmf D_s"
  define BODY where "BODY = (\<lambda>a t (h :: 'r) k s s' b mu y.
      rounds ask upd (kn_hint hTs a t (fst k) b s s') n (absorb (snd k) b (post mu y)) \<bind> (\<lambda>\<sigma>. fin \<sigma> mu))"
  define T1 where "T1 = (\<lambda>a t h k s s' b. spmf_of_pmf M \<bind> (\<lambda>mu. ?U \<bind> (\<lambda>w0.
      ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3. BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu)))))))"
  have otp: "?U \<bind> (\<lambda>w3. BODY a t h k s s' b mu (w0, w1, w2, w3))
      = ?U \<bind> (\<lambda>w3. BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu))" for a t h k s s' b mu w0 w1 w2
    by (rule uniform_plus[where F = "\<lambda>w. BODY a t h k s s' b mu (w0, w1, w2, w)" and c = "enc mu", symmetric])
  have L: "k5 False hTs ?U A1 (chal_unif M post) absorb ask upd fin n
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'.
          ?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v))))))))"
  proof -
    have "k5 False hTs ?U A1 (chal_unif M post) absorb ask upd fin n
        = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'.
            ?U \<bind> (\<lambda>v. spmf_of_pmf M \<bind> (\<lambda>mu. ?U \<bind> (\<lambda>w0. ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3.
              BODY a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v) mu (w0, w1, w2, w3)))))))))))))"
      unfolding k5_def chal_unif_def
      by (simp only: if_False bind_spmf_assoc return_bind_spmf fst_conv snd_conv BODY_def)
    then show ?thesis by (simp only: otp T1_def)
  qed
  have sh: "?U \<bind> (\<lambda>v. T1 a t h k s s' (\<beta> - (a * fst (fst k) + snd (fst k)) - v)) = ?U \<bind> (\<lambda>b. T1 a t h k s s' b)"
    for a t h k s s'
    by (rule uniform_shift[where c = "\<beta> - (a * fst (fst k) + snd (fst k))", symmetric])
  have R: "mlwe.rand_game (B6k hTs A1 M post enc absorb ask upd fin n)
      = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>w0.
          ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu)))))))))))))"
    by (simp only: mlwe.rand_game_quad B6k_def vec4_nth vec1_nth BODY_def)
  have "?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>h. A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>b. T1 a t h k s s' b))))))
      = ?U \<bind> (\<lambda>b. ?U \<bind> (\<lambda>h. ?U \<bind> (\<lambda>t. ?U \<bind> (\<lambda>w0.
          ?U \<bind> (\<lambda>w1. ?U \<bind> (\<lambda>w2. ?U \<bind> (\<lambda>w3.
          A1 a t h \<bind> (\<lambda>k. ?S \<bind> (\<lambda>s. ?S \<bind> (\<lambda>s'. spmf_of_pmf M \<bind> (\<lambda>mu.
            BODY a t h k s s' b mu (w0, w1, w2, w3 + enc mu))))))))))))" for a
    unfolding T1_def by (rule chal_reorder_rand)
  then show ?thesis by (simp only: L sh R)
qed

text \<open>The real challenge against the uniform one, in which \<open>enc\<close> does not occur: exactly the
  four-sample RLWE advantage of \<open>B6K\<close>.\<close>

theorem known_hyb6:
  fixes A1 :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (known5 False N (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n) True
    - spmf (known5 False N (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n) True\<bar>
   = mlwe.adv chi (B6K N A1 M post enc absorb ask upd fin n)"
proof -
  have re: "known5 False N (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n
      = mlwe.real_game chi (B6K N A1 M post enc absorb ask upd fin n)"
  proof -
    have "known5 False N (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n
        = tab gen N \<bind> (\<lambda>hTs. mlwe.real_game chi (B6k hTs (A1 (map fst hTs)) M post enc absorb ask upd fin n))"
      unfolding known5_def by (simp only: k5_chal_real)
    also have "\<dots> = mlwe.real_game chi
        (\<lambda>Am y. tab gen N \<bind> (\<lambda>hTs. B6k hTs (A1 (map fst hTs)) M post enc absorb ask upd fin n Am y))"
      by (rule mlwe_real_mix)
    finally show ?thesis by (simp only: B6K_def[abs_def])
  qed
  have ra: "known5 False N (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n
      = mlwe.rand_game (B6K N A1 M post enc absorb ask upd fin n)"
  proof -
    have "known5 False N (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n
        = tab gen N \<bind> (\<lambda>hTs. mlwe.rand_game (B6k hTs (A1 (map fst hTs)) M post enc absorb ask upd fin n))"
      unfolding known5_def by (simp only: k5_chal_unif[where enc = enc])
    also have "\<dots> = mlwe.rand_game
        (\<lambda>Am y. tab gen N \<bind> (\<lambda>hTs. B6k hTs (A1 (map fst hTs)) M post enc absorb ask upd fin n Am y))"
      by (rule mlwe_rand_mix)
    finally show ?thesis by (simp only: B6K_def[abs_def])
  qed
  show ?thesis by (simp only: re ra mlwe.adv_def)
qed

section \<open>The identity blocks\<close>

text \<open>The blocks of the table: uniform in the scheme, generated keys in the proof. One
  \<open>trapdoor_ntru_adv\<close> per entry; the distinguisher for entry i is the game itself with the
  entries before i generated and the later ones uniform.\<close>

definition known_ntru_red :: "nat \<Rightarrow> 'r spmf \<Rightarrow> ('r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf)
    \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('w \<times> 'c) spmf) \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'c \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> (nat \<times> 'r \<times> 'r \<times> 'r) spmf)
    \<Rightarrow> ('s \<Rightarrow> nat \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> 'r \<Rightarrow> bool spmf" where
  "known_ntru_red N Hs A1 chal absorb ask upd fin n i =
     tab_red (map_spmf fst gen) (spmf_of_set UNIV)
       (\<lambda>hs. kn_game (kn_real hs) Hs (A1 hs) chal absorb ask upd fin n) N i"

theorem known_ntru:
  "\<bar>spmf (known_real (map_spmf fst gen) N Hs A1 chal absorb ask upd fin n) True
    - spmf (known_real (spmf_of_set UNIV) N Hs A1 chal absorb ask upd fin n) True\<bar>
   \<le> (\<Sum>i<N. trapdoor_ntru_adv gen (known_ntru_red N Hs A1 chal absorb ask upd fin n i))"
  using tab_hybrid[where PA = "map_spmf fst gen" and PB = "spmf_of_set UNIV" and n = N
      and F = "\<lambda>hs. kn_game (kn_real hs) Hs (A1 hs) chal absorb ask upd fin n"]
  by (simp only: known_real_def known_ntru_red_def trapdoor_ntru_adv_fst)

text \<open>The challenge identity block: a generated key or uniform, one \<open>trapdoor_ntru_adv\<close>, in
  either game.\<close>

lemma kn_game_hstar:
  "kn_game rel Hs A1 chal absorb ask upd fin n
     = Hs \<bind> (\<lambda>h. kn_game rel (return_spmf h) A1 chal absorb ask upd fin n)"
  unfolding kn_game_def
  by (simp only: return_bind_spmf bind_commute_spmf[where q = Hs])

lemma k5_hstar:
  "k5 rl hTs Hs A1 chal absorb ask upd fin n
     = Hs \<bind> (\<lambda>h. k5 rl hTs (return_spmf h) A1 chal absorb ask upd fin n)"
  unfolding k5_def
  by (simp only: return_bind_spmf bind_commute_spmf[where q = Hs])

lemma known_real_hstar:
  "known_real B N Hs A1 chal absorb ask upd fin n
     = Hs \<bind> (\<lambda>h. known_real B N (return_spmf h) A1 chal absorb ask upd fin n)"
proof -
  have "known_real B N Hs A1 chal absorb ask upd fin n
      = tab B N \<bind> (\<lambda>hs. Hs \<bind> (\<lambda>h. kn_game (kn_real hs) (return_spmf h) (A1 hs) chal absorb ask upd fin n))"
    unfolding known_real_def by (simp only: kn_game_hstar[of _ Hs])
  also have "\<dots> = Hs \<bind> (\<lambda>h. tab B N \<bind> (\<lambda>hs. kn_game (kn_real hs) (return_spmf h) (A1 hs) chal absorb ask upd fin n))"
    by (rule bind_commute_spmf)
  finally show ?thesis by (simp only: known_real_def)
qed

lemma known5_hstar:
  "known5 rl N Hs A1 chal absorb ask upd fin n
     = Hs \<bind> (\<lambda>h. known5 rl N (return_spmf h) A1 chal absorb ask upd fin n)"
proof -
  have "known5 rl N Hs A1 chal absorb ask upd fin n
      = tab gen N \<bind> (\<lambda>hTs. Hs \<bind> (\<lambda>h. k5 rl hTs (return_spmf h) (A1 (map fst hTs)) chal absorb ask upd fin n))"
    unfolding known5_def by (simp only: k5_hstar[of _ _ Hs])
  also have "\<dots> = Hs \<bind> (\<lambda>h. tab gen N \<bind> (\<lambda>hTs. k5 rl hTs (return_spmf h) (A1 (map fst hTs)) chal absorb ask upd fin n))"
    by (rule bind_commute_spmf)
  finally show ?thesis by (simp only: known5_def)
qed

theorem known_real_hstar_ntru:
  "\<bar>spmf (known_real B N (map_spmf fst gen) A1 chal absorb ask upd fin n) True
    - spmf (known_real B N (spmf_of_set UNIV) A1 chal absorb ask upd fin n) True\<bar>
   = trapdoor_ntru_adv gen (\<lambda>h. known_real B N (return_spmf h) A1 chal absorb ask upd fin n)"
  by (simp only: known_real_hstar[of B N "map_spmf fst gen"] known_real_hstar[of B N "spmf_of_set UNIV"]
      trapdoor_ntru_adv_fst)

theorem known5_hstar_ntru:
  "\<bar>spmf (known5 rl N (map_spmf fst gen) A1 chal absorb ask upd fin n) True
    - spmf (known5 rl N (spmf_of_set UNIV) A1 chal absorb ask upd fin n) True\<bar>
   = trapdoor_ntru_adv gen (\<lambda>h. known5 rl N (return_spmf h) A1 chal absorb ask upd fin n)"
  by (simp only: known5_hstar[of rl N "map_spmf fst gen"] known5_hstar[of rl N "spmf_of_set UNIV"]
      trapdoor_ntru_adv_fst)

section \<open>From the scheme's releases to the uniform challenge, for known identities\<close>

text \<open>
  Left: the scheme. All N + 1 identity blocks are uniform (random-oracle outputs) and the
  adversary holds them before the long-term key exists; releases in the real order, each for
  an entry of the adversary's choice; the real challenge. Right: releases from hints, a
  uniform public-key element, a challenge of four uniform elements. In between, in this
  order: the challenge identity block becomes a generated key; the N blocks of the table
  become generated keys; the order change; Hint-RLWE; the challenge identity block becomes
  uniform again; RLWE.
\<close>

theorem known_scheme_to_hyb6:
  fixes A1 :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (known_real (spmf_of_set UNIV) N (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin n) True
    - spmf (known5 False N (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin n) True\<bar>
   \<le> trapdoor_ntru_adv gen (\<lambda>h. known_real (spmf_of_set UNIV) N (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin n)
     + (\<Sum>i<N. trapdoor_ntru_adv gen (known_ntru_red N (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin n i))
     + real n * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + hint_rlwe.adv D_s D_1 chal_law n (B5K N (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin)
     + trapdoor_ntru_adv gen (\<lambda>h. known5 False N (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin n)
     + mlwe.adv chi (B6K N A1 M post enc absorb ask upd fin n)"
  using known_real_hstar_ntru[of "spmf_of_set UNIV" N A1 "chal_real M chi post enc" absorb ask upd fin n]
    known_ntru[of N "map_spmf fst gen" A1 "chal_real M chi post enc" absorb ask upd fin n]
    known_hyb4[of N "map_spmf fst gen" A1 "chal_real M chi post enc" absorb ask upd fin n]
    known_hyb5[of N "map_spmf fst gen" A1 "chal_real M chi post enc" absorb ask upd fin n]
    known5_hstar_ntru[of False N A1 "chal_real M chi post enc" absorb ask upd fin n]
    known_hyb6[of N A1 M chi post enc absorb ask upd fin n]
  by linarith

end

section \<open>With RLWE advantages only\<close>

text \<open>As \<open>C1_Secrecy.scheme_to_hyb6_rlwe\<close>: the hardness of Hint-RLWE from RLWE is the one named
  assumption of locale \<open>c1_hint_hard\<close>, for \<open>Qn\<close> releases.\<close>

theorem (in c1_hint_hard) known_scheme_to_hyb6_rlwe:
  fixes A1 :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (known_real (spmf_of_set UNIV) N (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin Qn) True
    - spmf (known5 False N (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin Qn) True\<bar>
   \<le> trapdoor_ntru_adv gen (\<lambda>h. known_real (spmf_of_set UNIV) N (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin Qn)
     + (\<Sum>i<N. trapdoor_ntru_adv gen (known_ntru_red N (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin Qn i))
     + real Qn * (2 * \<epsilon>_conv + \<epsilon>_smp)
     + mlwe.adv chi0 (K (B5K N (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin))
     + 4 * \<epsilon>_hint + 2 * \<delta>_hint
     + trapdoor_ntru_adv gen (\<lambda>h. known5 False N (return_spmf h) A1 (chal_real M chi post enc) absorb ask upd fin Qn)
     + mlwe.adv chi (B6K N A1 M post enc absorb ask upd fin Qn)"
  using known_scheme_to_hyb6[of N A1 M chi post enc absorb ask upd fin Qn]
    hint_rlwe_hard[of "B5K N (map_spmf fst gen) A1 (chal_real M chi post enc) absorb ask upd fin"]
  by linarith

section \<open>An instance: uniform laws\<close>

text \<open>
  The instance of theory \<open>C1_Secrecy\<close>: over any finite commutative ring, every law uniform,
  the generator a uniform block with an empty trapdoor, both errors 0. Every NTRU advantage is
  0 there, and the bound for known identities is the two RLWE advantages. It shows that the
  assumptions under which \<open>known_scheme_to_hyb6_rlwe\<close> is stated are consistent; it is not the
  scheme.
\<close>

lemma uniform_gen_ntru_zero:
  "trapdoor_ntru_adv (map_spmf (\<lambda>h. (h, ())) (spmf_of_set (UNIV :: 'r::finite set))) \<A> = 0"
proof -
  have e: "map_spmf (\<lambda>h. (h, ())) (spmf_of_set (UNIV :: 'r set)) \<bind> (\<lambda>(h, T). \<A> h) = spmf_of_set UNIV \<bind> \<A>"
    by (simp only: bind_map_spmf o_def prod.case)
  show ?thesis unfolding trapdoor_ntru_adv_def ntru_rand_def e by simp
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

lemma uniform_hard_known_bound:
  fixes A1 :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> 's) spmf"
    and M :: "'w pmf" and post :: "'w \<Rightarrow> 'r \<times> 'r \<times> 'r \<times> 'r \<Rightarrow> 'c" and enc :: "'w \<Rightarrow> 'r"
  shows "\<bar>spmf (uniform_hard.known_real (spmf_of_set UNIV) N (spmf_of_set UNIV) A1 (chal_real M chi post enc) absorb ask upd fin Qn) True
    - spmf (uniform_hard.known5 False N (spmf_of_set UNIV) A1 (chal_unif M post) absorb ask upd fin Qn) True\<bar>
   \<le> mlwe.adv chi0 (K (uniform_hard.B5K N (map_spmf fst (map_spmf (\<lambda>h. (h, ())) (spmf_of_set (UNIV :: 'r set))))
         A1 (chal_real M chi post enc) absorb ask upd fin))
     + mlwe.adv chi (uniform_hard.B6K N A1 M post enc absorb ask upd fin Qn)"
proof -
  note b = uniform_hard.known_scheme_to_hyb6_rlwe[of N A1 M chi post enc absorb ask upd fin]
  show ?thesis using b unfolding uniform_gen_ntru_zero by simp
qed

end

end
