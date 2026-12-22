theory Leaf_Hiding
  imports Secrecy_ROM
begin

text \<open>
  The seed hashes that pqtr-sched publishes (src/master.rs, \<open>commit_ticketed\<close>: every key of a
  member travels with \<open>keccak(seed)\<close>, and both sit in the committed leaf; src/tickets.rs,
  \<open>seed_leaf\<close>: for a ticket the hash is over the ticket index and the seed).

  The ML-KEM seed is 64 bytes, \<open>d \<parallel> z\<close>. The encapsulation key is a function of d alone:
  FIPS 203, Algorithm 16 (\<open>ML-KEM.KeyGen_internal(d, z)\<close>) runs \<open>K-PKE.KeyGen(d)\<close>, takes its
  encryption key as ek, and puts z only into the decapsulation key; libcrux-ml-kem 0.0.13
  (\<open>ind_cca::generate_keypair\<close>) splits the 64 bytes at 32 in the same way. Here the seed is a
  pair (d, z), z uniform, and the key generation is \<open>\<lambda>(d, z). (ekf d, skf (d, z))\<close>.

  The hash is a uniformly random function F that the adversary queries through an oracle; the
  oracle records the points asked. The label of atom a is \<open>F (tw a, seed a)\<close>, where \<open>tw a\<close> is
  whatever public value the code hashes with the seed (nothing for a plain key, the ticket
  index for a ticket key).

  Theorem \<open>leaf_secrecy\<close>: the static secrecy game of theory Secrecy_ROM, with every public key
  carrying its label and with the hash oracle given to both stages, is as hard as the game
  without labels and without the hash, up to (number of honest atoms) times (number of atoms
  plus number of hash queries) divided by the number of values of z, for each challenge bit.
\<close>

section \<open>A uniformly random function, resampled at chosen points\<close>

lemma fun_resample:
  fixes C :: "('x::finite \<Rightarrow> 'l::finite) \<Rightarrow> 'r spmf" and x :: 'x
  shows "bind_spmf (spmf_of_set UNIV) C
       = bind_spmf (spmf_of_set (UNIV :: 'l set)) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F. C (F(x := y))))"
proof -
  let ?f = "\<lambda>p :: 'l \<times> ('x \<Rightarrow> 'l). (snd p x, (snd p)(x := fst p))"
  let ?P = "pair_spmf (spmf_of_set (UNIV :: 'l set)) (spmf_of_set (UNIV :: ('x \<Rightarrow> 'l) set))"
  have inv: "?f (?f p) = p" for p by (cases p) simp
  have inj: "inj ?f" by (rule inj_on_inverseI[where g = ?f]) (rule inv)
  have surj: "range ?f = UNIV"
  proof -
    have "p \<in> range ?f" for p by (rule range_eqI[where x = "?f p"]) (rule inv[symmetric])
    then show ?thesis by blast
  qed
  have P: "?P = spmf_of_set UNIV" by (simp add: pair_spmf_of_set)
  have m: "map_spmf ?f ?P = ?P" unfolding P by (simp add: map_spmf_of_set_inj_on[OF inj] surj)
  have "bind_spmf (spmf_of_set (UNIV :: 'l set)) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F. C (F(x := y))))
      = bind_spmf ?P (\<lambda>p. C (snd (?f p)))"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf (map_spmf ?f ?P) (\<lambda>q. C (snd q))" by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?P (\<lambda>q. C (snd q))" by (simp only: m)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) C"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc bind_spmf_const lossless_weight_spmfD)
  finally show ?thesis by simp
qed

text \<open>\<open>updF F p u as\<close> is F with the value \<open>u a\<close> written at the point \<open>p a\<close>, for every listed a.\<close>

primrec updF :: "('x \<Rightarrow> 'l) \<Rightarrow> ('a \<Rightarrow> 'x) \<Rightarrow> ('a \<Rightarrow> 'l) \<Rightarrow> 'a list \<Rightarrow> 'x \<Rightarrow> 'l" where
  "updF F p u [] = F"
| "updF F p u (a # as) = (updF F p u as)(p a := u a)"

lemma updF_upd: "a \<notin> set as \<Longrightarrow> updF F p (u(a := y)) as = updF F p u as"
  by (induction as) auto

lemma updF_notin: "x \<notin> p ` set as \<Longrightarrow> updF F p u as x = F x"
  by (induction as) auto

lemma updF_in: "inj_on p (set as) \<Longrightarrow> a \<in> set as \<Longrightarrow> updF F p u as (p a) = u a"
  by (induction as) (auto simp add: inj_on_def)

text \<open>A uniform function is a uniform function overwritten at any points with independent
  uniform values.\<close>

lemma fun_resample_list:
  fixes C :: "('x::finite \<Rightarrow> 'l::finite) \<Rightarrow> 'r spmf"
  assumes "distinct as"
  shows "bind_spmf (spmf_of_set UNIV) C
     = bind_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: 'l set)) as) (\<lambda>u. bind_spmf (spmf_of_set UNIV) (\<lambda>F. C (updF F p u as)))"
  using assms
proof (induction as arbitrary: C)
  case Nil
  show ?case by simp
next
  case (Cons a as)
  have d: "a \<notin> set as" "distinct as" using Cons.prems by simp_all
  have "bind_spmf (spmf_of_set UNIV) C
      = bind_spmf (spmf_of_set (UNIV :: 'l set)) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F. C (F(p a := y))))"
    by (rule fun_resample)
  also have "\<dots> = bind_spmf (spmf_of_set (UNIV :: 'l set)) (\<lambda>y. bind_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: 'l set)) as) (\<lambda>u.
        bind_spmf (spmf_of_set UNIV) (\<lambda>F. C ((updF F p u as)(p a := y)))))"
    by (rule bind_spmf_cong[OF refl]) (rule Cons.IH[OF d(2)])
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: 'l set)) (a # as)) (\<lambda>u.
        bind_spmf (spmf_of_set UNIV) (\<lambda>F. C (updF F p u (a # as))))"
    using d(1) by (simp add: bind_spmf_assoc updF_upd)
  finally show ?case .
qed

section \<open>The hash oracle beside another oracle\<close>

text \<open>The hash oracle answers with F and records the point. \<open>hor_stop\<close> fails on a point of S.\<close>

definition hor :: "('x \<Rightarrow> 'l) \<Rightarrow> 'x set \<Rightarrow> 'x \<Rightarrow> ('l \<times> 'x set) spmf" where
  "hor F s x = return_spmf (F x, insert x s)"

definition hor_stop :: "'x set \<Rightarrow> ('x \<Rightarrow> 'l) \<Rightarrow> 'x set \<Rightarrow> 'x \<Rightarrow> ('l \<times> 'x set) spmf" where
  "hor_stop S F s x = (if x \<in> S then return_pmf None else hor F s x)"

text \<open>Two oracles side by side, each with its own state.\<close>

definition por :: "('s \<Rightarrow> 'x \<Rightarrow> ('l \<times> 's) spmf) \<Rightarrow> ('t \<Rightarrow> 'w \<Rightarrow> ('r \<times> 't) spmf) \<Rightarrow> 's \<times> 't \<Rightarrow> 'x + 'w
    \<Rightarrow> (('l + 'r) \<times> 's \<times> 't) spmf" where
  "por A B st q = (case q of
       Inl x \<Rightarrow> map_spmf (\<lambda>y. (Inl (fst y), snd y, snd st)) (A (fst st) x)
     | Inr w \<Rightarrow> map_spmf (\<lambda>y. (Inr (fst y), fst st, snd y)) (B (snd st) w))"

definition hit :: "'x set \<Rightarrow> 'x set \<times> 't \<Rightarrow> bool" where "hit S s \<longleftrightarrow> fst s \<inter> S \<noteq> {}"

lemma hor_stop_cong: "(\<And>x. x \<notin> S \<Longrightarrow> F x = F' x) \<Longrightarrow> hor_stop S F = hor_stop S F'"
  by (auto simp add: hor_stop_def hor_def fun_eq_iff)

lemma exec_hor_stop:
  assumes "s \<inter> S = {}"
  shows "exec_gpv (por (hor_stop S F) orc) A (s, t)
       = bind_spmf (exec_gpv (por (hor F) orc) A (s, t)) (keep (\<lambda>(a, s'). \<not> hit S s'))"
  apply (rule exec_gpv_stop[where bad = "hit S"])
  subgoal for st q
    by (cases q) (auto simp add: por_def hor_stop_def hor_def hit_def keep_def bind_map_spmf o_def map_spmf_conv_bind_spmf)
  subgoal for st q y st'
    by (cases q) (auto simp add: por_def hor_def hit_def)
  subgoal using assms by (simp add: hit_def)
  done

lemma exec_hor_mono:
  assumes "(a, s') \<in> set_spmf (exec_gpv (por (hor F) orc) A s)"
  shows "fst s \<subseteq> fst s'"
proof -
  interpret inv: callee_invariant_on "por (hor F) orc" "\<lambda>s'. fst s \<subseteq> fst s'" \<I>_full
    by unfold_locales (auto simp add: por_def hor_def split: sum.split_asm)
  show ?thesis by (rule inv.exec_gpv_invariant[OF assms]) simp_all
qed

lemma exec_hor_hit:
  assumes "hit S s"
  shows "bind_spmf (exec_gpv (por (hor F) orc) A s) (keep (\<lambda>(a, s'). \<not> hit S s')) = return_pmf None"
proof -
  have "bind_spmf (exec_gpv (por (hor F) orc) A s) (keep (\<lambda>(a, s'). \<not> hit S s'))
      = bind_spmf (exec_gpv (por (hor F) orc) A s) (\<lambda>_. return_pmf None)"
  proof (rule bind_spmf_cong[OF refl])
    fix r assume "r \<in> set_spmf (exec_gpv (por (hor F) orc) A s)"
    then have "fst s \<subseteq> fst (snd r)" using exec_hor_mono[of "fst r" "snd r" F orc A s] by simp
    with assms have "hit S (snd r)" by (auto simp add: hit_def)
    then show "keep (\<lambda>(a, s'). \<not> hit S s') r = return_pmf None" by (simp add: keep_def split_def)
  qed
  then show ?thesis by simp
qed

text \<open>The adversary with the hash answered inside, as an adversary for the other oracle alone.\<close>

definition cv :: "('x \<Rightarrow> 'l) \<Rightarrow> 'x set \<Rightarrow> 'x + 'w \<Rightarrow> (('l + 'r) \<times> 'x set, 'w, 'r) gpv" where
  "cv F s q = (case q of Inl x \<Rightarrow> Done (Inl (F x), insert x s) | Inr w \<Rightarrow> Pause w (\<lambda>r. Done (Inr r, s)))"

lemma exec_cv:
  "exec_gpv orc (inline (cv F) A s) t
     = map_spmf (\<lambda>r. ((fst r, fst (snd r)), snd (snd r))) (exec_gpv (por (hor F) orc) A (s, t))"
proof -
  have o: "(\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv orc (cv F s' y) s)) = por (hor F) orc"
    by (auto simp add: fun_eq_iff por_def hor_def cv_def map_spmf_conv_bind_spmf split_def split: sum.split)
  show ?thesis unfolding exec_gpv_inline o by (simp add: split_def)
qed

section \<open>Small facts\<close>

lemma tri2:
  fixes a b c d e r :: real
  shows "\<bar>a - c\<bar> \<le> e \<Longrightarrow> \<bar>b - d\<bar> \<le> e \<Longrightarrow> \<bar>c - d\<bar> \<le> r \<Longrightarrow> \<bar>a - b\<bar> \<le> r + 2 * e"
  by linarith

lemma map_spmf_if: "map_spmf f (if c then p else q) = (if c then map_spmf f p else map_spmf f q)"
  by simp

lemma bind_spmf_if: "bind_spmf (if c then p else q) f = (if c then bind_spmf p f else bind_spmf q f)"
  by simp

lemma spmf_bind_cong_True:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) True = spmf (g x) True"
  shows "spmf (bind_spmf p f) True = spmf (bind_spmf p g) True"
proof (rule order_antisym)
  show "spmf (bind_spmf p f) True \<le> spmf (bind_spmf p g) True" by (rule spmf_bind_mono) (simp add: assms)
  show "spmf (bind_spmf p g) True \<le> spmf (bind_spmf p f) True" by (rule spmf_bind_mono) (simp add: assms)
qed

lemma pi_keep:
  "bind_spmf (map_spmf (\<lambda>y. (fst y, fst (snd y))) E) (keep (\<lambda>r. snd r \<inter> S = {}))
   = map_spmf (\<lambda>y. (fst y, fst (snd y))) (bind_spmf E (keep (\<lambda>(a, s'). \<not> hit S s')))"
  by (simp add: bind_map_spmf map_bind_spmf o_def keep_def hit_def split_def map_spmf_if cong: if_cong)

text \<open>A uniform z is in a set of q points with probability at most q over the number of values.\<close>

lemma z_guess:
  fixes L :: "('t \<times> 'dd \<times> 'z::finite) set"
  assumes "finite L" "card L \<le> q"
  shows "spmf (map_spmf (\<lambda>z. (t, d, z) \<in> L) (spmf_of_set UNIV)) True \<le> real q / real CARD('z)"
proof -
  let ?A = "{z. (t, d, z) \<in> L}"
  have sub: "(\<lambda>z. (t, d, z)) ` ?A \<subseteq> L" by auto
  have inj: "inj_on (\<lambda>z. (t, d, z)) ?A" by (simp add: inj_on_def)
  have "card ?A \<le> card L" by (rule card_inj_on_le[OF inj sub assms(1)])
  then have c: "card ?A \<le> q" using assms(2) by simp
  have "spmf (map_spmf (\<lambda>z. (t, d, z) \<in> L) (spmf_of_set UNIV)) True
      = measure (measure_spmf (spmf_of_set (UNIV :: 'z set))) ?A"
    by (simp add: spmf_pred_conv_measure)
  also have "\<dots> = real (card ?A) / real CARD('z)" by (simp add: measure_spmf_of_set)
  also have "\<dots> \<le> real q / real CARD('z)" using c by (simp add: divide_right_mono)
  finally show ?thesis .
qed

section \<open>The game with labelled keys and the hash oracle\<close>

text \<open>
  The locale is the setting of theory Secrecy_ROM with public keys that are pairs (ek, label).
  Rogue keys and the header are over such pairs. \<open>P\<close> is the same setting without labels: its
  sender context carries the labels, so its header is the same header.
\<close>

locale secrecy_leaf =
  P: secrecy_rom pt N "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" "\<lambda>\<sigma>. (ekf (fst \<sigma>), skf \<sigma>)"
    coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    "\<lambda>cu a. fst (rkeys (fst cu) a)"
    "\<lambda>fP cu. header (fst fP, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (snd fP a, snd cu a)) (fst cu)"
    digest mask aead_enc bk_gen valid_msgs
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and d_gen :: "'dd::finite spmf"
    and ekf :: "'dd \<Rightarrow> 'ek"
    and skf :: "'dd \<times> 'z::finite \<Rightarrow> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'ek \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l::finite"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
  +
  fixes tw :: "'a \<Rightarrow> 'tw::finite"
begin

text \<open>The honest atoms, each once.\<close>

definition hs :: "'a list" where "hs = remdups (filter (\<lambda>a. a \<notin> opened) atoms)"

lemma hs_iff: "a \<in> set hs \<longleftrightarrow> a \<in> set atoms \<and> a \<notin> opened" by (auto simp add: hs_def)

text \<open>The point at which the hash gives the label of atom a.\<close>

definition hpt :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> 'a \<Rightarrow> 'tw \<times> 'dd \<times> 'z" where "hpt sd a = (tw a, sd a)"

definition lab :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> ('tw \<times> 'dd \<times> 'z \<Rightarrow> 'l) \<Rightarrow> 'a \<Rightarrow> 'l" where
  "lab sd F a = (if a \<in> set atoms then F (hpt sd a) else undefined)"

text \<open>The header over labelled keys: the adversary's pair at a rogue atom, (ek, label) elsewhere.\<close>

definition lhdr :: "('a \<Rightarrow> 'ek) \<Rightarrow> 'ctx \<times> ('a \<Rightarrow> 'l) \<Rightarrow> 'hdr" where
  "lhdr Pe cu = header (formula, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (Pe a, snd cu a)) (fst cu)"

lemma ek_in_hdr:
  "(\<lambda>a. if a \<in> rogue then (r a :: 'ek \<times> 'l) else (P.ek Pe cu a, v a)) = (\<lambda>a. if a \<in> rogue then r a else (Pe a, v a))"
  by (auto simp add: fun_eq_iff P.ek_def)

text \<open>
  One run after the seeds, the labels u and the hash function are fixed. H is the hash oracle.
  Stage 1 gets the labelled keys and the opened seeds, and both oracles. The challenge is that
  of \<open>rom_game\<close>. The result is the guess and the set of points at which the hash was asked. With
  \<open>tot\<close> a run with an invalid message pair ends with the guess False instead of no result.
\<close>

definition gtail where
  "gtail tot b \<A>2 Pe u H z =
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (P.sel (snd (snd z)) (K, digest (lhdr Pe (fst (fst z), u)))) (\<lambda>\<rho>.
       if valid_msgs (fst (snd (fst z))) (fst (snd (snd (fst z)))) then
         map_spmf (\<lambda>y. (fst y, fst (snd y)))
           (exec_gpv (por H (P.ro_at (K, digest (lhdr Pe (fst (fst z), u))) \<rho>))
             (\<A>2 (snd (snd (snd (fst z)))) (P.enc_with (P.ek Pe (fst (fst z), u)) (fst (fst z), u) K \<rho>
                (if b then fst (snd (fst z)) else fst (snd (snd (fst z)))))) (snd z))
       else if tot then return_spmf (False, fst (snd z)) else return_pmf None))"

definition grun where
  "grun tot b \<A>1 \<A>2 Pe os u H =
     bind_spmf (exec_gpv (por H P.ro) (\<A>1 (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty)) (\<lambda>z. gtail tot b \<A>2 Pe u H z)"

definition lrun where "lrun tot b \<A>1 \<A>2 Pe os u F = grun tot b \<A>1 \<A>2 Pe os u (hor F)"

text \<open>The game: fresh seeds, a uniform hash function, the label of each atom the hash of its
  point.\<close>

definition lgame where
  "lgame b \<A>1 \<A>2 = map_spmf fst (bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms) (\<lambda>sd.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F. lrun False b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (lab sd F) F)))"

definition ladv where
  "ladv \<A>1 \<A>2 = \<bar>spmf (lgame True \<A>1 \<A>2) True - spmf (lgame False \<A>1 \<A>2) True\<bar>"

subsection \<open>The run with independent labels at the honest atoms\<close>

definition uW :: "('a \<Rightarrow> ('dd \<times> 'z) option) \<Rightarrow> ('tw \<times> 'dd \<times> 'z \<Rightarrow> 'l) \<Rightarrow> ('a \<Rightarrow> 'l) \<Rightarrow> 'a \<Rightarrow> 'l" where
  "uW os F y a = (if a \<in> set hs then y a else if a \<in> set atoms then F (tw a, the (os a)) else undefined)"

definition irun where
  "irun tot b \<A>1 \<A>2 Pe os = bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
      lrun tot b \<A>1 \<A>2 Pe os (uW os F y) F))"

lemma lrun_tot:
  "spmf (map_spmf fst (lrun False b \<A>1 \<A>2 Pe os u F)) True = spmf (map_spmf fst (lrun True b \<A>1 \<A>2 Pe os u F)) True"
  unfolding lrun_def grun_def gtail_def map_bind_spmf o_def
  by (intro spmf_bind_cong_True) simp

text \<open>The seeds of the honest atoms give distinct points, none of them the point of another
  listed atom.\<close>

definition Dist :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> bool" where
  "Dist sd \<longleftrightarrow> inj_on (hpt sd) (set hs) \<and> (\<forall>a\<in>set hs. \<forall>c\<in>set atoms. c \<notin> set hs \<longrightarrow> hpt sd a \<noteq> hpt sd c)"

lemma lab_resampled:
  assumes "Dist sd"
  shows "lab sd (updF F (hpt sd) y hs) = uW (P.osd sd) F y"
proof (rule ext)
  fix a
  show "lab sd (updF F (hpt sd) y hs) a = uW (P.osd sd) F y a"
  proof (cases "a \<in> set hs")
    case True
    then have "a \<in> set atoms" by (simp add: hs_iff)
    moreover have "updF F (hpt sd) y hs (hpt sd a) = y a"
      by (rule updF_in) (use assms True in \<open>simp_all add: Dist_def\<close>)
    ultimately show ?thesis using True by (simp add: lab_def uW_def)
  next
    case False
    show ?thesis
    proof (cases "a \<in> set atoms")
      case True
      then have op: "a \<in> opened" using False by (simp add: hs_iff)
      have "hpt sd a \<notin> hpt sd ` set hs"
      proof
        assume "hpt sd a \<in> hpt sd ` set hs"
        then obtain x where x: "x \<in> set hs" "hpt sd a = hpt sd x" by auto
        from assms x(1) True False have "hpt sd x \<noteq> hpt sd a" by (simp add: Dist_def)
        with x(2) show False by simp
      qed
      then have "updF F (hpt sd) y hs (hpt sd a) = F (hpt sd a)" by (rule updF_notin)
      then show ?thesis using True False op by (simp add: lab_def uW_def P.osd_def hpt_def)
    next
      case F2: False
      then show ?thesis using False by (simp add: lab_def uW_def)
    qed
  qed
qed

subsection \<open>Runs that never ask the hash at a point of S\<close>

lemma gtail_good:
  assumes "\<not> hit S (snd z)"
  shows "bind_spmf (gtail True b \<A>2 Pe u (hor F) z) (keep (\<lambda>r. snd r \<inter> S = {})) = gtail True b \<A>2 Pe u (hor_stop S F) z"
proof -
  have g: "fst (snd z) \<inter> S = {}" using assms by (simp add: hit_def)
  have st: "exec_gpv (por (hor_stop S F) orc) A (snd z)
      = bind_spmf (exec_gpv (por (hor F) orc) A (snd z)) (keep (\<lambda>(a, s'). \<not> hit S s'))" for orc A
    using exec_hor_stop[OF g, of F orc A "snd (snd z)"] by simp
  show ?thesis
    unfolding gtail_def bind_spmf_assoc
    by (intro bind_spmf_cong refl) (simp add: bind_spmf_if pi_keep st keep_def g)
qed

lemma gtail_hit:
  assumes "hit S (snd z)"
  shows "bind_spmf (gtail True b \<A>2 Pe u (hor F) z) (keep (\<lambda>r. snd r \<inter> S = {})) = return_pmf None"
proof -
  have g: "fst (snd z) \<inter> S \<noteq> {}" using assms by (simp add: hit_def)
  have st: "bind_spmf (exec_gpv (por (hor F) orc) A (snd z)) (keep (\<lambda>(a, s'). \<not> hit S s')) = return_pmf None" for orc A
    by (rule exec_hor_hit[OF assms])
  show ?thesis
    unfolding gtail_def bind_spmf_assoc
    by (simp add: bind_spmf_if pi_keep st keep_def g cong: if_cong)
qed

lemma lrun_keep:
  "bind_spmf (lrun True b \<A>1 \<A>2 Pe os u F) (keep (\<lambda>r. snd r \<inter> S = {})) = grun True b \<A>1 \<A>2 Pe os u (hor_stop S F)"
proof -
  let ?E = "exec_gpv (por (hor F) P.ro) (\<A>1 (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty)"
  have s1: "exec_gpv (por (hor_stop S F) P.ro) (\<A>1 (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty)
      = bind_spmf ?E (keep (\<lambda>(a, s'). \<not> hit S s'))"
    by (rule exec_hor_stop) simp
  have "bind_spmf (lrun True b \<A>1 \<A>2 Pe os u F) (keep (\<lambda>r. snd r \<inter> S = {}))
      = bind_spmf ?E (\<lambda>z. bind_spmf (gtail True b \<A>2 Pe u (hor F) z) (keep (\<lambda>r. snd r \<inter> S = {})))"
    by (simp add: lrun_def grun_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?E (\<lambda>z. bind_spmf (keep (\<lambda>(a, s'). \<not> hit S s') z) (gtail True b \<A>2 Pe u (hor_stop S F)))"
  proof (rule bind_spmf_cong[OF refl])
    fix z
    show "bind_spmf (gtail True b \<A>2 Pe u (hor F) z) (keep (\<lambda>r. snd r \<inter> S = {}))
        = bind_spmf (keep (\<lambda>(a, s'). \<not> hit S s') z) (gtail True b \<A>2 Pe u (hor_stop S F))"
      by (cases "hit S (snd z)") (simp_all add: gtail_good gtail_hit keep_def split_def)
  qed
  also have "\<dots> = grun True b \<A>1 \<A>2 Pe os u (hor_stop S F)"
    by (simp add: grun_def s1 bind_spmf_assoc)
  finally show ?thesis .
qed

lemma lrun_agree:
  assumes "\<And>x. x \<notin> S \<Longrightarrow> F x = F' x"
  shows "bind_spmf (lrun True b \<A>1 \<A>2 Pe os u F) (keep (\<lambda>r. snd r \<inter> S = {}))
       = bind_spmf (lrun True b \<A>1 \<A>2 Pe os u F') (keep (\<lambda>r. snd r \<inter> S = {}))"
  unfolding lrun_keep by (simp add: hor_stop_cong[OF assms])

lemma lossless_lrun:
  assumes l1: "\<And>P os. lossless_gpv \<I>_full (\<A>1 P os)" and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
  shows "lossless_spmf (lrun True b \<A>1 \<A>2 Pe os u F)"
proof -
  have e: "lossless_spmf (exec_gpv (por (hor F) orc) A s)"
    if "lossless_gpv \<I>_full A" "\<And>t w. lossless_spmf (orc t w)" for orc A s
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: that por_def hor_def split: sum.split)
  have sel: "lossless_spmf (P.sel tab x)" for tab x
    by (simp add: P.sel_def P.lossless_rho_gen split: option.split)
  show ?thesis
    unfolding lrun_def grun_def gtail_def
    by (simp add: e l1 l2 sel P.lossless_ro P.lossless_ro_at)
qed

text \<open>For seeds with distinct points: the game and the run with independent labels differ by at
  most the probability that the latter asks the hash at the point of an honest atom.\<close>

lemma hop_fixed:
  assumes l1: "\<And>P os. lossless_gpv \<I>_full (\<A>1 P os)" and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and D: "Dist sd"
  shows "\<bar>spmf (map_spmf fst (bind_spmf (spmf_of_set UNIV) (\<lambda>F. lrun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (lab sd F) F))) True
          - spmf (map_spmf fst (irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd))) True\<bar>
       \<le> spmf (map_spmf (\<lambda>r. snd r \<inter> hpt sd ` set hs \<noteq> {}) (irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd))) True"
proof -
  let ?S = "hpt sd ` set hs"
  let ?Y = "sampf (\<lambda>_. spmf_of_set (UNIV :: 'l set)) hs"
  define p where "p = bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
      lrun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (uW (P.osd sd) F y) (updF F (hpt sd) y hs)))"
  define q where "q = irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd)"
  have real: "bind_spmf (spmf_of_set UNIV) (\<lambda>F. lrun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (lab sd F) F) = p"
  proof -
    have dh: "distinct hs" by (simp add: hs_def)
    show ?thesis
      unfolding p_def
      by (rule trans[OF fun_resample_list[OF dh, where p = "hpt sd"]]) (simp add: lab_resampled[OF D])
  qed
  have q': "q = bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
      lrun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (uW (P.osd sd) F y) F))"
    by (simp add: q_def irun_def)
  have eq: "bind_spmf p (keep (\<lambda>r. snd r \<inter> ?S = {})) = bind_spmf q (keep (\<lambda>r. snd r \<inter> ?S = {}))"
    unfolding p_def q' bind_spmf_assoc
  proof (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule lrun_agree)
    fix y :: "'a \<Rightarrow> 'l" and F :: "'tw \<times> 'dd \<times> 'z \<Rightarrow> 'l" and x
    assume "x \<notin> ?S"
    then show "updF F (hpt sd) y hs x = F x" by (rule updF_notin)
  qed
  have lp: "lossless_spmf p" unfolding p_def by (simp add: lossless_lrun[OF l1 l2] lossless_sampf)
  have lq: "lossless_spmf q" unfolding q' by (simp add: lossless_lrun[OF l1 l2] lossless_sampf)
  have "\<bar>spmf (map_spmf fst p) True - spmf (map_spmf fst q) True\<bar> \<le> spmf (map_spmf (\<lambda>r. \<not> (snd r \<inter> ?S = {})) q) True"
    by (rule until_bad[OF eq lp lq])
  then show ?thesis unfolding real q_def by simp
qed

subsection \<open>An honest seed's z is independent of whatever does not read it\<close>

lemma seed_hit:
  assumes a: "a \<in> set atoms"
    and ind: "\<And>g d z z'. W (g(a := (d, z))) = W (g(a := (d, z')))"
    and bd: "\<And>sd L. L \<in> set_spmf (W sd) \<Longrightarrow> finite L \<and> card L \<le> q"
  shows "spmf (bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms) (\<lambda>sd. map_spmf (\<lambda>L. hpt sd a \<in> L) (W sd))) True
       \<le> real q / real CARD('z)"
proof -
  let ?f = "\<lambda>_ :: 'a. pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))"
  have ld: "lossless_spmf (?f a)" using P.lossless_seed_gen by simp
  define W0 where "W0 d g = W (g(a := (d, undefined)))" for d g
  have W_eq: "W (g(a := (d, z))) = W0 d g" for g d z unfolding W0_def by (rule ind)
  have bd0: "L \<in> set_spmf (W0 d g) \<Longrightarrow> finite L \<and> card L \<le> q" for L d g unfolding W0_def by (rule bd)
  have "bind_spmf (sampf ?f atoms) (\<lambda>sd. map_spmf (\<lambda>L. hpt sd a \<in> L) (W sd))
      = bind_spmf (?f a) (\<lambda>\<sigma>. bind_spmf (sampf ?f atoms) (\<lambda>g. map_spmf (\<lambda>L. hpt (g(a := \<sigma>)) a \<in> L) (W (g(a := \<sigma>)))))"
    by (rule sampf_update_bind[OF ld a])
  also have "\<dots> = bind_spmf d_gen (\<lambda>d. bind_spmf (spmf_of_set UNIV) (\<lambda>z. bind_spmf (sampf ?f atoms) (\<lambda>g.
        map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (W0 d g))))"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc hpt_def W_eq)
  also have "\<dots> = bind_spmf d_gen (\<lambda>d. bind_spmf (sampf ?f atoms) (\<lambda>g. bind_spmf (W0 d g) (\<lambda>L.
        map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV))))"
  proof (rule bind_spmf_cong[OF refl])
    fix d
    have "bind_spmf (spmf_of_set UNIV) (\<lambda>z. bind_spmf (sampf ?f atoms) (\<lambda>g. map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (W0 d g)))
        = bind_spmf (sampf ?f atoms) (\<lambda>g. bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (W0 d g)))"
      by (rule bind_commute_spmf)
    also have "\<dots> = bind_spmf (sampf ?f atoms) (\<lambda>g. bind_spmf (W0 d g) (\<lambda>L. map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV)))"
      by (rule bind_spmf_cong[OF refl]) (unfold map_spmf_conv_bind_spmf, rule bind_commute_spmf)
    finally show "bind_spmf (spmf_of_set UNIV) (\<lambda>z. bind_spmf (sampf ?f atoms) (\<lambda>g. map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (W0 d g)))
        = bind_spmf (sampf ?f atoms) (\<lambda>g. bind_spmf (W0 d g) (\<lambda>L. map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV)))" .
  qed
  finally have E: "bind_spmf (sampf ?f atoms) (\<lambda>sd. map_spmf (\<lambda>L. hpt sd a \<in> L) (W sd))
      = bind_spmf d_gen (\<lambda>d. bind_spmf (sampf ?f atoms) (\<lambda>g. bind_spmf (W0 d g) (\<lambda>L.
        map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV))))" .
  show ?thesis unfolding E
  proof (rule spmf_bind_le_const)
    show "0 \<le> real q / real CARD('z)" by simp
    fix d
    show "spmf (bind_spmf (sampf ?f atoms) (\<lambda>g. bind_spmf (W0 d g) (\<lambda>L. map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV)))) True
        \<le> real q / real CARD('z)"
    proof (rule spmf_bind_le_const)
      show "0 \<le> real q / real CARD('z)" by simp
      fix g
      show "spmf (bind_spmf (W0 d g) (\<lambda>L. map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV))) True \<le> real q / real CARD('z)"
      proof (rule spmf_bind_le_const)
        show "0 \<le> real q / real CARD('z)" by simp
        fix L assume "L \<in> set_spmf (W0 d g)"
        from bd0[OF this] show "spmf (map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV)) True \<le> real q / real CARD('z)"
          by (intro z_guess) simp_all
      qed
    qed
  qed
qed

lemma pkf_upd: "P.pkf (g(a := (d, z))) = (P.pkf g)(a := ekf d)"
  by (auto simp add: P.pkf_def P.K.kem_pk_def fun_eq_iff)

lemma osd_upd: "a \<notin> opened \<Longrightarrow> P.osd (g(a := \<sigma>)) = P.osd g"
  by (auto simp add: P.osd_def fun_eq_iff)

lemma bad_bound:
  assumes hq: "\<And>Pe os u F r. r \<in> set_spmf (lrun True b \<A>1 \<A>2 Pe os u F) \<Longrightarrow> finite (snd r) \<and> card (snd r) \<le> qH"
  shows "spmf (bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms) (\<lambda>sd.
           map_spmf (\<lambda>r. snd r \<inter> hpt sd ` set hs \<noteq> {}) (irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd)))) True
       \<le> real (length hs) * (real qH / real CARD('z))"
proof -
  let ?sd = "sampf (\<lambda>_ :: 'a. pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) atoms"
  define J where "J = bind_spmf ?sd (\<lambda>sd. map_spmf (Pair sd) (irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd)))"
  have 1: "bind_spmf ?sd (\<lambda>sd. map_spmf (\<lambda>r. snd r \<inter> hpt sd ` set hs \<noteq> {}) (irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd)))
      = map_spmf (\<lambda>x. snd (snd x) \<inter> hpt (fst x) ` set hs \<noteq> {}) J"
    by (simp add: J_def map_bind_spmf o_def spmf.map_comp)
  have 2: "spmf (map_spmf (\<lambda>x. snd (snd x) \<inter> hpt (fst x) ` set hs \<noteq> {}) J) True
      \<le> spmf (map_spmf (\<lambda>_. False) J) True
        + (\<Sum>i<length hs. spmf (map_spmf (\<lambda>x. hpt (fst x) (hs ! i) \<in> snd (snd x)) J) True)"
  proof (rule spmf_map_pred_union)
    fix x assume "snd (snd x) \<inter> hpt (fst x) ` set hs \<noteq> {}"
    then obtain a where a: "a \<in> set hs" "hpt (fst x) a \<in> snd (snd x)" by auto
    from a(1) obtain i where "i < length hs" "hs ! i = a" by (auto simp add: in_set_conv_nth)
    with a(2) show "False \<or> (\<exists>i<length hs. hpt (fst x) (hs ! i) \<in> snd (snd x))" by auto
  qed
  have 0: "spmf (map_spmf (\<lambda>_. False) J) True = 0" by (simp add: spmf_pred_conv_measure)
  have 3: "spmf (map_spmf (\<lambda>x. hpt (fst x) (hs ! i) \<in> snd (snd x)) J) True \<le> real qH / real CARD('z)"
    if i: "i < length hs" for i
  proof -
    let ?a = "hs ! i"
    have "?a \<in> set hs" using i by simp
    then have a: "?a \<in> set atoms" "?a \<notin> opened" by (simp_all add: hs_iff)
    define W where "W sd = map_spmf snd (irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd))" for sd
    have e: "map_spmf (\<lambda>x. hpt (fst x) ?a \<in> snd (snd x)) J = bind_spmf ?sd (\<lambda>sd. map_spmf (\<lambda>L. hpt sd ?a \<in> L) (W sd))"
      by (simp add: J_def W_def map_bind_spmf o_def spmf.map_comp)
    show ?thesis unfolding e
    proof (rule seed_hit[OF a(1)])
      show "W (g(?a := (d, z))) = W (g(?a := (d, z')))" for g d z z'
        by (simp add: W_def pkf_upd osd_upd[OF a(2)])
      show "L \<in> set_spmf (W sd) \<Longrightarrow> finite L \<and> card L \<le> qH" for sd L
        using hq by (auto simp add: W_def irun_def)
    qed
  qed
  have "(\<Sum>i<length hs. spmf (map_spmf (\<lambda>x. hpt (fst x) (hs ! i) \<in> snd (snd x)) J) True)
      \<le> (\<Sum>i<length hs. real qH / real CARD('z))"
    by (rule sum_mono) (simp add: 3)
  then show ?thesis unfolding 1 using 2 0 by simp
qed

lemma clash_bound:
  "spmf (map_spmf (\<lambda>sd. \<not> Dist sd) (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms)) True
     \<le> real (length hs) * (real (length atoms) / real CARD('z))"
proof -
  let ?sd = "sampf (\<lambda>_ :: 'a. pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) atoms"
  have 2: "spmf (map_spmf (\<lambda>sd. \<not> Dist sd) ?sd) True
      \<le> spmf (map_spmf (\<lambda>_. False) ?sd) True
        + (\<Sum>i<length hs. spmf (map_spmf (\<lambda>sd. hpt sd (hs ! i) \<in> hpt sd ` (set atoms - {hs ! i})) ?sd) True)"
  proof (rule spmf_map_pred_union)
    fix sd assume "\<not> Dist sd"
    then consider (inj) a c where "a \<in> set hs" "c \<in> set hs" "a \<noteq> c" "hpt sd a = hpt sd c"
      | (op) a c where "a \<in> set hs" "c \<in> set atoms" "c \<notin> set hs" "hpt sd a = hpt sd c"
      by (auto simp add: Dist_def inj_on_def)
    then obtain a c where ac: "a \<in> set hs" "c \<in> set atoms" "c \<noteq> a" "hpt sd a = hpt sd c"
    proof cases
      case inj
      then show ?thesis using that[of a c] by (auto simp add: hs_iff)
    next
      case op
      then show ?thesis using that[of a c] by auto
    qed
    from ac(1) obtain i where i: "i < length hs" "hs ! i = a" by (auto simp add: in_set_conv_nth)
    have "hpt sd a \<in> hpt sd ` (set atoms - {a})" by (rule image_eqI[where x = c]) (use ac in auto)
    then show "False \<or> (\<exists>i<length hs. hpt sd (hs ! i) \<in> hpt sd ` (set atoms - {hs ! i}))" using i by auto
  qed
  have 0: "spmf (map_spmf (\<lambda>_. False) ?sd) True = 0" by (simp add: spmf_pred_conv_measure)
  have 3: "spmf (map_spmf (\<lambda>sd. hpt sd (hs ! i) \<in> hpt sd ` (set atoms - {hs ! i})) ?sd) True
      \<le> real (length atoms) / real CARD('z)" if i: "i < length hs" for i
  proof -
    let ?a = "hs ! i"
    have "?a \<in> set hs" using i by simp
    then have a: "?a \<in> set atoms" by (simp add: hs_iff)
    define W where "W sd = return_spmf (hpt sd ` (set atoms - {?a}))" for sd
    have e: "map_spmf (\<lambda>sd. hpt sd ?a \<in> hpt sd ` (set atoms - {?a})) ?sd
        = bind_spmf ?sd (\<lambda>sd. map_spmf (\<lambda>L. hpt sd ?a \<in> L) (W sd))"
      by (simp add: W_def map_spmf_conv_bind_spmf)
    show ?thesis unfolding e
    proof (rule seed_hit[OF a])
      show "W (g(?a := (d, z))) = W (g(?a := (d, z')))" for g d z z'
        unfolding W_def hpt_def by (rule arg_cong[where f = return_spmf], rule image_cong) auto
      show "L \<in> set_spmf (W sd) \<Longrightarrow> finite L \<and> card L \<le> length atoms" for sd L
      proof -
        assume "L \<in> set_spmf (W sd)"
        then have L: "L = hpt sd ` (set atoms - {?a})" by (simp add: W_def)
        have "card L \<le> card (set atoms - {?a})" unfolding L by (rule card_image_le) simp
        also have "\<dots> \<le> card (set atoms)" by (rule card_mono) auto
        also have "\<dots> \<le> length atoms" by (rule card_length)
        finally show ?thesis by (simp add: L)
      qed
    qed
  qed
  have "(\<Sum>i<length hs. spmf (map_spmf (\<lambda>sd. hpt sd (hs ! i) \<in> hpt sd ` (set atoms - {hs ! i})) ?sd) True)
      \<le> (\<Sum>i<length hs. real (length atoms) / real CARD('z))"
    by (rule sum_mono) (simp add: 3)
  then show ?thesis using 2 0 by simp
qed

subsection \<open>The run with independent labels is the game without labels\<close>

text \<open>The adversary for \<open>rom_game\<close> of the setting P: it draws the labels of the honest atoms and
  the hash function itself, hashes the opened seeds, and answers the hash queries.\<close>

definition W1 where
  "W1 \<A>1 Pe os = bind_gpv (lift_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs)) (\<lambda>y. bind_gpv (lift_spmf (spmf_of_set UNIV)) (\<lambda>F.
     map_gpv (\<lambda>r. ((fst (fst r), uW os F y), fst (snd (fst r)), fst (snd (snd (fst r))), (snd (snd (snd (fst r))), F, snd r))) id
       (inline (cv F) (\<A>1 (\<lambda>a. (Pe a, uW os F y a)) os) {})))"

definition W2 where
  "W2 \<A>2 s ct = map_gpv fst id (inline (cv (fst (snd s))) (\<A>2 (fst s) ct) (snd (snd s)))"

lemma exec_W1:
  "exec_gpv P.ro (W1 \<A>1 Pe os) Map.empty
     = bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
         map_spmf (\<lambda>z. (((fst (fst z), uW os F y), fst (snd (fst z)), fst (snd (snd (fst z))), (snd (snd (snd (fst z))), F, fst (snd z))), snd (snd z)))
           (exec_gpv (por (hor F) P.ro) (\<A>1 (\<lambda>a. (Pe a, uW os F y a)) os) ({}, Map.empty))))"
  by (simp add: W1_def exec_gpv_bind_lift_spmf exec_gpv_map_gpv_id exec_cv spmf.map_comp o_def apfst_def map_prod_def split_def)

lemma exec_W2:
  "exec_gpv orc (W2 \<A>2 s ct) tab
     = map_spmf (\<lambda>r. (fst r, snd (snd r))) (exec_gpv (por (hor (fst (snd s))) orc) (\<A>2 (fst s) ct) (snd (snd s), tab))"
  by (simp add: W2_def exec_gpv_map_gpv_id exec_cv spmf.map_comp o_def apfst_def map_prod_def split_def)

lemma ideal_plain:
  "P.rom_game b (W1 \<A>1) (W2 \<A>2)
     = map_spmf fst (bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms) (\<lambda>sd.
         irun False b \<A>1 \<A>2 (P.pkf sd) (P.osd sd)))"
  unfolding P.rom_game_def irun_def lrun_def grun_def gtail_def exec_W1 exec_W2
  by (simp add: bind_map_spmf map_bind_spmf o_def bind_spmf_assoc spmf.map_comp map_spmf_if lhdr_def ek_in_hdr cong: if_cong)

lemma W2_lossless:
  assumes "lossless_gpv \<I>_full (\<A>2 (fst s) ct)"
  shows "lossless_gpv \<I>_full (W2 \<A>2 s ct)"
  unfolding W2_def
  by (auto intro!: lossless_inline[where \<I> = \<I>_full] assms simp add: cv_def split: sum.split)

lemma W_qb:
  assumes qb: "\<And>Pe os u F z ct y. z \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>1 (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty))
      \<Longrightarrow> y \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd (snd z)) \<union> dom (snd (snd y))) \<and> card (dom (snd (snd z)) \<union> dom (snd (snd y))) \<le> q"
    and z: "z \<in> set_spmf (exec_gpv P.ro (W1 \<A>1 Pe os) Map.empty)"
    and y: "y \<in> set_spmf (exec_gpv P.ro (W2 \<A>2 (snd (snd (snd (fst z)))) ct) (snd z))"
  shows "finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
proof -
  from z obtain yy F z0 where z0: "z0 \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>1 (\<lambda>a. (Pe a, uW os F yy a)) os) ({}, Map.empty))"
    and zz: "z = (((fst (fst z0), uW os F yy), fst (snd (fst z0)), fst (snd (snd (fst z0))), (snd (snd (snd (fst z0))), F, fst (snd z0))), snd (snd z0))"
    by (auto simp add: exec_W1)
  from y obtain y0 where y0: "y0 \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>2 (snd (snd (snd (fst z0)))) ct) (snd z0))"
    and yy: "snd y = snd (snd y0)"
    unfolding zz by (auto simp add: exec_W2)
  from qb[OF z0 y0] show ?thesis by (simp add: zz yy)
qed

subsection \<open>The theorem\<close>

lemma hop:
  assumes l1: "\<And>P os. lossless_gpv \<I>_full (\<A>1 P os)" and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and hq: "\<And>b Pe os u F r. r \<in> set_spmf (lrun True b \<A>1 \<A>2 Pe os u F) \<Longrightarrow> finite (snd r) \<and> card (snd r) \<le> qH"
  shows "\<bar>spmf (lgame b \<A>1 \<A>2) True - spmf (P.rom_game b (W1 \<A>1) (W2 \<A>2)) True\<bar>
       \<le> real (length hs) * (real (length atoms) / real CARD('z)) + real (length hs) * (real qH / real CARD('z))"
proof -
  let ?sd = "sampf (\<lambda>_ :: 'a. pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) atoms"
  let ?R = "\<lambda>sd. bind_spmf (spmf_of_set UNIV) (\<lambda>F. lrun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (lab sd F) F)"
  let ?I = "\<lambda>sd. irun True b \<A>1 \<A>2 (P.pkf sd) (P.osd sd)"
  let ?B = "\<lambda>sd. map_spmf (\<lambda>r. snd r \<inter> hpt sd ` set hs \<noteq> {}) (?I sd)"
  have a: "spmf (lgame b \<A>1 \<A>2) True = spmf (bind_spmf ?sd (\<lambda>sd. map_spmf fst (?R sd))) True"
    unfolding lgame_def map_bind_spmf o_def
    by (intro spmf_bind_cong_True) (rule lrun_tot)
  have b: "spmf (P.rom_game b (W1 \<A>1) (W2 \<A>2)) True = spmf (bind_spmf ?sd (\<lambda>sd. map_spmf fst (?I sd))) True"
    unfolding ideal_plain map_bind_spmf o_def irun_def
    by (intro spmf_bind_cong_True) (rule lrun_tot)
  have c: "\<bar>spmf (bind_spmf ?sd (\<lambda>sd. map_spmf fst (?R sd))) True - spmf (bind_spmf ?sd (\<lambda>sd. map_spmf fst (?I sd))) True\<bar>
      \<le> spmf (bind_spmf ?sd (\<lambda>sd. if Dist sd then ?B sd else return_spmf True)) True"
  proof (rule abs_bind_le)
    fix sd
    show "\<bar>spmf (map_spmf fst (?R sd)) True - spmf (map_spmf fst (?I sd)) True\<bar>
        \<le> spmf (if Dist sd then ?B sd else return_spmf True) True"
    proof (cases "Dist sd")
      case True
      then show ?thesis using hop_fixed[OF l1 l2 True, of b] by simp
    next
      case False
      have "\<bar>spmf X True - spmf Y True\<bar> \<le> 1" for X Y :: "bool spmf"
        using pmf_le_1[of X "Some True"] pmf_le_1[of Y "Some True"] pmf_nonneg[of X "Some True"] pmf_nonneg[of Y "Some True"]
        by linarith
      then show ?thesis using False by simp
    qed
  qed
  have d: "spmf (bind_spmf ?sd (\<lambda>sd. if Dist sd then ?B sd else return_spmf True)) True
      \<le> spmf (bind_spmf ?sd (\<lambda>sd. return_spmf (\<not> Dist sd))) True + spmf (bind_spmf ?sd ?B) True"
    by (rule spmf_bind_le_add) simp
  have e: "bind_spmf ?sd (\<lambda>sd. return_spmf (\<not> Dist sd)) = map_spmf (\<lambda>sd. \<not> Dist sd) ?sd"
    by (simp add: map_spmf_conv_bind_spmf)
  note cl = clash_bound
  have bb: "spmf (bind_spmf ?sd ?B) True \<le> real (length hs) * (real qH / real CARD('z))"
    by (rule bad_bound) (erule hq)
  show ?thesis unfolding a b using c d cl bb unfolding e by linarith
qed

text \<open>
  Static secrecy with the seed hashes published. The adversary's stages are lossless, ask the
  hash at no more than qH points and the derivation oracle at no more than q points. Its
  advantage in the game with labelled keys and the hash oracle is at most the bound of theorem
  \<open>rom_secrecy\<close> for the setting without labels (IND-CPA of the KEM whose public key is ek alone,
  the mask and the body terms, and 2q over the number of message keys), for the adversary that
  answers the hash itself, plus twice (honest atoms) times (atoms + qH) over the number of z.
\<close>

theorem leaf_secrecy:
  assumes l1: "\<And>P os. lossless_gpv \<I>_full (\<A>1 P os)" and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and hq: "\<And>b Pe os u F r. r \<in> set_spmf (lrun True b \<A>1 \<A>2 Pe os u F) \<Longrightarrow> finite (snd r) \<and> card (snd r) \<le> qH"
    and qb: "\<And>Pe os u F z ct y. z \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>1 (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty))
      \<Longrightarrow> y \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd (snd z)) \<union> dom (snd (snd y))) \<and> card (dom (snd (snd z)) \<union> dom (snd (snd y))) \<le> q"
  shows "ladv \<A>1 \<A>2 \<le> P.rom_bound q (W1 \<A>1) (W2 \<A>2)
      + 2 * (real (length hs) * (real (length atoms + qH) / real CARD('z)))"
proof -
  have T: "\<bar>spmf (lgame True \<A>1 \<A>2) True - spmf (P.rom_game True (W1 \<A>1) (W2 \<A>2)) True\<bar>
       \<le> real (length hs) * (real (length atoms) / real CARD('z)) + real (length hs) * (real qH / real CARD('z))"
    by (rule hop[OF l1 l2]) (erule hq)
  have F: "\<bar>spmf (lgame False \<A>1 \<A>2) True - spmf (P.rom_game False (W1 \<A>1) (W2 \<A>2)) True\<bar>
       \<le> real (length hs) * (real (length atoms) / real CARD('z)) + real (length hs) * (real qH / real CARD('z))"
    by (rule hop[OF l1 l2]) (erule hq)
  have R: "P.rom_adv (W1 \<A>1) (W2 \<A>2) \<le> P.rom_bound q (W1 \<A>1) (W2 \<A>2)"
  proof (rule P.rom_secrecy_bound)
    show "lossless_gpv \<I>_full (W2 \<A>2 st ct)" for st ct by (rule W2_lossless) (rule l2)
    show "finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
      if "z \<in> set_spmf (exec_gpv P.ro (W1 \<A>1 (P.pkf sd) (P.osd sd)) Map.empty)"
        and "y \<in> set_spmf (exec_gpv P.ro (W2 \<A>2 (snd (snd (snd (fst z)))) ct) (snd z))" for sd z ct y
      by (rule W_qb[OF _ that]) (erule (1) qb)
  qed
  have ar: "real (length hs) * (real (length atoms + qH) / real CARD('z))
      = real (length hs) * (real (length atoms) / real CARD('z)) + real (length hs) * (real qH / real CARD('z))"
    by (simp add: add_divide_distrib distrib_left)
  show ?thesis unfolding ladv_def ar by (rule tri2[OF T F R[unfolded P.rom_adv_def]])
qed

end

end
