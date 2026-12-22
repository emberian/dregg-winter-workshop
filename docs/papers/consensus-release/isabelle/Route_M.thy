theory Route_M
  imports Linear_Release "HOL-Library.Function_Algebras"
begin

text \<open>
  Route M as a game. The adversary sees the honest members' public keys and chooses, for N
  honest orders, the header parts and two candidate vectors for each, and the public keys of
  the corrupted members C (fewer than t of them). The challenger seals the orders for one of
  the two vector families. The adversary then builds a batch of its own choosing: honest orders
  verbatim or altered, dropped or kept, and orders of its own, whose KEM ciphertexts the honest
  members decapsulate. Every honest member releases its sum over the batch if the batch rule
  accepts it. The adversary must choose the vectors so that their sums agree over the honest
  orders that its batch contains (by head and KEM ciphertexts); otherwise the game outputs
  False. The statement: it cannot tell which family was sealed.

  The pad here is addition in the field of a value derived from the KEM secret, the order digest
  and the member, and unpadding subtracts it, as in the code (src/linear.rs, \<open>padded\<close> and
  \<open>unpadded\<close>). With a pad XORed into the bytes of the share, as the code first had it, the
  statement is false.

  Every honest member sums the same batch here. The code enforces that: a member sums only the
  batch that its lane's decision carries (\<open>Master::release_sum\<close>, \<open>Resolver::submit_batch\<close>).
  Theory Route_M_Code has the game with the code's keys, dealer and signed releases, and says
  why one batch is needed.

  Assumptions, as games with explicit reductions:
  \<^item> the KEM is IND-CCA in the multi-user, multi-challenge form \<open>mcca_game\<close>: one key pair per
    honest member, N real-or-random challenges per key, then one batch of decapsulation
    queries, refused on that member's challenge ciphertexts;
  \<^item> G keyed by a KEM key is a PRF for two queries per key, the second chosen after the first
    answer (\<open>prf_game\<close>);
  \<^item> the order digest is collision resistant (\<open>cr_adv\<close> of theory Primitives);
  \<^item> two adversary-independent probabilities of the KEM with honest keys and fresh coins: a
    decapsulation failure (\<open>fail_prob\<close>) and two equal ciphertexts to one member (\<open>coll_prob\<close>).
\<close>

section \<open>Generic steps\<close>

lemma sum_fun_apply: "(\<Sum>i\<in>A. f i) x = (\<Sum>i\<in>A. f i x)"
  for f :: "'i \<Rightarrow> 'x \<Rightarrow> 'v::comm_monoid_add"
  by (induction A rule: infinite_finite_induct) simp_all

text \<open>Two games that are binds over the same distribution and agree outside an event differ by at
  most the probability of the event.\<close>

lemma bind_bad:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> bad x \<Longrightarrow> f x = g x"
  shows "\<bar>spmf (bind_spmf p f) True - spmf (bind_spmf p g) True\<bar> \<le> spmf (map_spmf bad p) True"
proof -
  have le: "spmf (bind_spmf p f') True \<le> spmf (bind_spmf p g') True + spmf (map_spmf bad p) True"
    if "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> bad x \<Longrightarrow> f' x = g' x" for f' g' :: "'a \<Rightarrow> bool spmf"
  proof -
    have "spmf (bind_spmf p f') True \<le> spmf (bind_spmf p g') True + spmf (bind_spmf p (\<lambda>x. return_spmf (bad x))) True"
    proof (rule spmf_bind_le_add)
      fix x assume x: "x \<in> set_spmf p"
      show "spmf (f' x) True \<le> spmf (g' x) True + spmf (return_spmf (bad x)) True"
      proof (cases "bad x")
        case True
        have "spmf (f' x) True \<le> 1" by (simp add: pmf_le_1)
        moreover have "0 \<le> spmf (g' x) True" by simp
        ultimately have "spmf (f' x) True \<le> spmf (g' x) True + 1" by linarith
        then show ?thesis using True by simp
      next
        case False
        then show ?thesis using that[OF x] by simp
      qed
    qed
    then show ?thesis by (simp add: map_spmf_conv_bind_spmf)
  qed
  have 1: "spmf (bind_spmf p f) True \<le> spmf (bind_spmf p g) True + spmf (map_spmf bad p) True"
    by (rule le) (rule assms)
  have 2: "spmf (bind_spmf p g) True \<le> spmf (bind_spmf p f) True + spmf (map_spmf bad p) True"
    by (rule le) (rule assms[symmetric])
  show ?thesis using 1 2 by linarith
qed

text \<open>An event of the first and third samples of a run, whatever happens between and after, is
  at most as likely as under those two samples alone.\<close>

lemma marginal_le:
  assumes "\<And>s z c r. s \<in> set_spmf S \<Longrightarrow> z \<in> set_spmf (A s) \<Longrightarrow> c \<in> set_spmf Cs \<Longrightarrow> r \<in> set_spmf (R s z c)
      \<Longrightarrow> E' r = E s c"
  shows "spmf (map_spmf E' (bind_spmf S (\<lambda>s. bind_spmf (A s) (\<lambda>z. bind_spmf Cs (\<lambda>c. R s z c))))) True
      \<le> spmf (bind_spmf S (\<lambda>s. map_spmf (E s) Cs)) True"
proof -
  have "spmf (map_spmf E' (bind_spmf S (\<lambda>s. bind_spmf (A s) (\<lambda>z. bind_spmf Cs (\<lambda>c. R s z c))))) True
      = spmf (bind_spmf S (\<lambda>s. bind_spmf (A s) (\<lambda>z. bind_spmf Cs (\<lambda>c. map_spmf E' (R s z c))))) True"
    by (simp add: map_bind_spmf o_def)
  also have "\<dots> \<le> spmf (bind_spmf S (\<lambda>s. map_spmf (E s) Cs)) True"
  proof (rule spmf_bind_mono)
    fix s assume s: "s \<in> set_spmf S"
    show "spmf (bind_spmf (A s) (\<lambda>z. bind_spmf Cs (\<lambda>c. map_spmf E' (R s z c)))) True \<le> spmf (map_spmf (E s) Cs) True"
    proof (rule spmf_bind_le_const)
      fix z assume z: "z \<in> set_spmf (A s)"
      have "spmf (bind_spmf Cs (\<lambda>c. map_spmf E' (R s z c))) True \<le> spmf (bind_spmf Cs (\<lambda>c. return_spmf (E s c))) True"
      proof (rule spmf_bind_mono)
        fix c assume c: "c \<in> set_spmf Cs"
        have e: "map_spmf E' (R s z c) = map_spmf (\<lambda>_. E s c) (R s z c)"
          by (rule map_spmf_cong[OF refl]) (rule assms[OF s z c])
        show "spmf (map_spmf E' (R s z c)) True \<le> spmf (return_spmf (E s c)) True"
        proof (cases "E s c")
          case True
          then show ?thesis by (simp add: pmf_le_1)
        next
          case False
          then show ?thesis unfolding e by (simp add: spmf_map vimage_def)
        qed
      qed
      then show "spmf (bind_spmf Cs (\<lambda>c. map_spmf E' (R s z c))) True \<le> spmf (map_spmf (E s) Cs) True"
        by (simp add: map_spmf_conv_bind_spmf)
    qed simp
  qed
  finally show ?thesis .
qed

text \<open>Translating a uniformly sampled function at the listed points preserves its distribution.\<close>

lemma sampf_translate:
  fixes a :: "'x \<Rightarrow> 'v::{ab_group_add,finite}"
  shows "map_spmf (\<lambda>g p. if p \<in> set xs then g p + a p else g p) (sampf (\<lambda>_. spmf_of_set UNIV) xs)
       = sampf (\<lambda>_. spmf_of_set UNIV) xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  let ?U = "spmf_of_set (UNIV :: 'v set)"
  let ?T = "\<lambda>xs g p. if p \<in> set xs then g p + a p else g p"
  have tr: "?T (x # xs) (g(x := y)) = (?T xs g)(x := y + a x)" for g y
    by (auto simp add: fun_eq_iff)
  have img: "(\<lambda>y. y + a x) ` UNIV = (UNIV :: 'v set)"
  proof -
    have "z \<in> (\<lambda>y. y + a x) ` UNIV" for z :: 'v by (rule image_eqI[where x = "z - a x"]) simp_all
    then show ?thesis by blast
  qed
  have u: "map_spmf (\<lambda>y. y + a x) ?U = ?U"
  proof -
    have inj: "inj_on (\<lambda>y. y + a x) UNIV" by (auto intro: inj_onI)
    show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj] img)
  qed
  have "map_spmf (?T (x # xs)) (sampf (\<lambda>_. ?U) (x # xs))
      = bind_spmf ?U (\<lambda>y. bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>g. return_spmf (?T (x # xs) (g(x := y)))))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?U (\<lambda>y. bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>g. return_spmf ((?T xs g)(x := y + a x))))"
    by (simp only: tr)
  also have "\<dots> = bind_spmf ?U (\<lambda>y. bind_spmf (map_spmf (?T xs) (sampf (\<lambda>_. ?U) xs)) (\<lambda>g. return_spmf (g(x := y + a x))))"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?U (\<lambda>y. bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>g. return_spmf (g(x := y + a x))))"
    by (simp only: Cons.IH)
  also have "\<dots> = bind_spmf (map_spmf (\<lambda>y. y + a x) ?U) (\<lambda>y. bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>g. return_spmf (g(x := y))))"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = sampf (\<lambda>_. ?U) (x # xs)" unfolding u by simp
  finally show ?case .
qed

lemma abs_chain5:
  fixes a0 a1 a2 a3 a4 a5 :: real
  assumes "\<bar>a0 - a1\<bar> \<le> e1" "\<bar>a1 - a2\<bar> \<le> e2" "\<bar>a2 - a3\<bar> \<le> e3" "\<bar>a3 - a4\<bar> \<le> e4" "\<bar>a4 - a5\<bar> \<le> e5"
  shows "\<bar>a0 - a5\<bar> \<le> e1 + e2 + e3 + e4 + e5"
  using assms unfolding abs_le_iff by (intro conjI; linarith)

lemma abs_tri:
  fixes a b x :: real
  assumes "\<bar>a - x\<bar> \<le> e" "\<bar>b - x\<bar> \<le> f"
  shows "\<bar>a - b\<bar> \<le> e + f"
  using assms unfolding abs_le_iff by (intro conjI; linarith)

section \<open>The game\<close>

locale route_m =
  linear_release pt n t +
  K: kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf" +
  fixes digest :: "('h \<times> ('m::finite \<Rightarrow> 'f)) \<times> 'kc list \<Rightarrow> 'd"
    and G :: "'k \<Rightarrow> 'd \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f"
    and C :: "nat set"
    and N :: nat
  assumes C_sub: "C \<subseteq> {..<n}"
    and C_small: "card C < t"
    and ll_seed: "lossless_spmf seed_gen"
    and ll_coin: "lossless_spmf coin_gen"
    and ll_key: "lossless_spmf kem_key_gen"
begin

text \<open>The field-additive pad: member j's padded share is the share plus G(ss, (digest, j)).\<close>

sublocale B: linear_batch n digest "\<lambda>k d j s. s + G k (d, j)" "\<lambda>k d j w. w - G k (d, j)"
  by unfold_locales simp

definition hm :: "nat list" where "hm = filter (\<lambda>j. j \<notin> C) [0..<n]"
definition cm :: "nat list" where "cm = filter (\<lambda>j. j \<in> C) [0..<n]"
definition hp :: "(nat \<times> nat) list" where "hp = concat (map (\<lambda>i. map (Pair i) hm) [0..<N])"
definition cp :: "(nat \<times> nat) list" where "cp = concat (map (\<lambda>i. map (Pair i) cm) [0..<N])"

lemma set_hm: "set hm = {j. j < n \<and> j \<notin> C}" by (auto simp add: hm_def)
lemma set_cm: "set cm = C" using C_sub by (auto simp add: cm_def)
lemma set_hp: "set hp = {..<N} \<times> set hm" by (auto simp add: hp_def)

text \<open>Stage 1 of the adversary outputs \<open>ch\<close> = (header parts, vectors for b = False, vectors for
  b = True, the corrupted members' public keys), each indexed by order or member.\<close>

definition xsel :: "bool \<Rightarrow> (nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk) \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "xsel b ch = (if b then fst (snd (snd ch)) else fst (snd ch))"

definition pkof :: "(nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk) \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> nat \<Rightarrow> 'pk" where
  "pkof ch \<sigma> j = (if j \<in> C then snd (snd (snd ch)) j else K.kem_pk (\<sigma> j))"

definition encf where
  "encf ch \<sigma> cH cC i j = encaps_det (pkof ch \<sigma> j) (if j \<in> C then cC (i, j) else cH (i, j))"

text \<open>An order from its head, its KEM ciphertexts and its padded shares as a function of the
  order digest.\<close>

definition mko :: "'h \<times> ('m \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'kc) \<Rightarrow> (nat \<Rightarrow> 'd \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order" where
  "mko hdr cs wfn = (hdr, map cs [0..<n], map (\<lambda>j. wfn j (digest (hdr, map cs [0..<n]))) [0..<n])"

lemma mko_parts:
  "fst (mko hdr cs wfn) = hdr" "fst (snd (mko hdr cs wfn)) = map cs [0..<n]"
  "B.odig (mko hdr cs wfn) = digest (hdr, map cs [0..<n])"
  "j < n \<Longrightarrow> B.ct (mko hdr cs wfn) j = cs j"
  "j < n \<Longrightarrow> snd (snd (mko hdr cs wfn)) ! j = wfn j (digest (hdr, map cs [0..<n]))"
  by (simp_all add: mko_def B.odig_def B.ct_def)

lemma seal_order_mko:
  "B.seal_order hdr enc sh = mko hdr (\<lambda>j. fst (enc j)) (\<lambda>j d. sh j + G (snd (enc j)) (d, j))"
  by (simp add: B.seal_order_def mko_def)

text \<open>The honest orders. Pads to corrupted members are real; \<open>pf i j s d\<close> is the padded share
  of honest member j in order i, given its share s and the order digest d.\<close>

definition osf where
  "osf b ch \<omega>s enc pf = map (\<lambda>i. mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (\<lambda>j. fst (enc i j))
     (\<lambda>j d. if j \<in> C then share (\<omega>s ! i) j + G (snd (enc i j)) (d, j) else pf i j (share (\<omega>s ! i) j) d)) [0..<N]"

lemma length_osf [simp]: "length (osf b ch \<omega>s enc pf) = N"
  by (simp add: osf_def)

lemma osf_nth: "i < N \<Longrightarrow> osf b ch \<omega>s enc pf ! i = mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (\<lambda>j. fst (enc i j))
     (\<lambda>j d. if j \<in> C then share (\<omega>s ! i) j + G (snd (enc i j)) (d, j) else pf i j (share (\<omega>s ! i) j) d)"
  by (simp add: osf_def cong: if_cong)

lemma osf_ct: "i < N \<Longrightarrow> j < n \<Longrightarrow> B.ct (osf b ch \<omega>s enc pf ! i) j = fst (enc i j)"
  by (simp add: osf_nth mko_parts)

lemma osf_cong:
  assumes e1: "\<And>i j. i < N \<Longrightarrow> j < n \<Longrightarrow> fst (enc i j) = fst (enc' i j)"
    and e2: "\<And>i j. i < N \<Longrightarrow> j \<in> C \<Longrightarrow> snd (enc i j) = snd (enc' i j)"
    and e3: "\<And>i j. i < N \<Longrightarrow> j < n \<Longrightarrow> j \<notin> C
      \<Longrightarrow> pf i j (share (\<omega>s ! i) j) (digest ((fst ch i, masked (xsel b ch i) (\<omega>s ! i)), map (\<lambda>j. fst (enc i j)) [0..<n]))
        = pf' i j (share (\<omega>s ! i) j) (digest ((fst ch i, masked (xsel b ch i) (\<omega>s ! i)), map (\<lambda>j. fst (enc i j)) [0..<n]))"
  shows "osf b ch \<omega>s enc pf = osf b ch \<omega>s enc' pf'"
  unfolding osf_def
proof (rule map_cong[OF refl])
  fix i assume "i \<in> set [0..<N]"
  then have i: "i < N" by simp
  have cs: "map (\<lambda>j. fst (enc i j)) [0..<n] = map (\<lambda>j. fst (enc' i j)) [0..<n]"
    by (rule map_cong[OF refl]) (simp add: e1 i)
  show "mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (\<lambda>j. fst (enc i j))
      (\<lambda>j d. if j \<in> C then share (\<omega>s ! i) j + G (snd (enc i j)) (d, j) else pf i j (share (\<omega>s ! i) j) d)
    = mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (\<lambda>j. fst (enc' i j))
      (\<lambda>j d. if j \<in> C then share (\<omega>s ! i) j + G (snd (enc' i j)) (d, j) else pf' i j (share (\<omega>s ! i) j) d)"
    unfolding mko_def cs[symmetric] using e2[OF i] e3[OF i] by (auto intro!: map_cong)
qed

text \<open>The honest orders whose head and KEM ciphertexts occur in the batch, and the condition on
  the adversary's vectors.\<close>

definition Hset :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat set" where
  "Hset os bt = {i. i < N \<and> (\<exists>od\<in>set bt. fst od = fst (os ! i) \<and> fst (snd od) = fst (snd (os ! i)))}"

definition valid where
  "valid ch os bt \<longleftrightarrow> (\<forall>m. (\<Sum>i\<in>Hset os bt. fst (snd ch) i m) = (\<Sum>i\<in>Hset os bt. fst (snd (snd ch)) i m))"

definition fin where
  "fin A3 ch os bt s2 S = (if valid ch os bt
     then A3 s2 (if B.accepts bt then Some (map S hm) else None) else return_spmf False)"

lemma fin_cong:
  assumes "valid ch os bt \<Longrightarrow> B.accepts bt \<Longrightarrow> \<forall>j\<in>set hm. S j = S' j"
  shows "fin A3 ch os bt s2 S = fin A3 ch os bt s2 S'"
proof (cases "valid ch os bt \<and> B.accepts bt")
  case True
  have e: "map S hm = map S' hm" by (rule map_cong[OF refl]) (use assms True in auto)
  show ?thesis unfolding fin_def e by (rule refl)
next
  case False
  then show ?thesis by (auto simp add: fin_def)
qed

text \<open>The game as the code runs it (with the field-additive pad).\<close>

definition rm_game where
  "rm_game b A1 A2 A3 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     (ch, s1) \<leftarrow> (A1 (\<lambda>j. K.kem_pk (\<sigma> j)) :: _ spmf);
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     let os = map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N];
     (bt, s2) \<leftarrow> (A2 s1 os :: _ spmf);
     fin A3 ch os bt s2 (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j bt)
   }"

definition rm_adv where
  "rm_adv A1 A2 A3 = \<bar>spmf (rm_game True A1 A2 A3) True - spmf (rm_game False A1 A2 A3) True\<bar>"

section \<open>One skeleton for all hybrids\<close>

text \<open>The hybrids differ in an extra sample x, in the honest pads \<open>pf\<close>, in what a member adds for
  an order (\<open>cf\<close>), and in an event \<open>cut\<close> on which the game outputs False.\<close>

definition pre where
  "pre b X pf A1 A2 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     (ch, s1) \<leftarrow> (A1 (\<lambda>j. K.kem_pk (\<sigma> j)) :: _ spmf);
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     bind_spmf X (\<lambda>x. do {
       let os = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf x (encf ch \<sigma> cH cC));
       (bt, s2) \<leftarrow> (A2 s1 os :: _ spmf);
       return_spmf (\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) })
   }"

definition post where
  "post cf cut A3 = (\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). if cut \<sigma> cH os bt then return_spmf False
     else fin A3 ch os bt s2 (\<lambda>j. \<Sum>k<length bt. cf x \<sigma> (encf ch \<sigma> cH cC) os \<omega>s j (bt ! k)))"

definition skel where
  "skel b X pf cf cut A1 A2 A3 = bind_spmf (pre b X pf A1 A2) (post cf cut A3)"

lemma skel_def2:
  "skel b X pf cf cut A1 A2 A3 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     (ch, s1) \<leftarrow> (A1 (\<lambda>j. K.kem_pk (\<sigma> j)) :: _ spmf);
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     bind_spmf X (\<lambda>x. do {
       let os = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf x (encf ch \<sigma> cH cC));
       (bt, s2) \<leftarrow> (A2 s1 os :: _ spmf);
       if cut \<sigma> cH os bt then return_spmf False
       else fin A3 ch os bt s2 (\<lambda>j. \<Sum>k<length bt. cf x \<sigma> (encf ch \<sigma> cH cC) os \<omega>s j (bt ! k)) })
   }"
  by (simp add: skel_def pre_def post_def bind_spmf_assoc split_def Let_def cong: if_cong)

text \<open>Swapping the finishing step: the difference is at most the probability of the event on
  which the two finishing steps differ.\<close>

lemma skel_bad:
  assumes "\<And>r. r \<in> set_spmf (pre b X pf A1 A2) \<Longrightarrow> \<not> E r \<Longrightarrow> post cf cut A3 r = post cf' cut' A3 r"
  shows "\<bar>spmf (skel b X pf cf cut A1 A2 A3) True - spmf (skel b X pf cf' cut' A1 A2 A3) True\<bar>
     \<le> spmf (map_spmf E (pre b X pf A1 A2)) True"
  unfolding skel_def by (rule bind_bad) (rule assms)

text \<open>An event of the keys and the honest coins alone.\<close>

lemma pre_marginal:
  assumes "\<And>\<sigma> ch cH cC \<omega>s x os bt s2. (\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) \<in> set_spmf (pre b X pf A1 A2)
     \<Longrightarrow> E (\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) = E0 \<sigma> cH"
  shows "spmf (map_spmf E (pre b X pf A1 A2)) True
     \<le> spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. map_spmf (E0 \<sigma>) (sampf (\<lambda>_. coin_gen) hp))) True"
proof -
  define R where "R = (\<lambda>\<sigma> z cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
      bind_spmf X (\<lambda>x. bind_spmf (A2 (snd z) (osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf x (encf (fst z) \<sigma> cH cC))))
      (\<lambda>y. return_spmf (\<sigma>, fst z, cH, cC, \<omega>s, x, osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf x (encf (fst z) \<sigma> cH cC)), fst y, snd y))))))"
  have P: "pre b X pf A1 A2 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (A1 (\<lambda>j. K.kem_pk (\<sigma> j)))
      (\<lambda>z. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. R \<sigma> z cH)))"
    by (simp add: pre_def R_def split_def Let_def)
  show ?thesis unfolding P
  proof (rule marginal_le)
    fix \<sigma> z cH r
    assume "\<sigma> \<in> set_spmf (sampf (\<lambda>_. seed_gen) hm)" "z \<in> set_spmf (A1 (\<lambda>j. K.kem_pk (\<sigma> j)))"
      "cH \<in> set_spmf (sampf (\<lambda>_. coin_gen) hp)" and r: "r \<in> set_spmf (R \<sigma> z cH)"
    then have rp: "r \<in> set_spmf (pre b X pf A1 A2)" unfolding P by auto
    obtain \<sigma>' ch cH' cC \<omega>s x os bt s2 where re: "r = (\<sigma>', ch, cH', cC, \<omega>s, x, os, bt, s2)" by (cases r) auto
    have "\<sigma>' = \<sigma>" "cH' = cH" using r re by (auto simp add: R_def)
    then show "E r = E0 \<sigma> cH"
      using assms[of \<sigma>' ch cH' cC \<omega>s x os bt s2] rp re by simp
  qed
qed

lemma pre_os:
  assumes "(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) \<in> set_spmf (pre b X pf A1 A2)"
  shows "os = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf x (encf ch \<sigma> cH cC))"
  using assms by (auto simp add: pre_def split_def Let_def)

lemma pre_ct:
  assumes "(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) \<in> set_spmf (pre b X pf A1 A2)" "i < N" "j \<in> set hm"
  shows "B.ct (os ! i) j = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j)))"
proof -
  have os: "os = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf x (encf ch \<sigma> cH cC))"
    using assms(1) by (auto simp add: pre_def split_def Let_def)
  have j: "j < n" "j \<notin> C" using assms(3) by (simp_all add: set_hm)
  show ?thesis unfolding os using assms(2) j by (simp add: osf_ct encf_def pkof_def)
qed

text \<open>An x that the pads and the members' additions ignore can be dropped.\<close>

lemma skel_drop:
  assumes "lossless_spmf X" "\<And>x. pf x = pf0" "\<And>x. cf x = cf0"
  shows "skel b X pf cf cut A1 A2 A3 = skel b (return_spmf ()) (\<lambda>_. pf0) (\<lambda>_. cf0) cut A1 A2 A3"
  by (simp add: skel_def2 assms(2,3) bind_spmf_const lossless_weight_spmfD[OF assms(1)] cong: if_cong)

section \<open>The hybrids\<close>

definition chal :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat \<Rightarrow> 'kc \<Rightarrow> bool" where
  "chal os j c \<longleftrightarrow> (\<exists>i<N. B.ct (os ! i) j = c)"

definition fi :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat \<Rightarrow> 'kc \<Rightarrow> nat" where
  "fi os j c = (LEAST i. i < N \<and> B.ct (os ! i) j = c)"

lemma fi: "chal os j c \<Longrightarrow> fi os j c < N \<and> B.ct (os ! fi os j c) j = c"
  unfolding chal_def fi_def by (rule LeastI_ex)

lemma fiN: "chal os j c \<Longrightarrow> fi os j c < N"
  using fi by simp

abbreviation (input) wsh :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "wsh od j \<equiv> snd (snd od) ! j"

text \<open>Real: the pad keyed by the encapsulated secret; members decapsulate everything.\<close>

definition pf_real where "pf_real x enc i j s d = s + G (snd (enc i j)) (d, j)"

definition cf_real where
  "cf_real x \<sigma> enc os \<omega>s j od = wsh od j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct od j)) (B.odig od, j)"

text \<open>Hybrid 1: on an honest ciphertext a member uses the encapsulated secret instead.\<close>

definition cf_1 where
  "cf_1 x \<sigma> enc os \<omega>s j od = (if chal os j (B.ct od j)
     then wsh od j - G (snd (enc (fi os j (B.ct od j)) j)) (B.odig od, j) else cf_real x \<sigma> enc os \<omega>s j od)"

text \<open>Hybrid 2: the honest secrets are independent keys kr.\<close>

definition pf_2 where "pf_2 kr enc i j s d = s + G (kr (i, j)) (d, j)"

definition cf_2 where
  "cf_2 kr \<sigma> enc os \<omega>s j od = (if chal os j (B.ct od j)
     then wsh od j - G (kr (fi os j (B.ct od j), j)) (B.odig od, j) else cf_real kr \<sigma> enc os \<omega>s j od)"

text \<open>Hybrid 3: G under those keys is a random function, evaluated at the honest digest and at
  most at one more point.\<close>

definition pf_3 where "pf_3 v enc i j s d = s + fst v (i, j)"

definition cf_3 where
  "cf_3 v \<sigma> enc os \<omega>s j od = (if chal os j (B.ct od j)
     then wsh od j - (if B.odig od = B.odig (os ! fi os j (B.ct od j)) then fst v (fi os j (B.ct od j), j) else snd v (fi os j (B.ct od j), j))
     else cf_real v \<sigma> enc os \<omega>s j od)"

text \<open>Hybrid 4: the honest padded shares are uniform values u, and the pad is u minus the share.\<close>

definition pf_4 where "pf_4 v enc i j s d = fst v (i, j)"

definition cf_4 where
  "cf_4 v \<sigma> enc os \<omega>s j od = (if chal os j (B.ct od j)
     then wsh od j - (if B.odig od = B.odig (os ! fi os j (B.ct od j))
        then fst v (fi os j (B.ct od j), j) - share (\<omega>s ! fi os j (B.ct od j)) j else snd v (fi os j (B.ct od j), j))
     else cf_real v \<sigma> enc os \<omega>s j od)"

definition UU :: "((nat \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f)) spmf" where
  "UU = pair_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (sampf (\<lambda>_. spmf_of_set UNIV) hp)"

definition nocut :: "(nat \<Rightarrow> 'seed) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list
    \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> bool" where
  "nocut \<sigma> cH os bt = False"

text \<open>The two bad events: two honest orders with one KEM ciphertext for an honest member; and an
  order in the batch whose digest is an honest order's digest without its head and ciphertexts.\<close>

definition collO :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> bool" where
  "collO os \<longleftrightarrow> (\<exists>j\<in>set hm. \<exists>i<N. \<exists>i'<N. i \<noteq> i' \<and> B.ct (os ! i) j = B.ct (os ! i') j)"

definition crO :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> bool" where
  "crO os bt \<longleftrightarrow> (\<exists>od\<in>set bt. \<exists>i<N. B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i))))"

definition cut_coll where "cut_coll \<sigma> cH os bt \<longleftrightarrow> collO os"
definition cut_both where "cut_both \<sigma> cH os bt \<longleftrightarrow> collO os \<or> crO os bt"

text \<open>The two KEM probabilities, for honest keys and fresh coins; they do not depend on the
  adversary.\<close>

definition failH :: "(nat \<Rightarrow> 'seed) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> bool" where
  "failH \<sigma> cH \<longleftrightarrow> (\<exists>p\<in>set hp. K.fails (\<sigma> (snd p)) (cH p))"

definition collH :: "(nat \<Rightarrow> 'seed) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> bool" where
  "collH \<sigma> cH \<longleftrightarrow> (\<exists>j\<in>set hm. \<exists>i<N. \<exists>i'<N. i \<noteq> i'
     \<and> fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j))) = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i', j))))"

definition fail_prob where
  "fail_prob = spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. map_spmf (failH \<sigma>) (sampf (\<lambda>_. coin_gen) hp))) True"

definition coll_prob where
  "coll_prob = spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. map_spmf (collH \<sigma>) (sampf (\<lambda>_. coin_gen) hp))) True"

section \<open>The real game is the first skeleton\<close>

lemma rm_game_skel: "rm_game b A1 A2 A3 = skel b (return_spmf ()) pf_real cf_real nocut A1 A2 A3"
proof -
  have os: "map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N]
      = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf_real () (encf ch \<sigma> cH cC))" for ch \<omega>s \<sigma> cH cC
    by (simp add: osf_def seal_order_mko pf_real_def cong: if_cong)
  show ?thesis unfolding rm_game_def skel_def2 os
    by (simp add: nocut_def cf_real_def B.member_sum_def B.contrib_def cong: if_cong)
qed

definition kbody where
  "kbody b X pf cf cut A2 A3 \<sigma> ch s1 cH cC \<omega>s = bind_spmf X (\<lambda>x.
     let os = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf x (encf ch \<sigma> cH cC)) in
     bind_spmf (A2 s1 os) (\<lambda>(bt, s2). if cut \<sigma> cH os bt then return_spmf False
       else fin A3 ch os bt s2 (\<lambda>j. \<Sum>k<length bt. cf x \<sigma> (encf ch \<sigma> cH cC) os \<omega>s j (bt ! k))))"

lemma skel_kbody:
  "skel b X pf cf cut A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (\<lambda>z.
     bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
     bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s. kbody b X pf cf cut A2 A3 \<sigma> (fst z) (snd z) cH cC \<omega>s)))))"
  by (simp add: skel_def2 kbody_def split_def cong: if_cong)

lemma commute3:
  "bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. bind_spmf r (\<lambda>z. f x y z)))
   = bind_spmf q (\<lambda>y. bind_spmf r (\<lambda>z. bind_spmf p (\<lambda>x. f x y z)))"
proof -
  have "bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. bind_spmf r (\<lambda>z. f x y z)))
      = bind_spmf q (\<lambda>y. bind_spmf p (\<lambda>x. bind_spmf r (\<lambda>z. f x y z)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf q (\<lambda>y. bind_spmf r (\<lambda>z. bind_spmf p (\<lambda>x. f x y z)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma ll_U: "lossless_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)) xs)"
  by (rule lossless_sampf) simp

lemma ll_K: "lossless_spmf (sampf (\<lambda>_. kem_key_gen) xs)"
  by (rule lossless_sampf) (simp add: ll_key)

section \<open>Hop 1: decapsulation failures\<close>

lemma hop_fail:
  "\<bar>spmf (skel b (return_spmf ()) pf_real cf_real nocut A1 A2 A3) True
    - spmf (skel b (return_spmf ()) pf_real cf_1 nocut A1 A2 A3) True\<bar> \<le> fail_prob"
proof -
  let ?E = "\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). failH \<sigma> cH"
  have "\<bar>spmf (skel b (return_spmf ()) pf_real cf_real nocut A1 A2 A3) True
      - spmf (skel b (return_spmf ()) pf_real cf_1 nocut A1 A2 A3) True\<bar>
      \<le> spmf (map_spmf ?E (pre b (return_spmf ()) pf_real A1 A2)) True"
  proof (rule skel_bad)
    fix r assume r: "r \<in> set_spmf (pre b (return_spmf ()) pf_real A1 A2)" and nb: "\<not> ?E r"
    obtain \<sigma> ch cH cC \<omega>s x os bt s2 where re: "r = (\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2)" by (cases r) auto
    have nf: "\<not> failH \<sigma> cH" using nb re by simp
    have rr: "(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) \<in> set_spmf (pre b (return_spmf ()) pf_real A1 A2)" using r re by simp
    have eq: "cf_real u \<sigma> (encf ch \<sigma> cH cC) os \<omega>s j od = cf_1 u \<sigma> (encf ch \<sigma> cH cC) os \<omega>s j od"
      if j: "j \<in> set hm" for j od and u :: unit
    proof (cases "chal os j (B.ct od j)")
      case True
      let ?i = "fi os j (B.ct od j)"
      have i: "?i < N" and c: "B.ct (os ! ?i) j = B.ct od j" using fi[OF True] by simp_all
      have jn: "j < n" "j \<notin> C" using j by (simp_all add: set_hm)
      have p: "(?i, j) \<in> set hp" using i j by (simp add: set_hp)
      have "\<not> K.fails (\<sigma> j) (cH (?i, j))" using nf p by (auto simp add: failH_def)
      then have d: "decaps (K.kem_sk (\<sigma> j)) (fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j))))
          = snd (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j)))"
        by (simp add: K.fails_def split_def)
      have ct: "B.ct od j = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j)))" using c pre_ct[OF rr i j] by simp
      have k: "snd (encf ch \<sigma> cH cC ?i j) = snd (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j)))"
        using jn by (simp add: encf_def pkof_def)
      show ?thesis using True by (simp add: cf_1_def cf_real_def k d[folded ct])
    next
      case False
      then show ?thesis by (simp add: cf_1_def)
    qed
    show "post cf_real nocut A3 r = post cf_1 nocut A3 r"
      unfolding re post_def nocut_def prod.case if_False
      by (rule fin_cong) (auto intro!: sum.cong simp add: eq)
  qed
  also have "\<dots> \<le> fail_prob" unfolding fail_prob_def by (rule pre_marginal) simp
  finally show ?thesis .
qed

section \<open>Hop 2: IND-CCA of the KEM, many users and challenges\<close>

text \<open>
  The assumption. Keys for the honest members; the adversary sees the public keys, then N
  challenges per member (ciphertext and, for b, the encapsulated secret or an independent key),
  then asks one list of decapsulations, which are refused on that member's challenge
  ciphertexts. It is implied by single-key IND-CCA with a loss of the number of members times
  N (the usual hybrid); that step is not formalized here.
\<close>

definition chlf where
  "chlf b \<sigma> cH kr = (\<lambda>p. (fst (encaps_det (K.kem_pk (\<sigma> (snd p))) (cH p)),
     if b \<or> p \<notin> set hp then snd (encaps_det (K.kem_pk (\<sigma> (snd p))) (cH p)) else kr p))"

definition ansf where
  "ansf \<sigma> chl qs = (\<lambda>q. if q \<in> set qs \<and> fst q \<in> set hm \<and> (\<forall>i<N. snd q \<noteq> fst (chl (i, fst q)))
     then Some (decaps (K.kem_sk (\<sigma> (fst q))) (snd q)) else None)"

definition mcca_game where
  "mcca_game b B1 B2 B3 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     bind_spmf (B1 (\<lambda>j. K.kem_pk (\<sigma> j))) (\<lambda>a. do {
       cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
       kr \<leftarrow> sampf (\<lambda>_. kem_key_gen) hp;
       (qs, a') \<leftarrow> (B2 a (chlf b \<sigma> cH kr) :: _ spmf);
       (B3 a' (ansf \<sigma> (chlf b \<sigma> cH kr) qs) :: bool spmf) })
   }"

definition mcca_adv where
  "mcca_adv B1 B2 B3 = \<bar>spmf (mcca_game True B1 B2 B3) True - spmf (mcca_game False B1 B2 B3) True\<bar>"

text \<open>The reduction: it seals the honest orders with the challenges (and its own encapsulations to
  the corrupted members), runs the adversary, asks the decapsulation of every ciphertext of the
  batch for every honest member, and uses the challenge secret where it is refused.\<close>

definition encR where
  "encR ch cC chl = (\<lambda>i j. if j \<in> C then encaps_det (snd (snd (snd ch)) j) (cC (i, j)) else chl (i, j))"

definition osR where
  "osR b ch \<omega>s cC chl = osf b ch \<omega>s (encR ch cC chl) (\<lambda>i j s d. s + G (snd (encR ch cC chl i j)) (d, j))"

definition qsR where
  "qsR bt = concat (map (\<lambda>j. map (\<lambda>od. (j, B.ct od j)) bt) hm)"

definition rB2 where
  "rB2 b A2 = (\<lambda>(ch, s1) chl. do {
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     (bt, s2) \<leftarrow> (A2 s1 (osR b ch \<omega>s cC chl) :: _ spmf);
     return_spmf (qsR bt, (ch, \<omega>s, encR ch cC chl, osR b ch \<omega>s cC chl, bt, s2))
   })"

definition SR where
  "SR enc os bt ans = (\<lambda>j. \<Sum>k<length bt. wsh (bt ! k) j
     - G (case ans (j, B.ct (bt ! k) j) of Some key \<Rightarrow> key | None \<Rightarrow> snd (enc (fi os j (B.ct (bt ! k) j)) j)) (B.odig (bt ! k), j))"

definition rB3 where
  "rB3 A3 = (\<lambda>(ch, \<omega>s, enc, os, bt, s2) ans. fin A3 ch os bt s2 (SR enc os bt ans))"

lemma mcca_body:
  "bind_spmf (rB2 b A2 z chl) (\<lambda>(qs, a'). rB3 A3 a' (ansf \<sigma> chl qs))
   = bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
       bind_spmf (A2 (snd z) (osR b (fst z) \<omega>s cC chl)) (\<lambda>(bt, s2).
         fin A3 (fst z) (osR b (fst z) \<omega>s cC chl) bt s2 (SR (encR (fst z) cC chl) (osR b (fst z) \<omega>s cC chl) bt (ansf \<sigma> chl (qsR bt))))))"
  by (cases z) (simp add: rB2_def rB3_def bind_spmf_assoc split_def)

lemma encR_real: "encR ch cC (chlf True \<sigma> cH kr) = encf ch \<sigma> cH cC"
  by (intro ext) (simp add: encR_def chlf_def encf_def pkof_def)

lemma osR_real: "osR b ch \<omega>s cC (chlf True \<sigma> cH kr) = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf_real kr (encf ch \<sigma> cH cC))"
  by (simp add: osR_def encR_real pf_real_def[abs_def])

lemma osR_ideal: "osR b ch \<omega>s cC (chlf False \<sigma> cH kr) = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf_2 kr (encf ch \<sigma> cH cC))"
  unfolding osR_def
  by (rule osf_cong) (simp_all add: encR_def chlf_def encf_def pkof_def pf_2_def set_hp set_hm)

lemma SR_chal:
  assumes j: "j \<in> set hm" and os: "os = osf b ch \<omega>s (encf ch \<sigma> cH cC) pfx"
  shows "SR enc' os bt (ansf \<sigma> (chlf b' \<sigma> cH kr) (qsR bt)) j
    = (\<Sum>k<length bt. if chal os j (B.ct (bt ! k) j)
         then wsh (bt ! k) j - G (snd (enc' (fi os j (B.ct (bt ! k) j)) j)) (B.odig (bt ! k), j)
         else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))"
  unfolding SR_def
proof (rule sum.cong[OF refl])
  fix k assume "k \<in> {..<length bt}"
  then have k: "k < length bt" by simp
  have jn: "j < n" "j \<notin> C" using j by (simp_all add: set_hm)
  let ?c = "B.ct (bt ! k) j"
  have "(j, ?c) \<in> set (map (\<lambda>od. (j, B.ct od j)) bt)" using nth_mem[OF k] by auto
  then have q: "(j, ?c) \<in> set (qsR bt)" using j by (auto simp add: qsR_def)
  have f: "fst (chlf b' \<sigma> cH kr (i, j)) = B.ct (os ! i) j" if "i < N" for i
    using that jn by (simp add: chlf_def os osf_ct encf_def pkof_def)
  have a: "(\<forall>i<N. ?c \<noteq> fst (chlf b' \<sigma> cH kr (i, j))) \<longleftrightarrow> \<not> chal os j ?c"
    by (auto simp add: chal_def f)
  show "wsh (bt ! k) j - G (case ansf \<sigma> (chlf b' \<sigma> cH kr) (qsR bt) (j, ?c) of Some key \<Rightarrow> key
        | None \<Rightarrow> snd (enc' (fi os j ?c) j)) (B.odig (bt ! k), j)
      = (if chal os j ?c then wsh (bt ! k) j - G (snd (enc' (fi os j ?c) j)) (B.odig (bt ! k), j)
         else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))"
    using q j a by (auto simp add: ansf_def)
qed

lemma mcca_real:
  "mcca_game True A1 (rB2 b A2) (rB3 A3) = skel b (sampf (\<lambda>_. kem_key_gen) hp) pf_real cf_1 nocut A1 A2 A3"
proof -
  have inner: "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. bind_spmf (rB2 b A2 z (chlf True \<sigma> cH kr))
        (\<lambda>(qs, a'). rB3 A3 a' (ansf \<sigma> (chlf True \<sigma> cH kr) qs)))
      = bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
          kbody b (sampf (\<lambda>_. kem_key_gen) hp) pf_real cf_1 nocut A2 A3 \<sigma> (fst z) (snd z) cH cC \<omega>s))" for z \<sigma> cH
  proof -
    have e: "bind_spmf (A2 (snd z) (osR b (fst z) \<omega>s cC (chlf True \<sigma> cH kr))) (\<lambda>(bt, s2).
          fin A3 (fst z) (osR b (fst z) \<omega>s cC (chlf True \<sigma> cH kr)) bt s2
            (SR (encR (fst z) cC (chlf True \<sigma> cH kr)) (osR b (fst z) \<omega>s cC (chlf True \<sigma> cH kr)) bt (ansf \<sigma> (chlf True \<sigma> cH kr) (qsR bt))))
        = (let os = osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf_real kr (encf (fst z) \<sigma> cH cC)) in
           bind_spmf (A2 (snd z) os) (\<lambda>(bt, s2). if nocut \<sigma> cH os bt then return_spmf False
             else fin A3 (fst z) os bt s2 (\<lambda>j. \<Sum>k<length bt. cf_1 kr \<sigma> (encf (fst z) \<sigma> cH cC) os \<omega>s j (bt ! k))))"
      for kr cC \<omega>s
    proof -
      let ?os = "osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf_real kr (encf (fst z) \<sigma> cH cC))"
      have S: "SR (encf (fst z) \<sigma> cH cC) ?os bt (ansf \<sigma> (chlf True \<sigma> cH kr) (qsR bt)) j
          = (\<Sum>k<length bt. cf_1 kr \<sigma> (encf (fst z) \<sigma> cH cC) ?os \<omega>s j (bt ! k))" if "j \<in> set hm" for j bt
      proof -
        have "SR (encf (fst z) \<sigma> cH cC) ?os bt (ansf \<sigma> (chlf True \<sigma> cH kr) (qsR bt)) j
            = (\<Sum>k<length bt. if chal ?os j (B.ct (bt ! k) j)
                then wsh (bt ! k) j - G (snd (encf (fst z) \<sigma> cH cC (fi ?os j (B.ct (bt ! k) j)) j)) (B.odig (bt ! k), j)
                else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))"
          by (rule SR_chal[OF that refl])
        also have "\<dots> = (\<Sum>k<length bt. cf_1 kr \<sigma> (encf (fst z) \<sigma> cH cC) ?os \<omega>s j (bt ! k))"
          by (rule sum.cong[OF refl]) (simp add: cf_1_def cf_real_def)
        finally show ?thesis .
      qed
      show ?thesis unfolding osR_real encR_real Let_def nocut_def if_False
        by (rule bind_spmf_cong[OF refl]) (auto intro!: fin_cong simp add: S split: prod.split)
    qed
    have "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. bind_spmf (rB2 b A2 z (chlf True \<sigma> cH kr))
        (\<lambda>(qs, a'). rB3 A3 a' (ansf \<sigma> (chlf True \<sigma> cH kr) qs)))
      = bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
          bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
          (let os = osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf_real kr (encf (fst z) \<sigma> cH cC)) in
           bind_spmf (A2 (snd z) os) (\<lambda>(bt, s2). if nocut \<sigma> cH os bt then return_spmf False
             else fin A3 (fst z) os bt s2 (\<lambda>j. \<Sum>k<length bt. cf_1 kr \<sigma> (encf (fst z) \<sigma> cH cC) os \<omega>s j (bt ! k)))))))"
      by (simp only: mcca_body e)
    also have "\<dots> = bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
          kbody b (sampf (\<lambda>_. kem_key_gen) hp) pf_real cf_1 nocut A2 A3 \<sigma> (fst z) (snd z) cH cC \<omega>s))"
      unfolding kbody_def by (rule commute3)
    finally show ?thesis .
  qed
  show ?thesis unfolding mcca_game_def skel_kbody by (simp only: inner)
qed

lemma mcca_ideal:
  "mcca_game False A1 (rB2 b A2) (rB3 A3) = skel b (sampf (\<lambda>_. kem_key_gen) hp) pf_2 cf_2 nocut A1 A2 A3"
proof -
  have inner: "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. bind_spmf (rB2 b A2 z (chlf False \<sigma> cH kr))
        (\<lambda>(qs, a'). rB3 A3 a' (ansf \<sigma> (chlf False \<sigma> cH kr) qs)))
      = bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
          kbody b (sampf (\<lambda>_. kem_key_gen) hp) pf_2 cf_2 nocut A2 A3 \<sigma> (fst z) (snd z) cH cC \<omega>s))" for z \<sigma> cH
  proof -
    have e: "bind_spmf (A2 (snd z) (osR b (fst z) \<omega>s cC (chlf False \<sigma> cH kr))) (\<lambda>(bt, s2).
          fin A3 (fst z) (osR b (fst z) \<omega>s cC (chlf False \<sigma> cH kr)) bt s2
            (SR (encR (fst z) cC (chlf False \<sigma> cH kr)) (osR b (fst z) \<omega>s cC (chlf False \<sigma> cH kr)) bt (ansf \<sigma> (chlf False \<sigma> cH kr) (qsR bt))))
        = (let os = osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf_2 kr (encf (fst z) \<sigma> cH cC)) in
           bind_spmf (A2 (snd z) os) (\<lambda>(bt, s2). if nocut \<sigma> cH os bt then return_spmf False
             else fin A3 (fst z) os bt s2 (\<lambda>j. \<Sum>k<length bt. cf_2 kr \<sigma> (encf (fst z) \<sigma> cH cC) os \<omega>s j (bt ! k))))"
      for kr cC \<omega>s
    proof -
      let ?os = "osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf_2 kr (encf (fst z) \<sigma> cH cC))"
      have kr: "snd (encR (fst z) cC (chlf False \<sigma> cH kr) i j) = kr (i, j)" if "j \<in> set hm" "i < N" for i j
        using that by (simp add: encR_def chlf_def set_hp set_hm)
      have S: "SR (encR (fst z) cC (chlf False \<sigma> cH kr)) ?os bt (ansf \<sigma> (chlf False \<sigma> cH kr) (qsR bt)) j
          = (\<Sum>k<length bt. cf_2 kr \<sigma> (encf (fst z) \<sigma> cH cC) ?os \<omega>s j (bt ! k))" if j: "j \<in> set hm" for j bt
      proof -
        have "SR (encR (fst z) cC (chlf False \<sigma> cH kr)) ?os bt (ansf \<sigma> (chlf False \<sigma> cH kr) (qsR bt)) j
            = (\<Sum>k<length bt. if chal ?os j (B.ct (bt ! k) j)
                then wsh (bt ! k) j - G (snd (encR (fst z) cC (chlf False \<sigma> cH kr) (fi ?os j (B.ct (bt ! k) j)) j)) (B.odig (bt ! k), j)
                else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))"
          by (rule SR_chal[OF j refl])
        also have "\<dots> = (\<Sum>k<length bt. cf_2 kr \<sigma> (encf (fst z) \<sigma> cH cC) ?os \<omega>s j (bt ! k))"
          by (rule sum.cong[OF refl]) (simp add: cf_2_def cf_real_def kr[OF j] fiN)
        finally show ?thesis .
      qed
      show ?thesis unfolding osR_ideal Let_def nocut_def if_False
        by (rule bind_spmf_cong[OF refl]) (auto intro!: fin_cong simp add: S split: prod.split)
    qed
    have "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. bind_spmf (rB2 b A2 z (chlf False \<sigma> cH kr))
        (\<lambda>(qs, a'). rB3 A3 a' (ansf \<sigma> (chlf False \<sigma> cH kr) qs)))
      = bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
          bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
          (let os = osf b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (pf_2 kr (encf (fst z) \<sigma> cH cC)) in
           bind_spmf (A2 (snd z) os) (\<lambda>(bt, s2). if nocut \<sigma> cH os bt then return_spmf False
             else fin A3 (fst z) os bt s2 (\<lambda>j. \<Sum>k<length bt. cf_2 kr \<sigma> (encf (fst z) \<sigma> cH cC) os \<omega>s j (bt ! k)))))))"
      by (simp only: mcca_body e)
    also have "\<dots> = bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
          kbody b (sampf (\<lambda>_. kem_key_gen) hp) pf_2 cf_2 nocut A2 A3 \<sigma> (fst z) (snd z) cH cC \<omega>s))"
      unfolding kbody_def by (rule commute3)
    finally show ?thesis .
  qed
  show ?thesis unfolding mcca_game_def skel_kbody by (simp only: inner)
qed

section \<open>Hop 3: the pad generator is a PRF under a fresh KEM key\<close>

text \<open>
  The assumption: one key per honest pair (order, member). The adversary names one input per key
  and gets G under the key or a random value; then it names a second input per key and gets G
  or the random function's value (the first answer again if the input repeats).
\<close>

definition F1f where "F1f b ks v1 x1 = (\<lambda>p. if b then G (ks p) (x1 p) else v1 p)"

definition F2f where
  "F2f b ks v1 v2 x1 x2 = (\<lambda>p. if b then G (ks p) (x2 p) else if x2 p = x1 p then v1 p else v2 p)"

definition prf_game where
  "prf_game b D1 D2 D3 = do {
     (x1, a) \<leftarrow> (D1 :: _ spmf);
     ks \<leftarrow> sampf (\<lambda>_. kem_key_gen) hp;
     v1 \<leftarrow> sampf (\<lambda>_. spmf_of_set UNIV) hp;
     v2 \<leftarrow> sampf (\<lambda>_. spmf_of_set UNIV) hp;
     (x2, a') \<leftarrow> (D2 a (F1f b ks v1 x1) :: _ spmf);
     (D3 a' (F2f b ks v1 v2 x1 x2) :: bool spmf)
   }"

definition prf_adv where
  "prf_adv D1 D2 D3 = \<bar>spmf (prf_game True D1 D2 D3) True - spmf (prf_game False D1 D2 D3) True\<bar>"

definition x1f where
  "x1f b ch \<omega>s enc = (\<lambda>p. (digest ((fst ch (fst p), masked (xsel b ch (fst p)) (\<omega>s ! fst p)), map (\<lambda>j. fst (enc (fst p) j)) [0..<n]), snd p))"

definition x2f where
  "x2f os bt = (\<lambda>p. case find (\<lambda>od. B.ct od (snd p) = B.ct (os ! fst p) (snd p)) bt of
     None \<Rightarrow> (B.odig (os ! fst p), snd p) | Some od \<Rightarrow> (B.odig od, snd p))"

definition rD1 where
  "rD1 b A1 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     z \<leftarrow> (A1 (\<lambda>j. K.kem_pk (\<sigma> j)) :: _ spmf);
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     return_spmf (x1f b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC), (\<sigma>, fst z, snd z, cH, cC, \<omega>s))
   }"

definition osP where
  "osP b ch \<omega>s enc F1 = osf b ch \<omega>s enc (\<lambda>i j s d. s + F1 (i, j))"

definition rD2 where
  "rD2 b A2 = (\<lambda>(\<sigma>, ch, s1, cH, cC, \<omega>s) F1. do {
     (bt, s2) \<leftarrow> (A2 s1 (osP b ch \<omega>s (encf ch \<sigma> cH cC) F1) :: _ spmf);
     return_spmf (x2f (osP b ch \<omega>s (encf ch \<sigma> cH cC) F1) bt, (\<sigma>, ch, cH, cC, \<omega>s, osP b ch \<omega>s (encf ch \<sigma> cH cC) F1, bt, s2))
   })"

definition SP where
  "SP \<sigma> os bt F2 = (\<lambda>j. \<Sum>k<length bt. if chal os j (B.ct (bt ! k) j)
     then wsh (bt ! k) j - F2 (fi os j (B.ct (bt ! k) j), j)
     else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))"

definition rD3 where
  "rD3 A3 = (\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, os, bt, s2) F2. fin A3 ch os bt s2 (SP \<sigma> os bt F2))"

lemma x2f_at:
  assumes acc: "B.accepts bt" and j: "j < n" and k: "k < length bt" and c: "chal os j (B.ct (bt ! k) j)"
  shows "x2f os bt (fi os j (B.ct (bt ! k) j), j) = (B.odig (bt ! k), j)"
proof -
  have e: "B.ct (os ! fi os j (B.ct (bt ! k) j)) j = B.ct (bt ! k) j" using fi[OF c] by simp
  have "find (\<lambda>od. B.ct od j = B.ct (bt ! k) j) bt = Some (bt ! k)"
    unfolding find_Some_iff
  proof (intro exI[of _ k] conjI allI impI)
    fix i assume i: "i < k"
    show "\<not> B.ct (bt ! i) j = B.ct (bt ! k) j"
      using B.ciphertext_once[OF acc j, of k i] i k by auto
  qed (use k in auto)
  then show ?thesis by (simp add: x2f_def e)
qed

lemma odig_os:
  "i < N \<Longrightarrow> B.odig (osf b ch \<omega>s enc pf ! i) = fst (x1f b ch \<omega>s enc (i, j))"
  by (simp add: osf_nth mko_parts x1f_def)

lemma prf_body:
  "bind_spmf (rD1 b A1) (\<lambda>(x1, a). bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     bind_spmf (rD2 b A2 a (F1f b' ks v1 x1)) (\<lambda>(x2, a'). rD3 A3 a' (F2f b' ks v1 v2 x1 x2))))))
   = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (\<lambda>z.
     bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
     bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
     bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     let os = osP b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC) (F1f b' ks v1 (x1f b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC))) in
     bind_spmf (A2 (snd z) os) (\<lambda>(bt, s2). fin A3 (fst z) os bt s2
       (SP \<sigma> os bt (F2f b' ks v1 v2 (x1f b (fst z) \<omega>s (encf (fst z) \<sigma> cH cC)) (x2f os bt))))))))))))"
  by (simp add: rD1_def rD2_def rD3_def bind_spmf_assoc split_def Let_def)

lemma prf_real:
  "prf_game True (rD1 b A1) (rD2 b A2) (rD3 A3) = skel b (sampf (\<lambda>_. kem_key_gen) hp) pf_2 cf_2 nocut A1 A2 A3"
proof -
  have inner: "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     let os = osP b ch \<omega>s (encf ch \<sigma> cH cC) (F1f True ks v1 (x1f b ch \<omega>s (encf ch \<sigma> cH cC))) in
     bind_spmf (A2 s1 os) (\<lambda>(bt, s2). fin A3 ch os bt s2
       (SP \<sigma> os bt (F2f True ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f os bt)))))))
     = kbody b (sampf (\<lambda>_. kem_key_gen) hp) pf_2 cf_2 nocut A2 A3 \<sigma> ch s1 cH cC \<omega>s" for \<sigma> ch s1 cH cC \<omega>s
  proof -
    have os: "osP b ch \<omega>s (encf ch \<sigma> cH cC) (F1f True ks v1 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)))
        = osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf_2 ks (encf ch \<sigma> cH cC))" for ks v1
      unfolding osP_def by (rule osf_cong) (simp_all add: F1f_def pf_2_def x1f_def)
    let ?os = "\<lambda>ks. osf b ch \<omega>s (encf ch \<sigma> cH cC) (pf_2 ks (encf ch \<sigma> cH cC))"
    have S: "SP \<sigma> (?os ks) bt (F2f True ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f (?os ks) bt)) j
        = (\<Sum>k<length bt. cf_2 ks \<sigma> (encf ch \<sigma> cH cC) (?os ks) \<omega>s j (bt ! k))"
      if acc: "B.accepts bt" and j: "j \<in> set hm" for ks v1 v2 bt j
      unfolding SP_def
    proof (rule sum.cong[OF refl])
      fix k assume "k \<in> {..<length bt}"
      then have k: "k < length bt" by simp
      have jn: "j < n" using j by (simp add: set_hm)
      show "(if chal (?os ks) j (B.ct (bt ! k) j)
            then wsh (bt ! k) j - F2f True ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f (?os ks) bt) (fi (?os ks) j (B.ct (bt ! k) j), j)
            else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))
          = cf_2 ks \<sigma> (encf ch \<sigma> cH cC) (?os ks) \<omega>s j (bt ! k)"
        by (simp add: x2f_at[OF acc jn k] cf_2_def cf_real_def F2f_def)
    qed
    have "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     let os = osP b ch \<omega>s (encf ch \<sigma> cH cC) (F1f True ks v1 (x1f b ch \<omega>s (encf ch \<sigma> cH cC))) in
     bind_spmf (A2 s1 os) (\<lambda>(bt, s2). fin A3 ch os bt s2
       (SP \<sigma> os bt (F2f True ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f os bt)))))))
      = bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)) hp) (\<lambda>v2.
     bind_spmf (A2 s1 (?os ks)) (\<lambda>(bt, s2). fin A3 ch (?os ks) bt s2
       (\<lambda>j. \<Sum>k<length bt. cf_2 ks \<sigma> (encf ch \<sigma> cH cC) (?os ks) \<omega>s j (bt ! k))))))"
      unfolding os Let_def
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
         (auto intro!: fin_cong simp add: S split: prod.split)
    also have "\<dots> = kbody b (sampf (\<lambda>_. kem_key_gen) hp) pf_2 cf_2 nocut A2 A3 \<sigma> ch s1 cH cC \<omega>s"
      by (simp add: kbody_def nocut_def bind_spmf_const lossless_weight_spmfD[OF ll_U] Let_def)
    finally show ?thesis .
  qed
  show ?thesis unfolding prf_game_def prf_body skel_kbody by (simp only: inner)
qed

lemma prf_ideal:
  "prf_game False (rD1 b A1) (rD2 b A2) (rD3 A3) = skel b UU pf_3 cf_3 nocut A1 A2 A3"
proof -
  have inner: "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     let os = osP b ch \<omega>s (encf ch \<sigma> cH cC) (F1f False ks v1 (x1f b ch \<omega>s (encf ch \<sigma> cH cC))) in
     bind_spmf (A2 s1 os) (\<lambda>(bt, s2). fin A3 ch os bt s2
       (SP \<sigma> os bt (F2f False ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f os bt)))))))
     = kbody b UU pf_3 cf_3 nocut A2 A3 \<sigma> ch s1 cH cC \<omega>s" for \<sigma> ch s1 cH cC \<omega>s
  proof -
    let ?os = "\<lambda>v1. osf b ch \<omega>s (encf ch \<sigma> cH cC) (\<lambda>i j s d. s + v1 (i, j))"
    have os: "osP b ch \<omega>s (encf ch \<sigma> cH cC) (F1f False ks v1 (x1f b ch \<omega>s (encf ch \<sigma> cH cC))) = ?os v1"
      for ks v1
      unfolding osP_def by (rule osf_cong) (simp_all add: F1f_def)
    have pf3: "pf_3 v enc = (\<lambda>i j s d. s + fst v (i, j))" for v :: "(nat \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f)" and enc :: "nat \<Rightarrow> nat \<Rightarrow> 'kc \<times> 'k"
      by (intro ext) (simp add: pf_3_def)
    have S: "SP \<sigma> (?os v1) bt (F2f False ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f (?os v1) bt)) j
        = (\<Sum>k<length bt. cf_3 (v1, v2) \<sigma> (encf ch \<sigma> cH cC) (?os v1) \<omega>s j (bt ! k))"
      if acc: "B.accepts bt" and j: "j \<in> set hm" for ks v1 v2 bt j
      unfolding SP_def
    proof (rule sum.cong[OF refl])
      fix k assume "k \<in> {..<length bt}"
      then have k: "k < length bt" by simp
      have jn: "j < n" using j by (simp add: set_hm)
      show "(if chal (?os v1) j (B.ct (bt ! k) j)
            then wsh (bt ! k) j - F2f False ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f (?os v1) bt) (fi (?os v1) j (B.ct (bt ! k) j), j)
            else wsh (bt ! k) j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j)) (B.odig (bt ! k), j))
          = cf_3 (v1, v2) \<sigma> (encf ch \<sigma> cH cC) (?os v1) \<omega>s j (bt ! k)"
      proof (cases "chal (?os v1) j (B.ct (bt ! k) j)")
        case True
        let ?i = "fi (?os v1) j (B.ct (bt ! k) j)"
        have i: "?i < N" using fi[OF True] by simp
        have d: "B.odig (?os v1 ! ?i) = fst (x1f b ch \<omega>s (encf ch \<sigma> cH cC) (?i, j))"
          by (rule odig_os[OF i])
        have eqv: "(x2f (?os v1) bt (?i, j) = x1f b ch \<omega>s (encf ch \<sigma> cH cC) (?i, j))
            \<longleftrightarrow> B.odig (bt ! k) = B.odig (?os v1 ! ?i)"
          using x2f_at[OF acc jn k True] d by (simp add: x1f_def)
        show ?thesis using True eqv by (simp add: cf_3_def F2f_def)
      next
        case False
        then show ?thesis by (simp add: cf_3_def cf_real_def)
      qed
    qed
    have "bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     let os = osP b ch \<omega>s (encf ch \<sigma> cH cC) (F1f False ks v1 (x1f b ch \<omega>s (encf ch \<sigma> cH cC))) in
     bind_spmf (A2 s1 os) (\<lambda>(bt, s2). fin A3 ch os bt s2
       (SP \<sigma> os bt (F2f False ks v1 v2 (x1f b ch \<omega>s (encf ch \<sigma> cH cC)) (x2f os bt)))))))
      = bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>ks.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     bind_spmf (A2 s1 (?os v1)) (\<lambda>(bt, s2). fin A3 ch (?os v1) bt s2
       (\<lambda>j. \<Sum>k<length bt. cf_3 (v1, v2) \<sigma> (encf ch \<sigma> cH cC) (?os v1) \<omega>s j (bt ! k))))))"
      unfolding os Let_def
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
         (auto intro!: fin_cong simp add: S split: prod.split)
    also have "\<dots> = bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v1. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hp) (\<lambda>v2.
     bind_spmf (A2 s1 (?os v1)) (\<lambda>(bt, s2). fin A3 ch (?os v1) bt s2
       (\<lambda>j. \<Sum>k<length bt. cf_3 (v1, v2) \<sigma> (encf ch \<sigma> cH cC) (?os v1) \<omega>s j (bt ! k)))))"
      by (simp add: bind_spmf_const lossless_weight_spmfD[OF ll_K])
    also have "\<dots> = kbody b UU pf_3 cf_3 nocut A2 A3 \<sigma> ch s1 cH cC \<omega>s"
      by (simp add: kbody_def UU_def pair_spmf_alt_def bind_spmf_assoc nocut_def Let_def pf3)
    finally show ?thesis .
  qed
  show ?thesis unfolding prf_game_def prf_body skel_kbody by (simp only: inner)
qed

section \<open>Hop 4: change of variables\<close>

text \<open>With a uniform pad value v1 for each honest wrap, the padded share u = share + v1 is
  uniform; write the pad as u minus the share.\<close>

lemma cov: "skel b UU pf_3 cf_3 cut A1 A2 A3 = skel b UU pf_4 cf_4 cut A1 A2 A3"
proof -
  have inner: "kbody b UU pf_3 cf_3 cut A2 A3 \<sigma> ch s1 cH cC \<omega>s = kbody b UU pf_4 cf_4 cut A2 A3 \<sigma> ch s1 cH cC \<omega>s"
    for \<sigma> ch s1 cH cC \<omega>s
  proof -
    let ?s = "\<lambda>p. share (\<omega>s ! fst p) (snd p)"
    define Tr where "Tr = (\<lambda>v1 p. if p \<in> set hp then v1 p + ?s p else v1 p)"
    define TrP where "TrP = (\<lambda>v :: (nat \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f). (Tr (fst v), snd v))"
    have mT: "map_spmf TrP UU = UU"
    proof -
      have t: "map_spmf Tr (sampf (\<lambda>_. spmf_of_set UNIV) hp) = sampf (\<lambda>_. spmf_of_set UNIV) hp"
        unfolding Tr_def by (rule sampf_translate)
      have "map_spmf TrP UU = pair_spmf (map_spmf Tr (sampf (\<lambda>_. spmf_of_set UNIV) hp)) (sampf (\<lambda>_. spmf_of_set UNIV) hp)"
        by (simp add: UU_def TrP_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
      then show ?thesis unfolding t UU_def .
    qed
    let ?enc = "encf ch \<sigma> cH cC"
    have os: "osf b ch \<omega>s ?enc (pf_3 v ?enc) = osf b ch \<omega>s ?enc (pf_4 (TrP v) ?enc)" for v
      by (rule osf_cong) (auto simp add: pf_3_def pf_4_def TrP_def Tr_def set_hp set_hm add.commute)
    have cf: "cf_3 v \<sigma> ?enc os \<omega>s j od = cf_4 (TrP v) \<sigma> ?enc os \<omega>s j od" if j: "j \<in> set hm" for v os j od
    proof (cases "chal os j (B.ct od j)")
      case True
      have "fi os j (B.ct od j) < N" using fi[OF True] by simp
      then have "(fi os j (B.ct od j), j) \<in> set hp" using j by (simp add: set_hp)
      then show ?thesis using True by (simp add: cf_3_def cf_4_def TrP_def Tr_def)
    next
      case False
      then show ?thesis by (simp add: cf_3_def cf_4_def cf_real_def)
    qed
    define B4 where "B4 = (\<lambda>v. let os = osf b ch \<omega>s ?enc (pf_4 v ?enc) in bind_spmf (A2 s1 os) (\<lambda>(bt, s2).
      if cut \<sigma> cH os bt then return_spmf False
      else fin A3 ch os bt s2 (\<lambda>j. \<Sum>k<length bt. cf_4 v \<sigma> ?enc os \<omega>s j (bt ! k))))"
    have k3: "kbody b UU pf_3 cf_3 cut A2 A3 \<sigma> ch s1 cH cC \<omega>s = bind_spmf UU (\<lambda>v. B4 (TrP v))"
      unfolding kbody_def B4_def Let_def os
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
         (auto intro!: fin_cong simp add: cf split: prod.split)
    have k4: "kbody b UU pf_4 cf_4 cut A2 A3 \<sigma> ch s1 cH cC \<omega>s = bind_spmf UU B4"
      by (simp add: kbody_def B4_def)
    have m: "bind_spmf UU (\<lambda>v. B4 (TrP v)) = bind_spmf UU B4"
    proof -
      have "bind_spmf UU B4 = bind_spmf (map_spmf TrP UU) B4" by (simp only: mT)
      also have "\<dots> = bind_spmf UU (\<lambda>v. B4 (TrP v))" by (simp add: bind_map_spmf o_def)
      finally show ?thesis by (rule sym)
    qed
    show ?thesis unfolding k3 k4 by (rule m)
  qed
  have inner': "kbody b UU pf_3 cf_3 cut A2 A3 \<sigma> ch s1 cH cC = kbody b UU pf_4 cf_4 cut A2 A3 \<sigma> ch s1 cH cC"
    for \<sigma> ch s1 cH cC
    by (rule ext) (rule inner)
  show ?thesis unfolding skel_kbody by (simp only: inner')
qed

section \<open>The bad events\<close>

lemma hop_coll:
  "\<bar>spmf (skel b UU pf_4 cf_4 nocut A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_coll A1 A2 A3) True\<bar> \<le> coll_prob"
proof -
  have "\<bar>spmf (skel b UU pf_4 cf_4 nocut A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_coll A1 A2 A3) True\<bar>
      \<le> spmf (map_spmf (\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). collO os) (pre b UU pf_4 A1 A2)) True"
    by (rule skel_bad) (simp add: post_def nocut_def cut_coll_def split_def)
  also have "\<dots> \<le> coll_prob" unfolding coll_prob_def
  proof (rule pre_marginal)
    fix \<sigma> ch cH cC \<omega>s x os bt s2
    assume r: "(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) \<in> set_spmf (pre b UU pf_4 A1 A2)"
    have ct: "B.ct (os ! i) j = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j)))" if "i < N" "j \<in> set hm" for i j
      by (rule pre_ct[OF r that])
    show "(\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). collO os) (\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2) = collH \<sigma> cH"
      by (simp add: collO_def collH_def ct cong: conj_cong)
  qed
  finally show ?thesis .
qed

definition crP where
  "crP os od \<longleftrightarrow> (\<exists>i<N. B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i))))"

definition crwit where
  "crwit os bt = (case find (crP os) bt of None \<Rightarrow> None
     | Some od \<Rightarrow> Some ((fst od, fst (snd od)),
         (fst (os ! (SOME i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i))))),
          fst (snd (os ! (SOME i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i)))))))))"

lemma crwit_some:
  assumes "crO os bt"
  shows "\<exists>y. crwit os bt = Some y \<and> (\<lambda>(x, y). x \<noteq> y \<and> digest x = digest y) y"
proof -
  have "\<exists>od\<in>set bt. crP os od" using assms by (simp add: crO_def crP_def)
  then obtain od where f: "find (crP os) bt = Some od" by (metis find_None_iff not_Some_eq)
  then have "crP os od" by (auto simp add: find_Some_iff)
  then have "\<exists>i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i)))"
    by (simp add: crP_def)
  then have s: "(SOME i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i))))
      < N \<and> B.odig od = B.odig (os ! (SOME i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i)))))
      \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! (SOME i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i))))),
          fst (snd (os ! (SOME i. i < N \<and> B.odig od = B.odig (os ! i) \<and> (fst od, fst (snd od)) \<noteq> (fst (os ! i), fst (snd (os ! i)))))))"
    by (rule someI_ex)
  show ?thesis using f s by (simp add: crwit_def B.odig_def)
qed

definition rR3 where
  "rR3 b A1 A2 = bind_spmf (pre b UU pf_4 A1 A2) (\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). return_pmf (crwit os bt))"

lemma hop_cr:
  "\<bar>spmf (skel b UU pf_4 cf_4 cut_coll A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_both A1 A2 A3) True\<bar>
   \<le> cr_adv digest (rR3 b A1 A2)"
proof -
  have "\<bar>spmf (skel b UU pf_4 cf_4 cut_coll A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_both A1 A2 A3) True\<bar>
      \<le> spmf (map_spmf (\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). crO os bt) (pre b UU pf_4 A1 A2)) True"
    by (rule skel_bad) (simp add: post_def cut_coll_def cut_both_def split_def)
  also have "\<dots> \<le> spmf (map_spmf (\<lambda>(x, y). x \<noteq> y \<and> digest x = digest y)
      (bind_spmf (pre b UU pf_4 A1 A2) (\<lambda>r. return_pmf ((\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). crwit os bt) r)))) True"
  proof (rule spmf_map_pred_le_bind_option)
    fix r assume "r \<in> set_spmf (pre b UU pf_4 A1 A2)" and c: "(\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). crO os bt) r"
    obtain \<sigma> ch cH cC \<omega>s x os bt s2 where re: "r = (\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2)" by (cases r) auto
    show "\<exists>y. (\<lambda>(\<sigma>, ch, cH, cC, \<omega>s, x, os, bt, s2). crwit os bt) r = Some y \<and> (\<lambda>(x, y). x \<noteq> y \<and> digest x = digest y) y"
      using crwit_some[of os bt] c re by simp
  qed
  also have "\<dots> = cr_adv digest (rR3 b A1 A2)"
    by (simp add: cr_adv_def cr_game_def rR3_def split_def)
  finally show ?thesis .
qed

section \<open>The last hybrid does not depend on the bit\<close>

definition z_4 where
  "z_4 v \<sigma> os j od = (if chal os j (B.ct od j)
     then wsh od j - (if B.odig od = B.odig (os ! fi os j (B.ct od j)) then fst v (fi os j (B.ct od j), j) else snd v (fi os j (B.ct od j), j))
     else wsh od j - G (decaps (K.kem_sk (\<sigma> j)) (B.ct od j)) (B.odig od, j))"

text \<open>In an accepted batch without the two bad events, what an honest member adds is the sum of
  its shares of the honest orders the batch contains, plus terms in which no share occurs.\<close>

lemma cf4_split:
  assumes acc: "B.accepts bt" and j: "j \<in> set hm" and nc: "\<not> collO os" and ncr: "\<not> crO os bt"
  shows "(\<Sum>k<length bt. cf_4 v \<sigma> enc os \<omega>s j (bt ! k))
       = (\<Sum>i\<in>Hset os bt. share (\<omega>s ! i) j) + (\<Sum>k<length bt. z_4 v \<sigma> os j (bt ! k))"
proof -
  have jn: "j < n" using j by (simp add: set_hm)
  let ?c = "\<lambda>k. B.ct (bt ! k) j"
  let ?i = "\<lambda>k. fi os j (?c k)"
  define KK where "KK = {k \<in> {..<length bt}. chal os j (?c k) \<and> B.odig (bt ! k) = B.odig (os ! ?i k)}"
  have pw: "cf_4 v \<sigma> enc os \<omega>s j (bt ! k) = z_4 v \<sigma> os j (bt ! k) + (if k \<in> KK then share (\<omega>s ! ?i k) j else 0)"
    if "k < length bt" for k
    using that by (auto simp add: cf_4_def z_4_def cf_real_def KK_def fun_eq_iff algebra_simps)
  have s1: "(\<Sum>k<length bt. cf_4 v \<sigma> enc os \<omega>s j (bt ! k))
      = (\<Sum>k<length bt. z_4 v \<sigma> os j (bt ! k)) + (\<Sum>k<length bt. if k \<in> KK then share (\<omega>s ! ?i k) j else 0)"
    by (simp add: pw sum.distrib)
  have Ksub: "KK \<subseteq> {..<length bt}" by (auto simp add: KK_def)
  have s2: "(\<Sum>k<length bt. if k \<in> KK then share (\<omega>s ! ?i k) j else 0) = (\<Sum>k\<in>KK. share (\<omega>s ! ?i k) j)"
    using sum.inter_restrict[where A = "{..<length bt}" and B = KK and g = "\<lambda>k. share (\<omega>s ! ?i k) j"] Ksub
    by (simp add: Int_absorb1)
  have inj: "inj_on ?i KK"
  proof (rule inj_onI)
    fix k k' assume k: "k \<in> KK" and k': "k' \<in> KK" and e: "?i k = ?i k'"
    have ck: "chal os j (?c k)" "chal os j (?c k')" using k k' by (simp_all add: KK_def)
    have a: "B.ct (os ! ?i k) j = ?c k" using fi[OF ck(1)] by (rule conjunct2)
    have b: "B.ct (os ! ?i k') j = ?c k'" using fi[OF ck(2)] by (rule conjunct2)
    have ceq: "?c k = ?c k'" using a b e by metis
    have kl: "k < length bt" "k' < length bt" using k k' by (simp_all add: KK_def)
    show "k = k'" by (rule B.ciphertext_once[OF acc jn kl(2) kl(1) ceq])
  qed
  have img: "?i ` KK = Hset os bt"
  proof
    show "?i ` KK \<subseteq> Hset os bt"
    proof
      fix i assume "i \<in> ?i ` KK"
      then obtain k where k: "k \<in> KK" "i = ?i k" by auto
      have ch: "chal os j (?c k)" and kl: "k < length bt" and dg: "B.odig (bt ! k) = B.odig (os ! i)"
        using k by (auto simp add: KK_def)
      have iN: "i < N" using fi[OF ch] k(2) by simp
      have "fst (bt ! k) = fst (os ! i) \<and> fst (snd (bt ! k)) = fst (snd (os ! i))"
        using ncr nth_mem[OF kl] iN dg unfolding crO_def by auto
      then show "i \<in> Hset os bt" using iN kl by (auto simp add: Hset_def intro!: bexI[of _ "bt ! k"])
    qed
    show "Hset os bt \<subseteq> ?i ` KK"
    proof
      fix i assume "i \<in> Hset os bt"
      then obtain od where i: "i < N" and od: "od \<in> set bt" "fst od = fst (os ! i)" "fst (snd od) = fst (snd (os ! i))"
        by (auto simp add: Hset_def)
      obtain k where k: "k < length bt" "bt ! k = od" using od(1) by (auto simp add: in_set_conv_nth)
      have c: "?c k = B.ct (os ! i) j" using k od by (simp add: B.ct_def)
      have ch: "chal os j (?c k)" using c i by (auto simp add: chal_def)
      have ik: "?i k = i"
      proof -
        have f1: "?i k < N" using fi[OF ch] by (rule conjunct1)
        have "B.ct (os ! ?i k) j = ?c k" using fi[OF ch] by (rule conjunct2)
        then have f2: "B.ct (os ! ?i k) j = B.ct (os ! i) j" using c by metis
        show ?thesis using f1 f2 nc i j unfolding collO_def by blast
      qed
      have "B.odig (bt ! k) = B.odig (os ! ?i k)" using k od ik by (simp add: B.odig_def)
      then have "k \<in> KK" using k ch by (simp add: KK_def)
      then show "i \<in> ?i ` KK" using ik by (auto intro!: image_eqI[where x = k])
    qed
  qed
  have s3: "(\<Sum>k\<in>KK. share (\<omega>s ! ?i k) j) = (\<Sum>i\<in>Hset os bt. share (\<omega>s ! i) j)"
    using sum.reindex[OF inj, where g = "\<lambda>i. share (\<omega>s ! i) j"] img by (simp add: o_def)
  show ?thesis using s1 s2 s3 by (simp add: add.commute)
qed

lemma it_inner:
  "bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s. kbody True UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC \<omega>s)
 = bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s. kbody False UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC \<omega>s)"
proof -
  obtain h0 xs0 xs1 pkC where ch: "ch = (h0, xs0, xs1, pkC)" by (cases ch) auto
  let ?p = "order_rand (t - 1) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf"
  have nz: "0 \<notin> set (map pt cm)" using pt_nz by (auto simp add: cm_def)
  obtain q :: "'f poly" where q0: "degree q \<le> length cm" "poly q 0 = 1" "\<forall>z\<in>set (map pt cm). poly q z = 0"
    using vanishing_poly[OF nz] by auto
  have lcm: "length cm = card C"
  proof -
    have "distinct cm" by (simp add: cm_def)
    then show ?thesis using distinct_card[of cm] set_cm by simp
  qed
  have q: "degree q \<le> t - 1" "coeff q 0 = 1" "\<And>c. c \<in> C \<Longrightarrow> poly q (pt c) = 0"
    using q0 lcm C_small set_cm by (auto simp add: poly_0_coeff_0)
  define \<delta> where "\<delta> = (\<lambda>i m. xs1 i m - xs0 i m)"
  define T where "T = (\<lambda>\<omega>s :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list. map (\<lambda>(d, \<omega>). shift q d \<omega>) (zip (map \<delta> [0..<N]) \<omega>s))"
  have inv: "map_spmf T (iid N ?p) = iid N ?p"
    using iid_map_each[where F = "shift q" and p = ?p and \<delta>s = "map \<delta> [0..<N]", OF shift_order_rand]
    by (simp add: T_def)
  have Tn: "T \<omega>s ! i = shift q (\<delta> i) (\<omega>s ! i)" if "length \<omega>s = N" "i < N" for \<omega>s i
    using that by (simp add: T_def)
  have sh: "share (shift q d \<omega>) j = (\<lambda>m. share \<omega> j m - d m * poly q (pt j))"
    if "length (snd \<omega>) = t - 1" for \<omega> d j
  proof -
    have "degree q \<le> length (snd \<omega>)" using q(1) that by simp
    from shamir_eval_shift[OF this, where r = "fst \<omega>" and \<delta> = d and x = "pt j"] show ?thesis
      by (simp add: share_def shift_def)
  qed
  let ?enc = "encf ch \<sigma> cH cC"
  have key: "kbody True UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC (T \<omega>s) = kbody False UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC \<omega>s"
    if \<omega>s: "\<omega>s \<in> set_spmf (iid N ?p)" for \<omega>s
  proof -
    have l: "length \<omega>s = N" using \<omega>s by (rule set_iid_length)
    have d: "length (snd (\<omega>s ! i)) = t - 1" if "i < N" for i
    proof -
      have "\<omega>s ! i \<in> set \<omega>s" using that l by simp
      then have "\<omega>s ! i \<in> set_spmf ?p" by (rule set_iid_mem[OF \<omega>s])
      then show ?thesis by (rule set_order_rand)
    qed
    have mk: "masked (xsel True ch i) (T \<omega>s ! i) = masked (xsel False ch i) (\<omega>s ! i)" if "i < N" for i
      using that by (simp add: Tn l masked_def shift_def \<delta>_def q(2) xsel_def ch fun_eq_iff algebra_simps)
    have shC: "share (T \<omega>s ! i) j = share (\<omega>s ! i) j" if "i < N" "j \<in> C" for i j
      using that by (simp add: Tn l sh d q(3))
    have shA: "share (T \<omega>s ! i) j = (\<lambda>m. share (\<omega>s ! i) j m - \<delta> i m * poly q (pt j))" if "i < N" for i j
      using that by (simp add: Tn l sh d)
    have os: "osf True ch (T \<omega>s) ?enc (pf_4 v ?enc) = osf False ch \<omega>s ?enc (pf_4 v ?enc)" for v
      unfolding osf_def by (rule map_cong[OF refl]) (auto simp add: mk shC pf_4_def mko_def cong: if_cong intro!: map_cong)
    have S: "(\<Sum>k<length bt. cf_4 v \<sigma> ?enc os (T \<omega>s) j (bt ! k)) = (\<Sum>k<length bt. cf_4 v \<sigma> ?enc os \<omega>s j (bt ! k))"
      if acc: "B.accepts bt" and j: "j \<in> set hm" and nc: "\<not> collO os" and ncr: "\<not> crO os bt"
        and val: "valid ch os bt" for v os bt j
    proof -
      have H: "Hset os bt \<subseteq> {..<N}" by (auto simp add: Hset_def)
      have z: "(\<Sum>i\<in>Hset os bt. \<delta> i m) = 0" for m
        using val by (simp add: valid_def ch \<delta>_def sum_subtractf)
      have "(\<Sum>i\<in>Hset os bt. share (T \<omega>s ! i) j) = (\<Sum>i\<in>Hset os bt. share (\<omega>s ! i) j)"
      proof
        fix m
        have "(\<Sum>i\<in>Hset os bt. share (T \<omega>s ! i) j) m = (\<Sum>i\<in>Hset os bt. share (\<omega>s ! i) j m - \<delta> i m * poly q (pt j))"
          unfolding sum_fun_apply by (rule sum.cong[OF refl]) (use H in \<open>auto simp add: shA\<close>)
        also have "\<dots> = (\<Sum>i\<in>Hset os bt. share (\<omega>s ! i) j m)"
          by (simp add: sum_subtractf sum_distrib_right[symmetric] z)
        finally show "(\<Sum>i\<in>Hset os bt. share (T \<omega>s ! i) j) m = (\<Sum>i\<in>Hset os bt. share (\<omega>s ! i) j) m"
          by (simp add: sum_fun_apply)
      qed
      then show ?thesis unfolding cf4_split[OF acc j nc ncr] by simp
    qed
    show ?thesis unfolding kbody_def os Let_def cut_both_def
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
         (auto intro!: fin_cong simp add: S split: prod.split if_split)
  qed
  have "bind_spmf (iid N ?p) (\<lambda>\<omega>s. kbody True UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC \<omega>s)
      = bind_spmf (map_spmf T (iid N ?p)) (\<lambda>\<omega>s. kbody True UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC \<omega>s)"
    by (simp only: inv)
  also have "\<dots> = bind_spmf (iid N ?p) (\<lambda>\<omega>s. kbody True UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC (T \<omega>s))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (iid N ?p) (\<lambda>\<omega>s. kbody False UU pf_4 cf_4 cut_both A2 A3 \<sigma> ch s1 cH cC \<omega>s)"
    by (rule bind_spmf_cong[OF refl]) (rule key)
  finally show ?thesis .
qed

lemma it_step: "skel True UU pf_4 cf_4 cut_both A1 A2 A3 = skel False UU pf_4 cf_4 cut_both A1 A2 A3"
  unfolding skel_kbody by (simp only: it_inner)

section \<open>The theorem\<close>

text \<open>
  Route M, batch chosen by the adversary: the advantage of telling which of two families of
  honest vectors was sealed, when the two agree in their sum over the honest orders the batch
  contains, is at most twice the two KEM failure probabilities, plus, for each challenge bit,
  one multi-user IND-CCA advantage, one PRF advantage and one collision advantage against the
  order digest. Every reduction is a definition above.
\<close>

theorem route_m_secure:
  "rm_adv A1 A2 A3 \<le> 2 * fail_prob + 2 * coll_prob
     + mcca_adv A1 (rB2 True A2) (rB3 A3) + mcca_adv A1 (rB2 False A2) (rB3 A3)
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"
proof -
  have chain: "\<bar>spmf (rm_game b A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_both A1 A2 A3) True\<bar>
     \<le> fail_prob + mcca_adv A1 (rB2 b A2) (rB3 A3) + prf_adv (rD1 b A1) (rD2 b A2) (rD3 A3)
        + coll_prob + cr_adv digest (rR3 b A1 A2)" for b
  proof -
    have e0: "rm_game b A1 A2 A3 = skel b (return_spmf ()) pf_real cf_real nocut A1 A2 A3"
      by (rule rm_game_skel)
    have h1: "\<bar>spmf (skel b (return_spmf ()) pf_real cf_real nocut A1 A2 A3) True
        - spmf (skel b (return_spmf ()) pf_real cf_1 nocut A1 A2 A3) True\<bar> \<le> fail_prob"
      by (rule hop_fail)
    have pr: "(\<lambda>_ :: unit. pf_real ()) = pf_real" by (rule ext) simp
    have cr: "(\<lambda>_ :: unit. cf_1 ()) = cf_1" by (rule ext) simp
    have e1: "skel b (return_spmf ()) pf_real cf_1 nocut A1 A2 A3 = mcca_game True A1 (rB2 b A2) (rB3 A3)"
    proof -
      have "mcca_game True A1 (rB2 b A2) (rB3 A3) = skel b (sampf (\<lambda>_. kem_key_gen) hp) pf_real cf_1 nocut A1 A2 A3"
        by (rule mcca_real)
      also have "\<dots> = skel b (return_spmf ()) (\<lambda>_. pf_real ()) (\<lambda>_. cf_1 ()) nocut A1 A2 A3"
        by (rule skel_drop[OF ll_K]) (simp_all add: pf_real_def[abs_def] cf_1_def[abs_def] cf_real_def[abs_def] cong: if_cong)
      finally show ?thesis unfolding pr cr by (rule sym)
    qed
    have e2: "mcca_game False A1 (rB2 b A2) (rB3 A3) = prf_game True (rD1 b A1) (rD2 b A2) (rD3 A3)"
      by (simp only: mcca_ideal prf_real)
    have e3: "prf_game False (rD1 b A1) (rD2 b A2) (rD3 A3) = skel b UU pf_4 cf_4 nocut A1 A2 A3"
      by (simp only: prf_ideal cov)
    have h4: "\<bar>spmf (skel b UU pf_4 cf_4 nocut A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_coll A1 A2 A3) True\<bar> \<le> coll_prob"
      by (rule hop_coll)
    have h5: "\<bar>spmf (skel b UU pf_4 cf_4 cut_coll A1 A2 A3) True - spmf (skel b UU pf_4 cf_4 cut_both A1 A2 A3) True\<bar>
        \<le> cr_adv digest (rR3 b A1 A2)"
      by (rule hop_cr)
    have m: "\<bar>spmf (mcca_game True A1 (rB2 b A2) (rB3 A3)) True - spmf (mcca_game False A1 (rB2 b A2) (rB3 A3)) True\<bar>
        \<le> mcca_adv A1 (rB2 b A2) (rB3 A3)" by (simp add: mcca_adv_def)
    have p: "\<bar>spmf (prf_game True (rD1 b A1) (rD2 b A2) (rD3 A3)) True - spmf (prf_game False (rD1 b A1) (rD2 b A2) (rD3 A3)) True\<bar>
        \<le> prf_adv (rD1 b A1) (rD2 b A2) (rD3 A3)" by (simp add: prf_adv_def)
    show ?thesis unfolding e0
      by (rule abs_chain5[OF h1 m[folded e1] p[folded e2, unfolded e3] h4 h5])
  qed
  show ?thesis unfolding rm_adv_def
    using abs_tri[OF chain[of True] chain[of False, unfolded it_step[symmetric]]] by linarith
qed


section \<open>The two KEM probabilities, per encapsulation\<close>

text \<open>\<open>fail_prob\<close> and \<open>coll_prob\<close> are at most the number of honest encapsulations (pairs of them
  to one member) times the probability for one key pair from a fresh seed and fresh coins.\<close>

lemma sampf_marginal:
  assumes "x \<in> set xs" "\<And>y. lossless_spmf (f y)"
  shows "map_spmf (\<lambda>g. g x) (sampf f xs) = f x"
  using assms(1)
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  have ll: "lossless_spmf (sampf f ys)" by (rule lossless_sampf) (rule assms(2))
  show ?case
  proof (cases "x = y")
    case True
    have "map_spmf (\<lambda>g. g x) (sampf f (y # ys)) = bind_spmf (f y) (\<lambda>v. bind_spmf (sampf f ys) (\<lambda>_. return_spmf v))"
      using True by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = f y" by (simp add: bind_spmf_const lossless_weight_spmfD[OF ll])
    finally show ?thesis using True by simp
  next
    case False
    then have x: "x \<in> set ys" using Cons.prems by simp
    have "map_spmf (\<lambda>g. g x) (sampf f (y # ys)) = bind_spmf (f y) (\<lambda>v. map_spmf (\<lambda>g. g x) (sampf f ys))"
      using False by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = f x" unfolding Cons.IH[OF x] by (simp add: bind_spmf_const lossless_weight_spmfD[OF assms(2)])
    finally show ?thesis .
  qed
qed

lemma sampf_marginal2:
  assumes "x \<in> set xs" "x' \<in> set xs" "x \<noteq> x'" "\<And>y. lossless_spmf (f y)"
  shows "map_spmf (\<lambda>g. (g x, g x')) (sampf f xs) = pair_spmf (f x) (f x')"
  using assms(1,2)
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases "x = y")
    case True
    then have x': "x' \<in> set ys" using Cons.prems assms(3) by auto
    have "map_spmf (\<lambda>g. (g x, g x')) (sampf f (y # ys))
        = bind_spmf (f y) (\<lambda>v. map_spmf (Pair v) (map_spmf (\<lambda>g. g x') (sampf f ys)))"
      using True assms(3) by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = pair_spmf (f x) (f x')"
      unfolding sampf_marginal[where f = f, OF x' assms(4)] using True by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
    finally show ?thesis .
  next
    case False
    show ?thesis
    proof (cases "x' = y")
      case True
      then have x: "x \<in> set ys" using Cons.prems False by auto
      have "map_spmf (\<lambda>g. (g x, g x')) (sampf f (y # ys))
          = bind_spmf (f y) (\<lambda>v. map_spmf (\<lambda>w. (w, v)) (map_spmf (\<lambda>g. g x) (sampf f ys)))"
        using True False by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
      also have "\<dots> = bind_spmf (f x') (\<lambda>v. bind_spmf (f x) (\<lambda>w. return_spmf (w, v)))"
        unfolding sampf_marginal[where f = f, OF x assms(4)] using True by (simp add: map_spmf_conv_bind_spmf)
      also have "\<dots> = pair_spmf (f x) (f x')"
        unfolding pair_spmf_alt_def by (rule bind_commute_spmf)
      finally show ?thesis .
    next
      case False': False
      then have xs: "x \<in> set ys" "x' \<in> set ys" using Cons.prems False by auto
      have "map_spmf (\<lambda>g. (g x, g x')) (sampf f (y # ys)) = bind_spmf (f y) (\<lambda>_. map_spmf (\<lambda>g. (g x, g x')) (sampf f ys))"
        using False False' by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
      also have "\<dots> = pair_spmf (f x) (f x')"
        unfolding Cons.IH[OF xs] by (simp add: bind_spmf_const lossless_weight_spmfD[OF assms(4)])
      finally show ?thesis .
    qed
  qed
qed

definition fail_delta where
  "fail_delta = spmf (bind_spmf seed_gen (\<lambda>\<sigma>. map_spmf (K.fails \<sigma>) coin_gen)) True"

lemma fail_prob_bound: "fail_prob \<le> real (length hp) * fail_delta"
proof -
  let ?P = "pair_spmf (sampf (\<lambda>_. seed_gen) hm) (sampf (\<lambda>_. coin_gen) hp)"
  define R where "R = (\<lambda>i (\<sigma>, cH). K.fails (\<sigma> (snd (hp ! i))) (cH (hp ! i)))"
  have e: "fail_prob = spmf (map_spmf (\<lambda>(\<sigma>, cH). failH \<sigma> cH) ?P) True"
    by (simp add: fail_prob_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  have u: "spmf (map_spmf (\<lambda>(\<sigma>, cH). failH \<sigma> cH) ?P) True
      \<le> spmf (map_spmf (\<lambda>_. False) ?P) True + (\<Sum>i<length hp. spmf (map_spmf (R i) ?P) True)"
  proof (rule spmf_map_pred_union)
    fix x assume "x \<in> set_spmf ?P" and f: "(\<lambda>(\<sigma>, cH). failH \<sigma> cH) x"
    obtain \<sigma> cH where x: "x = (\<sigma>, cH)" by (cases x)
    from f x obtain p where p: "p \<in> set hp" "K.fails (\<sigma> (snd p)) (cH p)" by (auto simp add: failH_def)
    from p(1) obtain i where i: "i < length hp" "hp ! i = p" by (auto simp add: in_set_conv_nth)
    have "R i x" using i(2) p(2) x by (simp add: R_def)
    then show "False \<or> (\<exists>i<length hp. R i x)" using i(1) by blast
  qed
  have z: "spmf (map_spmf (\<lambda>_. False) ?P) True = 0" by (simp add: spmf_map vimage_def)
  have r: "spmf (map_spmf (R i) ?P) True = fail_delta" if "i < length hp" for i
  proof -
    have p: "hp ! i \<in> set hp" using that by simp
    then have j: "snd (hp ! i) \<in> set hm" by (auto simp add: set_hp)
    have "map_spmf (R i) ?P = map_spmf (\<lambda>(s, c). K.fails s c)
        (pair_spmf (map_spmf (\<lambda>\<sigma>. \<sigma> (snd (hp ! i))) (sampf (\<lambda>_. seed_gen) hm)) (map_spmf (\<lambda>g. g (hp ! i)) (sampf (\<lambda>_. coin_gen) hp)))"
      by (simp add: pair_map_spmf spmf.map_comp o_def R_def split_def)
    also have "\<dots> = map_spmf (\<lambda>(s, c). K.fails s c) (pair_spmf seed_gen coin_gen)"
      by (simp only: sampf_marginal[where f = "\<lambda>_. seed_gen", OF j ll_seed] sampf_marginal[where f = "\<lambda>_. coin_gen", OF p ll_coin])
    finally have eq: "map_spmf (R i) ?P = map_spmf (\<lambda>(s, c). K.fails s c) (pair_spmf seed_gen coin_gen)" .
    show ?thesis unfolding eq
      by (simp add: fail_delta_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  qed
  show ?thesis using u unfolding e z by (simp add: r)
qed

definition tl3 :: "(nat \<times> nat \<times> nat) list" where
  "tl3 = filter (\<lambda>(i, i', j). i' \<noteq> i) (List.product [0..<N] (List.product [0..<N] hm))"

lemma set_tl3: "set tl3 = {(i, i', j). j \<in> set hm \<and> i < N \<and> i' < N \<and> i' \<noteq> i}"
  by (auto simp add: tl3_def)

definition coll_delta where
  "coll_delta = spmf (bind_spmf seed_gen (\<lambda>\<sigma>. map_spmf (\<lambda>(r1, r2).
     fst (encaps_det (K.kem_pk \<sigma>) r1) = fst (encaps_det (K.kem_pk \<sigma>) r2)) (pair_spmf coin_gen coin_gen))) True"

lemma coll_prob_bound: "coll_prob \<le> real (length tl3) * coll_delta"
proof -
  let ?P = "pair_spmf (sampf (\<lambda>_. seed_gen) hm) (sampf (\<lambda>_. coin_gen) hp)"
  define R where "R = (\<lambda>k (\<sigma>, cH). case tl3 ! k of (i, i', j) \<Rightarrow>
     fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j))) = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i', j))))"
  have e: "coll_prob = spmf (map_spmf (\<lambda>(\<sigma>, cH). collH \<sigma> cH) ?P) True"
    by (simp add: coll_prob_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  have u: "spmf (map_spmf (\<lambda>(\<sigma>, cH). collH \<sigma> cH) ?P) True
      \<le> spmf (map_spmf (\<lambda>_. False) ?P) True + (\<Sum>k<length tl3. spmf (map_spmf (R k) ?P) True)"
  proof (rule spmf_map_pred_union)
    fix x assume "x \<in> set_spmf ?P" and c: "(\<lambda>(\<sigma>, cH). collH \<sigma> cH) x"
    obtain \<sigma> cH where x: "x = (\<sigma>, cH)" by (cases x)
    from c x obtain j i i' where t: "j \<in> set hm" "i < N" "i' < N" "i \<noteq> i'"
      and eq: "fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j))) = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i', j)))"
      by (auto simp add: collH_def)
    have "(i, i', j) \<in> set tl3" using t by (simp add: set_tl3)
    then obtain k where k: "k < length tl3" "tl3 ! k = (i, i', j)" by (auto simp add: in_set_conv_nth)
    show "False \<or> (\<exists>k<length tl3. R k x)" using k eq x by (auto simp add: R_def)
  qed
  have z: "spmf (map_spmf (\<lambda>_. False) ?P) True = 0" by (simp add: spmf_map vimage_def)
  have r: "spmf (map_spmf (R k) ?P) True = coll_delta" if "k < length tl3" for k
  proof -
    obtain i i' j where t: "tl3 ! k = (i, i', j)" by (cases "tl3 ! k") auto
    have "(i, i', j) \<in> set tl3" using that t by (metis nth_mem)
    then have m: "j \<in> set hm" "i < N" "i' < N" "i' \<noteq> i" by (simp_all add: set_tl3)
    have p: "(i, j) \<in> set hp" "(i', j) \<in> set hp" "(i, j) \<noteq> (i', j)" using m by (auto simp add: set_hp)
    have "map_spmf (R k) ?P = map_spmf (\<lambda>(s, c1, c2). fst (encaps_det (K.kem_pk s) c1) = fst (encaps_det (K.kem_pk s) c2))
        (pair_spmf (map_spmf (\<lambda>\<sigma>. \<sigma> j) (sampf (\<lambda>_. seed_gen) hm)) (map_spmf (\<lambda>g. (g (i, j), g (i', j))) (sampf (\<lambda>_. coin_gen) hp)))"
      by (simp add: pair_map_spmf spmf.map_comp o_def R_def t split_def)
    also have "\<dots> = map_spmf (\<lambda>(s, c1, c2). fst (encaps_det (K.kem_pk s) c1) = fst (encaps_det (K.kem_pk s) c2))
        (pair_spmf seed_gen (pair_spmf coin_gen coin_gen))"
      by (simp only: sampf_marginal[where f = "\<lambda>_. seed_gen", OF m(1) ll_seed] sampf_marginal2[where f = "\<lambda>_. coin_gen", OF p ll_coin])
    finally have eq: "map_spmf (R k) ?P = map_spmf (\<lambda>(s, c1, c2). fst (encaps_det (K.kem_pk s) c1) = fst (encaps_det (K.kem_pk s) c2))
        (pair_spmf seed_gen (pair_spmf coin_gen coin_gen))" .
    show ?thesis unfolding eq
      by (simp add: coll_delta_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  qed
  show ?thesis using u unfolding e z by (simp add: r)
qed

text \<open>With the two KEM probabilities written per encapsulation.\<close>

corollary route_m_secure_kem:
  "rm_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + mcca_adv A1 (rB2 True A2) (rB3 A3) + mcca_adv A1 (rB2 False A2) (rB3 A3)
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"
  using route_m_secure[of A1 A2 A3] fail_prob_bound coll_prob_bound by linarith

end

end
