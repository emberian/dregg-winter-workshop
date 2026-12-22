theory Cascade_Whole
  imports Cascade_Layer
begin

text \<open>
  The whole cascade (pqtr-sched, src/mint.rs, \<open>Cascade::hide\<close>, \<open>Cascade::open\<close>, \<open>Mixer::peel\<close>)
  from the statement about one honest layer (theory Cascade_Layer).

  A cascade is a list of mixers. A buyer with 32 bytes k hides a commitment cm in one layer per
  mixer, the last mixer's innermost: layer j is an encapsulation to mixer j's key with the
  coins SHAKE256(label, k, cm, j) and a body that holds the item of the layers after j, and the
  innermost body holds the commitment. Each mixer in turn opens its layer of every item of the
  batch it is handed, drops what does not open and what repeats, and sorts.

  Here \<open>nb\<close> mixers come before the honest one and \<open>na\<close> after it; the adversary chooses all
  their keys after it has seen the honest mixer's key, and it plays them: it gets every hidden
  value as the buyers post it, chooses the batch the honest mixer is handed, and sees what the
  honest mixer puts out. \<open>hl\<close> is \<open>Cascade::hide\<close>, written out; theory Cascade_Layer had the
  payload of the honest layer and the outer layers as abstract functions.

  The game is about any number of honest buyers. The adversary names their commitments and a
  sequence of swaps of two buyers. Either buyer i hides the i-th commitment, or the buyers hide
  the commitments after the swaps have been applied; any reassignment of the commitments to
  the buyers is such a sequence. A batch that holds some but not all of the honest buyers'
  items as they reach the honest mixer ends the game: the buyers whose keys are missing from
  the list discard it (module text of src/mint.rs).

  Theorem \<open>cascade_unlinkable\<close>: the advantage is at most the sum, over the swaps, of the
  advantage in the one-layer game of theory Cascade_Layer for an explicit adversary, which
  hides the other buyers' commitments itself. Corollary \<open>cascade_unlinkable_layer\<close> puts
  theorem \<open>cascade_layer_unlinkable\<close> into every term.
\<close>

section \<open>Splitting an experiment by a condition\<close>

lemma bind_split_if:
  "spmf (bind_spmf p (\<lambda>y. if P y then f y else h y)) x
   = spmf (bind_spmf p (\<lambda>y. if P y then f y else return_pmf None)) x
     + spmf (bind_spmf p (\<lambda>y. if P y then return_pmf None else h y)) x"
proof -
  have "spmf (bind_spmf p (\<lambda>y. if P y then f y else h y)) x
      = (\<integral>y. spmf (if P y then f y else return_pmf None) x + spmf (if P y then return_pmf None else h y) x \<partial>measure_spmf p)"
    unfolding spmf_bind by (rule Bochner_Integration.integral_cong) auto
  also have "\<dots> = spmf (bind_spmf p (\<lambda>y. if P y then f y else return_pmf None)) x
     + spmf (bind_spmf p (\<lambda>y. if P y then return_pmf None else h y)) x"
    by (simp add: spmf_bind integrable_spmf_fun)
  finally show ?thesis .
qed

lemma bind2_split_if:
  "spmf (bind_spmf p (\<lambda>a. bind_spmf (q a) (\<lambda>y. if P a y then f a y else h a y))) x
   = spmf (bind_spmf p (\<lambda>a. bind_spmf (q a) (\<lambda>y. if P a y then f a y else return_pmf None))) x
     + spmf (bind_spmf p (\<lambda>a. bind_spmf (q a) (\<lambda>y. if P a y then return_pmf None else h a y))) x"
proof -
  have e: "bind_spmf p (\<lambda>a. bind_spmf (q a) (G a))
      = bind_spmf (bind_spmf p (\<lambda>a. map_spmf (Pair a) (q a))) (\<lambda>z. G (fst z) (snd z))" for G :: "'b \<Rightarrow> 'c \<Rightarrow> 'a spmf"
    by (simp add: bind_spmf_assoc bind_map_spmf o_def)
  show ?thesis
    unfolding e
    by (rule bind_split_if[where P = "\<lambda>z. P (fst z) (snd z)" and f = "\<lambda>z. f (fst z) (snd z)" and h = "\<lambda>z. h (fst z) (snd z)"])
qed

section \<open>Swaps\<close>

definition swp :: "'a list \<Rightarrow> nat \<times> nat \<Rightarrow> 'a list" where
  "swp xs p = (if fst p < length xs \<and> snd p < length xs \<and> fst p \<noteq> snd p
     then xs[fst p := xs ! snd p, snd p := xs ! fst p] else xs)"

lemma length_swp [simp]: "length (swp xs p) = length xs"
  by (simp add: swp_def)

lemma length_foldl_swp [simp]: "length (foldl swp xs ps) = length xs"
  by (induction ps arbitrary: xs) simp_all

section \<open>Nested layers\<close>

context mixer
begin

text \<open>The layers of the given keys and coins around a payload, the first outermost. \<open>emb\<close> writes
  an item as a payload.\<close>

primrec nest :: "('kc \<times> 'body \<Rightarrow> 'msg) \<Rightarrow> ('pk \<times> 'coin) list \<Rightarrow> 'msg \<Rightarrow> 'msg" where
  "nest emb [] m = m"
| "nest emb (p # ps) m = emb (item (fst p) (snd p) (nest emb ps m))"

end

section \<open>The cascade\<close>

locale cascade =
  mixer seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen combine aead_enc bk_gen valid_msgs aead_dec xc la some
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and combine :: "'x::finite \<Rightarrow> 'k \<Rightarrow> 'bk::finite"
    and aead_enc :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and aead_dec :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'body \<Rightarrow> 'res"
    and xc :: "'kc \<Rightarrow> 'x"
    and la :: "'aad"
    and some :: "'msg \<Rightarrow> 'res"
  +
  fixes bs_gen :: "'bs spmf"
    and lc :: "'bs \<Rightarrow> 'cm \<Rightarrow> nat \<Rightarrow> 'coin"
    and emb :: "'kc \<times> 'body \<Rightarrow> 'msg"
    and cmm :: "'cm \<Rightarrow> 'msg"
    and nb :: nat
    and na :: nat
  assumes lossless_bs: "lossless_spmf bs_gen"
    and pay_valid: "length oi = length ik \<Longrightarrow> length oi' = length ik
      \<Longrightarrow> valid_msgs (nest emb (zip ik oi) (cmm c)) (nest emb (zip ik oi') (cmm c'))"
begin

text \<open>\<open>pay_valid\<close>: two payloads of the honest layer made with the same later keys are a valid
  pair of messages. In the code \<open>valid_msgs\<close> is equal length, a commitment is 32 bytes and
  every layer adds the same number of bytes (\<open>Cascade::hidden_len\<close>).\<close>

text \<open>\<open>Cascade::hide\<close> for the mixers \<open>ks\<close>, the first of which has index j: the payload that holds
  the item of these layers.\<close>

primrec hl :: "'pk list \<Rightarrow> nat \<Rightarrow> 'bs \<Rightarrow> 'cm \<Rightarrow> 'msg" where
  "hl [] j k cm = cmm cm"
| "hl (pk # ks) j k cm = emb (item pk (lc k cm j) (hl ks (Suc j) k cm))"

lemma hl_split:
  "hl (xs @ ys) j k cm = nest emb (zip xs (map (lc k cm) [j..<j + length xs])) (hl ys (j + length xs) k cm)"
proof (induction xs arbitrary: j)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have u: "[j..<j + length (x # xs)] = j # [Suc j..<Suc j + length xs]"
    using upt_conv_Cons[of j "j + length (x # xs)"] by simp
  show ?case unfolding u by (simp add: Cons.IH)
qed

text \<open>The one-layer setting of theory Cascade_Layer: the expansion gives the honest layer's
  coins, the coins of the layers before it and those of the layers after it.\<close>

definition xp :: "'bs \<Rightarrow> 'cm \<Rightarrow> 'coin \<times> 'coin list \<times> 'coin list" where
  "xp k cm = (lc k cm nb, map (lc k cm) [0..<nb], map (lc k cm) [Suc nb..<Suc nb + na])"

definition py :: "'pk list \<Rightarrow> 'coin list \<Rightarrow> 'cm \<Rightarrow> 'msg" where
  "py ik oi cm = nest emb (zip ik oi) (cmm cm)"

sublocale L: cascade_layer seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen combine aead_enc bk_gen
  valid_msgs aead_dec xc la some bs_gen xp "iid nb coin_gen" "iid na coin_gen" py
  by unfold_locales

text \<open>The item of buyer bytes k and commitment c as it reaches the honest mixer, and the hidden
  value the buyer posts.\<close>

definition inner :: "'pk \<Rightarrow> 'pk list \<Rightarrow> 'bs \<Rightarrow> 'cm \<Rightarrow> 'kc \<times> 'body" where
  "inner pk ik k c = item pk (lc k c nb) (hl ik (Suc nb) k c)"

definition full :: "'pk list \<Rightarrow> 'pk \<Rightarrow> 'pk list \<Rightarrow> 'bs \<Rightarrow> 'cm \<Rightarrow> 'msg" where
  "full prs pk ik k c = hl (prs @ pk # ik) 0 k c"

lemma inner_eq:
  assumes "length ik = na"
  shows "item pk (fst (xp k c)) (py ik (snd (snd (xp k c))) c) = inner pk ik k c"
  using hl_split[of ik "[]" "Suc nb" k c] assms by (simp add: xp_def py_def inner_def)

lemma full_eq:
  assumes "length prs = nb"
  shows "nest emb (zip prs (fst (snd (xp k c)))) (emb (inner pk ik k c)) = full prs pk ik k c"
  using hl_split[of prs "pk # ik" 0 k c] assms by (simp add: xp_def inner_def full_def)

section \<open>The game\<close>

text \<open>Stage 1 outputs ((the keys before, the keys after, the commitments, the swaps), state).\<close>

definition ypre where "ypre y = fst (fst y)"
definition yik where "yik y = fst (snd (fst y))"
definition ycm where "ycm y = fst (snd (snd (fst y)))"
definition ysw where "ysw y = snd (snd (snd (fst y)))"

definition okk where "okk y \<longleftrightarrow> length (ypre y) = nb \<and> length (yik y) = na"

text \<open>The commitments after the first t swaps.\<close>

definition asg where "asg t y = foldl swp (ycm y) (take t (ysw y))"

lemma length_asg [simp]: "length (asg t y) = length (ycm y)"
  by (simp add: asg_def)

lemma asg_0 [simp]: "asg 0 y = ycm y"
  by (simp add: asg_def)

lemma asg_Suc:
  "asg (Suc t) y = (if t < length (ysw y) then swp (asg t y) (ysw y ! t) else asg t y)"
  by (simp add: asg_def take_Suc_conv_app_nth)

text \<open>After the hidden values are posted: the adversary chooses the batch; if it holds all of
  the buyers' items as they reach the honest mixer, or none, the adversary sees what the
  honest mixer puts out for it. IN l is buyer l's item at the honest mixer, FU l its hidden
  value.\<close>

definition ntl where
  "ntl \<A>2 \<A>3 sk st N IN FU = bind_spmf (\<A>2 st (map FU [0..<N])) (\<lambda>z.
     if (\<forall>l<N. IN l \<in> set (fst z)) \<or> (\<forall>l<N. IN l \<notin> set (fst z))
     then \<A>3 (snd z) ((\<lambda>it. dec sk (toq it)) ` set (fst z)) else return_pmf None)"

lemma ntl_cong:
  assumes "\<And>l. l < N \<Longrightarrow> IN l = IN' l" "\<And>l. l < N \<Longrightarrow> FU l = FU' l"
  shows "ntl \<A>2 \<A>3 sk st N IN FU = ntl \<A>2 \<A>3 sk st N IN' FU'"
proof -
  have m: "map FU [0..<N] = map FU' [0..<N]" using assms(2) by simp
  show ?thesis unfolding ntl_def m using assms(1) by simp
qed

text \<open>Buyer l has fresh bytes and hides the l-th commitment of the list a.\<close>

definition ntail where
  "ntail \<A>2 \<A>3 pk sk y a = bind_spmf (sampf (\<lambda>_. bs_gen) [0..<length a]) (\<lambda>kf.
     ntl \<A>2 \<A>3 sk (snd y) (length a) (\<lambda>l. inner pk (yik y) (kf l) (a ! l)) (\<lambda>l. full (ypre y) pk (yik y) (kf l) (a ! l)))"

definition ngame where
  "ngame af \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     if okk y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (af y) else return_pmf None))"

text \<open>The advantage in telling the commitments as named from the commitments after T swaps.\<close>

definition nadv where
  "nadv T \<A>1 \<A>2 \<A>3 = \<bar>spmf (ngame (asg 0) \<A>1 \<A>2 \<A>3) True - spmf (ngame (asg T) \<A>1 \<A>2 \<A>3) True\<bar>"

section \<open>The adversary for swap t\<close>

text \<open>Swap t counts if it names two different buyers.\<close>

definition vs where
  "vs t y \<longleftrightarrow> okk y \<and> t < length (ysw y) \<and> fst (ysw y ! t) < length (ycm y) \<and> snd (ysw y ! t) < length (ycm y)
     \<and> fst (ysw y ! t) \<noteq> snd (ysw y ! t)"

lemma asg_Suc_not: "okk y \<Longrightarrow> \<not> vs t y \<Longrightarrow> asg (Suc t) y = asg t y"
  by (auto simp add: asg_Suc vs_def swp_def)

lemma asg_Suc_vs:
  "vs t y \<Longrightarrow> asg (Suc t) y = (asg t y)[fst (ysw y ! t) := asg t y ! snd (ysw y ! t), snd (ysw y ! t) := asg t y ! fst (ysw y ! t)]"
  by (simp add: asg_Suc vs_def swp_def)

text \<open>Stage 1 for the one-layer game: the two commitments the swap exchanges.\<close>

definition N1 where
  "N1 t \<A>1 pk = bind_spmf (\<A>1 pk) (\<lambda>y.
     if vs t y then return_spmf ((yik y, asg t y ! fst (ysw y ! t), asg t y ! snd (ysw y ! t)), (y, pk))
     else return_pmf None)"

text \<open>Buyer l's item at the honest mixer and its hidden value, with the two challenge items at
  the swapped buyers i and j; u0 and u1 are the earlier layers' coins of the two.\<close>

definition inn where
  "inn i j h0 h1 pk ik kf a l = (if l = i then h0 else if l = j then h1 else inner pk ik (kf l) (a ! l))"

definition ful where
  "ful i j prs u0 u1 h0 h1 pk ik kf a l = (if l = i then nest emb (zip prs u0) (emb h0)
     else if l = j then nest emb (zip prs u1) (emb h1) else full prs pk ik (kf l) (a ! l))"

text \<open>Stage 2 for the one-layer game: it hides the other buyers' commitments, wraps the two
  challenge items in the earlier layers, and passes the batch on if it holds all buyers'
  items or none.\<close>

definition n2 where
  "n2 \<A>2 st i j prs u0 u1 h0 h1 pk ik a = bind_spmf (sampf (\<lambda>_. bs_gen) [0..<length a]) (\<lambda>kf.
     bind_spmf (\<A>2 st (map (ful i j prs u0 u1 h0 h1 pk ik kf a) [0..<length a])) (\<lambda>z.
       if (\<forall>l<length a. inn i j h0 h1 pk ik kf a l \<in> set (fst z)) \<or> (\<forall>l<length a. inn i j h0 h1 pk ik kf a l \<notin> set (fst z))
       then return_spmf z else return_pmf None))"

definition N2 where
  "N2 t \<A>2 s h0 h1 = n2 \<A>2 (snd (fst (fst s))) (fst (ysw (fst (fst s)) ! t)) (snd (ysw (fst (fst s)) ! t))
     (ypre (fst (fst s))) (fst (snd s)) (snd (snd s)) h0 h1 (snd (fst s)) (yik (fst (fst s))) (asg t (fst (fst s)))"

text \<open>What stage 2 and the honest mixer's output amount to.\<close>

lemma inn_both:
  assumes i: "i < length a" and j: "j < length a" and ij: "i \<noteq> j"
    and C: "(\<forall>l<length a. inn i j h0 h1 pk ik kf a l \<in> set B) \<or> (\<forall>l<length a. inn i j h0 h1 pk ik kf a l \<notin> set B)"
  shows "(h0 \<in> set B) = (h1 \<in> set B)"
proof -
  have a0: "inn i j h0 h1 pk ik kf a i = h0" by (simp add: inn_def)
  have a1: "inn i j h0 h1 pk ik kf a j = h1" using ij by (simp add: inn_def)
  from C show ?thesis
  proof (elim disjE)
    assume A: "\<forall>l<length a. inn i j h0 h1 pk ik kf a l \<in> set B"
    from A i have "inn i j h0 h1 pk ik kf a i \<in> set B" by blast
    moreover from A j have "inn i j h0 h1 pk ik kf a j \<in> set B" by blast
    ultimately show ?thesis unfolding a0 a1 by simp
  next
    assume A: "\<forall>l<length a. inn i j h0 h1 pk ik kf a l \<notin> set B"
    from A i have "inn i j h0 h1 pk ik kf a i \<notin> set B" by blast
    moreover from A j have "inn i j h0 h1 pk ik kf a j \<notin> set B" by blast
    ultimately show ?thesis unfolding a0 a1 by simp
  qed
qed

lemma aon_step:
  assumes "C \<Longrightarrow> (h0 \<in> set (fst z)) = (h1 \<in> set (fst z))"
  shows "bind_spmf (if C then return_spmf z else return_pmf None)
          (\<lambda>z. if (h0 \<in> set (fst z)) = (h1 \<in> set (fst z)) then \<A>3 (snd z) (outs False sk m0 m1 h0 h1 (fst z)) else return_pmf None)
      = (if C then \<A>3 (snd z) ((\<lambda>it. dec sk (toq it)) ` set (fst z)) else return_pmf None)"
  using assms by (cases C) (simp_all add: outs_def)

lemma mtail_n2:
  assumes i: "i < length a" and j: "j < length a" and ij: "i \<noteq> j"
  shows "bind_spmf (n2 \<A>2 st i j prs u0 u1 h0 h1 pk ik a) (\<lambda>z.
       if (h0 \<in> set (fst z)) = (h1 \<in> set (fst z)) then \<A>3 (snd z) (outs False sk m0 m1 h0 h1 (fst z)) else return_pmf None)
     = bind_spmf (sampf (\<lambda>_. bs_gen) [0..<length a]) (\<lambda>kf.
         ntl \<A>2 \<A>3 sk st (length a) (inn i j h0 h1 pk ik kf a) (ful i j prs u0 u1 h0 h1 pk ik kf a))"
  unfolding n2_def ntl_def bind_spmf_assoc
  apply (intro bind_spmf_cong refl)
  apply (rule aon_step)
  apply (erule inn_both[OF i j ij])
  done

lemma cT_step:
  assumes v: "vs t y"
  defines "i \<equiv> fst (ysw y ! t)" and "j \<equiv> snd (ysw y ! t)" and "a \<equiv> asg t y"
  shows "L.cT b (N2 t \<A>2) \<A>3 \<sigma> ((yik y, a ! i, a ! j), (y, K.kem_pk \<sigma>))
        (xp k0 (if b then a ! i else a ! j)) (xp k1 (if b then a ! j else a ! i))
     = bind_spmf (sampf (\<lambda>_. bs_gen) [0..<length a]) (\<lambda>kf. ntl \<A>2 \<A>3 (K.kem_sk \<sigma>) (snd y) (length a)
          (\<lambda>l. inner (K.kem_pk \<sigma>) (yik y) ((kf(j := k1, i := k0)) l) ((if b then a else asg (Suc t) y) ! l))
          (\<lambda>l. full (ypre y) (K.kem_pk \<sigma>) (yik y) ((kf(j := k1, i := k0)) l) ((if b then a else asg (Suc t) y) ! l)))"
proof -
  define cA where "cA = (if b then a ! i else a ! j)"
  define cB where "cB = (if b then a ! j else a ! i)"
  define a' where "a' = (if b then a else asg (Suc t) y)"
  from v have iN: "i < length a" and jN: "j < length a" and ij: "i \<noteq> j"
    and lp: "length (ypre y) = nb" and li: "length (yik y) = na"
    by (simp_all add: vs_def okk_def i_def j_def a_def)
  have sa: "asg (Suc t) y = a[i := a ! j, j := a ! i]"
    using asg_Suc_vs[OF v] by (simp add: i_def j_def a_def)
  have ai: "a' ! i = cA" using iN jN ij by (simp add: a'_def cA_def sa nth_list_update)
  have aj: "a' ! j = cB" using iN jN ij by (simp add: a'_def cB_def sa nth_list_update)
  have al: "a' ! l = a ! l" if "l \<noteq> i" "l \<noteq> j" for l using that by (simp add: a'_def sa)
  have lx: "length (snd (snd (xp k c))) = length (yik y)" for k c by (simp add: xp_def li)
  have val: "valid_msgs (py (yik y) (snd (snd (if b then xp k0 cA else xp k1 cB))) (a ! i))
      (py (yik y) (snd (snd (if b then xp k1 cB else xp k0 cA))) (a ! j))"
    unfolding py_def by (rule pay_valid) (simp_all add: lx)
  have h0: "item (K.kem_pk \<sigma>) (fst (xp k0 cA)) (py (yik y) (snd (snd (xp k0 cA))) cA) = inner (K.kem_pk \<sigma>) (yik y) k0 cA"
    by (rule inner_eq[OF li])
  have h1: "item (K.kem_pk \<sigma>) (fst (xp k1 cB)) (py (yik y) (snd (snd (xp k1 cB))) cB) = inner (K.kem_pk \<sigma>) (yik y) k1 cB"
    by (rule inner_eq[OF li])
  have IN: "inn i j (inner (K.kem_pk \<sigma>) (yik y) k0 cA) (inner (K.kem_pk \<sigma>) (yik y) k1 cB) (K.kem_pk \<sigma>) (yik y) kf a l
      = inner (K.kem_pk \<sigma>) (yik y) ((kf(j := k1, i := k0)) l) (a' ! l)" for kf l
    using ij by (cases "l = i"; cases "l = j") (simp_all add: inn_def ai aj al)
  have FU: "ful i j (ypre y) (fst (snd (xp k0 cA))) (fst (snd (xp k1 cB))) (inner (K.kem_pk \<sigma>) (yik y) k0 cA) (inner (K.kem_pk \<sigma>) (yik y) k1 cB)
        (K.kem_pk \<sigma>) (yik y) kf a l
      = full (ypre y) (K.kem_pk \<sigma>) (yik y) ((kf(j := k1, i := k0)) l) (a' ! l)" for kf l
    using ij by (cases "l = i"; cases "l = j") (simp_all add: ful_def ai aj al full_eq[OF lp])
  have "L.cT b (N2 t \<A>2) \<A>3 \<sigma> ((yik y, a ! i, a ! j), (y, K.kem_pk \<sigma>)) (xp k0 cA) (xp k1 cB)
      = mtail False (N2 t \<A>2) \<A>3 (K.kem_sk \<sigma>)
          (py (yik y) (snd (snd (if b then xp k0 cA else xp k1 cB))) (a ! i))
          (py (yik y) (snd (snd (if b then xp k1 cB else xp k0 cA))) (a ! j))
          ((y, K.kem_pk \<sigma>), fst (snd (xp k0 cA)), fst (snd (xp k1 cB)))
          (inner (K.kem_pk \<sigma>) (yik y) k0 cA) (inner (K.kem_pk \<sigma>) (yik y) k1 cB)"
    unfolding L.cT_def fst_conv snd_conv L.cmA_def L.cmB_def
    unfolding cA_def[symmetric] cB_def[symmetric] if_P[OF val] h0 h1 ..
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. bs_gen) [0..<length a]) (\<lambda>kf. ntl \<A>2 \<A>3 (K.kem_sk \<sigma>) (snd y) (length a)
        (inn i j (inner (K.kem_pk \<sigma>) (yik y) k0 cA) (inner (K.kem_pk \<sigma>) (yik y) k1 cB) (K.kem_pk \<sigma>) (yik y) kf a)
        (ful i j (ypre y) (fst (snd (xp k0 cA))) (fst (snd (xp k1 cB))) (inner (K.kem_pk \<sigma>) (yik y) k0 cA) (inner (K.kem_pk \<sigma>) (yik y) k1 cB)
           (K.kem_pk \<sigma>) (yik y) kf a))"
    unfolding mtail_def N2_def fst_conv snd_conv i_def[symmetric] j_def[symmetric] a_def[symmetric]
    by (rule mtail_n2[OF iN jN ij])
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. bs_gen) [0..<length a]) (\<lambda>kf. ntl \<A>2 \<A>3 (K.kem_sk \<sigma>) (snd y) (length a)
          (\<lambda>l. inner (K.kem_pk \<sigma>) (yik y) ((kf(j := k1, i := k0)) l) (a' ! l))
          (\<lambda>l. full (ypre y) (K.kem_pk \<sigma>) (yik y) ((kf(j := k1, i := k0)) l) (a' ! l)))"
    by (intro bind_spmf_cong refl ntl_cong IN FU)
  finally show ?thesis unfolding cA_def cB_def a'_def .
qed

lemma step_game:
  "L.cgame b (N1 t \<A>1) (N2 t \<A>2) \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     if vs t y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (if b then asg t y else asg (Suc t) y)
     else return_pmf None))"
  unfolding L.cgame_def N1_def bind_spmf_assoc
proof (intro bind_spmf_cong refl)
  fix \<sigma> y
  show "bind_spmf (if vs t y then return_spmf ((yik y, asg t y ! fst (ysw y ! t), asg t y ! snd (ysw y ! t)), (y, K.kem_pk \<sigma>))
            else return_pmf None)
          (\<lambda>y'. bind_spmf bs_gen (\<lambda>k0. bind_spmf bs_gen (\<lambda>k1.
             L.cT b (N2 t \<A>2) \<A>3 \<sigma> y' (xp k0 (L.cmA b y')) (xp k1 (L.cmB b y')))))
      = (if vs t y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (if b then asg t y else asg (Suc t) y)
         else return_pmf None)"
  proof (cases "vs t y")
    case False
    show ?thesis unfolding if_not_P[OF False] by simp
  next
    case True
    let ?i = "fst (ysw y ! t)" and ?j = "snd (ysw y ! t)" and ?N = "length (asg t y)"
    from True have iN: "?i \<in> set [0..<?N]" and jN: "?j \<in> set [0..<?N]" by (simp_all add: vs_def)
    have len: "length (if b then asg t y else asg (Suc t) y) = ?N" by simp
    have s1: "bind_spmf (sampf (\<lambda>_. bs_gen) [0..<?N]) G
        = bind_spmf bs_gen (\<lambda>k0. bind_spmf (sampf (\<lambda>_. bs_gen) [0..<?N]) (\<lambda>g. G (g(?i := k0))))"
      for G
      by (rule sampf_update_bind[where f = "\<lambda>_. bs_gen", OF lossless_bs iN])
    have s2: "bind_spmf (sampf (\<lambda>_. bs_gen) [0..<?N]) (\<lambda>g. G (g(?i := k0)))
        = bind_spmf bs_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. bs_gen) [0..<?N]) (\<lambda>g. G (g(?j := k1, ?i := k0))))"
      for G and k0
      using sampf_update_bind[where f = "\<lambda>_. bs_gen" and G = "\<lambda>g. G (g(?i := k0))", OF lossless_bs jN] by simp
    define G where "G = (\<lambda>kf. ntl \<A>2 \<A>3 (K.kem_sk \<sigma>) (snd y) ?N
        (\<lambda>l. inner (K.kem_pk \<sigma>) (yik y) (kf l) ((if b then asg t y else asg (Suc t) y) ! l))
        (\<lambda>l. full (ypre y) (K.kem_pk \<sigma>) (yik y) (kf l) ((if b then asg t y else asg (Suc t) y) ! l)))"
    have X: "bind_spmf (sampf (\<lambda>_. bs_gen) [0..<?N]) G
        = bind_spmf bs_gen (\<lambda>k0. bind_spmf bs_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. bs_gen) [0..<?N]) (\<lambda>g. G (g(?j := k1, ?i := k0)))))"
      using s1[of G] s2[of G] by simp
    show ?thesis
      unfolding if_P[OF True] return_bind_spmf L.cmA_def L.cmB_def fst_conv snd_conv cT_step[OF True]
      unfolding ntail_def len
      by (rule X[unfolded G_def, symmetric])
  qed
qed

section \<open>The theorem\<close>

lemma step_adv:
  "\<bar>spmf (ngame (asg t) \<A>1 \<A>2 \<A>3) True - spmf (ngame (asg (Suc t)) \<A>1 \<A>2 \<A>3) True\<bar>
     = L.cadv (N1 t \<A>1) (N2 t \<A>2) \<A>3"
proof -
  define W where "W \<sigma> y = (if okk y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (asg t y) else return_pmf None)" for \<sigma> y
  have A: "ngame (asg t) \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
      if vs t y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (if True then asg t y else asg (Suc t) y) else W \<sigma> y))"
    unfolding ngame_def W_def by (intro bind_spmf_cong refl) (simp add: vs_def)
  have B: "ngame (asg (Suc t)) \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
      if vs t y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (if False then asg t y else asg (Suc t) y) else W \<sigma> y))"
    unfolding ngame_def W_def
  proof (intro bind_spmf_cong refl)
    fix \<sigma> y
    show "(if okk y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (asg (Suc t) y) else return_pmf None)
        = (if vs t y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (if False then asg t y else asg (Suc t) y)
           else if okk y then ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (asg t y) else return_pmf None)"
    proof (cases "vs t y")
      case True
      then have "okk y" by (simp add: vs_def)
      with True show ?thesis by simp
    next
      case False
      show ?thesis using False asg_Suc_not[OF _ False] by (cases "okk y") simp_all
    qed
  qed
  let ?V = "\<lambda>b \<sigma> y. ntail \<A>2 \<A>3 (K.kem_pk \<sigma>) (K.kem_sk \<sigma>) y (if b then asg t y else asg (Suc t) y)"
  note sT = bind2_split_if[where p = seed_gen and q = "\<lambda>\<sigma>. \<A>1 (K.kem_pk \<sigma>)" and P = "\<lambda>\<sigma>. vs t"
      and f = "?V True" and h = W and x = True]
  note sF = bind2_split_if[where p = seed_gen and q = "\<lambda>\<sigma>. \<A>1 (K.kem_pk \<sigma>)" and P = "\<lambda>\<sigma>. vs t"
      and f = "?V False" and h = W and x = True]
  show ?thesis
    unfolding L.cadv_def step_game A B using sT sF by simp
qed

text \<open>
  With one honest mixer anywhere in the cascade, whoever plays every other mixer, sees every
  hidden value and chooses the batch the honest mixer opens cannot tell which honest buyer
  hid which commitment: for a reassignment written as T swaps the advantage is at most T
  advantages in the one-layer game.
\<close>

theorem cascade_unlinkable:
  "nadv T \<A>1 \<A>2 \<A>3 \<le> (\<Sum>t<T. L.cadv (N1 t \<A>1) (N2 t \<A>2) \<A>3)"
proof -
  have "nadv T \<A>1 \<A>2 \<A>3 \<le> (\<Sum>t<T. \<bar>spmf (ngame (asg t) \<A>1 \<A>2 \<A>3) True - spmf (ngame (asg (Suc t)) \<A>1 \<A>2 \<A>3) True\<bar>)"
    unfolding nadv_def by (rule telescope_abs)
  then show ?thesis unfolding step_adv .
qed

text \<open>The bound of \<open>cascade_layer_unlinkable\<close> for one swap: four advantages against the
  expansion of the buyer's bytes into the layers' coins, and the advantage in the mixer game
  with independent coins.\<close>

definition lterm where
  "lterm \<B>1 \<B>2 \<B>3 = L.xadv (L.xD1 True True \<B>1) (L.xD2a True \<B>2 \<B>3) + L.xadv (L.xD1 False True \<B>1) (L.xD2b True \<B>2 \<B>3)
     + L.xadv (L.xD1 True False \<B>1) (L.xD2a False \<B>2 \<B>3) + L.xadv (L.xD1 False False \<B>1) (L.xD2b False \<B>2 \<B>3)
     + mix_adv (L.cA1 \<B>1) \<B>2 \<B>3"

corollary cascade_unlinkable_layer:
  "nadv T \<A>1 \<A>2 \<A>3 \<le> (\<Sum>t<T. lterm (N1 t \<A>1) (N2 t \<A>2) \<A>3)"
  by (rule order_trans[OF cascade_unlinkable], rule sum_mono) (simp add: lterm_def L.cascade_layer_unlinkable)

end

end
