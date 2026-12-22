theory Cascade_Layer
  imports Mixer_CCA
begin

text \<open>
  The mixer game of theory Mixer_CCA with the buyer's randomness as the code makes it
  (pqtr-sched, src/mint.rs, \<open>Cascade::hide\<close>). A buyer has 32 uniform bytes k and a commitment
  cm. The coins of layer j are SHAKE256(label, k, cm, j); layer j is an encapsulation to mixer
  j's key with those coins and a body that holds the item of the layers after j. ML-KEM's coins
  are the encapsulated message, so mixer j learns the coins of its own layer.

  For the honest mixer, \<open>expand k cm\<close> is the triple of: the coins of its own layer; the coins
  of the layers before it (\<open>oo\<close>, which the mixers before it learn, attached to the item as it
  arrives); the coins of the layers after it (\<open>oi\<close>, inside the payload). \<open>pay ik oi cm\<close> is the
  payload: the item of the later layers, made with the later mixers' keys \<open>ik\<close>, which the
  adversary chooses.

  The assumption on the expansion is one game: for a commitment the adversary chooses, the
  whole of \<open>expand k cm\<close> under a fresh k against three independent uniform values.

  The game: the adversary sees the mixer's key and chooses the later mixers' keys and two
  commitments. Two buyers with fresh bytes hide them, in one order or the other. The adversary
  gets both items as they reach the mixer and the earlier layers' coins of each, chooses the
  batch, and sees what the mixer puts out.
\<close>

section \<open>Reordering\<close>

lemma pull_r:
  "bind_spmf R (\<lambda>r0. bind_spmf X (\<lambda>x1. bind_spmf U (\<lambda>u1. H r0 x1 u1)))
   = bind_spmf X (\<lambda>x1. bind_spmf U (\<lambda>u1. bind_spmf R (\<lambda>r0. H r0 x1 u1)))"
proof -
  have "bind_spmf R (\<lambda>r0. bind_spmf X (\<lambda>x1. bind_spmf U (\<lambda>u1. H r0 x1 u1)))
      = bind_spmf X (\<lambda>x1. bind_spmf R (\<lambda>r0. bind_spmf U (\<lambda>u1. H r0 x1 u1)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf X (\<lambda>x1. bind_spmf U (\<lambda>u1. bind_spmf R (\<lambda>r0. H r0 x1 u1)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma swap_x:
  "bind_spmf X (\<lambda>x0. bind_spmf U (\<lambda>u0. bind_spmf X (\<lambda>x1. H x0 u0 x1)))
   = bind_spmf X (\<lambda>x1. bind_spmf U (\<lambda>u0. bind_spmf X (\<lambda>x0. H x0 u0 x1)))"
proof -
  have "bind_spmf X (\<lambda>x0. bind_spmf U (\<lambda>u0. bind_spmf X (\<lambda>x1. H x0 u0 x1)))
      = bind_spmf U (\<lambda>u0. bind_spmf X (\<lambda>x0. bind_spmf X (\<lambda>x1. H x0 u0 x1)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf U (\<lambda>u0. bind_spmf X (\<lambda>x1. bind_spmf X (\<lambda>x0. H x0 u0 x1)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf X (\<lambda>x1. bind_spmf U (\<lambda>u0. bind_spmf X (\<lambda>x0. H x0 u0 x1)))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma tri5:
  fixes a b a1 a2 b1 b2 :: real
  shows "\<bar>a - a1\<bar> \<le> e1 \<Longrightarrow> \<bar>a1 - a2\<bar> \<le> e2 \<Longrightarrow> \<bar>b - b1\<bar> \<le> e3 \<Longrightarrow> \<bar>b1 - b2\<bar> \<le> e4 \<Longrightarrow> \<bar>a2 - b2\<bar> \<le> m
    \<Longrightarrow> \<bar>a - b\<bar> \<le> e1 + e2 + e3 + e4 + m"
  by linarith

section \<open>One honest layer\<close>

locale cascade_layer =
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
    and expand :: "'bs \<Rightarrow> 'cm \<Rightarrow> 'coin \<times> 'oo \<times> 'oi"
    and oo_gen :: "'oo spmf"
    and oi_gen :: "'oi spmf"
    and pay :: "'ik \<Rightarrow> 'oi \<Rightarrow> 'cm \<Rightarrow> 'msg"
begin

text \<open>Three independent values in place of an expansion.\<close>

definition egen :: "('coin \<times> 'oo \<times> 'oi) spmf" where
  "egen = bind_spmf oi_gen (\<lambda>x. bind_spmf oo_gen (\<lambda>u. bind_spmf coin_gen (\<lambda>r. return_spmf (r, u, x))))"

text \<open>The assumption as a game: one commitment of the adversary's choice per key.\<close>

definition xgame :: "bool \<Rightarrow> ('cm \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'coin \<times> 'oo \<times> 'oi \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "xgame b D1 D2 = bind_spmf D1 (\<lambda>d.
     if b then bind_spmf bs_gen (\<lambda>k. D2 (snd d) (expand k (fst d))) else bind_spmf egen (D2 (snd d)))"

definition xadv where "xadv D1 D2 = \<bar>spmf (xgame True D1 D2) True - spmf (xgame False D1 D2) True\<bar>"

text \<open>Stage 1 outputs y = ((ik, c0, c1), st). The commitment of the first and of the second
  item: in order if b, swapped otherwise.\<close>

definition cmA :: "bool \<Rightarrow> ('ik \<times> 'cm \<times> 'cm) \<times> 'st \<Rightarrow> 'cm" where
  "cmA b y = (if b then fst (snd (fst y)) else snd (snd (fst y)))"

definition cmB :: "bool \<Rightarrow> ('ik \<times> 'cm \<times> 'cm) \<times> 'st \<Rightarrow> 'cm" where
  "cmB b y = (if b then snd (snd (fst y)) else fst (snd (fst y)))"

text \<open>The game after the two expansions e0 (first item) and e1 (second item). m0 is the payload
  of commitment c0, m1 that of c1. Both payloads must be a valid pair (in the code: one
  length).\<close>

definition cT where
  "cT b \<A>2 \<A>3 \<sigma> y e0 e1 =
     (if valid_msgs (pay (fst (fst y)) (snd (snd (if b then e0 else e1))) (fst (snd (fst y))))
                    (pay (fst (fst y)) (snd (snd (if b then e1 else e0))) (snd (snd (fst y)))) then
        mtail False \<A>2 \<A>3 (K.kem_sk \<sigma>)
          (pay (fst (fst y)) (snd (snd (if b then e0 else e1))) (fst (snd (fst y))))
          (pay (fst (fst y)) (snd (snd (if b then e1 else e0))) (snd (snd (fst y))))
          (snd y, fst (snd e0), fst (snd e1))
          (item (K.kem_pk \<sigma>) (fst e0) (pay (fst (fst y)) (snd (snd e0)) (cmA b y)))
          (item (K.kem_pk \<sigma>) (fst e1) (pay (fst (fst y)) (snd (snd e1)) (cmB b y)))
      else return_pmf None)"

definition cgame where
  "cgame b \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     bind_spmf bs_gen (\<lambda>k0. bind_spmf bs_gen (\<lambda>k1.
       cT b \<A>2 \<A>3 \<sigma> y (expand k0 (cmA b y)) (expand k1 (cmB b y))))))"

definition cadv where
  "cadv \<A>1 \<A>2 \<A>3 = \<bar>spmf (cgame True \<A>1 \<A>2 \<A>3) True - spmf (cgame False \<A>1 \<A>2 \<A>3) True\<bar>"

definition igame where
  "igame b \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     bind_spmf egen (\<lambda>e0. bind_spmf egen (\<lambda>e1. cT b \<A>2 \<A>3 \<sigma> y e0 e1))))"

subsection \<open>The two expansions, one after the other\<close>

definition xD1 where
  "xD1 first b \<A>1 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     return_spmf (if first then cmA b y else cmB b y, (\<sigma>, y))))"

definition xD2a where
  "xD2a b \<A>2 \<A>3 s e0 = bind_spmf bs_gen (\<lambda>k1. cT b \<A>2 \<A>3 (fst s) (snd s) e0 (expand k1 (cmB b (snd s))))"

definition xD2b where
  "xD2b b \<A>2 \<A>3 s e1 = bind_spmf egen (\<lambda>e0. cT b \<A>2 \<A>3 (fst s) (snd s) e0 e1)"

lemma c_real: "cgame b \<A>1 \<A>2 \<A>3 = xgame True (xD1 True b \<A>1) (xD2a b \<A>2 \<A>3)"
  by (simp add: cgame_def xgame_def xD1_def xD2a_def bind_spmf_assoc)

lemma c_mid: "xgame False (xD1 True b \<A>1) (xD2a b \<A>2 \<A>3) = xgame True (xD1 False b \<A>1) (xD2b b \<A>2 \<A>3)"
  apply (simp add: xgame_def xD1_def xD2a_def[abs_def] xD2b_def[abs_def] bind_spmf_assoc)
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_commute_spmf)
  done

lemma c_ideal: "xgame False (xD1 False b \<A>1) (xD2b b \<A>2 \<A>3) = igame b \<A>1 \<A>2 \<A>3"
  apply (simp add: xgame_def xD1_def xD2b_def[abs_def] igame_def bind_spmf_assoc)
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_commute_spmf)
  done

subsection \<open>With independent coins it is the mixer game\<close>

text \<open>The stage 1 for the mixer game: it draws the later layers' coins and the earlier layers'
  coins itself, and names the two payloads.\<close>

definition cA1 where
  "cA1 \<A>1 pk = bind_spmf (\<A>1 pk) (\<lambda>y. bind_spmf oi_gen (\<lambda>x1. bind_spmf oo_gen (\<lambda>u1.
     bind_spmf oi_gen (\<lambda>x2. bind_spmf oo_gen (\<lambda>u2.
       return_spmf ((pay (fst (fst y)) x1 (fst (snd (fst y))), pay (fst (fst y)) x2 (snd (snd (fst y)))), (snd y, u1, u2)))))))"

definition cG where
  "cG b \<A>2 \<A>3 \<sigma> y x0 u0 x1 u1 = bind_spmf coin_gen (\<lambda>r0. bind_spmf coin_gen (\<lambda>r1.
     cT b \<A>2 \<A>3 \<sigma> y (r0, u0, x0) (r1, u1, x1)))"

lemma igame_cG:
  "igame b \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     bind_spmf oi_gen (\<lambda>x0. bind_spmf oo_gen (\<lambda>u0. bind_spmf oi_gen (\<lambda>x1. bind_spmf oo_gen (\<lambda>u1.
       cG b \<A>2 \<A>3 \<sigma> y x0 u0 x1 u1))))))"
  unfolding igame_def cG_def egen_def bind_spmf_assoc return_bind_spmf
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_spmf_cong[OF refl])
  apply (rule bind_spmf_cong[OF refl])
  apply (rule pull_r)
  done

lemma mg_cG:
  "mg False b b (cA1 \<A>1) \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y.
     bind_spmf oi_gen (\<lambda>x1. bind_spmf oo_gen (\<lambda>u1. bind_spmf oi_gen (\<lambda>x2. bind_spmf oo_gen (\<lambda>u2.
       cG b \<A>2 \<A>3 \<sigma> y (if b then x1 else x2) u1 (if b then x2 else x1) u2))))))"
proof (cases b)
  case True
  show ?thesis
    by (simp add: True mg_def cA1_def cG_def cT_def cmA_def cmB_def bind_spmf_assoc push_if cong: if_cong)
next
  case False
  show ?thesis
    by (simp add: False mg_def cA1_def cG_def cT_def cmA_def cmB_def bind_spmf_assoc push_if cong: if_cong)
qed

lemma i_mix: "igame b \<A>1 \<A>2 \<A>3 = mg False b b (cA1 \<A>1) \<A>2 \<A>3"
proof (cases b)
  case True
  show ?thesis by (simp add: igame_cG mg_cG True)
next
  case False
  show ?thesis unfolding igame_cG mg_cG
    apply (simp only: False if_False)
    apply (rule bind_spmf_cong[OF refl])
    apply (rule bind_spmf_cong[OF refl])
    apply (rule swap_x)
    done
qed

subsection \<open>The theorem\<close>

text \<open>
  Unlinkability at one honest mixer with the buyer's coins expanded as in the code: four
  advantages against the expansion (two buyers, two orders) plus the advantage in the mixer game
  with independent coins, which theorem \<open>mixer_unlinkable_cca\<close> bounds.
\<close>

theorem cascade_layer_unlinkable:
  "cadv \<A>1 \<A>2 \<A>3 \<le> xadv (xD1 True True \<A>1) (xD2a True \<A>2 \<A>3) + xadv (xD1 False True \<A>1) (xD2b True \<A>2 \<A>3)
     + xadv (xD1 True False \<A>1) (xD2a False \<A>2 \<A>3) + xadv (xD1 False False \<A>1) (xD2b False \<A>2 \<A>3)
     + mix_adv (cA1 \<A>1) \<A>2 \<A>3"
proof -
  have a1: "\<bar>spmf (cgame b \<A>1 \<A>2 \<A>3) True - spmf (xgame False (xD1 True b \<A>1) (xD2a b \<A>2 \<A>3)) True\<bar>
      \<le> xadv (xD1 True b \<A>1) (xD2a b \<A>2 \<A>3)" for b
    by (simp add: xadv_def c_real)
  have a2: "\<bar>spmf (xgame False (xD1 True b \<A>1) (xD2a b \<A>2 \<A>3)) True - spmf (mg False b b (cA1 \<A>1) \<A>2 \<A>3) True\<bar>
      \<le> xadv (xD1 False b \<A>1) (xD2b b \<A>2 \<A>3)" for b
    by (simp add: xadv_def c_mid c_ideal i_mix)
  have m: "\<bar>spmf (mg False True True (cA1 \<A>1) \<A>2 \<A>3) True - spmf (mg False False False (cA1 \<A>1) \<A>2 \<A>3) True\<bar>
      \<le> mix_adv (cA1 \<A>1) \<A>2 \<A>3"
    by (simp add: mix_adv_def mix_game_def)
  show ?thesis unfolding cadv_def
    by (rule tri5[OF a1[of True] a2[of True] a1[of False] a2[of False] m])
qed

end

end
