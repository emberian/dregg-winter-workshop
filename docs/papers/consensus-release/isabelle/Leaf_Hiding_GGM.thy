theory Leaf_Hiding_GGM
  imports Leaf_Hiding Secrecy_GGM
begin

text \<open>
  Theorem \<open>leaf_secrecy\<close> with the seeds the code uses: each honest member's seeds are the
  expansions of the tips of its GGM tree, the node values at the cuts go to stage 1, and every
  key still carries the hash of its seed. The game and the step are those of theory
  Secrecy_GGM; the tree costs the same two terms.
\<close>

locale secrecy_leaf_ggm =
  secrecy_leaf pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs tw +
  T: ggm node_gen G "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" E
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
    and tw :: "'a \<Rightarrow> 'tw::finite"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'dd \<times> 'z"
  +
  fixes forest :: "'a shape list" and rest :: "'a list"
  assumes atoms_forest: "atoms = tipsF forest @ rest"
begin

text \<open>The game of theory Leaf_Hiding after the seeds are fixed.\<close>

definition lbody where
  "lbody b \<A>1 \<A>2 sd = map_spmf fst (bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     lrun False b \<A>1 \<A>2 (P.pkf sd) (P.osd sd) (lab sd F) F))"

lemma lgame_body:
  "lgame b \<A>1 \<A>2 = bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms) (\<lambda>sd. lbody b \<A>1 \<A>2 sd)"
  by (simp add: lgame_def lbody_def map_bind_spmf o_def)

text \<open>One master per tree, the seeds from the trees, the cut values to stage 1.\<close>

definition lggm_dist where
  "lggm_dist b \<A>1 \<A>2 = (\<lambda>zs. bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) rest) (\<lambda>g.
     lbody b (\<A>1 (lefts zs)) \<A>2 (sdu zs g)))"

definition lggm_game where
  "lggm_game b \<A>1 \<A>2 = bind_spmf (T.evF forest) (lggm_dist b \<A>1 \<A>2)"

definition lggm_adv where
  "lggm_adv \<A>1 \<A>2 = \<bar>spmf (lggm_game True \<A>1 \<A>2) True - spmf (lggm_game False \<A>1 \<A>2) True\<bar>"

text \<open>The adversary for the game with fresh seeds: it samples independent cut values itself.\<close>

definition with_aux where
  "with_aux \<A>1 = (\<lambda>P os. bind_gpv (lift_spmf (T.auxIF forest)) (\<lambda>aux. \<A>1 aux P os))"

lemma lbody_aux:
  "lbody b (with_aux \<A>1) \<A>2 sd = bind_spmf (T.auxIF forest) (\<lambda>aux. lbody b (\<A>1 aux) \<A>2 sd)"
  unfolding lbody_def lrun_def grun_def with_aux_def exec_gpv_bind_lift_spmf bind_spmf_assoc map_bind_spmf o_def
  by (rule bind_commute_spmf)

lemma ideal_lgame: "bind_spmf (T.idlF forest) (lggm_dist b \<A>1 \<A>2) = lgame b (with_aux \<A>1) \<A>2"
proof -
  have "bind_spmf (T.idlF forest) (lggm_dist b \<A>1 \<A>2)
      = bind_spmf (T.auxIF forest) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) (tipsF forest @ rest))
          (\<lambda>sd. lbody b (\<A>1 aux) \<A>2 sd))"
    unfolding lggm_dist_def by (rule T.idlF_seeds[where C = "\<lambda>aux sd. lbody b (\<A>1 aux) \<A>2 sd"])
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms)
          (\<lambda>sd. bind_spmf (T.auxIF forest) (\<lambda>aux. lbody b (\<A>1 aux) \<A>2 sd))"
    unfolding atoms_forest by (rule bind_commute_spmf)
  also have "\<dots> = lgame b (with_aux \<A>1) \<A>2"
    by (simp add: lgame_body lbody_aux)
  finally show ?thesis .
qed

text \<open>
  Static secrecy with GGM seeds and published seed hashes: the bound of \<open>leaf_secrecy\<close> for the
  adversary that samples the cut values itself, plus the bound of the forest for each bit.
\<close>

theorem leaf_ggm_secrecy:
  assumes l1: "\<And>P os. lossless_gpv \<I>_full (with_aux \<A>1 P os)" and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and hq: "\<And>b Pe os u F r. r \<in> set_spmf (lrun True b (with_aux \<A>1) \<A>2 Pe os u F) \<Longrightarrow> finite (snd r) \<and> card (snd r) \<le> qH"
    and qb: "\<And>Pe os u F z ct y. z \<in> set_spmf (exec_gpv (por (hor F) P.ro) (with_aux \<A>1 (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty))
      \<Longrightarrow> y \<in> set_spmf (exec_gpv (por (hor F) P.ro) (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd (snd z)) \<union> dom (snd (snd y))) \<and> card (dom (snd (snd z)) \<union> dom (snd (snd y))) \<le> q"
  shows "lggm_adv \<A>1 \<A>2 \<le> P.rom_bound q (W1 (with_aux \<A>1)) (W2 \<A>2)
      + 2 * (real (length hs) * (real (length atoms + qH) / real CARD('z)))
      + T.gbF forest (lggm_dist True \<A>1 \<A>2) + T.gbF forest (lggm_dist False \<A>1 \<A>2)"
proof -
  have fT: "\<bar>spmf (lggm_game True \<A>1 \<A>2) True - spmf (lgame True (with_aux \<A>1) \<A>2) True\<bar>
      \<le> T.gbF forest (lggm_dist True \<A>1 \<A>2)"
    unfolding lggm_game_def ideal_lgame[symmetric] by (rule T.forest)
  have fF: "\<bar>spmf (lggm_game False \<A>1 \<A>2) True - spmf (lgame False (with_aux \<A>1) \<A>2) True\<bar>
      \<le> T.gbF forest (lggm_dist False \<A>1 \<A>2)"
    unfolding lggm_game_def ideal_lgame[symmetric] by (rule T.forest)
  have L: "ladv (with_aux \<A>1) \<A>2 \<le> P.rom_bound q (W1 (with_aux \<A>1)) (W2 \<A>2)
      + 2 * (real (length hs) * (real (length atoms + qH) / real CARD('z)))"
    by (rule leaf_secrecy) (rule l1, rule l2, erule hq, erule (1) qb)
  have tri: "\<bar>a - c\<bar> \<le> e1 \<Longrightarrow> \<bar>b - d\<bar> \<le> e2 \<Longrightarrow> \<bar>c - d\<bar> \<le> r \<Longrightarrow> \<bar>a - b\<bar> \<le> r + e1 + e2" for a b c d e1 e2 r :: real
    by linarith
  show ?thesis unfolding lggm_adv_def by (rule tri[OF fT fF L[unfolded ladv_def]])
qed

end

end
