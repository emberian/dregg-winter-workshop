theory Framing_GGM
  imports Evidence GGM
begin

text \<open>
  The framing game of theory Evidence with the honest member's seeds taken from its GGM tree.
  The shape t has the member's n slots at its tips, in slot order (the code sorts tags by
  path, which is the left-to-right order of the tree). The node values at the cuts of t go to
  the adversary before it sees anything else.
\<close>

locale framing_ggm =
  framing seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen H conflicts me ts +
  T: ggm node_gen G seed_gen E
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and H :: "('mem, 'tag, 'seed, 'pk, 'd) pre \<Rightarrow> 'd"
    and conflicts :: "'tag \<Rightarrow> 'tag \<Rightarrow> bool"
    and me :: 'mem and ts :: "'tag list"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "nat \<Rightarrow> 's \<Rightarrow> 'seed"
  +
  fixes t :: "nat shape"
  assumes tips_t: "tips t = [0..<length ts]"
begin

definition frame_body where
  "frame_body \<A>1 \<A>2 sd = bind_spmf (\<A>1 (pubs sd)) (\<lambda>y. bind_spmf (\<A>2 (snd y) (rels sd (fst y)))
     (\<lambda>evd. return_spmf (frame_win (sd, fst y, evd))))"

lemma frame_game_body: "frame_game \<A>1 \<A>2 = bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd. frame_body \<A>1 \<A>2 sd)"
  unfolding frame_game_def frame_exp_def frame_body_def[abs_def]
  by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc split_def)

definition ggm_frame_game where
  "ggm_frame_game \<A>1 \<A>2 = bind_spmf node_gen (\<lambda>s. frame_body (\<A>1 (lefts (T.ev t s))) \<A>2 (sdu (T.ev t s) (\<lambda>_. undefined)))"

definition aux_adv where
  "aux_adv \<A>1 = (\<lambda>ps. bind_spmf (T.auxI t) (\<lambda>aux. \<A>1 aux ps))"

theorem ggm_framing:
  "\<bar>spmf (ggm_frame_game \<A>1 \<A>2) True - spmf (frame_game (aux_adv \<A>1) \<A>2) True\<bar>
     \<le> T.gb t (\<lambda>zs. frame_body (\<A>1 (lefts zs)) \<A>2 (sdu zs (\<lambda>_. undefined)))"
proof -
  let ?D = "\<lambda>zs. frame_body (\<A>1 (lefts zs)) \<A>2 (sdu zs (\<lambda>_. undefined))"
  have "bind_spmf (T.idl t) ?D
      = bind_spmf (T.auxI t) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips t) (\<lambda>_. undefined)) (\<lambda>sd. frame_body (\<A>1 aux) \<A>2 sd))"
    by (rule T.idl_split[where C = "\<lambda>aux sd. frame_body (\<A>1 aux) \<A>2 sd"])
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd. bind_spmf (T.auxI t) (\<lambda>aux. frame_body (\<A>1 aux) \<A>2 sd))"
    unfolding tips_t sampf_sampa by (rule bind_commute_spmf)
  also have "\<dots> = frame_game (aux_adv \<A>1) \<A>2"
    unfolding frame_game_body
    by (rule bind_spmf_cong[OF refl]) (simp add: frame_body_def aux_adv_def bind_spmf_assoc)
  finally have e: "bind_spmf (T.idl t) ?D = frame_game (aux_adv \<A>1) \<A>2" .
  show ?thesis unfolding ggm_frame_game_def e[symmetric] by (rule T.frontier[of ?D t])
qed

text \<open>An honest member whose seeds come from its tree is framed with probability at most the
  bound of the tree plus the bound of theory Evidence.\<close>

corollary ggm_framing_bound:
  "spmf (ggm_frame_game \<A>1 \<A>2) True
     \<le> T.gb t (\<lambda>zs. frame_body (\<A>1 (lefts zs)) \<A>2 (sdu zs (\<lambda>_. undefined)))
       + cr_adv H (cr_red (aux_adv \<A>1) \<A>2) + (\<Sum>i<n. ow_adv (ow_red i (aux_adv \<A>1) \<A>2))"
  using ggm_framing[of \<A>1 \<A>2] framing_bound[of "aux_adv \<A>1" \<A>2] by linarith

end

end
