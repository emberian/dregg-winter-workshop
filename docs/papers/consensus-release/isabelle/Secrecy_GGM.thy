theory Secrecy_GGM
  imports Secrecy_ROM GGM
begin

text \<open>
  Static secrecy with the seeds the code uses. Each honest member has one independent master
  and a shape: the cut through its tree whose tips are the member's atoms in the policy. The
  seed of an atom is the expansion E of the tree node at its tip. The node values at the cuts
  are given to the adversary before it chooses anything. With the spine shapes of theory GGM
  those are the member's state after puncturing; in general they are everything in the
  member's tree except the nodes of its atoms in the policy, so every other seed of the member
  is the adversary's to compute. Atoms in \<open>rest\<close> keep fresh seeds (members that are not
  modelled by a tree, and rogue atoms, whose seeds are never used).

  The set of members whose tree leaks is fixed in advance, like the opened set. Corruption that
  is chosen after the ciphertext exists is out of scope here as everywhere in this session.
\<close>

locale secrecy_ggm =
  secrecy_rom pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs +
  T: ggm node_gen G seed_gen E
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
  +
  fixes forest :: "'a shape list" and rest :: "'a list"
  assumes atoms_forest: "atoms = tipsF forest @ rest"
begin

text \<open>The game: one master per tree, the seeds from the trees, the cut values to stage 1.\<close>

definition ggm_dist where
  "ggm_dist b \<A>1 \<A>2 = (\<lambda>zs. bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g. rom_body b (\<A>1 (lefts zs)) \<A>2 (sdu zs g)))"

definition ggm_game where
  "ggm_game b \<A>1 \<A>2 = bind_spmf (T.evF forest) (ggm_dist b \<A>1 \<A>2)"

definition ggm_adv where
  "ggm_adv \<A>1 \<A>2 = \<bar>spmf (ggm_game True \<A>1 \<A>2) True - spmf (ggm_game False \<A>1 \<A>2) True\<bar>"

text \<open>The adversary for the game with fresh seeds: it samples independent cut values itself.\<close>

definition with_aux where
  "with_aux \<A>1 = (\<lambda>P os. bind_gpv (lift_spmf (T.auxIF forest)) (\<lambda>aux. \<A>1 aux P os))"

lemma exec_with_aux:
  "exec_gpv ro (with_aux \<A>1 P os) s = bind_spmf (T.auxIF forest) (\<lambda>aux. exec_gpv ro (\<A>1 aux P os) s)"
  by (simp add: with_aux_def exec_gpv_bind bind_map_spmf o_def)

lemma rom_body_aux:
  "rom_body b (with_aux \<A>1) \<A>2 = (\<lambda>sd. bind_spmf (T.auxIF forest) (\<lambda>aux. rom_body b (\<A>1 aux) \<A>2 sd))"
  by (rule ext) (simp add: rom_body_def exec_with_aux bind_spmf_assoc)

lemma ideal_game: "bind_spmf (T.idlF forest) (ggm_dist b \<A>1 \<A>2) = rom_game b (with_aux \<A>1) \<A>2"
proof -
  have "bind_spmf (T.idlF forest) (ggm_dist b \<A>1 \<A>2)
      = bind_spmf (T.auxIF forest) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. seed_gen) (tipsF forest @ rest)) (\<lambda>sd. rom_body b (\<A>1 aux) \<A>2 sd))"
    unfolding ggm_dist_def by (rule T.idlF_seeds[where C = "\<lambda>aux sd. rom_body b (\<A>1 aux) \<A>2 sd"])
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd. bind_spmf (T.auxIF forest) (\<lambda>aux. rom_body b (\<A>1 aux) \<A>2 sd))"
    unfolding atoms_forest by (rule bind_commute_spmf)
  also have "\<dots> = rom_game b (with_aux \<A>1) \<A>2"
    by (simp add: rom_game_body rom_body_aux)
  finally show ?thesis .
qed

text \<open>
  Static secrecy with GGM seeds. The advantage is at most the bound of the game with fresh
  seeds (theorem \<open>rom_secrecy\<close>, for the adversary that samples the cut values itself), plus,
  for each challenge bit, the bound of the forest: one advantage against the length-doubling
  generator per inner node of every shape and one against the seed expansion per tip.
\<close>

theorem ggm_secrecy:
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>aux sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 aux (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "ggm_adv \<A>1 \<A>2 \<le> rom_bound q (with_aux \<A>1) \<A>2
      + T.gbF forest (ggm_dist True \<A>1 \<A>2) + T.gbF forest (ggm_dist False \<A>1 \<A>2)"
proof -
  have fT: "\<bar>spmf (ggm_game True \<A>1 \<A>2) True - spmf (rom_game True (with_aux \<A>1) \<A>2) True\<bar>
      \<le> T.gbF forest (ggm_dist True \<A>1 \<A>2)"
    unfolding ggm_game_def ideal_game[symmetric] by (rule T.forest)
  have fF: "\<bar>spmf (ggm_game False \<A>1 \<A>2) True - spmf (rom_game False (with_aux \<A>1) \<A>2) True\<bar>
      \<le> T.gbF forest (ggm_dist False \<A>1 \<A>2)"
    unfolding ggm_game_def ideal_game[symmetric] by (rule T.forest)
  have "rom_adv (with_aux \<A>1) \<A>2 \<le> rom_bound q (with_aux \<A>1) \<A>2"
  proof (rule rom_secrecy_bound[OF ll])
    fix sd z ct y
    assume z: "z \<in> set_spmf (exec_gpv ro (with_aux \<A>1 (pkf sd) (osd sd)) Map.empty)"
      and y: "y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))"
    from z obtain aux where "z \<in> set_spmf (exec_gpv ro (\<A>1 aux (pkf sd) (osd sd)) Map.empty)"
      by (auto simp add: exec_with_aux)
    then show "finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
      using y by (rule qb)
  qed
  then show ?thesis unfolding ggm_adv_def rom_adv_def using fT fF by linarith
qed

end

end
