theory Secrecy_Adaptive_Hash_GGM
  imports Secrecy_Adaptive_Hash Secrecy_Adaptive_GGM
begin

text \<open>
  Late corruption with the seed hashes in the game and the seeds the code uses: each member
  holds one master, the seed (d, z) of an atom is the expansion of the tree node at the
  atom's path, and the adversary opens by seed or by node (locale \<open>secrecy_adaptive_ggm\<close>).

  An opening by node returns the node and the seed of every atom the node covers. For the
  atoms below the node that is what the node derives. An atom strictly above the node is
  covered too in \<open>secrecy_adaptive_ggm\<close> although the node does not derive its seed; here the
  adversary gets that seed as well, which is more. No state of a member in pqtr-sched holds
  a node below the node of a key (src/master.rs: a tag's seed comes from the node at the
  tag's path, ticket seeds from the nodes at the tickets' paths below a ticketed tag, and a
  ticketed tag's own node gives no key).
\<close>

locale secrecy_adaptive_hash_ggm =
  GG: secrecy_adaptive_ggm pt N "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" "\<lambda>\<sigma>. (ekf (fst \<sigma>), skf \<sigma>)"
    coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    "\<lambda>cu a. fst (rkeys (fst cu) a)"
    "\<lambda>fP cu. header (fst fP, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (snd fP a, snd cu a)) (fst cu)"
    digest aead_enc bk_gen valid_msgs node_gen G E M own path rest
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
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'dd \<times> 'z"
    and M :: nat
    and own :: "'a \<Rightarrow> nat option"
    and path :: "'a \<Rightarrow> bool list"
    and rest :: "'a list"
  +
  fixes tw :: "'a \<Rightarrow> 'tw::finite"
begin

sublocale H: secrecy_adaptive_hash pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    rkeys header digest aead_enc bk_gen valid_msgs GG.gkst GG.gsd GG.glk GG.gcov GG.grv GG.gpv GG.gpvi GG.gsdp GG.glkp GG.grvp tw
  by unfold_locales

text \<open>The term of leaf i, as \<open>gleaf\<close> of theory \<open>Secrecy_Adaptive_GGM\<close>, for the KEM whose
  public key is the encapsulation key alone and the adversary that answers the hash itself.\<close>

definition hgleaf where
  "hgleaf q \<delta> i \<A>0 \<A>1 = (if GG.hon (leaf_paths formula ! i) then
     GG.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) True (H.W0 \<A>0) (H.W1 \<A>1))
     + GG.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) False (H.W0 \<A>0) (H.W1 \<A>1)) + 2 * (real q * \<delta>)
     + GG.gterm (atom_at formula (leaf_paths formula ! i)) (H.P.DL (leaf_paths formula ! i) True (H.W0 \<A>0) (H.W1 \<A>1))
     + GG.gterm (atom_at formula (leaf_paths formula ! i)) (H.P.DL (leaf_paths formula ! i) False (H.W0 \<A>0) (H.W1 \<A>1)) else 0)"

text \<open>The hiding term of honest atom i: for each challenge bit the tree's bound for the spine
  to the atom's path (z is the tree's output there), and the number of atoms plus the number
  of hash queries over the number of values of z.\<close>

definition hgterm where
  "hgterm qh i \<A>0 \<A>1 = GG.gterm (H.hs ! i) (H.DH (H.hs ! i) True \<A>0 \<A>1) + GG.gterm (H.hs ! i) (H.DH (H.hs ! i) False \<A>0 \<A>1)
     + 2 * (real (length atoms + qh) / real CARD('z))"

text \<open>
  Secrecy against late corruption with tree-derived seeds, corruption of members' states, the
  seed hashes published and the hash a random oracle. The bound of \<open>adaptive_secrecy_ggm\<close>
  for the KEM whose public key is the encapsulation key alone, plus, for each atom outside
  the initial opened set: for each challenge bit one advantage against the tree generator per
  bit of the atom's path and one against the seed expansion, and twice (atoms + qh0 + qh1)
  over the number of values of z.
\<close>

theorem adaptive_hash_secrecy_ggm:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "H.hadv \<A>0 \<A>1
     \<le> (\<Sum>i<length (leaf_paths formula). hgleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + GG.aead_adv (H.P.aead_redA1 (H.W0 \<A>0)) (H.P.aead_redA2 (H.W1 \<A>1))
       + (\<Sum>i<length H.hs. hgterm (qh0 + qh1) i \<A>0 \<A>1)"
proof -
  have pt: "H.P.punc_adv a D \<le> GG.gterm a D" if "a \<in> set atoms" for a D
    using GG.punc_tree[OF that, of D] by (simp add: H.P.punc_adv_def GG.A.punc_adv_def)
  have 1: "H.P.aleafc (qp0 + qp1) \<delta> i (H.W0 \<A>0) (H.W1 \<A>1) \<le> hgleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1"
    if "i < length (leaf_paths formula)" for i
  proof -
    have aa: "atom_at formula (leaf_paths formula ! i) \<in> set atoms" using that by (intro GG.atoms_cover) simp
    show ?thesis
      using pt[OF aa, of "H.P.DL (leaf_paths formula ! i) True (H.W0 \<A>0) (H.W1 \<A>1)"]
        pt[OF aa, of "H.P.DL (leaf_paths formula ! i) False (H.W0 \<A>0) (H.W1 \<A>1)"]
      by (simp add: H.P.aleafc_def hgleaf_def)
  qed
  have 2: "H.hleaf (qh0 + qh1) i \<A>0 \<A>1 \<le> hgterm (qh0 + qh1) i \<A>0 \<A>1" if "i < length H.hs" for i
  proof -
    have "H.hs ! i \<in> set H.hs" using that by simp
    then have aa: "H.hs ! i \<in> set atoms" by (simp add: H.hs_iff)
    show ?thesis
      using pt[OF aa, of "H.DH (H.hs ! i) True \<A>0 \<A>1"] pt[OF aa, of "H.DH (H.hs ! i) False \<A>0 \<A>1"]
      by (simp add: H.hleaf_def hgterm_def)
  qed
  have s1: "(\<Sum>i<length (leaf_paths formula). H.P.aleafc (qp0 + qp1) \<delta> i (H.W0 \<A>0) (H.W1 \<A>1))
      \<le> (\<Sum>i<length (leaf_paths formula). hgleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)"
    by (intro sum_mono) (simp add: 1)
  have s2: "(\<Sum>i<length H.hs. H.hleaf (qh0 + qh1) i \<A>0 \<A>1) \<le> (\<Sum>i<length H.hs. hgterm (qh0 + qh1) i \<A>0 \<A>1)"
    by (intro sum_mono) (simp add: 2)
  show ?thesis
    using H.adaptive_hash_secrecy[where ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1, OF l0 l1 d0 d1 p0 p1 h0 h1 \<delta>] s1 s2
    by linarith
qed

end

end
