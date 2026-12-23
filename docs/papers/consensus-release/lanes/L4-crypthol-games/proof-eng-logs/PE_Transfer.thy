theory PE_Transfer
  imports Consensus_Release_A.Secrecy_Adaptive Game_Tools.Game_Tools
begin

text \<open>Transfer test: proofs of \<open>Secrecy_Adaptive\<close> (not written with the toolkit in mind, and not
  edited) proved again with \<open>Game_Tools\<close>. Statements are copied verbatim.\<close>

text \<open>\<open>Secrecy_Adaptive.bind_rot3\<close> (10 lines there).\<close>

lemma bind_rot3_again:
  "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F a b c)))
   = bind_spmf C (\<lambda>c. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. F a b c)))"
  by monad_simp

context secrecy_adaptive
begin

text \<open>\<open>secrecy_adaptive.leaf_embed\<close> (36 lines of proof there).\<close>

lemma leaf_embed_v1:
  assumes l: "l \<in> set ls" "hon l"
  shows "spmf (bind_spmf (pvi (atom_at formula l)) (\<lambda>p. bind_spmf seed_gen (\<lambda>\<sigma>. DL l b \<A>0 \<A>1 p \<sigma>))) True
       \<le> spmf (K.cpa_game True (cpa_redA l b \<A>0 \<A>1)) True"
proof -
  have c: "bind_spmf (sampf (\<lambda>_. coin_gen) ls) G
      = bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn. G (cn(l := r))))" for G
    using sampf_update_bind[where f="\<lambda>_. coin_gen" and j=l and xs=ls and G=G] l(1) by (simp add: lossless_coin_gen)
  show ?thesis
    apply (unfold DL_def)
    apply (subst c)
    apply (unfold K.cpa_game_def K.encaps_def cpa_redA_def)
    apply (monad_simp add: bind_map_spmf o_def split_def lossless_kem_key_gen)
    apply (intro spmf_bind_mono abody_leaf[where l=l] l; simp)
    done
qed

text \<open>\<open>secrecy_adaptive.exec0_count_der_gen\<close> (21 lines of proof there; three more of the same
  shape follow it).\<close>

lemma exec0_count_der_gen_again:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (orc0 rv) A s0)"
    and d: "interaction_bounded_by' is_der A qd" and f0: "finite (dom (snd s0))"
  shows "finite (dom (snd t)) \<and> card (dom (snd t)) \<le> qd + card (dom (snd s0))"
  by (rule exec_gpv_count_inv[where I="\<lambda>s. finite (dom (snd s))" and cnt="\<lambda>s. card (dom (snd s))", OF d run f0])
     (rule orc0_step_der)

lemma exec0_count_pad_gen_again:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (orc0 rv) A s0)"
    and p: "interaction_bounded_by' is_pad A qp" and f0: "finite (dom (fst s0))"
  shows "finite (dom (fst t)) \<and> card (dom (fst t)) \<le> qp + card (dom (fst s0))"
  by (rule exec_gpv_count_inv[where I="\<lambda>s. finite (dom (fst s))" and cnt="\<lambda>s. card (dom (fst s))", OF p run f0])
     (rule orc0_step_pad)

end

end
