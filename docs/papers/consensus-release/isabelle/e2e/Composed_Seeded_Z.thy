theory Composed_Seeded_Z
  imports Composed_Shared_Z
begin

text \<open>
  The composed statements of \<open>Composed_Shared_Z\<close> with seeded key generation on the right-hand
  side.

  \<open>core_tendermint_int_z_while_undecided\<close> and \<open>core_tendermint_int_z_once_decided_otherwise\<close>
  bound the advantage against the session followed by the Tendermint model by the IND-CCA
  advantage against the KEM whose key generation is \<open>keys0c\<close>: a seed \<open>\<rho>\<close> from \<open>rho_gen\<close> and
  independent fair bits. FIPS 203 expands both from one short seed. The step from the one to the
  other is \<open>uz_seeded\<close> of \<open>Shared_Z\<close>, proved in \<open>mpc_shared_z\<close>; here that locale is
  instantiated with the session's key function, and the two composed statements are restated
  with its right-hand side: IND-CCA against the KEM with key generation
  \<open>std_keygen seed_gen expand\<close> and uniform z, the two seed-expansion terms (one distinguisher
  for each value of the game's bit, between ideal (\<open>\<rho>\<close>, bits) and the expansion of a seed), and
  the terms for z as before. \<open>seed_gen\<close> and \<open>expand\<close> are arbitrary; nothing here bounds the two
  seed-expansion terms.
\<close>

sublocale tendermint_core_shared_z \<subseteq> cm: mpc_shared_z rho_gen key_of "length bl" encaps decaps_z G kem_key_gen zgen
    "3 * f + 1" d slot_list
  by unfold_locales (rule cs_distinct_slots cs_slots_nonempty cs_d_less_n cs_n_le cs_lossless_rho)+

context tendermint_core_shared_z
begin

text \<open>The key generation of the instantiated locale is the session's key without r.\<close>

lemma cm_keys0: "cm.keys0 = keys0c"
  by (simp add: cm.keys0_def cm.ideal0_def keys0c_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)

text \<open>The right-hand side for one reduction and an arbitrary map G.\<close>

definition core_std_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "core_std_bound seed_gen expand \<B> =
     kem.cca_adv (cm.std_keygen seed_gen expand) encaps csz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist True \<B>)
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist False \<B>)
     + dist_adv (map_spmf G (spmf_of_set UNIV)) zgen (csz.kz.z_dist True \<B>)
     + dist_adv (map_spmf G (spmf_of_set UNIV)) zgen (csz.kz.z_dist False \<B>)"

lemma core_uz_seeded:
  "kem.cca_adv csz.kz.keygen_z encaps csz.kz.decaps_pair kem_key_gen \<B>
   \<le> kem.cca_adv (cm.std_keygen seed_gen expand) encaps csz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist True \<B>)
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist False \<B>)"
  using cm.uz_seeded[of \<B> seed_gen expand] unfolding cm_keys0 .

lemma csz_bound_std: "csz.sz_bound \<B> \<le> core_std_bound seed_gen expand \<B>"
  unfolding csz.sz_bound_def core_std_bound_def using core_uz_seeded[of \<B> seed_gen expand] by linarith

theorem core_tendermint_shared_z_seeded_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P>
   \<le> length slot_list * core_std_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
proof -
  have "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule core_tendermint_shared_z_while_undecided)
  also have "\<dots> \<le> length slot_list * core_std_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule mult_left_mono[OF csz_bound_std]) simp
  finally show ?thesis .
qed

theorem core_tendermint_shared_z_seeded_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P>
   \<le> length slot_list * core_std_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
proof -
  have "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule core_tendermint_shared_z_once_decided_otherwise)
  also have "\<dots> \<le> length slot_list * core_std_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule mult_left_mono[OF csz_bound_std]) simp
  finally show ?thesis .
qed

end

section \<open>The code's z\<close>

context tendermint_core_int_z
begin

text \<open>
  The whole right-hand side for the implementation's key: IND-CCA of the KEM with seeded key
  generation and uniform z, the two seed-expansion terms, and twice the distance of z from
  uniform. It is \<open>int_bound\<close> of \<open>Shared_Z\<close> for the session's key function.
\<close>

definition core_int_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "core_int_bound seed_gen expand \<B> =
     kem.cca_adv (cm.std_keygen seed_gen expand) encaps csz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist True \<B>)
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist False \<B>)
     + 2 * z_eps (length wl)"

lemma ciz_bound_seeded: "ciz.iz_bound \<B> \<le> core_int_bound seed_gen expand \<B>"
  unfolding ciz.iz_bound_def core_int_bound_def using core_uz_seeded[of \<B> seed_gen expand] by linarith

text \<open>
  The composed statement for the implementation's key, against seeded key generation. n = 3f + 1
  parties generate one key per value by the modelled session (bit candidates with opened
  squares, a sharing of a uniform r under the first check and otherwise unopened; adaptive
  corruptions and aborts before the opening; erasure at the opening); then the Tendermint
  model on those keys, release after decision, decapsulation with z the integer of r modulo
  \<open>2^256\<close>. The advantage is at most the number of values times (IND-CCA advantage of an
  explicit adversary against the KEM whose key is expanded from a seed and whose z is uniform
  + the two seed-expansion terms + twice \<open>z_eps (length wl)\<close>).
\<close>

theorem core_tendermint_int_z_seeded_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P>
   \<le> length slot_list * core_int_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
proof -
  have "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule core_tendermint_int_z_while_undecided)
  also have "\<dots> \<le> length slot_list * core_int_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule mult_left_mono[OF ciz_bound_seeded]) simp
  finally show ?thesis .
qed

theorem core_tendermint_int_z_seeded_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P>
   \<le> length slot_list * core_int_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
proof -
  have "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule core_tendermint_int_z_once_decided_otherwise)
  also have "\<dots> \<le> length slot_list * core_int_bound seed_gen expand (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule mult_left_mono[OF ciz_bound_seeded]) simp
  finally show ?thesis .
qed

text \<open>It is the bound of the ideal-key-generation statement (\<open>int_bound\<close>) for the session's key
  function: the composed statement and \<open>tendermint_sealed_while_undecided_int_z\<close> have the same
  right-hand side, for different reductions.\<close>

lemma core_int_bound_is_int_bound:
  "core_int_bound seed_gen expand \<B>
   = kem.cca_adv (cm.std_keygen seed_gen expand) encaps cm.sz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist True \<B>)
     + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist False \<B>)
     + 2 * z_eps (length wl)"
  by (simp add: core_int_bound_def cm_keys0)

end

text \<open>
  The instances of \<open>Composed_Shared_Z\<close> (\<open>toy_tm_core_sz\<close>, \<open>toy_tm_core_iz\<close>) are instances of the
  statements above: no locale is added here. For \<open>toy_tm_core_iz\<close> (r of 34 field elements),
  with the two values counted:
\<close>

lemma toy_tm_core_iz_seeded:
  "toy_tm_core_iz.tk.und.comp_adv True \<sigma> \<P>
   \<le> 2 * toy_tm_core_iz.core_int_bound seed_gen expand
        (toy_tm_core_iz.release_reduction (toy_tm_core_iz.fs.ext.sim \<sigma> (toy_tm_core_iz.tk.und.wrap \<P>)))"
  using toy_tm_core_iz.core_tendermint_int_z_seeded_while_undecided[of \<sigma> \<P> seed_gen expand] by simp

end
