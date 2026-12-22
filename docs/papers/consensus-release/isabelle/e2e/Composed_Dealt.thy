theory Composed_Dealt
  imports Composed_Shared_Z MPC_Active.Dealt_Session
begin

text \<open>
  The composed statement of \<open>Composed_Shared_Z\<close> for the session in which the members deal.

  The game is the one of \<open>core_tendermint_int_z_*\<close> with one change: the randomness of a key
  generation attempt is what the n = 3f + 1 members deal (\<open>Dealt_Session\<close>), the bit candidates
  are the first rows with a nonzero square among the main rows, the randomness r is extracted
  rows, and a corrupted party gives up, besides the state of \<open>Full_State\<close>, its own dealt
  sharings and the share it received from every dealer. The bound is the same.
\<close>

locale tendermint_dealt_int_z =
  tendermint_core_int_z rho_gen enc rho_of that_of A Ls Le bl encaps decaps_z wl kem_key_gen f d slot_list \<kappa> kty
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'val list"
    and \<kappa> :: nat
    and kty :: "'kk::finite itself" +
  fixes k :: nat
    and mp :: "(nat \<times> 'ch::finite) list"
    and wp :: "'w \<Rightarrow> nat \<times> 'ch"
  assumes td_kd: "k + d \<le> 3 * f + 1"
    and td_mp_distinct: "distinct mp"
    and td_mp_lt: "p \<in> set mp \<Longrightarrow> fst p < k"
    and td_wp_inj: "inj wp"
    and td_wp_lt: "fst (wp w) < k"
    and td_wp_mp: "wp w \<notin> set mp"

sublocale tendermint_dealt_int_z \<subseteq> cd: core_dealt rho_gen enc rho_of that_of A Ls Le bl encaps
    "dec_shared decaps_z (z_of wl)" kem_key_gen "3 * f + 1" d slot_list \<kappa> kty k mp wp
  by (intro core_dealt.intro core_full_axioms core_dealt_axioms.intro td_kd td_mp_distinct td_mp_lt td_wp_inj td_wp_lt td_wp_mp)

sublocale tendermint_dealt_int_z \<subseteq> td: tendermint_attempts bits_keygen encaps "dec_shared decaps_z (z_of wl)" kem_key_gen f d
    "shamir_share (gf_points (3 * f + 1)) d" slot_list
    rho_gen rho_of "pair_spmf cd.dmu (flkz :: ('b, 'w, 'kk) zext spmf)" cd.dfview cd.dfres "\<lambda>t. cd.dok (fst t)"
    "\<lambda>\<pi> r'. ckpz \<pi> (fst (cd.dfproj r'))" "\<lambda>\<pi> r'. csshz \<pi> (fst (cd.dfproj r'))" "\<lambda>\<pi> r'. copnz \<pi> (fst (cd.dfproj r'))" caux
    "\<lambda>C r'. csopnz C (fst (cd.dfproj r'))" ctrz "{}" \<kappa>
  by (intro tendermint_attempts.intro cd.dl.ext.attempt_keygen_axioms tendermint_attempts_axioms.intro tc_f_le_d)

context tendermint_dealt_int_z
begin

theorem dealt_tendermint_int_z_while_undecided:
  "td.und.comp_adv True \<sigma> \<P>
   \<le> length slot_list * ciz.iz_bound (release_reduction (cd.dl.ext.sim \<sigma> (td.und.wrap \<P>)))"
proof -
  have "td.und.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (cd.dl.ext.sim \<sigma> (td.und.wrap \<P>)))"
    by (rule td.und.composed_secure)
  also have "\<dots> \<le> length slot_list * ciz.iz_bound (release_reduction (cd.dl.ext.sim \<sigma> (td.und.wrap \<P>)))"
    by (rule mult_left_mono[OF ciz.int_z_cca]) simp
  finally show ?thesis .
qed

theorem dealt_tendermint_int_z_once_decided_otherwise:
  "td.oth.comp_adv False \<sigma> \<P>
   \<le> length slot_list * ciz.iz_bound (release_reduction (cd.dl.ext.sim \<sigma> (td.oth.wrap \<P>)))"
proof -
  have "td.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (cd.dl.ext.sim \<sigma> (td.oth.wrap \<P>)))"
    by (rule td.oth.composed_secure_unchecked)
  also have "\<dots> \<le> length slot_list * ciz.iz_bound (release_reduction (cd.dl.ext.sim \<sigma> (td.oth.wrap \<P>)))"
    by (rule mult_left_mono[OF ciz.int_z_cca]) simp
  finally show ?thesis .
qed

end

text \<open>The instance of \<open>toy_tm_core_iz\<close> with dealers: four members, degree 1, three rows per
  chunk, 34 chunks; the main rows are row 0 of every chunk and the 34 rows of r are row 1.\<close>

global_interpretation toy_tm_dealt_iz: tendermint_dealt_int_z "return_spmf ()"
  "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek s (z :: nat) c. if even z then toy_decaps (ek ()) s c else None"
  "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 1 "[False, True]" 1 "TYPE(bool)"
  3 "map (\<lambda>c. (0 :: nat, c)) (Enum.enum :: 34 list)" "\<lambda>w :: 34. (1 :: nat, w)"
  by (rule tendermint_dealt_int_z.intro[OF toy_tm_core_iz.tendermint_core_int_z_axioms])
     (unfold_locales, auto simp add: inj_def distinct_map enum_distinct inj_on_def)

end
