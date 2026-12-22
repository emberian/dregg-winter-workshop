theory Composed_Shared_Z
  imports Composed_Keygen Availability
begin

text \<open>
  The composed statement with the right-hand side of the standard KEM, for the session as the
  code runs it.

  The session of \<open>Core_Protocol\<close> holds, besides the bit candidates, a sharing of a uniform
  vector r that is never squared or opened; a party keeps its shares of the secret vector and
  of r, and the public vector has no coordinate for r. \<open>tendermint_core_shared_z\<close> is that
  session followed by the Tendermint model (\<open>tendermint_core\<close>) with decapsulation
  \<open>dec_shared decaps_z G\<close>: the implicit-rejection value is G of r. Nothing is assumed about
  the key the session produces: that r is uniform and independent of the public key and of the
  secret vector is a property of the session's ideal key generation (\<open>core_r_indep\<close>), and that
  the session realises that key generation is \<open>core_tendermint_is_ideal\<close>.

  \<open>tendermint_core_int_z\<close> is the code's map: G reads r as an integer modulo \<open>2^256\<close>.
\<close>

locale tendermint_core_shared_z =
  tendermint_core rho_gen enc rho_of that_of A Ls Le bl encaps "dec_shared decaps_z G" kem_key_gen f d slot_list \<kappa> kty
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and G :: "('w::finite \<Rightarrow> gf3329) \<Rightarrow> 'z"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'val list"
    and \<kappa> :: nat
    and kty :: "'kk::finite itself" +
  fixes zgen :: "'z spmf"
begin

text \<open>The key generation of the KEM on the right-hand side: the session's key without r.\<close>

definition keys0c :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf" where
  "keys0c = do { \<rho> \<leftarrow> rho_gen; bs \<leftarrow> iid (length bl) coin_spmf; return_spmf (key_of \<rho> bs) }"

text \<open>In the key of the session's ideal key generation, r is uniform and independent of the
  public key and the secret vector.\<close>

lemma core_r_indep:
  "bits_keygen = do { (ek, s) \<leftarrow> keys0c; r \<leftarrow> spmf_of_set UNIV; return_spmf (ek, vjoin (s, r)) }"
proof -
  have "bits_keygen = rho_gen \<bind> (\<lambda>\<rho>. spmf_of_set UNIV \<bind> (\<lambda>r :: 'w \<Rightarrow> gf3329. iid (length bl) coin_spmf \<bind> (\<lambda>bs.
      return_spmf (fst (key_of \<rho> bs), vjoin (snd (key_of \<rho> bs), r)))))"
    by (subst bits_keygen_def) (simp add: key_ofz_def pair_spmf_alt_def bind_spmf_assoc)
  also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. iid (length bl) coin_spmf \<bind> (\<lambda>bs. spmf_of_set UNIV \<bind> (\<lambda>r :: 'w \<Rightarrow> gf3329.
      return_spmf (fst (key_of \<rho> bs), vjoin (snd (key_of \<rho> bs), r)))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = keys0c \<bind> (\<lambda>(ek, s). spmf_of_set UNIV \<bind> (\<lambda>r. return_spmf (ek, vjoin (s, r))))"
    by (simp add: keys0c_def bind_spmf_assoc split_def)
  finally show ?thesis .
qed

end

sublocale tendermint_core_shared_z \<subseteq> csz: shared_z_release "pair_spmf rho_gen (spmf_of_set UNIV)" key_ofz "length bl"
    encaps decaps_z G kem_key_gen "3 * f + 1" d slot_list keys0c "spmf_of_set UNIV" zgen
  by (intro shared_z_release.intro mpc_release_axioms shared_z_release_axioms.intro core_r_indep)

context tendermint_core_shared_z
begin

text \<open>
  One statement for: adaptive corruption and aborts during key generation by the modelled
  session (with the rows of r in it), erasure at the opening, the Tendermint model with
  adaptive corruption, release after decision, and decapsulation with z = G r. The advantage is
  at most the number of values times (IND-CCA advantage of an explicit adversary against the
  uniform-z KEM with key generation \<open>keys0c\<close> + the two terms for G on a uniform r).
\<close>

theorem core_tendermint_shared_z_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P>
   \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
proof -
  have "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule core_tendermint_sealed_while_undecided)
  also have "\<dots> \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule mult_left_mono[OF csz.shared_z_cca]) simp
  finally show ?thesis .
qed

theorem core_tendermint_shared_z_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P>
   \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
proof -
  have "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule core_tendermint_sealed_once_decided_otherwise)
  also have "\<dots> \<le> length slot_list * csz.sz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule mult_left_mono[OF csz.shared_z_cca]) simp
  finally show ?thesis .
qed

end

section \<open>The code's z\<close>

locale tendermint_core_int_z =
  tendermint_core_shared_z rho_gen enc rho_of that_of A Ls Le bl encaps decaps_z "z_of wl" kem_key_gen f d slot_list \<kappa> kty
    "spmf_of_set {..<2 ^ 256}"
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
  assumes ciz_wl: "distinct wl" "set wl = UNIV"

sublocale tendermint_core_int_z \<subseteq> ciz: int_z_release "pair_spmf rho_gen (spmf_of_set UNIV)" key_ofz "length bl"
    encaps decaps_z wl kem_key_gen "3 * f + 1" d slot_list keys0c
  using csz.shared_z_release_axioms ciz_wl by (simp add: int_z_release_def int_z_release_axioms_def)

context tendermint_core_int_z
begin

text \<open>
  The composed statement for the implementation's key. n = 3f + 1 parties generate one key per
  value by the modelled session: bit candidates with opened squares, and with them a sharing
  of a uniform vector r that is under the first check and otherwise unopened; adaptive
  corruptions and aborts before the opening, the pre-opening state of \<open>Full_State\<close> given up on
  corruption; erasure at the opening; then the Tendermint model on those keys, release after
  decision, decapsulation with z the integer of r modulo \<open>2^256\<close>. The advantage is at most the
  number of values times (IND-CCA advantage of an explicit adversary against the KEM with key
  generation \<open>keys0c\<close> and uniform z + twice the distance \<open>z_eps (length wl)\<close> of z from
  uniform). With 34 field elements that distance is below \<open>2^-148\<close> (\<open>z_eps_34\<close>).
\<close>

theorem core_tendermint_int_z_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P>
   \<le> length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
proof -
  have "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule core_tendermint_sealed_while_undecided)
  also have "\<dots> \<le> length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim \<sigma> (tk.und.wrap \<P>)))"
    by (rule mult_left_mono[OF ciz.int_z_cca]) simp
  finally show ?thesis .
qed

theorem core_tendermint_int_z_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P>
   \<le> length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
proof -
  have "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule core_tendermint_sealed_once_decided_otherwise)
  also have "\<dots> \<le> length slot_list * ciz.iz_bound (release_reduction (fs.ext.sim \<sigma> (tk.oth.wrap \<P>)))"
    by (rule mult_left_mono[OF ciz.int_z_cca]) simp
  finally show ?thesis .
qed

lemma ciz_eps_code: "length wl = 34 \<Longrightarrow> z_eps (length wl) < 1 / 2 ^ 148"
  using z_eps_34 by simp

end

section \<open>Instances\<close>

text \<open>
  Two bits per key (s and e), the public value s + e, and shared randomness r that is kept
  and has no coordinate in the public value. Four parties (f = 1), d = 1, two values, two
  attempts per slot, challenges in F^2, the toy KEM on the secret bit.
  \<open>toy_tm_core_sz\<close>: one field element r, z a boolean, G r true iff r is at most 1664.
  \<open>toy_tm_core_iz\<close>: r of 34 field elements and z their integer modulo \<open>2^256\<close>.
\<close>

text \<open>The session's own assumptions do not mention the decapsulation function, so they are
  those of \<open>toy_tm_core\<close>.\<close>

global_interpretation toy_tm_core_sz: tendermint_core_shared_z "return_spmf ()"
  "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek s (z :: bool) c. if z then toy_decaps (ek ()) s c else None"
  "\<lambda>r :: unit \<Rightarrow> gf3329. gf_bit (r ())"
  "spmf_of_set UNIV" 1 1 "[False, True]" 1 "TYPE(bool)" coin_spmf
  by unfold_locales

global_interpretation toy_tm_core_iz: tendermint_core_int_z "return_spmf ()"
  "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek s (z :: nat) c. if even z then toy_decaps (ek ()) s c else None"
  "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 1 1 "[False, True]" 1 "TYPE(bool)"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

end
