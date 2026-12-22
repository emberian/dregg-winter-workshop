theory Full_Wire
  imports Leak_Ext Full_State
begin

text \<open>
  The core session with the whole pre-opening state of \<open>Full_State\<close> in the view of a corrupted
  party (blinds, mask shares, square messages, the three check openings of every party, the
  public challenges, its shares of the randomness r, whose rows are under the first check), as
  an instance of \<open>leak_ext\<close>. The obligation is \<open>full_ext_z\<close>. The
  simulator of \<open>Attempts\<close> then runs this session honestly and hands that state out as it is,
  and the protocol game with aborts, adaptive corruptions and erasures equals the release
  game.
\<close>

locale core_full = core_attempts rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list \<kappa>
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m + 'w::finite \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and \<kappa> :: nat +
  fixes kty :: "'kk::finite itself"

sublocale core_full \<subseteq> fs: leak_ext bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of smuz cviewz cresz "\<lambda>_. True" ckpz csshz copnz caux csopnz ctrz "{}" \<kappa>
    "fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf" fviewz fresz fst "\<lambda>_. True" "flkz :: ('b, 'w, 'kk) zext spmf" fGz "\<lambda>_. True"
proof unfold_locales
  show "fviewz C r' = fresz C (fviewz C' r')" if "C \<subseteq> C'" for C C' and r' :: "('b, 'w) zrand \<times> ('b, 'w, 'kk) zext"
    using that by (rule fviewz_res)
  show "lossless_spmf (fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf)" by (rule lossless_fmuz)
  show "map_spmf (\<lambda>r'. (fviewz C r', if True then Some (fst r') else None)) (fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf)
      = map_spmf (\<lambda>t. (fGz C (cviewz C (fst t)) (snd t), if True \<and> True then Some (fst t) else None)) (pair_spmf smuz flkz)"
    if "C \<subseteq> {..<n}" "card C \<le> d" for C
    by (simp add: full_ext_z)
qed

context core_full
begin

theorem full_state_real_is_ideal: "fs.ext.real_game b \<sigma> \<A> = release_game b (fs.ext.sim \<sigma> \<A>)"
  by (rule fs.ext_real_is_ideal)

theorem full_state_secure:
  "fs.ext.real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (fs.ext.sim \<sigma> \<A>))"
  by (rule fs.ext_secure)

end

text \<open>An instance: the toy core with challenges in F^2.\<close>

global_interpretation toy_full: core_full "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]" 2 "TYPE(bool)"
  by (rule core_full.intro) (rule toy_attempts.core_attempts_axioms)

end
