theory Checks
  imports KEM_Steps
begin

text \<open>Build-time checks: the main theorems depend on no oracle (no skipped proof), and their
  fully elaborated statements are printed to the build log.\<close>

ML \<open>
  val check_thms =
    [("release_exact", @{thm threshold_release.release_exact}),
     ("release_secure", @{thm threshold_release.release_secure}),
     ("shamir_release_secure", @{thm shamir_release.shamir_release_secure}),
     ("gf3329_release_secure", @{thm gf3329_release.gf3329_release_secure}),
     ("toy_release_secure", @{thm toy_release_secure}),
     ("gf_mpc_keygen_exact", @{thm gf_mpc_keygen_exact}),
     ("mpc_key_exact", @{thm mpc_release.mpc_key_exact}),
     ("mpc_pool_exact", @{thm mpc_release.mpc_pool_exact}),
     ("mpc_release_secure", @{thm mpc_release.mpc_release_secure}),
     ("bits_keygen_cbd", @{thm mlkem768_mpc_release.bits_keygen_cbd}),
     ("seeded_keygen_step", @{thm mpc_release.seeded_keygen_step}),
     ("mpc_release_secure_seeded", @{thm mpc_release.mpc_release_secure_seeded}),
     ("prg_adv_two_step", @{thm mpc_release.prg_adv_two_step}),
     ("derived_z_step", @{thm kem_derived_z.derived_z_step}),
     ("rom_uniform_run_std", @{thm kem_derived_z.rom_uniform_run_std}),
     ("rom_cca_uniform_std", @{thm kem_derived_z.rom_cca_uniform_std}),
     ("derived_z_cca", @{thm kem_derived_z.derived_z_cca}),
     ("derived_z_release_secure", @{thm mlkem768_derived_z_release.derived_z_release_secure})];
  val check_oracles = Thm_Deps.all_oracles (map snd check_thms);
  val _ = if null check_oracles then ()
    else error ("CHECK: oracle found: " ^ commas (map (fn ((name, _), _) => name) check_oracles));
  val _ = warning ("CHECK oracles: " ^ string_of_int (length check_oracles));
  val _ = List.app (fn (name, th) =>
    warning ("CHECK " ^ name ^ ": " ^ Syntax.string_of_term @{context} (Thm.prop_of th))) check_thms;
\<close>

text \<open>
  The game answers a corruption and an honest vote share on the challenge slot after the
  challenge (when d is at least 2): the adversary below challenges slot s, then corrupts party
  0, then asks for party 1's vote share of s, and outputs True iff all three are answered. With
  terminating encapsulation it outputs True with probability 1.
\<close>

context threshold_release begin

definition post_challenge_adv :: "'slot \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "post_challenge_adv s = Pause (QChallenge s) (\<lambda>a. Pause (QCorrupt 0) (\<lambda>r. Pause (QVote (Suc 0) s) (\<lambda>v.
     Done (case (a, r, v) of (AChal _ _, AOk, AShare _) \<Rightarrow> True | _ \<Rightarrow> False))))"

lemma lossless_f_keygen: "lossless_spmf f_keygen"
  by (simp add: f_keygen_def lossless_iid lossless_key_and_shares)

lemma post_challenge_fixed_K:
  assumes s: "s \<in> slots" and d2: "2 \<le> d" and dn: "d < n"
    and le: "\<And>ek. lossless_spmf (encaps ek)" and lk: "lossless_spmf kem_key_gen"
  shows "map_spmf fst (exec_gpv (game_oracle b None False K) (post_challenge_adv s) (rinit, Map.empty)) = return_spmf True"
proof -
  have n: "2 < n" using d2 dn by simp
  define st1 where "st1 c = rinit\<lparr>rchal := Some (s, c)\<rparr>" for c :: 'c
  define st2 where "st2 c = (st1 c)\<lparr>rcorrupted := insert 0 (rcorrupted (st1 c))\<rparr>" for c
  define st3 where "st3 c = (st2 c)\<lparr>rvoted := insert (Suc 0, s) (rvoted (st2 c))\<rparr>" for c
  have op2: "opened (st2 c) s = {0}" for c using n by (auto simp add: opened_def st2_def st1_def rinit_def)
  have op3: "opened (st3 c) s = {0, Suc 0}" for c using n by (auto simp add: opened_def st3_def st2_def st1_def rinit_def)
  have corr: "rcorrupted (st2 c) = {0}" for c by (simp add: st2_def st1_def rinit_def)
  have ch2: "rchal (st2 c) = Some (s, c)" for c by (simp add: st2_def st1_def)
  have ch3: "rchal (st3 c) = Some (s, c)" for c by (simp add: st3_def st2_def st1_def)
  have step1: "game_oracle b None False K (rinit, Map.empty) (QChallenge s)
      = encaps (ek_of K s) \<bind> (\<lambda>(c, k0). kem_key_gen \<bind> (\<lambda>k1. return_spmf (AChal c (if b then k0 else k1), (st1 c, Map.empty))))"
    using s by (simp add: rinit_def opened_def st1_def)
  have step2: "game_oracle b None False K (st1 c, L) (QCorrupt 0) = return_spmf (AOk, (st2 c, L))" for c L
  proof -
    have "card (rcorrupted (st2 c)) \<le> d" "chal_ok (st2 c)" "\<not> over None (st2 c)"
      using d2 by (simp_all add: corr chal_ok_def ch2 op2 over_def)
    then show ?thesis using n by (simp add: Let_def st2_def[symmetric])
  qed
  have step3: "game_oracle b None False K (st2 c, L) (QVote (Suc 0) s) = return_spmf (AShare (sh_of K s ! Suc 0), (st3 c, L))" for c L
  proof -
    have "chal_ok (st3 c)" "\<not> over None (st3 c)"
      using d2 by (simp_all add: chal_ok_def ch3 op3 over_def)
    then show ?thesis using n s by (simp add: Let_def st3_def[symmetric] get_share_def)
  qed
  have ll: "lossless_spmf (encaps (ek_of K s))" "lossless_spmf kem_key_gen"
    by (simp_all add: le lk)
  show ?thesis
    unfolding post_challenge_adv_def
    using ll
    by (simp del: game_oracle.simps add: step1 step2 step3 map_spmf_bind_spmf bind_map_spmf o_def
          split_def bind_spmf_const lossless_weight_spmfD)
qed

lemma post_challenge_queries_answered:
  assumes s: "s \<in> slots" and d2: "2 \<le> d" and dn: "d < n"
    and le: "\<And>ek. lossless_spmf (encaps ek)" and lk: "lossless_spmf kem_key_gen"
  shows "release_game b (post_challenge_adv s) = return_spmf True"
proof -
  have "release_game b (post_challenge_adv s) = bind_spmf f_keygen (\<lambda>K. map_spmf fst (exec_gpv (game_oracle b None False K) (post_challenge_adv s) (rinit, Map.empty)))"
    by (simp only: release_game_def guessed_game_def map_spmf_conv_bind_spmf split_def)
  also have "\<dots> = bind_spmf f_keygen (\<lambda>K. return_spmf True)"
    by (simp only: post_challenge_fixed_K[OF s d2 dn le lk])
  also have "\<dots> = return_spmf True"
    using lossless_f_keygen by (simp add: bind_spmf_const lossless_weight_spmfD)
  finally show ?thesis .
qed

end

ML \<open>warning ("CHECK post_challenge_queries_answered: " ^ Syntax.string_of_term @{context}
  (Thm.prop_of @{thm threshold_release.post_challenge_queries_answered}))\<close>

end
