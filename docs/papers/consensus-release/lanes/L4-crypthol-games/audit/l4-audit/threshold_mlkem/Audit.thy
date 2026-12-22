theory Audit
  imports GF3329
begin

text \<open>Auditor's checks (not part of the lane's development).\<close>

ML \<open>
  val audit_thms =
    [@{thm gf3329_release.gf3329_release_secure}, @{thm shamir_release.shamir_release_secure},
     @{thm threshold_release.release_secure}, @{thm mlkem768_secret_and_error_exact},
     @{thm shamir_shares_uniform}, @{thm threshold_release.adaptive_shares_free},
     @{thm threshold_release.reduction_runs_guessed_game}, @{thm threshold_release.guess_sum}];
  val audit_oracles = Thm_Deps.all_oracles audit_thms;
  val _ = warning ("AUDIT oracles: " ^ string_of_int (length audit_oracles) ^ " " ^
    commas (map (fn ((name, _), _) => name) audit_oracles));
  val _ = if null audit_oracles then () else error "AUDIT: oracle found";
  val _ = warning ("AUDIT statement: " ^ Syntax.string_of_term @{context}
    (Thm.prop_of @{thm gf3329_release.gf3329_release_secure}));
  val _ = warning ("AUDIT mlkem768: " ^ Syntax.string_of_term @{context}
    (Thm.prop_of @{thm mlkem768_secret_and_error_exact}));
\<close>

text \<open>A1. The share function inherited by gf3329_release is Shamir at points 1..n with degree d.\<close>

lemma (in gf3329_release) audit_shares_are_shamir:
  "\<lbrakk>distinct js; set js \<subseteq> {..<n}; length js \<le> d\<rbrakk> \<Longrightarrow>
   map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share (gf_points n) d (dk :: 'm \<Rightarrow> gf3329)) = iid (length js) (spmf_of_set UNIV)"
  by (rule shares_uniform)

text \<open>A2. The gf3329_release assumptions are satisfiable with a nontrivial threshold (n = 4, d = 2).\<close>

lemma audit_ex: "gf3329_release (return_spmf ((), (\<lambda>_::unit. 0::gf3329))) (\<lambda>_. return_spmf ((), ()))
  (return_spmf ()) 4 2 [0::nat, 1, 2]"
  by unfold_locales auto



ML \<open>warning ("AUDIT A2: " ^ Syntax.string_of_term @{context} (Thm.prop_of @{thm audit_ex}))\<close>

text \<open>A3. The game does let the adversary corrupt and see honest vote shares after the challenge.\<close>

context threshold_release begin

definition audit_adv :: "'slot \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "audit_adv s = Pause (QChallenge s) (\<lambda>a. Pause (QCorrupt 0) (\<lambda>r. Pause (QVote (Suc 0) s) (\<lambda>v.
     Done (case (a, r, v) of (AChal _ _, AOk, AShare _) \<Rightarrow> True | _ \<Rightarrow> False))))"

lemma audit_lossless_f_keygen: "lossless_spmf f_keygen"
  by (simp add: f_keygen_def lossless_iid lossless_key_and_shares)

lemma audit_adaptive_fixed_K:
  assumes s: "s \<in> slots" and d2: "2 \<le> d"
  shows "map_spmf fst (exec_gpv (game_oracle b None False K) (audit_adv s) (rinit, Map.empty)) = return_spmf True"
proof -
  have n: "2 < n" using d2 d_less_n by simp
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
    by (simp_all add: lossless_encaps lossless_kem_key_gen)
  show ?thesis
    unfolding audit_adv_def
    using ll
    by (simp del: game_oracle.simps add: step1 step2 step3 map_spmf_bind_spmf bind_map_spmf o_def
          split_def bind_spmf_const lossless_weight_spmfD)
qed

lemma audit_adaptive_after_challenge:
  assumes s: "s \<in> slots" and d2: "2 \<le> d"
  shows "release_game b (audit_adv s) = return_spmf True"
proof -
  have "release_game b (audit_adv s) = bind_spmf f_keygen (\<lambda>K. map_spmf fst (exec_gpv (game_oracle b None False K) (audit_adv s) (rinit, Map.empty)))"
    by (simp only: release_game_def guessed_game_def map_spmf_conv_bind_spmf split_def)
  also have "\<dots> = bind_spmf f_keygen (\<lambda>K. return_spmf True)"
    by (simp only: audit_adaptive_fixed_K[OF s d2])
  also have "\<dots> = return_spmf True"
    using audit_lossless_f_keygen by (simp add: bind_spmf_const lossless_weight_spmfD)
  finally show ?thesis .
qed

end

ML \<open>warning ("AUDIT A3: " ^ Syntax.string_of_term @{context}
  (Thm.prop_of @{thm threshold_release.audit_adaptive_after_challenge}))\<close>

end
