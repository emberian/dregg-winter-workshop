theory C1_Guess
  imports CryptHOL.CryptHOL
begin

text \<open>
  The identity guess of the secrecy proof (pqtr docs/c1/v2/theorem.md, Hyb3; 2026/021 Theorem 2,
  the step that fixes which random-oracle query is the challenge identity), as a statement
  about any game.

  A game outputs an index below Q and whether the adversary won. The second game draws a
  guess j uniformly below Q, independently, and outputs the win bit when the guess is right
  and a fair coin when it is wrong. Its advantage over 1/2 is the first game's divided by Q.
\<close>

definition guess_game :: "nat \<Rightarrow> (nat \<times> bool) spmf \<Rightarrow> bool spmf" where
  "guess_game Q G = bind_spmf G (\<lambda>iw. bind_spmf (spmf_of_set {..<Q})
     (\<lambda>j. if fst iw = j then return_spmf (snd iw) else coin_spmf))"

lemma guess_one:
  assumes i: "i < Q"
  shows "spmf (bind_spmf (spmf_of_set {..<Q}) (\<lambda>j. if i = j then return_spmf w else coin_spmf)) True
     = 1/2 + (of_bool w - 1/2) / real Q"
proof -
  have Q: "0 < Q" using i by simp
  have "spmf (bind_spmf (spmf_of_set {..<Q}) (\<lambda>j. if i = j then return_spmf w else coin_spmf)) True
      = (\<Sum>j<Q. spmf (if i = j then return_spmf w else coin_spmf) True) / real (card {..<Q})"
    by (simp only: spmf_bind integral_spmf_of_set)
  also have "(\<Sum>j<Q. spmf (if i = j then return_spmf w else coin_spmf) True)
      = (\<Sum>j<Q. 1/2 + (if i = j then of_bool w - 1/2 else 0))"
    by (rule sum.cong[OF refl], cases w; simp add: spmf_of_set UNIV_bool)
  also have "\<dots> = real Q * (1/2) + (of_bool w - 1/2)"
    using i by (simp add: sum.distrib)
  finally show ?thesis using Q by (simp add: field_simps)
qed

theorem guess_advantage:
  fixes G :: "(nat \<times> bool) spmf"
  assumes ll: "lossless_spmf G"
    and bound: "\<And>i w. (i, w) \<in> set_spmf G \<Longrightarrow> i < Q"
  shows "spmf (guess_game Q G) True - 1/2 = (spmf (map_spmf snd G) True - 1/2) / real Q"
proof -
  let ?M = "measure_spmf G"
  let ?w = "\<lambda>iw :: nat \<times> bool. (of_bool (snd iw) :: real)"
  have int_w: "integrable ?M ?w"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) simp_all
  have mass: "measure ?M (space ?M) = 1"
    using ll by (simp add: lossless_spmf_def weight_spmf_def measure_spmf.emeasure_eq_measure space_measure_spmf)
  have win: "spmf (map_spmf snd G) True = (\<integral>iw. ?w iw \<partial>?M)"
  proof -
    have "spmf (map_spmf snd G) True = (\<integral>iw. spmf (return_spmf (snd iw)) True \<partial>?M)"
      by (simp only: map_spmf_conv_bind_spmf spmf_bind)
    also have "\<dots> = (\<integral>iw. ?w iw \<partial>?M)"
      by (rule Bochner_Integration.integral_cong) (auto simp add: of_bool_def)
    finally show ?thesis .
  qed
  have "spmf (guess_game Q G) True
      = (\<integral>iw. spmf (bind_spmf (spmf_of_set {..<Q}) (\<lambda>j. if fst iw = j then return_spmf (snd iw) else coin_spmf)) True \<partial>?M)"
    unfolding guess_game_def by (rule spmf_bind)
  also have "\<dots> = (\<integral>iw. 1/2 + (?w iw - 1/2) / real Q \<partial>?M)"
  proof (rule integral_cong_AE)
    show "AE iw in ?M. spmf (bind_spmf (spmf_of_set {..<Q}) (\<lambda>j. if fst iw = j then return_spmf (snd iw) else coin_spmf)) True
        = 1/2 + (?w iw - 1/2) / real Q"
    proof (simp only: AE_measure_spmf_iff, rule ballI)
      fix iw assume "iw \<in> set_spmf G"
      then have "fst iw < Q" using bound[of "fst iw" "snd iw"] by simp
      then show "spmf (bind_spmf (spmf_of_set {..<Q}) (\<lambda>j. if fst iw = j then return_spmf (snd iw) else coin_spmf)) True
          = 1/2 + (?w iw - 1/2) / real Q"
        by (rule guess_one)
    qed
  qed simp_all
  also have "\<dots> = (\<integral>iw. 1/2 - 1/2 / real Q \<partial>?M) + (\<integral>iw. ?w iw / real Q \<partial>?M)"
  proof -
    have "(\<integral>iw. 1/2 + (?w iw - 1/2) / real Q \<partial>?M) = (\<integral>iw. (1/2 - 1/2 / real Q) + ?w iw / real Q \<partial>?M)"
      by (rule Bochner_Integration.integral_cong) (simp_all add: diff_divide_distrib)
    also have "\<dots> = (\<integral>iw. 1/2 - 1/2 / real Q \<partial>?M) + (\<integral>iw. ?w iw / real Q \<partial>?M)"
      by (rule Bochner_Integration.integral_add) (simp_all add: int_w)
    finally show ?thesis .
  qed
  also have "(\<integral>iw. 1/2 - 1/2 / real Q \<partial>?M) = 1/2 - 1/2 / real Q"
    using mass by simp
  also have "(\<integral>iw. ?w iw / real Q \<partial>?M) = (\<integral>iw. ?w iw \<partial>?M) / real Q"
    by simp
  finally show ?thesis unfolding win by (simp add: diff_divide_distrib)
qed

corollary guess_advantage_abs:
  fixes G :: "(nat \<times> bool) spmf"
  assumes "lossless_spmf G" and "\<And>i w. (i, w) \<in> set_spmf G \<Longrightarrow> i < Q"
  shows "\<bar>spmf (guess_game Q G) True - 1/2\<bar> = \<bar>spmf (map_spmf snd G) True - 1/2\<bar> / real Q"
  using guess_advantage[OF assms] by (simp add: abs_divide)

text \<open>The hypotheses are met, and the factor is attained: a game that always names index 0
  and always wins.\<close>

lemma guess_example:
  assumes "0 < Q"
  shows "spmf (guess_game Q (return_spmf (0, True))) True - 1/2 = (1/2) / real Q"
  using guess_advantage[of "return_spmf (0, True)" Q] assms by simp

end
