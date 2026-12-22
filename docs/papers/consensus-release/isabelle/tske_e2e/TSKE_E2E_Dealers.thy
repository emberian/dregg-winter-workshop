theory TSKE_E2E_Dealers
  imports TSKE_E2E_Numbers TSKE_Release.TSKE_Dealers
begin

text \<open>
  "Some dealer outside the coalition", for the composed game.

  The session of \<open>TSKE_Compose\<close> has one dealer whose state before its post is not in the model:
  the statements are about a dealer that is not corrupted before the opening. In the protocol
  every seat of a dealer set deals. The first stage corrupts at most d seats (d = 2f). If
  the dealer set has more than d seats (all 3f + 1 seats, or any 2f + 1), some dealer is not
  corrupted before the opening, whatever the adversary does (\<open>TSKE_Dealers.all_deal_honest_outside\<close>
  for the count).

  \<open>least_dealer\<close>: the composed game answers True with the sum, over the dealers i, of the
  probabilities for the adversary \<open>pick Dl i \<P>\<close>, whose second stage runs only when i is the
  least dealer that the first stage did not corrupt. For \<open>pick Dl i \<P>\<close> dealer i is not corrupted
  before the opening. So the advantage of any adversary is at most the sum over the dealers of
  the advantages of adversaries for which that dealer is not corrupted before its post
  (\<open>least_dealer_adv\<close>): at most (number of dealers) times the largest, which is
  log2 (number of dealers) bits.

  What this does not give: a game with every dealer's dealing in it. The session's dealer is
  the same object in every term of the sum. The step from the protocol, in which dealer i's
  dealing is the session and the other dealers are \<open>rest0\<close>, to the term for i is the model.
\<close>

context composed_release
begin

definition pick :: "nat set \<Rightarrow> nat \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'ev, 'slot, 'c, 'ek, 'dk, 'sh, 'k) pstage2" where
  "pick Dl i \<P> = (\<lambda>\<iota> vs ops. if Dl - fst \<iota> \<noteq> {} \<and> i = Min (Dl - fst \<iota>) then \<P> \<iota> vs ops else Fail)"

lemma comp_body2_pick:
  "comp_body2 chk b (pick Dl i \<P>) \<iota> vs ops K' okb
   = (if Dl - fst \<iota> \<noteq> {} \<and> i = Min (Dl - fst \<iota>) then comp_body2 chk b \<P> \<iota> vs ops K' okb else return_pmf None)"
  by (cases okb; cases "cstart (fst \<iota>)") (simp_all add: comp_body2_def pick_def)

text \<open>For the picked adversary, dealer i is not corrupted before the opening: its second stage
  is the guarded one of \<open>TSKE_Compose.undealt\<close>.\<close>

lemma pick_undealt:
  assumes "finite Dl"
  shows "comp_body2 chk b (undealt i (pick Dl i \<P>)) \<iota> vs ops K' okb = comp_body2 chk b (pick Dl i \<P>) \<iota> vs ops K' okb"
proof (cases "i \<in> fst \<iota>")
  case False
  then show ?thesis by (rule undealt_honest)
next
  case True
  have "\<not> (Dl - fst \<iota> \<noteq> {} \<and> i = Min (Dl - fst \<iota>))"
  proof
    assume a: "Dl - fst \<iota> \<noteq> {} \<and> i = Min (Dl - fst \<iota>)"
    have "Min (Dl - fst \<iota>) \<in> Dl - fst \<iota>" by (rule Min_in) (use assms a in auto)
    then show False using a True by auto
  qed
  then have "comp_body2 chk b (pick Dl i \<P>) \<iota> vs ops K' okb = return_pmf None" by (auto simp add: comp_body2_pick)
  then show ?thesis by (simp add: undealt_corrupted[OF True])
qed

text \<open>The decomposition by the least dealer not corrupted in the first stage.\<close>

theorem least_dealer:
  assumes fin: "finite Dl" and big: "d < card Dl"
  shows "spmf (comp_game chk b \<sigma> \<P>) True = (\<Sum>i\<in>Dl. spmf (comp_game chk b \<sigma> (pick Dl i \<P>)) True)"
  unfolding comp_game_def Let_def
proof (rule spmf_bind_sum)
  fix zs
  let ?\<iota> = "corr \<sigma> zs"
  have a: "?\<iota> \<in> asets n d M \<kappa> C0" by (rule corr_asets)
  then have c: "card (fst ?\<iota>) \<le> d" and f: "finite (fst ?\<iota>)" by (auto simp add: asets_def intro: finite_subset)
  have ne: "Dl - fst ?\<iota> \<noteq> {}"
  proof
    assume "Dl - fst ?\<iota> = {}"
    then have "Dl \<subseteq> fst ?\<iota>" by auto
    then have "card Dl \<le> card (fst ?\<iota>)" by (rule card_mono[OF f])
    then show False using c big by linarith
  qed
  have m: "Min (Dl - fst ?\<iota>) \<in> Dl" using Min_in[OF _ ne] fin by auto
  show "spmf (comp_body2 chk b \<P> ?\<iota> (pview ?\<iota> zs) (opns_of (pposts ?\<iota> zs)) (K_of (pposts ?\<iota> zs)) (list_all (\<lambda>p. p \<noteq> None) (pposts ?\<iota> zs))) True
      = (\<Sum>i\<in>Dl. spmf (comp_body2 chk b (pick Dl i \<P>) ?\<iota> (pview ?\<iota> zs) (opns_of (pposts ?\<iota> zs)) (K_of (pposts ?\<iota> zs)) (list_all (\<lambda>p. p \<noteq> None) (pposts ?\<iota> zs))) True)"
    unfolding comp_body2_pick using m ne by (simp add: if_distrib[where f="\<lambda>p. spmf p True"] sum.delta[OF fin] cong: if_cong)
qed

corollary least_dealer_adv:
  assumes fin: "finite Dl" and big: "d < card Dl"
  shows "comp_adv chk \<sigma> \<P> \<le> (\<Sum>i\<in>Dl. comp_adv chk \<sigma> (pick Dl i \<P>))"
proof -
  have T: "spmf (comp_game chk True \<sigma> \<P>) True = (\<Sum>i\<in>Dl. spmf (comp_game chk True \<sigma> (pick Dl i \<P>)) True)"
    by (rule least_dealer[OF fin big])
  have F: "spmf (comp_game chk False \<sigma> \<P>) True = (\<Sum>i\<in>Dl. spmf (comp_game chk False \<sigma> (pick Dl i \<P>)) True)"
    by (rule least_dealer[OF fin big])
  have "comp_adv chk \<sigma> \<P> = \<bar>\<Sum>i\<in>Dl. spmf (comp_game chk True \<sigma> (pick Dl i \<P>)) True - spmf (comp_game chk False \<sigma> (pick Dl i \<P>)) True\<bar>"
    unfolding comp_adv_def T F by (simp only: sum_subtractf)
  also have "\<dots> \<le> (\<Sum>i\<in>Dl. \<bar>spmf (comp_game chk True \<sigma> (pick Dl i \<P>)) True - spmf (comp_game chk False \<sigma> (pick Dl i \<P>)) True\<bar>)"
    by (rule sum_abs)
  finally show ?thesis by (simp add: comp_adv_def)
qed

end

text \<open>With every seat dealing, n = 3f + 1 and degree 2f, the hypothesis holds: the dealer set has
  more seats than the first stage can corrupt, and at least f + 1 dealers stay outside.\<close>

lemma all_seats_deal: "2 * f < card {..<3 * f + 1}" by simp

end
