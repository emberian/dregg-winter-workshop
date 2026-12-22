theory Round_Curious
  imports Round_Slot
begin

text \<open>
  Curious seats and the round-key layer. A curious seat follows the protocol and hands
  everything it holds to the adversary: for the consensus it is honest, for secrecy it is
  known. Its seeds of every round are known from the start, so it is one more known seat of
  every layer of every round.

  The count of theory \<open>Round_Key\<close> has no room for one. For a layer of a value that loses, the
  corrupted seats and the seats whose seed of the layer's round is out number at most 2f, and
  the layer's key is shared at threshold 2f+1. With c curious seats the bound is 2f + c
  (\<open>losing_layer_with_curious\<close>), and it is reached: in the six-round execution of theory
  \<open>Tendermint_Model\<close> (f = 1, seat 3 corrupted) an honest party decides True while seat 0 has
  sent a layer for False in round 0, and the known seats of that round are exactly two, seat 3
  and seat 0. Any third seat that is curious brings them to 3 = 2f+1
  (\<open>one_curious_seat_reaches_the_threshold\<close>): the sealing key of seat 0's layer follows, and with
  it seat 0's share of the losing slot. The adversary then holds that share, the corrupted
  seat's and the curious seat's, which are 2f+1 shares of a key shared at degree 2f.

  So with the layer on, a losing slot is sealed against f corrupted seats and no curious seat.
  Release after the decision, without the layer, has no such count: there a losing slot's
  shares are those of the corrupted seats alone.
\<close>

theorem losing_layer_with_curious:
  assumes "execution.reach hinit (hstep f) x" "dec (ps (fst x) q) = Some (r', w)"
    and "(i, r, v) \<in> snd x" "v \<noteq> w"
  shows "card (kn f x r \<union> Cu) \<le> 2 * f + card Cu"
proof -
  have "card (kn f x r) \<le> 2 * f"
    unfolding kn_def by (rule losing_layers_sealed(2)[OF assms])
  moreover have "card (kn f x r \<union> Cu) \<le> card (kn f x r) + card Cu" by (rule card_Un_le)
  ultimately show ?thesis by linarith
qed

theorem one_curious_seat_reaches_the_threshold:
  "\<exists>x :: bool tstate \<times> (nat \<times> nat \<times> bool) set. execution.reach hinit (hstep 1) x
     \<and> card (corr (fst x)) = 1
     \<and> (\<exists>q r. q < 4 \<and> q \<notin> corr (fst x) \<and> dec (ps (fst x) q) = Some (r, True))
     \<and> (0, 0, False) \<in> snd x
     \<and> card (kn 1 x 0) = 2
     \<and> (\<forall>c. c \<notin> kn 1 x 0 \<longrightarrow> card (insert c (kn 1 x 0)) = 2 * 1 + 1)"
proof -
  obtain H where hr: "execution.reach hinit (hstep 1) (six_final, H)"
    using hreach_of_reach[OF six_reach] by blast
  have HI: "HI 1 (six_final, H)" using hreach_inv[OF hr] by simp
  have in_H: "(p, r, v) \<in> H" if "p < 3" "(p, r, Some v) \<in> precommits six_final" for p r v
    using HI that by (auto simp add: HI_def six_facts(1))
  have h0: "(0, 0, False) \<in> H" using in_H six_facts(3) by auto
  have h0': "(0, 0, False) \<in> snd (six_final, H)" by (simp add: h0)
  have d: "dec (ps (fst (six_final, H)) 0) = Some (5, True)" by (simp add: six_facts(2))
  have le': "card {j. j < 3 * 1 + 1 \<and> (j \<in> corr (fst (six_final, H)) \<or> seed_out (six_final, H) j 0)} \<le> 2 * 1"
    by (rule losing_layers_sealed(2)[OF hr d h0']) simp
  have le: "card (kn 1 (six_final, H) 0) \<le> 2" using le' by (simp add: kn_def)
  have in0: "0 \<in> kn 1 (six_final, H) 0" using h0 by (auto simp add: kn_def seed_out_def)
  have in3: "3 \<in> kn 1 (six_final, H) 0" by (simp add: kn_def six_facts(1))
  have "card {0, 3 :: nat} \<le> card (kn 1 (six_final, H) 0)"
    by (rule card_mono) (use in0 in3 in auto)
  then have eq: "card (kn 1 (six_final, H) 0) = 2" using le by simp
  have ins: "\<forall>c. c \<notin> kn 1 (six_final, H) 0 \<longrightarrow> card (insert c (kn 1 (six_final, H) 0)) = 2 * 1 + 1"
    using eq by simp
  have dq: "\<exists>q r. q < 4 \<and> q \<notin> corr (fst (six_final, H)) \<and> dec (ps (fst (six_final, H)) q) = Some (r, True)"
    by (intro exI[of _ 0] exI[of _ 5]) (simp add: six_facts(1,2))
  have c1: "card (corr (fst (six_final, H))) = 1" by (simp add: six_facts(1))
  show ?thesis
    by (rule exI[of _ "(six_final, H)"]) (intro conjI hr c1 dq h0' eq ins)
qed

end
