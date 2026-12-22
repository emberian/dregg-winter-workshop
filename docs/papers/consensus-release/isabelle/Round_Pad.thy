theory Round_Pad
  imports "Threshold_MLKEM_Release.GF3329" "Polynomial_Interpolation.Lagrange_Interpolation"
begin

text \<open>
  The outer sharing of a layer in pqtr-tske's round keys (src/roundkey.rs, \<open>RoundBook::layer\<close>).
  Dealer i holds, for one round, a pad of every seat j: the value seat j's seed of the round
  yields for dealer i (granted privately at setup). The dealer's polynomial P has degree below
  t = 2f+1 and goes through the pads of seats 0, ..., t-1 at their points; seat k's share is
  P at its point, which for k < t is its pad. The layer publishes, for every seat k \<ge> t, the
  correction P(x_k) - pad_k. The sealing key is a hash of P(0). Everything is per limb (13
  elements of Z_q in the code); here a vector \<open>'m \<Rightarrow> 'f\<close> over any finite field.

  The information-theoretic core: let K be the seats whose pads the adversary knows (corrupted
  seats, with pads of their own choice, and seats whose seed of the round is public), with fewer
  than t of them. If the other pads are uniform and independent, then P(0) is uniform and
  independent of all the corrections. With pads = H(seed, holder, dealer, round) for a random
  oracle H and unpublished seeds, the other pads are uniform until the adversary queries H at an
  unpublished seed; that step and the hybrid over dealers and rounds are stated, not
  formalized, in the text at the end.
\<close>

locale round_pad =
  fixes pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t :: nat
  assumes pt_inj: "inj_on pt {..<n}" and pt_nz: "j < n \<Longrightarrow> pt j \<noteq> 0"
    and t_pos: "0 < t" and t_le: "t \<le> n"
begin

section \<open>The dealer's polynomial, its value at zero, the corrections\<close>

definition dpoly :: "('m \<Rightarrow> 'f) list \<Rightarrow> 'm \<Rightarrow> 'f poly" where
  "dpoly pads m = lagrange_interpolation_poly (map (\<lambda>k. (pt k, (pads ! k) m)) [0..<t])"

definition secret :: "('m \<Rightarrow> 'f) list \<Rightarrow> 'm \<Rightarrow> 'f" where
  "secret pads = (\<lambda>m. poly (dpoly pads m) 0)"

definition share :: "('m \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "share pads k = (\<lambda>m. poly (dpoly pads m) (pt k))"

definition corrections :: "('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "corrections pads = map (\<lambda>k. \<lambda>m. share pads k m - (pads ! k) m) [t..<n]"

lemma pt_inj_t: "inj_on pt {..<t}"
  by (rule inj_on_subset[OF pt_inj]) (use t_le in auto)

lemma dpoly_degree: "degree (dpoly pads m) < t"
  using degree_lagrange_interpolation_poly[of "map (\<lambda>k. (pt k, (pads ! k) m)) [0..<t]"] t_pos
  by (simp add: dpoly_def)

lemma dpoly_at: "k < t \<Longrightarrow> poly (dpoly pads m) (pt k) = (pads ! k) m"
proof -
  assume k: "k < t"
  have d: "distinct (map fst (map (\<lambda>k. (pt k, (pads ! k) m)) [0..<t]))"
    using pt_inj_t by (simp add: o_def distinct_map lessThan_atLeast0)
  show ?thesis
    by (rule lagrange_interpolation_poly[OF d dpoly_def, of "pt k"]) (use k in auto)
qed

lemma share_low: "k < t \<Longrightarrow> share pads k = pads ! k"
  by (simp add: share_def dpoly_at fun_eq_iff)

text \<open>Two polynomials of degree below t that agree at the first t points are equal.\<close>

lemma poly_unique:
  fixes p q :: "'f poly"
  assumes "degree p < t" "degree q < t" "\<And>k. k < t \<Longrightarrow> poly p (pt k) = poly q (pt k)"
  shows "p = q"
proof (rule ccontr)
  assume ne: "p \<noteq> q"
  then have nz: "p - q \<noteq> 0" by simp
  have "pt ` {..<t} \<subseteq> {x. poly (p - q) x = 0}" using assms(3) by auto
  then have "card (pt ` {..<t}) \<le> card {x. poly (p - q) x = 0}"
    by (rule card_mono[OF poly_roots_finite[OF nz]])
  moreover have "card (pt ` {..<t}) = t" using card_image[OF pt_inj_t] by simp
  moreover have "card {x. poly (p - q) x = 0} \<le> degree (p - q)" by (rule poly_roots_degree[OF nz])
  moreover have "degree (p - q) < t"
    by (rule le_less_trans[OF degree_diff_le_max]) (use assms(1,2) in simp)
  ultimately show False by linarith
qed

section \<open>A polynomial that is 1 at zero and 0 at the known seats\<close>

definition vq :: "nat set \<Rightarrow> 'f poly" where
  "vq K = lagrange_interpolation_poly ((0, 1) # map (\<lambda>k. (pt k, 0)) (sorted_list_of_set K))"

lemma vq:
  assumes K: "K \<subseteq> {..<n}"
  shows "degree (vq K) \<le> card K" "poly (vq K) 0 = 1" "\<And>k. k \<in> K \<Longrightarrow> poly (vq K) (pt k) = 0"
proof -
  have fin: "finite K" using K by (rule finite_subset) simp
  let ?xs = "(0 :: 'f, 1 :: 'f) # map (\<lambda>k. (pt k, 0)) (sorted_list_of_set K)"
  have injK: "inj_on pt K" using pt_inj K by (rule inj_on_subset)
  have nzK: "0 \<notin> pt ` K" using pt_nz K by force
  have d: "distinct (map fst ?xs)"
    using injK nzK fin by (auto simp add: o_def distinct_map)
  show "degree (vq K) \<le> card K"
    using degree_lagrange_interpolation_poly[of ?xs] fin by (simp add: vq_def)
  show "poly (vq K) 0 = 1"
    by (rule lagrange_interpolation_poly[OF d vq_def]) simp
  show "poly (vq K) (pt k) = 0" if "k \<in> K" for k
    by (rule lagrange_interpolation_poly[OF d vq_def]) (use that fin in auto)
qed

section \<open>Known pads, unknown pads, and the shift\<close>

text \<open>The pad vector: the known pads a at the seats in K, the sampled ones elsewhere.\<close>

definition mrg :: "nat set \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "mrg K a us = map (\<lambda>k. if k \<in> K then a k else us ! k) [0..<n]"

definition shiftp :: "'f poly \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "shiftp q \<delta> us = map (\<lambda>k. \<lambda>m. (us ! k) m + \<delta> m * poly q (pt k)) [0..<length us]"

lemma shiftp_inv: "shiftp q (\<lambda>m. - \<delta> m) (shiftp q \<delta> us) = us"
  by (rule nth_equalityI) (simp_all add: shiftp_def fun_eq_iff)

lemma shiftp_uniform:
  "map_spmf (shiftp q \<delta>) (iid d (spmf_of_set UNIV)) = (iid d (spmf_of_set UNIV) :: ('m::finite \<Rightarrow> 'f) list spmf)"
proof -
  let ?A = "{xs :: ('m \<Rightarrow> 'f) list. length xs = d}"
  have inj: "inj_on (shiftp q \<delta>) ?A"
    by (rule inj_on_inverseI[where g = "shiftp q (\<lambda>m. - \<delta> m)"]) (rule shiftp_inv)
  have img: "shiftp q \<delta> ` ?A = ?A"
  proof (intro equalityI subsetI)
    fix y assume "y \<in> shiftp q \<delta> ` ?A"
    then show "y \<in> ?A" by (auto simp add: shiftp_def)
  next
    fix y assume y: "y \<in> ?A"
    have "shiftp q \<delta> (shiftp q (\<lambda>m. - \<delta> m) y) = y"
      using shiftp_inv[of q "\<lambda>m. - \<delta> m" y] by simp
    moreover have "shiftp q (\<lambda>m. - \<delta> m) y \<in> ?A" using y by (simp add: shiftp_def)
    ultimately show "y \<in> shiftp q \<delta> ` ?A" by (metis image_eqI)
  qed
  show ?thesis unfolding iid_uniform_lists by (simp add: map_spmf_of_set_inj_on[OF inj] img)
qed

lemma mrg_shift:
  assumes K: "K \<subseteq> {..<n}" and len: "length us = n" and k: "k < n"
  shows "mrg K a (shiftp (vq K) \<delta> us) ! k = (\<lambda>m. (mrg K a us ! k) m + \<delta> m * poly (vq K) (pt k))"
  using k len vq(3)[OF K, of k] by (simp add: mrg_def shiftp_def fun_eq_iff)

text \<open>Shifting the unknown pads along the vanishing polynomial moves P by \<open>\<delta>\<close> times it: the
  value at zero moves by \<open>\<delta>\<close>, every correction stays.\<close>

lemma dpoly_shift:
  assumes K: "K \<subseteq> {..<n}" "card K < t" and len: "length us = n"
  shows "dpoly (mrg K a (shiftp (vq K) \<delta> us)) m = dpoly (mrg K a us) m + smult (\<delta> m) (vq K)"
proof (rule poly_unique)
  show "degree (dpoly (mrg K a (shiftp (vq K) \<delta> us)) m) < t" by (rule dpoly_degree)
  have h1: "degree (smult (\<delta> m) (vq K)) < t" using vq(1)[OF K(1)] K(2) degree_smult_le[of "\<delta> m" "vq K"] by linarith
  show "degree (dpoly (mrg K a us) m + smult (\<delta> m) (vq K)) < t"
    by (meson degree_add_le_max dpoly_degree h1 le_less_trans max_less_iff_conj)
  fix k assume k: "k < t"
  then have kn: "k < n" using t_le by simp
  show "poly (dpoly (mrg K a (shiftp (vq K) \<delta> us)) m) (pt k) = poly (dpoly (mrg K a us) m + smult (\<delta> m) (vq K)) (pt k)"
    using k by (simp add: dpoly_at mrg_shift[OF K(1) len kn])
qed

lemma secret_shift:
  assumes "K \<subseteq> {..<n}" "card K < t" "length us = n"
  shows "secret (mrg K a (shiftp (vq K) \<delta> us)) = (\<lambda>m. secret (mrg K a us) m + \<delta> m)"
  using dpoly_shift[OF assms] vq(2)[OF assms(1)] by (simp add: secret_def fun_eq_iff)

lemma corrections_shift:
  assumes K: "K \<subseteq> {..<n}" "card K < t" and len: "length us = n"
  shows "corrections (mrg K a (shiftp (vq K) \<delta> us)) = corrections (mrg K a us)"
proof -
  have "(\<lambda>m. share (mrg K a (shiftp (vq K) \<delta> us)) k m - (mrg K a (shiftp (vq K) \<delta> us) ! k) m)
      = (\<lambda>m. share (mrg K a us) k m - (mrg K a us ! k) m)" if "k \<in> set [t..<n]" for k
  proof -
    have kn: "k < n" using that by simp
    show ?thesis
      by (simp add: share_def dpoly_shift[OF K len] mrg_shift[OF K(1) len kn] fun_eq_iff algebra_simps)
  qed
  then show ?thesis unfolding corrections_def by (rule map_cong[OF refl])
qed

section \<open>The secret is uniform and independent of the corrections\<close>

lemma translate_uniform: "map_spmf (\<lambda>\<delta>. (\<lambda>m. s m + \<delta> m)) (spmf_of_set UNIV) = (spmf_of_set (UNIV :: ('m::finite \<Rightarrow> 'f) set))"
proof -
  have inj: "inj_on (\<lambda>\<delta>. (\<lambda>m. s m + \<delta> m)) (UNIV :: ('m \<Rightarrow> 'f) set)"
    by (rule inj_onI) (simp add: fun_eq_iff)
  have "range (\<lambda>\<delta>. (\<lambda>m. s m + \<delta> m)) = (UNIV :: ('m \<Rightarrow> 'f) set)"
  proof (intro equalityI subsetI)
    fix y :: "'m \<Rightarrow> 'f"
    show "y \<in> range (\<lambda>\<delta>. (\<lambda>m. s m + \<delta> m))"
      by (rule image_eqI[where x = "\<lambda>m. y m - s m"]) (simp_all add: fun_eq_iff)
  qed simp
  then show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj])
qed

text \<open>
  For every choice a of the known pads (fewer than t seats, including corrupted seats that
  granted pads of their own choice), when the other pads are uniform and independent: the pair
  (corrections, P(0)) is distributed as the corrections paired with an independent uniform
  value. So the corrections and the known pads say nothing about P(0), and P(0) is a fresh
  uniform input to the sealing-key hash.
\<close>

theorem pad_sharing_hides_secret:
  fixes a :: "nat \<Rightarrow> 'm::finite \<Rightarrow> 'f"
  assumes K: "K \<subseteq> {..<n}" "card K < t"
  shows "map_spmf (\<lambda>us. (corrections (mrg K a us), secret (mrg K a us))) (iid n (spmf_of_set UNIV))
       = pair_spmf (map_spmf (\<lambda>us. corrections (mrg K a us)) (iid n (spmf_of_set UNIV))) (spmf_of_set UNIV)"
proof -
  let ?D = "iid n (spmf_of_set UNIV) :: ('m \<Rightarrow> 'f) list spmf"
  let ?U = "spmf_of_set UNIV :: ('m \<Rightarrow> 'f) spmf"
  let ?V = "\<lambda>us. corrections (mrg K a us)" and ?S = "\<lambda>us. secret (mrg K a us)"
  have llU: "lossless_spmf ?U" by simp
  have step: "map_spmf (\<lambda>us. (?V us, ?S us)) ?D = map_spmf (\<lambda>us. (?V us, \<lambda>m. ?S us m + \<delta> m)) ?D" for \<delta>
  proof -
    have "map_spmf (\<lambda>us. (?V us, ?S us)) ?D = map_spmf (\<lambda>us. (?V us, ?S us)) (map_spmf (shiftp (vq K) \<delta>) ?D)"
      by (simp only: shiftp_uniform)
    also have "\<dots> = map_spmf (\<lambda>us. (?V (shiftp (vq K) \<delta> us), ?S (shiftp (vq K) \<delta> us))) ?D"
      by (simp add: spmf.map_comp o_def)
    also have "\<dots> = map_spmf (\<lambda>us. (?V us, \<lambda>m. ?S us m + \<delta> m)) ?D"
    proof (rule map_spmf_cong[OF refl])
      fix us assume "us \<in> set_spmf ?D"
      then have len: "length us = n" by (rule set_iid_length)
      show "(?V (shiftp (vq K) \<delta> us), ?S (shiftp (vq K) \<delta> us)) = (?V us, \<lambda>m. ?S us m + \<delta> m)"
        by (simp add: corrections_shift[OF K len] secret_shift[OF K len])
    qed
    finally show ?thesis .
  qed
  have "map_spmf (\<lambda>us. (?V us, ?S us)) ?D = bind_spmf ?U (\<lambda>\<delta>. map_spmf (\<lambda>us. (?V us, \<lambda>m. ?S us m + \<delta> m)) ?D)"
    by (simp add: step[symmetric] bind_spmf_const lossless_weight_spmfD[OF llU])
  also have "\<dots> = bind_spmf ?D (\<lambda>us. map_spmf (\<lambda>\<delta>. (?V us, \<lambda>m. ?S us m + \<delta> m)) ?U)"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf ?D (\<lambda>us. map_spmf (\<lambda>z. (?V us, z)) ?U)"
  proof (rule bind_spmf_cong[OF refl])
    fix us
    have "map_spmf (\<lambda>\<delta>. (?V us, \<lambda>m. ?S us m + \<delta> m)) ?U = map_spmf (\<lambda>z. (?V us, z)) (map_spmf (\<lambda>\<delta>. (\<lambda>m. ?S us m + \<delta> m)) ?U)"
      by (simp add: spmf.map_comp o_def)
    then show "map_spmf (\<lambda>\<delta>. (?V us, \<lambda>m. ?S us m + \<delta> m)) ?U = map_spmf (\<lambda>z. (?V us, z)) ?U"
      by (simp only: translate_uniform)
  qed
  also have "\<dots> = pair_spmf (map_spmf ?V ?D) ?U"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?thesis .
qed

end

section \<open>An instance\<close>

text \<open>GF(3329), four seats (f = 1), threshold 2f+1 = 3, seat j at the point j+1.\<close>

interpretation ex_round_pad: round_pad "\<lambda>j. gf_points 4 ! j" 4 3
proof (unfold_locales)
  have d: "distinct (gf_points 4)" "0 \<notin> set (gf_points 4)" "length (gf_points 4) = 4"
    using gf_points[of 4] by simp_all
  show "inj_on (\<lambda>j. gf_points 4 ! j) {..<4}"
    using d by (simp add: inj_on_def nth_eq_iff_index_eq)
  show "j < 4 \<Longrightarrow> gf_points 4 ! j \<noteq> 0" for j
    using d by (metis nth_mem)
qed simp_all

text \<open>
  Where the rest is.

  This theory is the fixed-set, information-theoretic statement about the corrections. The
  steps around it are in three other theories.

  One layer (theory \<open>Round_Layer\<close>, \<open>layer_secrecy\<close>). The pad hash, the tag hash and the
  sealing-key hash are random oracles; the adversary sees an honest dealer's layer with the
  corrections and the tags of all n shares, obtains seeds one at a time while the known seats
  stay below t, and queries the oracles. Its advantage in telling two payloads apart is at
  most the one-time advantage against the sealing plus the probability that a query names the
  value at zero, an unknown seat's share or an unopened seat's seed. The known set grows
  during the run; \<open>run_shift\<close> there is the adaptive form of \<open>pad_sharing_hides_secret\<close>.

  The consensus (theories \<open>Round_Key\<close> and \<open>Round_Slot\<close> of session \<open>Consensus_Coupling\<close>). In
  every state from which a decision of another value is reached, a layer for a value has at
  most 2f seats that are corrupted or have released the seed of its round
  (\<open>losing_layer_below_threshold\<close>); a value that has lost has no layer that can be opened, and
  a value with such a layer never loses (\<open>lost_not_crossed\<close>, \<open>crossed_never_lost\<close>).

  The game with the consensus, every honest layer of every round and the slot keys (theory
  \<open>Round_Joint\<close>). The adversary drives the execution and the seeds that come out are the ones
  the execution releases. \<open>gate\<close>: refusing the steps that would open a layer for the
  challenged value does not change the winning probability. \<open>dummy_is_inner\<close>: with a constant
  in place of the shares in the honest layers for that value, the game is the protocol game of
  \<open>Coupled_Release\<close>. \<open>round_key_release\<close> joins them and has one quantity left on its
  right-hand side, \<open>layer_hop\<close>: the step from the shares to the constant.

  What is not written in Isabelle: the bound on \<open>layer_hop\<close> by \<open>layer_secrecy\<close> summed over the
  honest layers for the challenged value (each reduction runs the consensus, the slot keys and
  every other layer itself; the other dealers' layers of the same round are computed from the
  public parts of the seeds' oracle values). It needs a dealer's pads of a round to be gone
  from its state once its layer is sent (\<open>spent\<close> in \<open>Round_Joint\<close>): otherwise a dealer
  corrupted between its vote and its decision hands over the sealing key of a layer whose
  payload the proof has replaced.
\<close>

end
