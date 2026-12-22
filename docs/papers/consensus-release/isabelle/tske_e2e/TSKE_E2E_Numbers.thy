theory TSKE_E2E_Numbers
  imports TSKE_E2E_Grind
begin

text \<open>
  Two of the statistical terms of the end-to-end bound, as far as they are proved.

  \<^item> \<open>\<gamma>\<close> (the spread of the encryption, \<open>slot_kem.ct_spread\<close>): \<open>ct_spread_max\<close>. A ciphertext
    is hit by an honest encryption with probability at most the largest probability of \<open>chi\<close>.
    The first component of a ciphertext is u = (transpose of A) r + e1, so one coordinate of e1
    is determined by the ciphertext and r. (All coordinates are; one is enough: for the code
    \<open>chi\<close> is a ring element with 256 centred binomial coefficients of parameter 2, whose most
    likely value has probability (3/8)^256 < 2^-362.)

  \<^item> The decryption-failure term \<open>\<delta>\<close> (\<open>slot_pke.tail\<close>) from a bound for one coefficient:
    \<open>tail_union\<close>. If the decoder tolerates a noise whose coefficients all satisfy a bound, and
    each coefficient violates it with probability at most \<open>\<delta>1\<close>, then \<open>\<delta> = (number of
    coefficients) \<delta>1\<close>. The bound for one coefficient is a tail of a sum of independent centred
    binomials with weights from the key; it is not proved here (report-isa-tske-4.md says which
    inequality it is for the code's parameters).
\<close>

section \<open>The spread of the slot encryption\<close>

lemma prob_pair_le:
  assumes "\<And>a. measure_pmf.prob Q {b. R a b} \<le> g" and g: "0 \<le> g"
  shows "measure_pmf.prob (pair_pmf P Q) {x. R (fst x) (snd x)} \<le> g"
proof -
  have "measure_pmf.prob (pair_pmf P Q) {x. R (fst x) (snd x)}
      = spmf (map_spmf (\<lambda>x. R (fst x) (snd x)) (spmf_of_pmf (pair_pmf P Q))) True"
    by (simp only: spmf_pred_of_pmf)
  also have "map_spmf (\<lambda>x. R (fst x) (snd x)) (spmf_of_pmf (pair_pmf P Q))
      = bind_spmf (spmf_of_pmf P) (\<lambda>a. map_spmf (R a) (spmf_of_pmf Q))"
    by (simp add: map_spmf_conv_bind_spmf spmf_of_pair_pmf_bind del: bind_spmf_of_pmf map_spmf_of_pmf)
  also have "spmf (bind_spmf (spmf_of_pmf P) (\<lambda>a. map_spmf (R a) (spmf_of_pmf Q))) True \<le> g"
  proof (rule spmf_bind_leI[OF _ g])
    fix a
    show "spmf (map_spmf (R a) (spmf_of_pmf Q)) True \<le> g"
      unfolding spmf_pred_of_pmf by (rule assms(1))
  qed
  finally show ?thesis .
qed

lemma prob_vec_coord:
  fixes chi :: "'r pmf"
  shows "measure_pmf.prob (map_pmf vec_lambda (Pi_pmf (UNIV :: 'n::finite set) d (\<lambda>_. chi))) {e. e $ j = v} = pmf chi v"
proof -
  have "measure_pmf.prob (map_pmf vec_lambda (Pi_pmf (UNIV :: 'n set) d (\<lambda>_. chi))) {e. e $ j = v}
      = measure_pmf.prob (map_pmf (\<lambda>f. f j) (Pi_pmf (UNIV :: 'n set) d (\<lambda>_. chi))) {v}"
    by (simp add: vimage_def)
  also have "\<dots> = pmf chi v" by (simp add: Pi_pmf_component measure_pmf_single)
  finally show ?thesis .
qed

text \<open>The spread: no ciphertext is produced with probability more than the largest probability
  of \<open>chi\<close>. This is the assumption \<open>ct_spread\<close> of \<open>slot_kem\<close> with that value for \<open>\<gamma>\<close>.\<close>

theorem ct_spread_max:
  fixes chi :: "'r::{comm_ring_1,finite} pmf" and A :: "(('r,'k::finite) vec,'m::finite) vec"
  assumes mx: "\<And>x. pmf chi x \<le> \<gamma>"
  shows "measure_pmf.prob (pair_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))) (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))))
         {coins. enc encode cmp A t msg (fst coins) (snd coins) = c} \<le> \<gamma>"
proof -
  define j :: 'k where "j = undefined"
  let ?P = "map_pmf vec_lambda (Pi_pmf (UNIV :: 'm set) 0 (\<lambda>_. chi))"
  let ?Q = "map_pmf vec_lambda (Pi_pmf (UNIV :: 'k option set) 0 (\<lambda>_. chi))"
  have g0: "0 \<le> \<gamma>" using mx[of undefined] pmf_nonneg[of chi undefined] by linarith
  have sub: "{coins. enc encode cmp A t msg (fst coins) (snd coins) = c}
      \<subseteq> {x. snd x $ Some j = fst c $ j - (atm A t *v fst x) $ Some j}"
  proof
    fix coins assume "coins \<in> {coins. enc encode cmp A t msg (fst coins) (snd coins) = c}"
    then have "fst (enc encode cmp A t msg (fst coins) (snd coins)) $ j = fst c $ j" by simp
    then have "(atm A t *v fst coins) $ Some j + snd coins $ Some j = fst c $ j"
      by (simp add: enc_def pack_def)
    then show "coins \<in> {x. snd x $ Some j = fst c $ j - (atm A t *v fst x) $ Some j}"
      by (simp add: algebra_simps)
  qed
  have "measure_pmf.prob (pair_pmf ?P ?Q) {coins. enc encode cmp A t msg (fst coins) (snd coins) = c}
      \<le> measure_pmf.prob (pair_pmf ?P ?Q) {x. snd x $ Some j = fst c $ j - (atm A t *v fst x) $ Some j}"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> \<gamma>"
  proof (rule prob_pair_le[where R="\<lambda>r e'. e' $ Some j = fst c $ j - (atm A t *v r) $ Some j", OF _ g0])
    fix r
    show "measure_pmf.prob ?Q {e'. e' $ Some j = fst c $ j - (atm A t *v r) $ Some j} \<le> \<gamma>"
      unfolding prob_vec_coord by (rule mx)
  qed
  finally show ?thesis .
qed

section \<open>Decryption failure from a bound for one coefficient\<close>

text \<open>\<open>I\<close> is a finite set of coefficient positions and \<open>okc i w\<close> says that coefficient i of the
  noise w is within what the decoder absorbs. If each coefficient is outside with probability
  at most \<open>\<delta>1\<close> over the coins, some coefficient is outside with probability at most
  \<open>card I * \<delta>1\<close>. With \<open>tol w = (\<forall>i\<in>I. okc i w)\<close> this is the assumption \<open>tail\<close> of \<open>slot_pke\<close>.\<close>

theorem tail_union:
  fixes coins :: "'c pmf" and nz :: "'c \<Rightarrow> 'w"
  assumes fin: "finite I"
    and one: "\<And>i. i \<in> I \<Longrightarrow> measure_pmf.prob coins {x. \<not> okc i (nz x)} \<le> \<delta>1"
  shows "measure_pmf.prob coins {x. \<not> (\<forall>i\<in>I. okc i (nz x))} \<le> real (card I) * \<delta>1"
proof -
  have "{x. \<not> (\<forall>i\<in>I. okc i (nz x))} = (\<Union>i\<in>I. {x. \<not> okc i (nz x)})" by auto
  then have "measure_pmf.prob coins {x. \<not> (\<forall>i\<in>I. okc i (nz x))} = measure_pmf.prob coins (\<Union>i\<in>I. {x. \<not> okc i (nz x)})"
    by simp
  also have "\<dots> \<le> (\<Sum>i\<in>I. measure_pmf.prob coins {x. \<not> okc i (nz x)})"
    by (rule measure_UNION_le[OF fin]) simp
  also have "\<dots> \<le> (\<Sum>i\<in>I. \<delta>1)" by (rule sum_mono) (rule one)
  finally show ?thesis by simp
qed

end
