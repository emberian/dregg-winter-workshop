theory C1_Decoder_Prob
  imports C1_Decoder "HOL-Probability.Probability_Mass_Function"
begin

text \<open>
  The certificate decoder of theory \<open>C1_Decoder\<close> under uniform coefficients: how often a row
  off the honest polynomial has its error in the kernel of the combinations.
\<close>

section \<open>Uniform coefficients\<close>

text \<open>A nonzero vector over a finite field is orthogonal to one in q of the coefficient
  lists of its length.\<close>

lemma finite_lists_len: "finite {c :: 'a::finite list. length c = n \<and> Q c}"
  by (rule finite_subset[OF _ finite_lists_length_eq[of UNIV n]]) auto

lemma card_comb_fibre:
  fixes e :: "'a::{field,finite} list"
  assumes "\<exists>x\<in>set e. x \<noteq> 0"
  shows "card {c. length c = length e \<and> comb c e = t} = CARD('a) ^ (length e - 1)"
  using assms
proof (induction e arbitrary: t)
  case Nil
  then show ?case by simp
next
  case (Cons x e)
  let ?q = "CARD('a)"
  let ?f = "\<lambda>(a, c). a # c"
  let ?R = "SIGMA a:(UNIV :: 'a set). {c. length c = length e \<and> comb c e = t - a * x}"
  have split: "{c. length c = length (x # e) \<and> comb c (x # e) = t} = ?f ` ?R"
  proof (intro set_eqI iffI)
    fix c assume "c \<in> {c. length c = length (x # e) \<and> comb c (x # e) = t}"
    then obtain a c' where c: "c = a # c'" and l: "length c' = length e" and eq: "a * x + comb c' e = t"
      by (cases c) auto
    have "(a, c') \<in> ?R" using l eq by (auto simp add: algebra_simps)
    then show "c \<in> ?f ` ?R" unfolding c by force
  next
    fix c assume "c \<in> ?f ` ?R"
    then show "c \<in> {c. length c = length (x # e) \<and> comb c (x # e) = t}" by (auto simp add: algebra_simps)
  qed
  have inj: "inj_on ?f ?R" by (auto simp add: inj_on_def)
  have card: "card {c. length c = length (x # e) \<and> comb c (x # e) = t} = card ?R"
    unfolding split by (rule card_image[OF inj])
  show ?case
  proof (cases "\<exists>y\<in>set e. y \<noteq> 0")
    case True
    have "card ?R = (\<Sum>a\<in>(UNIV :: 'a set). card {c. length c = length e \<and> comb c e = t - a * x})"
      by (rule card_SigmaI) (auto intro: finite_lists_len)
    also have "\<dots> = (\<Sum>a\<in>(UNIV :: 'a set). ?q ^ (length e - 1))" using Cons.IH[OF True] by simp
    also have "\<dots> = ?q * ?q ^ (length e - 1)" by simp
    also have "\<dots> = ?q ^ length e" using True by (cases e) auto
    finally show ?thesis using card by simp
  next
    case False
    then have z: "comb c e = 0" for c by (intro comb_zero) auto
    have x: "x \<noteq> 0" using Cons.prems False by auto
    have "?R = {t / x} \<times> {c. length c = length e}" using z x by (auto simp add: field_simps)
    then have "card ?R = card {c :: 'a list. length c = length e}" by (simp add: card_cartesian_product)
    also have "{c :: 'a list. length c = length e} = {c. set c \<subseteq> UNIV \<and> length c = length e}" by auto
    also have "card \<dots> = ?q ^ length e" by (rule card_lists_length_eq) simp
    finally show ?thesis using card by simp
  qed
qed

text \<open>The lists of k coefficient lists of length n, and those that are all orthogonal to e.\<close>

definition coeffs :: "nat \<Rightarrow> nat \<Rightarrow> 'a::finite list list set" where
  "coeffs k n = {cs. set cs \<subseteq> {c. length c = n} \<and> length cs = k}"

lemma finite_len: "finite {c :: 'a::finite list. length c = n}"
  using finite_lists_length_eq[of "UNIV :: 'a set" n] by simp

lemma card_len: "card {c :: 'a::finite list. length c = n} = CARD('a) ^ n"
  using card_lists_length_eq[of "UNIV :: 'a set" n] by simp

lemma card_coeffs: "card (coeffs k n :: 'a::finite list list set) = CARD('a) ^ (n * k)"
  unfolding coeffs_def by (simp add: card_lists_length_eq[OF finite_len] card_len power_mult)

lemma finite_coeffs: "finite (coeffs k n :: 'a::finite list list set)"
  unfolding coeffs_def by (rule finite_lists_length_eq[OF finite_len])

lemma coeffs_nonempty: "(coeffs k n :: 'a::{finite,zero} list list set) \<noteq> {}"
proof -
  have "replicate k (replicate n (0 :: 'a)) \<in> coeffs k n" by (auto simp add: coeffs_def)
  then show ?thesis by blast
qed

lemma card_coeffs_kernel:
  fixes e :: "'a::{field,finite} list"
  assumes "\<exists>x\<in>set e. x \<noteq> 0"
  shows "card {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = 0} = CARD('a) ^ ((length e - 1) * k)"
proof -
  let ?K = "{c. length c = length e \<and> comb c e = (0 :: 'a)}"
  have "{cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = 0} = {cs. set cs \<subseteq> ?K \<and> length cs = k}"
    by (auto simp add: coeffs_def)
  moreover have "card {cs. set cs \<subseteq> ?K \<and> length cs = k} = card ?K ^ k"
    by (rule card_lists_length_eq) (rule finite_lists_len)
  ultimately show ?thesis using card_comb_fibre[OF assms, of 0] by (simp add: power_mult)
qed

text \<open>Union over a finite set E of nonzero vectors of length n: at most |E| / q^k of the
  coefficient choices put one of them in the kernel.\<close>

lemma kernel_prob:
  fixes E :: "'a::{field,finite} list set"
  assumes fin: "finite E" and nz: "\<And>e. e \<in> E \<Longrightarrow> length e = n \<and> (\<exists>x\<in>set e. x \<noteq> 0)"
  shows "measure_pmf.prob (pmf_of_set (coeffs k n)) {cs. \<exists>e\<in>E. \<forall>c\<in>set cs. comb c e = 0}
         \<le> real (card E) / real CARD('a) ^ k"
proof (cases "E = {}")
  case True
  then show ?thesis by simp
next
  case False
  then obtain e0 where e0: "e0 \<in> E" by blast
  then have n: "0 < n" using nz[OF e0] by (cases e0) auto
  let ?q = "CARD('a)"
  let ?B = "{cs. \<exists>e\<in>E. \<forall>c\<in>set cs. comb c e = 0}"
  have sub: "?B \<inter> coeffs k n \<subseteq> (\<Union>e\<in>E. {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = 0})"
    using nz by auto
  have finU: "finite (\<Union>e\<in>E. {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = (0 :: 'a)})"
    by (rule finite_UN_I[OF fin]) (rule finite_subset[OF _ finite_coeffs], auto)
  have "card (?B \<inter> coeffs k n) \<le> card (\<Union>e\<in>E. {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = 0})"
    by (rule card_mono[OF finU sub])
  also have "\<dots> \<le> (\<Sum>e\<in>E. card {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = (0 :: 'a)})"
    by (rule card_UN_le[OF fin])
  also have "\<dots> = (\<Sum>e\<in>E. ?q ^ ((n - 1) * k))"
  proof (rule sum.cong[OF refl])
    fix e assume e: "e \<in> E"
    have nze: "\<exists>x\<in>set e. x \<noteq> 0" and le: "length e = n" using nz[OF e] by blast+
    have "card {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = (0 :: 'a)} = ?q ^ ((length e - 1) * k)"
      by (rule card_coeffs_kernel[OF nze])
    then show "card {cs \<in> coeffs k (length e). \<forall>c\<in>set cs. comb c e = (0 :: 'a)} = ?q ^ ((n - 1) * k)"
      by (simp add: le)
  qed
  also have "\<dots> = card E * ?q ^ ((n - 1) * k)" by simp
  finally have le: "card (?B \<inter> coeffs k n) \<le> card E * ?q ^ ((n - 1) * k)" .
  have pw: "(?q :: nat) ^ (n * k) = ?q ^ ((n - 1) * k) * ?q ^ k"
  proof -
    have "n * k = (n - 1) * k + k" using n by (cases n) simp_all
    then show ?thesis by (simp add: power_add)
  qed
  have q0: "0 < real ?q" by simp
  have "measure_pmf.prob (pmf_of_set (coeffs k n :: 'a list list set)) ?B
      = real (card (?B \<inter> coeffs k n)) / real (card (coeffs k n :: 'a list list set))"
    by (simp add: measure_pmf_of_set[OF coeffs_nonempty finite_coeffs] Int_commute)
  also have "\<dots> \<le> real (card E * ?q ^ ((n - 1) * k)) / real (card (coeffs k n :: 'a list list set))"
  proof (rule divide_right_mono)
    show "real (card (?B \<inter> coeffs k n)) \<le> real (card E * ?q ^ ((n - 1) * k))"
      using le by (simp only: of_nat_le_iff)
    show "0 \<le> real (card (coeffs k n :: 'a list list set))" by simp
  qed
  also have "\<dots> = real (card E) / real ?q ^ k"
    unfolding card_coeffs pw using q0 by (simp add: field_simps)
  finally show ?thesis .
qed

section \<open>The decoder under uniform coefficients\<close>

text \<open>
  For rows that are fixed before the coefficients are drawn, the decoder returns anything
  other than the honest value with the honest agreeing rows with probability at most f / q^k
  over k uniform combinations. With the code's three combinations and its moduli above 2^60
  this is f times 2^-183 per decoding.

  In the code the coefficients are an extendable-output hash of a seed, and the seed is a hash
  of a salt private to the decoding validator and of the signed digests of all rows decoded
  (\<open>release::combination_seed\<close>). In the random-oracle model the coefficients of a decoding
  are therefore uniform and independent of its rows as long as no signer has queried the seed,
  which needs the salt. That step is not part of this theory.
\<close>

lemma diff_nonzero:
  fixes r r' :: "'a::ab_group_add list"
  assumes l: "length r = length r'" and ne: "r \<noteq> r'"
  shows "\<exists>x\<in>set (map2 (-) r r'). x \<noteq> 0"
proof (rule ccontr)
  assume "\<not> (\<exists>x\<in>set (map2 (-) r r'). x \<noteq> 0)"
  then have z: "\<And>x. x \<in> set (map2 (-) r r') \<Longrightarrow> x = 0" by blast
  have "r = r'"
  proof (rule nth_equalityI[OF l])
    fix j assume j: "j < length r"
    then have "map2 (-) r r' ! j \<in> set (map2 (-) r r')" using l by (intro nth_mem) simp
    then have "map2 (-) r r' ! j = 0" by (rule z)
    then show "r ! j = r' ! j" using j l by simp
  qed
  then show False using ne by simp
qed

theorem decode_comb_wrong_prob:
  fixes \<alpha> :: "nat \<Rightarrow> 'a::{field,finite}" and need k :: nat
  assumes D: "decoding \<alpha> f who C Ph y" and need: "2 * f + 1 \<le> need"
  shows "measure_pmf.prob (pmf_of_set (coeffs k (length Ph)))
           {cs. \<exists>v ag off. decode_comb \<alpha> f need cs who y = Some (v, ag, off)
                 \<and> \<not> (v = evalv Ph 0 \<and> ag = filter (\<lambda>i. y i = evalv Ph (\<alpha> i)) who
                      \<and> off = filter (\<lambda>i. y i \<noteq> evalv Ph (\<alpha> i)) who)}
         \<le> real f / real CARD('a) ^ k"
proof -
  interpret decoding \<alpha> f who C Ph y by (rule D)
  let ?S = "coeffs k (length Ph) :: 'a list list set"
  let ?W = "{i \<in> set who. y i \<noteq> evalv Ph (\<alpha> i)}"
  define E where "E = err ` ?W"
  let ?B = "{cs. \<exists>v ag off. decode_comb \<alpha> f need cs who y = Some (v, ag, off)
                 \<and> \<not> (v = evalv Ph 0 \<and> ag = filter (\<lambda>i. y i = evalv Ph (\<alpha> i)) who
                      \<and> off = filter (\<lambda>i. y i \<noteq> evalv Ph (\<alpha> i)) who)}"
  let ?K = "{cs. \<exists>e\<in>E. \<forall>c\<in>set cs. comb c e = 0}"
  have finE: "finite E" unfolding E_def by simp
  have "?W \<subseteq> set who \<inter> C" using honest by auto
  then have "card ?W \<le> card (set who \<inter> C)" by (intro card_mono) auto
  moreover have "card E \<le> card ?W" unfolding E_def by (rule card_image_le) simp
  ultimately have cE: "card E \<le> f" using corrupt by linarith
  have nz: "length e = length Ph \<and> (\<exists>x\<in>set e. x \<noteq> 0)" if "e \<in> E" for e
  proof -
    from that obtain i where i: "i \<in> set who" "y i \<noteq> evalv Ph (\<alpha> i)" and e: "e = err i" by (auto simp add: E_def)
    have l: "length (y i) = length (evalv Ph (\<alpha> i))" using len[OF i(1)] by (simp add: evalv_def)
    show ?thesis unfolding e err_def using diff_nonzero[OF l i(2)] l len[OF i(1)] by simp
  qed
  have sub: "?B \<inter> ?S \<subseteq> ?K \<inter> ?S"
  proof
    fix cs assume cs: "cs \<in> ?B \<inter> ?S"
    then obtain v ag off where dec: "decode_comb \<alpha> f need cs who y = Some (v, ag, off)"
      and bad: "\<not> (v = evalv Ph 0 \<and> ag = filter (\<lambda>i. y i = evalv Ph (\<alpha> i)) who
                      \<and> off = filter (\<lambda>i. y i \<noteq> evalv Ph (\<alpha> i)) who)" by blast
    have clen: "\<And>c. c \<in> set cs \<Longrightarrow> length c = length Ph" using cs by (auto simp add: coeffs_def)
    have "\<exists>i\<in>set who. in_kernel cs (err i) \<and> y i \<noteq> evalv Ph (\<alpha> i)"
    proof (rule ccontr)
      assume "\<not> (\<exists>i\<in>set who. in_kernel cs (err i) \<and> y i \<noteq> evalv Ph (\<alpha> i))"
      then have nok: "\<And>i. i \<in> set who \<Longrightarrow> in_kernel cs (err i) \<Longrightarrow> y i = evalv Ph (\<alpha> i)" by blast
      from decode_comb_honest[OF dec need clen nok] bad show False by blast
    qed
    then obtain i where i: "i \<in> set who" "in_kernel cs (err i)" "y i \<noteq> evalv Ph (\<alpha> i)" by blast
    then have "err i \<in> E" by (auto simp add: E_def)
    then show "cs \<in> ?K \<inter> ?S" using i(2) cs by (auto simp add: in_kernel_def)
  qed
  have "measure_pmf.prob (pmf_of_set ?S) ?B = real (card (?B \<inter> ?S)) / real (card ?S)"
    by (simp add: measure_pmf_of_set[OF coeffs_nonempty finite_coeffs] Int_commute)
  also have "\<dots> \<le> real (card (?K \<inter> ?S)) / real (card ?S)"
  proof (rule divide_right_mono)
    have "card (?B \<inter> ?S) \<le> card (?K \<inter> ?S)" by (rule card_mono[OF _ sub]) (simp add: finite_coeffs)
    then show "real (card (?B \<inter> ?S)) \<le> real (card (?K \<inter> ?S))" by (simp only: of_nat_le_iff)
    show "0 \<le> real (card ?S)" by simp
  qed
  also have "\<dots> = measure_pmf.prob (pmf_of_set ?S) ?K"
    by (simp add: measure_pmf_of_set[OF coeffs_nonempty finite_coeffs] Int_commute)
  also have "\<dots> \<le> real (card E) / real CARD('a) ^ k" by (rule kernel_prob[OF finE nz])
  also have "\<dots> \<le> real f / real CARD('a) ^ k"
  proof (rule divide_right_mono)
    show "real (card E) \<le> real f" using cE by (simp only: of_nat_le_iff)
    show "0 \<le> real CARD('a) ^ k" by simp
  qed
  finally show ?thesis .
qed

end
