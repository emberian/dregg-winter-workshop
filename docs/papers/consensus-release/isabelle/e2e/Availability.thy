theory Availability
  imports Coupled_Shared_Z
begin

text \<open>
  A conditional robustness statement for release. If enough parties that are honest in a
  consensus state have sent their shares of a slot, the slot's secret vector is determined by
  the released shares, whatever the corrupted parties post or withhold: it is the value at 0 of
  the unique polynomial of degree at most d within the unique-decoding radius of the board.

  The statement is conditional on the consensus state. It does not say that the consensus
  reaches such a state: termination of consensus is not claimed, and the model has no clock.
  The decoder here is specified, not computed: it is the definite description of the unique
  nearby codeword. The release function of the code (its control flow, its quorum of 2f + 1
  agreeing votes, the list decoding of packed shares) is modelled in \<open>Release_Decoder\<close>, which
  proves the statements of this theory for it.
\<close>

section \<open>Unique decoding of a polynomial from a board with errors and erasures\<close>

text \<open>\<open>R\<close> is the board: \<open>R j = Some y\<close> if position j shows the value y, \<open>None\<close> if it is missing.
  \<open>rs_err xs R p\<close> are the positions that show a value other than p at the point \<open>xs ! j\<close>.\<close>

definition rs_err :: "'f::field list \<Rightarrow> (nat \<rightharpoonup> 'f) \<Rightarrow> 'f poly \<Rightarrow> nat set" where
  "rs_err xs R p = {j \<in> dom R. R j \<noteq> Some (poly p (xs ! j))}"

text \<open>p has degree at most d and is within the unique-decoding radius of the board: with m
  values shown and e of them wrong, d + 2e < m.\<close>

definition rs_ok :: "'f::field list \<Rightarrow> nat \<Rightarrow> (nat \<rightharpoonup> 'f) \<Rightarrow> 'f poly \<Rightarrow> bool" where
  "rs_ok xs d R p \<longleftrightarrow> degree p \<le> d \<and> d + 2 * card (rs_err xs R p) < card (dom R)"

lemma rs_unique:
  fixes xs :: "'f::field list"
  assumes xs: "distinct xs" and dom: "dom R \<subseteq> {..<length xs}"
    and p: "rs_ok xs d R p" and q: "rs_ok xs d R q"
  shows "p = q"
proof (rule ccontr)
  assume ne: "p \<noteq> q"
  define A where "A = dom R - (rs_err xs R p \<union> rs_err xs R q)"
  have fin: "finite (dom R)" using dom by (rule finite_subset) simp
  have sub: "rs_err xs R p \<union> rs_err xs R q \<subseteq> dom R" by (auto simp add: rs_err_def)
  have fe: "finite (rs_err xs R p \<union> rs_err xs R q)" using sub fin by (rule finite_subset)
  have "card (rs_err xs R p \<union> rs_err xs R q) \<le> card (rs_err xs R p) + card (rs_err xs R q)" by (rule card_Un_le)
  moreover have "card A = card (dom R) - card (rs_err xs R p \<union> rs_err xs R q)"
    unfolding A_def by (rule card_Diff_subset[OF fe sub])
  moreover have "d + (card (rs_err xs R p) + card (rs_err xs R q)) < card (dom R)"
    using p q unfolding rs_ok_def by linarith
  ultimately have cA: "d < card A" by linarith
  have agree: "poly p (xs ! j) = poly q (xs ! j)" if "j \<in> A" for j
    using that by (auto simp add: A_def rs_err_def)
  have inj: "inj_on ((!) xs) A"
  proof (rule inj_onI)
    fix i j assume ij: "i \<in> A" "j \<in> A" "xs ! i = xs ! j"
    then have "i < length xs" "j < length xs" using dom by (auto simp add: A_def)
    with xs ij(3) show "i = j" by (simp add: nth_eq_iff_index_eq)
  qed
  have roots: "(!) xs ` A \<subseteq> {x. poly (p - q) x = 0}" using agree by auto
  have nz: "p - q \<noteq> 0" using ne by simp
  have "card A = card ((!) xs ` A)" using inj by (simp add: card_image)
  also have "\<dots> \<le> card {x. poly (p - q) x = 0}" by (rule card_mono[OF poly_roots_finite[OF nz] roots])
  also have "\<dots> \<le> degree (p - q)" by (rule poly_roots_degree[OF nz])
  also have "\<dots> \<le> d" using p q by (auto simp add: rs_ok_def intro: degree_diff_le)
  finally show False using cA by simp
qed

text \<open>The decoder: the codeword within the unique-decoding radius of the board. It is a function
  of the points, the degree and the board only.\<close>

definition rs_decode :: "'f::field list \<Rightarrow> nat \<Rightarrow> (nat \<rightharpoonup> 'f) \<Rightarrow> 'f poly" where
  "rs_decode xs d R = (THE p. rs_ok xs d R p)"

lemma rs_decode_eq:
  assumes "distinct xs" "dom R \<subseteq> {..<length xs}" "rs_ok xs d R p"
  shows "rs_decode xs d R = p"
  unfolding rs_decode_def
  by (rule the_equality[where P="rs_ok xs d R", OF assms(3)]) (rule rs_unique[OF assms(1,2) _ assms(3)])

text \<open>For vectors: a board of vector shares is decoded coordinate by coordinate, and the secret
  is the value at 0.\<close>

definition vec_decode :: "'f::field list \<Rightarrow> nat \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> 'f)) \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "vec_decode xs d R = (\<lambda>m. poly (rs_decode xs d (\<lambda>j. map_option (\<lambda>v. v m) (R j))) 0)"

text \<open>
  Error-corrected reconstruction of a Shamir sharing. Let \<open>sh\<close> be a sharing of s of degree d
  at distinct points. Let the board show m values, of which e differ from the true shares
  (a share that differs in any coordinate counts once). If d + 2e < m, the decoder returns s.
\<close>

theorem shamir_robust:
  fixes xs :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes xs: "distinct xs" and sh: "sh \<in> set_spmf (shamir_share xs d s)"
    and dom: "dom R \<subseteq> {..<length xs}"
    and few: "d + 2 * card {j \<in> dom R. R j \<noteq> Some (sh ! j)} < card (dom R)"
  shows "vec_decode xs d R = s"
proof
  fix m
  obtain cs where cs: "length cs = d" and shd: "sh = map (shamir_eval s cs) xs"
    using sh by (auto simp add: shamir_share_def dest: iid_length)
  define p where "p = Poly (s m # map (\<lambda>c. c m) cs)"
  define Rm where "Rm = (\<lambda>j. map_option (\<lambda>v. v m) (R j))"
  have dRm: "dom Rm = dom R" by (auto simp add: Rm_def dom_def)
  have fin: "finite (dom R)" using dom by (rule finite_subset) simp
  have deg: "degree p \<le> d" using degree_Poly_less[of "s m # map (\<lambda>c. c m) cs"] cs by (simp add: p_def)
  have val: "(sh ! j) m = poly p (xs ! j)" if "j < length xs" for j
    using that by (simp add: shd shamir_eval_def p_def)
  have sub: "rs_err xs Rm p \<subseteq> {j \<in> dom R. R j \<noteq> Some (sh ! j)}"
  proof
    fix j assume j: "j \<in> rs_err xs Rm p"
    then obtain v where v: "R j = Some v" and ne: "v m \<noteq> poly p (xs ! j)"
      by (auto simp add: rs_err_def Rm_def)
    have "j < length xs" using v dom by auto
    then have "v \<noteq> sh ! j" using ne val by auto
    then show "j \<in> {j \<in> dom R. R j \<noteq> Some (sh ! j)}" using v by auto
  qed
  have "card (rs_err xs Rm p) \<le> card {j \<in> dom R. R j \<noteq> Some (sh ! j)}"
    by (rule card_mono[OF _ sub]) (use fin in auto)
  then have ok: "rs_ok xs d Rm p" using few deg by (simp add: rs_ok_def dRm)
  have "rs_decode xs d Rm = p" by (rule rs_decode_eq[OF xs _ ok]) (simp add: dRm dom)
  then show "vec_decode xs d R m = s m" by (simp add: vec_decode_def Rm_def p_def)
qed

section \<open>The key of a slot in the ideal functionality's table\<close>

lemma iid_set: "ks \<in> set_spmf (iid k q) \<Longrightarrow> x \<in> set ks \<Longrightarrow> x \<in> set_spmf q"
  by (induction k arbitrary: ks) auto

context threshold_release
begin

lemma f_keygen_sharing:
  assumes K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots"
  shows "sh_of K s \<in> set_spmf (share (dk_of K s))"
proof -
  obtain ks where ks: "ks \<in> set_spmf (iid (length slot_list) key_and_shares)" and Kd: "K = map_of (zip slot_list ks)"
    using K by (auto simp add: f_keygen_def)
  have len: "length ks = length slot_list" using ks by (rule iid_length)
  obtain i where i: "i < length slot_list" "slot_list ! i = s" using s by (auto simp add: in_set_conv_nth)
  have Ks: "K s = Some (ks ! i)"
    unfolding Kd i(2)[symmetric] using len i(1) distinct_slots by (simp add: map_of_zip_nth)
  have "ks ! i \<in> set_spmf key_and_shares" using ks by (rule iid_set) (use len i(1) in simp)
  then obtain ek dk sh where t: "ks ! i = (ek, dk, sh)" and shs: "sh \<in> set_spmf (share dk)"
    by (auto simp add: key_and_shares_def)
  show ?thesis using shs by (simp add: sh_of_def dk_of_def Ks t)
qed

end

section \<open>Availability in the coupled model\<close>

context release_after_decision_mlkem
begin

text \<open>
  A board of released shares of slot s that is consistent with the consensus state \<open>st\<close> and
  the key table K: a party that is honest in \<open>st\<close> shows its true share if it has sent it and
  nothing otherwise; a party that is corrupted in \<open>st\<close> may show any value or nothing, also if
  it sent its true share while it was still honest.
\<close>

definition board_ok :: "'st \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) list)) \<Rightarrow> 'slot
    \<Rightarrow> (nat \<rightharpoonup> ('m \<Rightarrow> gf3329)) \<Rightarrow> bool" where
  "board_ok st K s R \<longleftrightarrow> dom R \<subseteq> {..<3 * f + 1}
     \<and> (\<forall>j<3 * f + 1. j \<notin> corrupted st \<longrightarrow> R j = (if (j, s) \<in> shared st then Some (sh_of K s ! j) else None))"

text \<open>
  The general condition. \<open>honest_shares st s\<close> are the parties honest in \<open>st\<close> that have sent
  their share of s. If they outnumber the corrupted parties that show a value by more than
  the degree d, the decoder returns the slot's secret vector. In terms of n = 3f + 1 points,
  a missing and e wrong shares: n - a - 2e > d suffices.
\<close>

theorem released_key_available:
  assumes K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and enough: "d + card (dom R \<inter> corrupted st) < card (honest_shares st s)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
proof (rule shamir_robust)
  let ?n = "3 * f + 1"
  have nle: "?n \<le> 3328" by (rule n_le)
  show "distinct (gf_points ?n)" using gf_points(1)[OF nle] .
  show "sh_of K s \<in> set_spmf (shamir_share (gf_points ?n) d (dk_of K s))" using K s by (rule f_keygen_sharing)
  have dom: "dom R \<subseteq> {..<?n}" using b by (simp add: board_ok_def)
  show "dom R \<subseteq> {..<length (gf_points ?n)}" using dom gf_points(3)[OF nle] by simp
  have fin: "finite (dom R)" using dom by (rule finite_subset) simp
  let ?H = "honest_shares st s"
  define W where "W = dom R \<inter> corrupted st"
  have hon: "R j = (if (j, s) \<in> shared st then Some (sh_of K s ! j) else None)" if "j < ?n" "j \<notin> corrupted st" for j
    using b that by (simp add: board_ok_def)
  have dsplit: "dom R = ?H \<union> W"
  proof (intro equalityI subsetI)
    fix j assume j: "j \<in> dom R"
    then have jn: "j < ?n" using dom by auto
    show "j \<in> ?H \<union> W"
    proof (cases "j \<in> corrupted st")
      case True then show ?thesis using j by (simp add: W_def)
    next
      case False
      then have "(j, s) \<in> shared st" using hon[OF jn False] j by (auto split: if_split_asm)
      then show ?thesis using jn False by (simp add: honest_shares_def)
    qed
  next
    fix j assume "j \<in> ?H \<union> W"
    then show "j \<in> dom R"
    proof
      assume "j \<in> ?H"
      then have "j < ?n" "j \<notin> corrupted st" "(j, s) \<in> shared st" by (auto simp add: honest_shares_def)
      then show ?thesis using hon[of j] by auto
    qed (simp add: W_def)
  qed
  have disj: "?H \<inter> W = {}" by (auto simp add: honest_shares_def W_def)
  have fH: "finite ?H" and fW: "finite W" using fin by (auto simp add: honest_shares_def W_def)
  have cd: "card (dom R) = card ?H + card W" unfolding dsplit by (rule card_Un_disjoint[OF fH fW disj])
  have bad: "{j \<in> dom R. R j \<noteq> Some (sh_of K s ! j)} \<subseteq> W"
  proof
    fix j assume j: "j \<in> {j \<in> dom R. R j \<noteq> Some (sh_of K s ! j)}"
    then have jn: "j < ?n" using dom by auto
    show "j \<in> W"
    proof (rule ccontr)
      assume "j \<notin> W"
      then have "j \<notin> corrupted st" using j by (auto simp add: W_def)
      then show False using hon[OF jn] j by (auto split: if_split_asm)
    qed
  qed
  have "card {j \<in> dom R. R j \<noteq> Some (sh_of K s ! j)} \<le> card W" by (rule card_mono[OF fW bad])
  then show "d + 2 * card {j \<in> dom R. R j \<noteq> Some (sh_of K s ! j)} < card (dom R)"
    using enough[folded W_def] cd by linarith
qed

text \<open>
  Degree d = f, as the modelled key generation produces. If at least n - f = 2f + 1 parties
  that are honest in a reachable state have sent their shares of s, the key of s is
  reconstructible from every consistent board: the at most f corrupted parties may post wrong
  shares or none.
\<close>

corollary released_key_available_quorum:
  assumes r: "reach st" and K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and df: "d = f" and q: "2 * f + 1 \<le> card (honest_shares st s)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
proof (rule released_key_available[OF K s b])
  have "card (dom R \<inter> corrupted st) \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF r] in auto)
  then show "d + card (dom R \<inter> corrupted st) < card (honest_shares st s)"
    using corrupted_bound[OF r] df q by linarith
qed

text \<open>The same when every party that is honest in the state has sent its share. Under rule (a)
  each of them has then decided s.\<close>

corollary released_key_available_all_honest:
  assumes r: "reach st" and K: "K \<in> set_spmf f_keygen" and s: "s \<in> slots" and b: "board_ok st K s R"
    and df: "d = f" and all: "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corrupted st \<Longrightarrow> (j, s) \<in> shared st"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
    and "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corrupted st \<Longrightarrow> s \<in> decided st j"
proof -
  have H: "honest_shares st s = {..<3 * f + 1} - corrupted st" using all by (auto simp add: honest_shares_def)
  have fc: "finite (corrupted st)" by (rule finite_corrupted[OF r])
  have "3 * f + 1 - card (corrupted st) \<le> card ({..<3 * f + 1} - corrupted st)"
    using diff_card_le_card_Diff[OF fc, of "{..<3 * f + 1}"] by simp
  then have "2 * f + 1 \<le> card ({..<3 * f + 1} - corrupted st)" using corrupted_bound[OF r] by linarith
  then have "2 * f + 1 \<le> card (honest_shares st s)" unfolding H .
  then show "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"
    by (rule released_key_available_quorum[OF r K s b df])
  show "s \<in> decided st j" if "j < 3 * f + 1" "j \<notin> corrupted st" for j
    using rule_a[OF r all[OF that]] .
qed

end

section \<open>The Tendermint model and the shared vector (\<open>\<hat>s\<close>, r)\<close>

sublocale release_after_decision_mpc \<subseteq> ram: release_after_decision_mlkem bits_keygen encaps decaps kem_key_gen f d slot_list
    cinit cstep corrupted decided conflict shared
  by (intro release_after_decision_mlkem.intro gf3329_release_axioms release_after_decision_axioms
      release_after_decision_mlkem_axioms.intro ram_f_le_d)

context tendermint_shared_z
begin

text \<open>
  In the Tendermint model a party's share of v counts as sent exactly when it has decided v.
  If every party that is honest in a reachable state has decided v, and the degree is f, then
  the released vector (\<open>\<hat>s\<close>, r) of v, and with it the decapsulation key with z = G r, is the
  decoder's output on every consistent board.
\<close>

theorem tendermint_key_available:
  assumes "tm.reach st" "K \<in> set_spmf f_keygen" "v \<in> set slot_list" "tm.ram.board_ok st K v R" "d = f"
    and "\<And>j. j < 3 * f + 1 \<Longrightarrow> j \<notin> corr st \<Longrightarrow> \<exists>r. dec (ps st j) = Some (r, v)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K v"
  using assms by (intro tm.ram.released_key_available_all_honest(1)) auto

end

text \<open>
  The hypotheses are met: in the toy Tendermint instance, with no party corrupted, the board on
  which all four parties show their true shares is consistent with any state in which all four
  have decided the value, and the decoder returns the key. (That such a state is reachable is
  a liveness question and is not claimed.)
\<close>

lemma toy_board_ok:
  assumes "\<And>j. j < 4 \<Longrightarrow> \<exists>r. dec (ps st j) = Some (r, v)" "corr st = {}"
  shows "toy_tm_sz.tsz.tm.ram.board_ok st K v (\<lambda>j. if j < 4 then Some (toy_tm_sz.sz.sh_of K v ! j) else None)"
  unfolding toy_tm_sz.tsz.tm.ram.board_ok_def using assms by (auto simp add: dom_def split: if_split_asm)

end
