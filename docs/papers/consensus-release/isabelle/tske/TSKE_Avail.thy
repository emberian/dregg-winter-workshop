theory TSKE_Avail
  imports TSKE_Verify
begin

text \<open>
  Availability of a slot key, conditionally: once enough validators have sent their shares, the
  key is rebuilt, and a wrong share does not get into it (release.rs: \<open>verify_share\<close>,
  \<open>combine\<close>).

  Nothing here says that a slot is ever decided or that the shares arrive: termination of the
  consensus and delivery are hypotheses. The statement is: among n = 3f + 1 seats, if the seats
  in \<open>Hn\<close> (at least 2f + 1 of them; with at most f seats wrong or missing, the others are that
  many) have sent the share they committed to, then
    \<^item> at least 2f + 1 received shares pass route F,
    \<^item> every received share that passes is the true share of its seat, and
    \<^item> any 2f + 1 of the shares that pass interpolate to the slot key,
  for every challenge outside an event of probability at most n / q^r (\<open>wrong_shares_identified\<close>;
  r = 8 fingerprint rows in the code), and as long as no accepted leaf collides with a committed
  one under the hash.

  As in \<open>TSKE_Verify\<close>: that the public fingerprint value of a seat is the fingerprint of its
  true share and mask is an input (the dealers' fingerprint polynomials, pinned at generation),
  and a commitment is the hash of some pair.
\<close>

section \<open>2f + 1 shares determine the key\<close>

lemma shares_determine_secret:
  fixes s s' :: "'m \<Rightarrow> 'f::field"
  assumes ps: "distinct ps" "length ps = Suc d"
    and len: "length cs = d" "length cs' = d"
    and eq: "map (shamir_eval s cs) ps = map (shamir_eval s' cs') ps"
  shows "s = s'"
proof (rule ext)
  fix m
  let ?p = "Poly (s m # map (\<lambda>c. c m) cs)" and ?q = "Poly (s' m # map (\<lambda>c. c m) cs')"
  have dp: "degree ?p \<le> d" using degree_Poly_less[of "s m # map (\<lambda>c. c m) cs"] len by simp
  have dq: "degree ?q \<le> d" using degree_Poly_less[of "s' m # map (\<lambda>c. c m) cs'"] len by simp
  have ev: "poly ?p x = poly ?q x" if "x \<in> set ps" for x
  proof -
    have "shamir_eval s cs x = shamir_eval s' cs' x" using eq that by (simp add: map_eq_conv)
    then have "shamir_eval s cs x m = shamir_eval s' cs' x m" by simp
    then show ?thesis by (simp add: shamir_eval_def)
  qed
  have z: "?p - ?q = 0"
  proof (rule ccontr)
    assume nz: "?p - ?q \<noteq> 0"
    have sub: "set ps \<subseteq> {x. poly (?p - ?q) x = 0}"
    proof (rule subsetI)
      fix x assume "x \<in> set ps"
      then have "poly (?p - ?q) x = 0" by (simp only: poly_diff ev diff_self)
      then show "x \<in> {x. poly (?p - ?q) x = 0}" by (rule CollectI)
    qed
    have "card (set ps) \<le> card {x. poly (?p - ?q) x = 0}"
      by (rule card_mono[OF poly_roots_finite[OF nz] sub])
    also have "\<dots> \<le> degree (?p - ?q)" by (rule poly_roots_degree[OF nz])
    also have "\<dots> \<le> d" by (rule degree_diff_le[OF dp dq])
    finally show False using ps by (simp add: distinct_card)
  qed
  then have "?p = ?q" by simp
  then have "coeff ?p 0 = coeff ?q 0" by (rule arg_cong)
  then show "s m = s' m" by (simp add: nth_default_def)
qed

text \<open>The key that a list of shares at the points \<open>ps\<close> determines. (The code interpolates; this
  is the same function wherever the shares come from one sharing.)\<close>

definition rebuild :: "nat \<Rightarrow> 'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "rebuild d ps v = (THE s. \<exists>cs. length cs = d \<and> map (shamir_eval s cs) ps = v)"

theorem rebuild_shares:
  fixes s :: "'m \<Rightarrow> 'f::field"
  assumes ps: "distinct ps" "length ps = Suc d" and len: "length cs = d"
  shows "rebuild d ps (map (shamir_eval s cs) ps) = s"
  unfolding rebuild_def
proof (rule the_equality)
  show "\<exists>cs'. length cs' = d \<and> map (shamir_eval s cs') ps = map (shamir_eval s cs) ps"
    using len by blast
next
  fix s' :: "'m \<Rightarrow> 'f"
  assume "\<exists>cs'. length cs' = d \<and> map (shamir_eval s' cs') ps = map (shamir_eval s cs) ps"
  then obtain cs' where l': "length cs' = d" and e: "map (shamir_eval s' cs') ps = map (shamir_eval s cs) ps"
    by blast
  show "s' = s" by (rule shares_determine_secret[OF ps l' len e])
qed

section \<open>The public fingerprint value of every seat is the fingerprint of its share\<close>

text \<open>
  \<open>wrong_share_detected\<close> (theory \<open>TSKE_Verify\<close>) takes the public value at a seat to be the
  fingerprint of that seat's true share and mask. Here that relation is derived from what the
  receivers check. The dealers post, after the challenge \<open>\<rho>\<close>, a fingerprint polynomial of
  degree at most d (coefficients \<open>\<psi>0\<close>, \<open>\<psi>s\<close>; any polynomial, a corrupt dealer's included). A
  receiver compares its value at its own point with the fingerprint of its own share and mask
  and complains otherwise (dkg.rs phase 7). If the shares and masks of all seats are the values
  of one sharing of degree at most d, and d + 1 receivers find no fault, then the posted
  polynomial has the right value at every point, the points of corrupt seats included: both
  sides are polynomials of degree at most d that agree at d + 1 points.

  What stays an input: that the committed shares and masks of all seats lie on one sharing of
  degree at most d that was fixed before the challenge. In the protocol that is what the phase-2
  degree test and the complaints are for; it is not proved here. The "true share" of a corrupt
  seat is the value of that sharing at its point.
\<close>

lemma poly_agree:
  fixes p q :: "'f::field poly"
  assumes dp: "degree p \<le> d" and dq: "degree q \<le> d"
    and ps: "distinct ps" "length ps = Suc d"
    and ev: "\<And>x. x \<in> set ps \<Longrightarrow> poly p x = poly q x"
  shows "p = q"
proof -
  have "p - q = 0"
  proof (rule ccontr)
    assume nz: "p - q \<noteq> 0"
    have sub: "set ps \<subseteq> {x. poly (p - q) x = 0}"
    proof (rule subsetI)
      fix x assume "x \<in> set ps"
      then have "poly (p - q) x = 0" by (simp only: poly_diff ev diff_self)
      then show "x \<in> {x. poly (p - q) x = 0}" by (rule CollectI)
    qed
    have "card (set ps) \<le> card {x. poly (p - q) x = 0}"
      by (rule card_mono[OF poly_roots_finite[OF nz] sub])
    also have "\<dots> \<le> degree (p - q)" by (rule poly_roots_degree[OF nz])
    also have "\<dots> \<le> d" by (rule degree_diff_le[OF dp dq])
    finally show False using ps by (simp add: distinct_card)
  qed
  then show ?thesis by simp
qed

text \<open>Row a of the fingerprint of a sharing, as a polynomial in the evaluation point.\<close>

definition fp_poly :: "('k \<Rightarrow> 'm::finite \<Rightarrow> 'f::field) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list
    \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) list \<Rightarrow> 'k \<Rightarrow> 'f poly" where
  "fp_poly \<rho> s cs m0 ms a =
     (\<Sum>c\<in>UNIV. smult (\<rho> a c) (Poly (s c # map (\<lambda>v. v c) cs))) + Poly (m0 a # map (\<lambda>v. v a) ms)"

lemma poly_fp_poly:
  "poly (fp_poly \<rho> s cs m0 ms a) x = fpr \<rho> (shamir_eval s cs x) (shamir_eval m0 ms x) a"
  by (simp add: fp_poly_def poly_sum fpr_def dot_def shamir_eval_def algebra_simps)

lemma degree_fp_poly:
  fixes \<rho> :: "'k \<Rightarrow> 'm::finite \<Rightarrow> 'f::field"
  assumes "length cs = d" "length ms = d"
  shows "degree (fp_poly \<rho> s cs m0 ms a) \<le> d"
  unfolding fp_poly_def
proof (rule degree_add_le)
  show "degree (\<Sum>c\<in>UNIV. smult (\<rho> a c) (Poly (s c # map (\<lambda>v. v c) cs))) \<le> d"
  proof (rule degree_sum_le)
    show "finite (UNIV :: 'm set)" by simp
    fix c :: 'm
    have "degree (smult (\<rho> a c) (Poly (s c # map (\<lambda>v. v c) cs))) \<le> degree (Poly (s c # map (\<lambda>v. v c) cs))"
      by (rule degree_smult_le)
    also have "\<dots> \<le> d" using degree_Poly_less[of "s c # map (\<lambda>v. v c) cs"] assms(1) by simp
    finally show "degree (smult (\<rho> a c) (Poly (s c # map (\<lambda>v. v c) cs))) \<le> d" .
  qed
  show "degree (Poly (m0 a # map (\<lambda>v. v a) ms)) \<le> d"
    using degree_Poly_less[of "m0 a # map (\<lambda>v. v a) ms"] assms(2) by simp
qed

theorem public_fingerprint_is_true:
  fixes \<rho> :: "'k \<Rightarrow> 'm::finite \<Rightarrow> 'f::field" and s :: "'m \<Rightarrow> 'f" and m0 \<psi>0 :: "'k \<Rightarrow> 'f"
  assumes len: "length cs = d" "length ms = d" and lpsi: "length \<psi>s = d"
    and ps: "distinct ps" "length ps = Suc d"
    and chk: "\<And>y. y \<in> set ps \<Longrightarrow> shamir_eval \<psi>0 \<psi>s y = fpr \<rho> (shamir_eval s cs y) (shamir_eval m0 ms y)"
  shows "shamir_eval \<psi>0 \<psi>s x = fpr \<rho> (shamir_eval s cs x) (shamir_eval m0 ms x)"
proof (rule ext)
  fix a
  let ?h = "Poly (\<psi>0 a # map (\<lambda>v. v a) \<psi>s)"
  have dh: "degree ?h \<le> d" using degree_Poly_less[of "\<psi>0 a # map (\<lambda>v. v a) \<psi>s"] lpsi by simp
  have ev: "poly ?h y = poly (fp_poly \<rho> s cs m0 ms a) y" if "y \<in> set ps" for y
  proof -
    have "shamir_eval \<psi>0 \<psi>s y a = fpr \<rho> (shamir_eval s cs y) (shamir_eval m0 ms y) a"
      using chk[OF that] by simp
    then show ?thesis unfolding poly_fp_poly by (simp add: shamir_eval_def)
  qed
  have "?h = fp_poly \<rho> s cs m0 ms a"
    by (rule poly_agree[OF dh degree_fp_poly[OF len] ps ev])
  then have "poly ?h x = poly (fp_poly \<rho> s cs m0 ms a) x" by simp
  then show "shamir_eval \<psi>0 \<psi>s x a = fpr \<rho> (shamir_eval s cs x) (shamir_eval m0 ms x) a"
    unfolding poly_fp_poly by (simp add: shamir_eval_def)
qed

section \<open>Wrong shares are rejected, for every seat at once\<close>

context route_f
begin

text \<open>The event that route F misjudges some seat of W: a share other than the true one is
  accepted without a collision. One challenge serves all seats.\<close>

definition misjudged :: "nat set \<Rightarrow> nat \<times> 'o option \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'k \<Rightarrow> 'f)
    \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'k \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'm \<Rightarrow> 'f) set" where
  "misjudged W sl \<sigma> \<mu> \<sigma>c \<mu>c = {\<rho>. \<exists>j\<in>W. \<exists>\<sigma>'. \<sigma>' \<noteq> \<sigma> j
       \<and> share_ok (H (PLeaf sl j (\<sigma>c j) (\<mu>c j))) \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) sl j \<sigma>'
       \<and> \<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) \<sigma>')) (PLeaf sl j (\<sigma>c j) (\<mu>c j))}"

theorem wrong_shares_identified:
  fixes \<sigma> \<sigma>c :: "nat \<Rightarrow> 'm \<Rightarrow> 'f" and \<mu> \<mu>c :: "nat \<Rightarrow> 'k \<Rightarrow> 'f"
  assumes fin: "finite W"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set))) (misjudged W sl \<sigma> \<mu> \<sigma>c \<mu>c)
       \<le> card W / real CARD('k \<Rightarrow> 'f)"
proof -
  let ?M = "measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set))"
  let ?E = "\<lambda>j::nat. {\<rho>. \<exists>\<sigma>'. \<sigma>' \<noteq> \<sigma> j
       \<and> share_ok (H (PLeaf sl j (\<sigma>c j) (\<mu>c j))) \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) sl j \<sigma>'
       \<and> \<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) \<sigma>')) (PLeaf sl j (\<sigma>c j) (\<mu>c j))}"
  have e: "misjudged W sl \<sigma> \<mu> \<sigma>c \<mu>c = (\<Union>j\<in>W. ?E j)" by (auto simp add: misjudged_def)
  have "measure ?M (\<Union>j\<in>W. ?E j) \<le> (\<Sum>j\<in>W. measure ?M (?E j))"
    by (rule measure_UNION_le) (use fin in auto)
  also have "\<dots> \<le> (\<Sum>j\<in>W. 1 / real CARD('k \<Rightarrow> 'f))"
    by (rule sum_mono) (rule wrong_share_detected)
  finally show ?thesis unfolding e by simp
qed

text \<open>
  Route F soundness with a hypothesis the receivers check. The sharing (s, cs) and the masks
  (m0, ms) are fixed before the challenge; seat j sits at the point xj and has committed to the
  leaf of some pair. After the challenge, any fingerprint polynomial of degree at most d may be
  posted, and any share may be released. The event: the posted polynomial passes the check of
  d + 1 receivers (the points \<open>ps\<close>), and yet a share other than the value of the sharing at xj
  is accepted for seat j without a hash collision. Its probability over the challenge is at most
  one over the number of fingerprint values. In the code the challenge is a hash of the board;
  a poster who can try several boards multiplies the bound by the number of tries, which is not
  modelled.
\<close>

theorem wrong_share_detected_checked:
  fixes s :: "'m \<Rightarrow> 'f" and m0 :: "'k \<Rightarrow> 'f" and \<sigma>c :: "'m \<Rightarrow> 'f" and \<mu>c :: "'k \<Rightarrow> 'f" and xj :: 'f
  assumes len: "length cs = d" "length ms = d" and ps: "distinct ps" "length ps = Suc d"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set)))
      {\<rho>. \<exists>\<psi>0 \<psi>s \<sigma>'. length \<psi>s = d
          \<and> (\<forall>y\<in>set ps. shamir_eval \<psi>0 \<psi>s y = fpr \<rho> (shamir_eval s cs y) (shamir_eval m0 ms y))
          \<and> \<sigma>' \<noteq> shamir_eval s cs xj
          \<and> share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> (shamir_eval \<psi>0 \<psi>s xj) sl j \<sigma>'
          \<and> \<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (shamir_eval \<psi>0 \<psi>s xj) \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)}
     \<le> 1 / real CARD('k \<Rightarrow> 'f)"
    (is "measure ?M ?E \<le> _")
proof -
  let ?\<sigma> = "shamir_eval s cs xj" and ?\<mu> = "shamir_eval m0 ms xj"
  let ?E' = "{\<rho>. \<exists>\<sigma>'. \<sigma>' \<noteq> ?\<sigma> \<and> share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> (fpr \<rho> ?\<sigma> ?\<mu>) sl j \<sigma>'
            \<and> \<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (fpr \<rho> ?\<sigma> ?\<mu>) \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)}"
  have sub: "?E \<subseteq> ?E'"
  proof (rule subsetI)
    fix \<rho> assume "\<rho> \<in> ?E"
    then obtain \<psi>0 \<psi>s \<sigma>' where l: "length \<psi>s = d"
      and chk: "\<forall>y\<in>set ps. shamir_eval \<psi>0 \<psi>s y = fpr \<rho> (shamir_eval s cs y) (shamir_eval m0 ms y)"
      and ne: "\<sigma>' \<noteq> ?\<sigma>"
      and ok: "share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> (shamir_eval \<psi>0 \<psi>s xj) sl j \<sigma>'"
      and nc: "\<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (shamir_eval \<psi>0 \<psi>s xj) \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)"
      by blast
    have e: "shamir_eval \<psi>0 \<psi>s xj = fpr \<rho> ?\<sigma> ?\<mu>"
      by (rule public_fingerprint_is_true[OF len l ps]) (use chk in blast)
    show "\<rho> \<in> ?E'" using ne ok nc unfolding e by blast
  qed
  have "measure ?M ?E \<le> measure ?M ?E'"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> 1 / real CARD('k \<Rightarrow> 'f)" by (rule wrong_share_detected)
  finally show ?thesis .
qed

section \<open>The slot key is rebuilt\<close>

theorem slot_key_available:
  fixes s :: "'m \<Rightarrow> 'f" and cs :: "('m \<Rightarrow> 'f) list" and pt :: "nat \<Rightarrow> 'f"
    and \<mu> \<mu>c :: "nat \<Rightarrow> 'k \<Rightarrow> 'f" and \<sigma>c rcv :: "nat \<Rightarrow> 'm \<Rightarrow> 'f" and sent :: "nat \<Rightarrow> bool"
    and sl :: "nat \<times> 'o option" and \<rho> :: "'k \<Rightarrow> 'm \<Rightarrow> 'f" and f :: nat and Hn :: "nat set"
  defines "\<sigma> \<equiv> \<lambda>j. shamir_eval s cs (pt j)"
  defines "com \<equiv> \<lambda>j. H (PLeaf sl j (\<sigma>c j) (\<mu>c j))"
  defines "Acc \<equiv> {j. j < 3 * f + 1 \<and> sent j \<and> share_ok (com j) \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) sl j (rcv j)}"
  assumes len: "length cs = 2 * f"
    and pt: "inj_on pt {..<3 * f + 1}"
    and Hn: "Hn \<subseteq> {..<3 * f + 1}" "2 * f + 1 \<le> card Hn"
    and honest: "\<And>j. j \<in> Hn \<Longrightarrow> sent j \<and> rcv j = \<sigma> j \<and> \<sigma>c j = \<sigma> j \<and> \<mu>c j = \<mu> j"
    and chal: "\<rho> \<notin> misjudged {..<3 * f + 1} sl \<sigma> \<mu> \<sigma>c \<mu>c"
    and nocol: "\<And>j. j \<in> Acc \<Longrightarrow>
       \<not> collides (PLeaf sl j (rcv j) (mask_of \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) (rcv j))) (PLeaf sl j (\<sigma>c j) (\<mu>c j))"
  shows "2 * f + 1 \<le> card Acc"
    and "\<And>j. j \<in> Acc \<Longrightarrow> rcv j = \<sigma> j"
    and "\<And>G. \<lbrakk> distinct G; set G \<subseteq> Acc; length G = 2 * f + 1 \<rbrakk> \<Longrightarrow> rebuild (2 * f) (map pt G) (map rcv G) = s"
proof -
  have finA: "finite Acc" by (simp add: Acc_def)
  have sub: "Hn \<subseteq> Acc"
  proof
    fix j assume j: "j \<in> Hn"
    have h: "sent j" "rcv j = \<sigma> j" "\<sigma>c j = \<sigma> j" "\<mu>c j = \<mu> j" using honest[OF j] by simp_all
    have "share_ok (com j) \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) sl j (rcv j)"
      unfolding com_def h by (rule share_ok_complete)
    then show "j \<in> Acc" using j Hn(1) h(1) by (auto simp add: Acc_def)
  qed
  show "2 * f + 1 \<le> card Acc" using card_mono[OF finA sub] Hn(2) by linarith
  show true: "rcv j = \<sigma> j" if j: "j \<in> Acc" for j
  proof (rule ccontr)
    assume ne: "rcv j \<noteq> \<sigma> j"
    have jn: "j \<in> {..<3 * f + 1}" and ok: "share_ok (H (PLeaf sl j (\<sigma>c j) (\<mu>c j))) \<rho> (fpr \<rho> (\<sigma> j) (\<mu> j)) sl j (rcv j)"
      using j by (simp_all add: Acc_def com_def)
    have "\<rho> \<in> misjudged {..<3 * f + 1} sl \<sigma> \<mu> \<sigma>c \<mu>c"
      unfolding misjudged_def using jn ne ok nocol[OF j] by blast
    then show False using chal by simp
  qed
  show "rebuild (2 * f) (map pt G) (map rcv G) = s"
    if G: "distinct G" "set G \<subseteq> Acc" "length G = 2 * f + 1" for G
  proof -
    have inG: "set G \<subseteq> {..<3 * f + 1}" using G(2) by (auto simp add: Acc_def)
    have d: "distinct (map pt G)"
      using G(1) inj_on_subset[OF pt inG] by (simp add: distinct_map)
    have l: "length (map pt G) = Suc (2 * f)" using G(3) by simp
    have "map rcv G = map \<sigma> G" by (rule map_cong[OF refl]) (use G(2) true in auto)
    also have "\<dots> = map (shamir_eval s cs) (map pt G)" by (simp add: \<sigma>_def o_def)
    finally have e: "map rcv G = map (shamir_eval s cs) (map pt G)" .
    show ?thesis unfolding e by (rule rebuild_shares[OF d l len])
  qed
qed

end

end
