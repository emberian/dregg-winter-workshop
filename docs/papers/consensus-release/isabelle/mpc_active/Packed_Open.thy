theory Packed_Open
  imports Packed_Refill
begin

text \<open>
  The opening of a packed session (\<open>packed.rs\<close>: rounds \<open>OSend\<close>, \<open>KingPost\<close>, the claim coin,
  \<open>Claim\<close>, \<open>ChainOpen\<close>; functions \<open>interpolate_openings\<close>, \<open>opening_is_authentic\<close>,
  \<open>claim_accepted\<close>, \<open>chain_open\<close>, \<open>ready\<close>), and the fingerprint of the committed shares
  (value 5 of a member's check post).

  A member i at the point \<open>pt i\<close> has committed, in round \<open>Commit\<close> and so before coin 0, to
  an opening body: a salt, its share \<open>Bs i\<close> of the fingerprint blind and its shares \<open>T i r\<close> of
  the rows r of the public vector. Rows have degree \<open>dc\<close> and carry one value per slot point.

  \<^item> \<open>king_post_correct\<close>: \<open>dc + 1\<close> openings whose shares lie on the row polynomials give the
    slot values of every row (\<open>interpolate_openings\<close>).
  \<^item> \<open>fingerprint_complete\<close>, \<open>fingerprint_degree_caught\<close>: the fingerprint test, on the
    positions of the honest members.
  \<^item> \<open>authentic_opening_bound\<close>: an opening body fixed before coin 0 whose shares are not the
    values of the row polynomials at its member's point agrees with the posted fingerprint
    with probability at most \<open>|F|^-K\<close>.
  \<^item> \<open>claim_complete\<close>, \<open>claim_sound\<close>: the claim check that decides the king's post; with more
    than \<open>dc\<close> true points among those it is checked against, a wrong post is confirmed with
    probability at most \<open>|F|^-K\<close> over the claim coin.
  \<^item> \<open>claim_accepted_complete\<close>, \<open>claim_accepted_sound\<close>: the same for \<open>claim_accepted\<close> with
    its guard (\<open>enough_take_part\<close>: \<open>t + dc + 1\<close> members take part, counting the benched
    members whose authentic opening is on the chain). \<open>opening_quorum\<close> is the count: at most
    t of those that take part are corrupt, so more than \<open>dc\<close> points are true, whoever is late.
  \<^item> \<open>chain_open_value\<close>, \<open>chain_open_spares_honest\<close>, \<open>chain_open_benched\<close>,
    \<open>chain_open_present_not_benched\<close>, \<open>chain_open_stayed_out_benched\<close>,
    \<open>chain_open_late_not_benched\<close>: the fallback.

  The functions are read on a chain in which the round they decide is final (\<open>claim_accepted\<close>
  and \<open>chain_open\<close> return \<open>None\<close> otherwise); what a final round shows does not change.

  Assumed and not modelled: the commitment is binding (a member has one opening body that
  matches its posted commitment; a second one is a collision of SHA3-256), so the body of a
  corrupted member is fixed when coin 0 is drawn; the coins are uniform and independent of
  everything fixed before they are revealed; \<open>sharing::interpolate\<close> computes the Lagrange
  interpolant.
\<close>

section \<open>Interpolation through the points of a set of members\<close>

definition lagS :: "'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> 'i \<Rightarrow> 'f poly" where
  "lagS V pt i = (\<Prod>j\<in>V - {i}. smult (inverse (pt i - pt j)) [:- pt j, 1:])"

definition intp :: "'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) \<Rightarrow> 'f poly" where
  "intp V pt v = (\<Sum>i\<in>V. smult (v i) (lagS V pt i))"

lemma poly_lagS_at: "poly (lagS V pt i) x = (\<Prod>j\<in>V - {i}. inverse (pt i - pt j) * (x - pt j))"
  unfolding lagS_def poly_prod by (rule prod.cong[OF refl]) (simp add: algebra_simps)

lemma poly_lagS:
  assumes fin: "finite V" and inj: "inj_on pt V" and i: "i \<in> V" and j: "j \<in> V"
  shows "poly (lagS V pt i) (pt j) = (if j = i then 1 else 0)"
proof (cases "j = i")
  case True
  have "(\<Prod>k\<in>V - {i}. inverse (pt i - pt k) * (pt i - pt k)) = (\<Prod>k\<in>V - {i}. 1)"
  proof (rule prod.cong[OF refl])
    fix k assume "k \<in> V - {i}"
    then have "pt i \<noteq> pt k" using inj i by (auto simp add: inj_on_def)
    then show "inverse (pt i - pt k) * (pt i - pt k) = 1" by simp
  qed
  then show ?thesis using True by (simp add: poly_lagS_at)
next
  case False
  have "(\<Prod>k\<in>V - {i}. inverse (pt i - pt k) * (pt j - pt k)) = 0"
    by (rule prod_zero) (use False fin j in \<open>auto intro!: bexI[of _ j]\<close>)
  then show ?thesis using False by (simp add: poly_lagS_at)
qed

lemma degree_lagS: "finite V \<Longrightarrow> i \<in> V \<Longrightarrow> degree (lagS V pt i) \<le> card V - 1"
proof -
  assume fin: "finite V" and i: "i \<in> V"
  have "degree (lagS V pt i) \<le> (\<Sum>j\<in>V - {i}. degree (smult (inverse (pt i - pt j)) [:- pt j, 1:]))"
    unfolding lagS_def using degree_prod_sum_le[of "V - {i}" "\<lambda>j. smult (inverse (pt i - pt j)) [:- pt j, 1:]"] fin
    by (simp add: o_def)
  also have "\<dots> \<le> (\<Sum>j\<in>V - {i}. 1)"
    by (rule sum_mono) (rule order_trans[OF degree_smult_le], simp)
  also have "\<dots> = card V - 1" using fin i by simp
  finally show ?thesis .
qed

lemma degree_intp:
  assumes fin: "finite V"
  shows "degree (intp V pt v) \<le> card V - 1"
  unfolding intp_def
proof (rule degree_sum_le[OF fin])
  fix i assume "i \<in> V"
  then show "degree (smult (v i) (lagS V pt i)) \<le> card V - 1"
    by (rule order_trans[OF degree_smult_le degree_lagS[OF fin]])
qed

lemma poly_intp:
  assumes fin: "finite V" and inj: "inj_on pt V" and j: "j \<in> V"
  shows "poly (intp V pt v) (pt j) = v j"
proof -
  have "poly (intp V pt v) (pt j) = (\<Sum>i\<in>V. (if j = i then 1 else 0) * v i)"
    unfolding intp_def poly_sum
    by (rule sum.cong[OF refl]) (simp add: poly_lagS[OF fin inj _ j])
  then show ?thesis using j by (simp add: sum_lag_delta[OF fin])
qed

lemma intp_unique:
  fixes p :: "'f::field poly"
  assumes fin: "finite V" and inj: "inj_on pt V" and d: "degree p < card V"
    and ag: "\<And>i. i \<in> V \<Longrightarrow> v i = poly p (pt i)"
  shows "intp V pt v = p"
proof (rule poly_eq_on[OF fin inj, where k = "card V - 1"])
  show "card V - 1 < card V" using d by simp
  show "degree (intp V pt v) \<le> card V - 1" by (rule degree_intp[OF fin])
  show "degree p \<le> card V - 1" using d by simp
  show "poly (intp V pt v) (pt i) = poly p (pt i)" if "i \<in> V" for i
    using poly_intp[OF fin inj that, of v] ag[OF that] by simp
qed

section \<open>The opening\<close>

text \<open>A post as a reader of the chain classifies it: one that has the expected form (with its
  content), one that does not, or none.\<close>

datatype 'a cpost = Val 'a | Junk | Silent

definition cbody :: "('x \<Rightarrow> gf3329) cpost \<Rightarrow> 'x \<Rightarrow> gf3329" where
  "cbody p = (case p of Val t \<Rightarrow> t | _ \<Rightarrow> (\<lambda>_. 0))"

lemma cbody_Val [simp]: "cbody (Val t) = t" by (simp add: cbody_def)

locale packed_open =
  fixes pt :: "'i::finite \<Rightarrow> gf3329"
    and \<beta> :: "'u::finite \<Rightarrow> gf3329"
    and dc :: nat
  assumes inj_pt: "inj pt"
begin

lemma inj_on_pt: "inj_on pt V" using inj_pt by (rule inj_on_subset) simp

subsection \<open>The king's post\<close>

text \<open>\<open>interpolate_openings\<close>: the slot values of row r from the openings of the members V
  (the code takes the first \<open>dc + 1\<close> authentic ones).\<close>

definition kingrows :: "'i set \<Rightarrow> ('i \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> 'r \<Rightarrow> 'u \<Rightarrow> gf3329" where
  "kingrows V T r u = poly (intp V pt (\<lambda>i. T i r)) (\<beta> u)"

theorem king_post_correct:
  assumes V: "card V = dc + 1"
    and dT: "\<And>r. degree (Th r) \<le> dc"
    and on: "\<And>i r. i \<in> V \<Longrightarrow> T i r = poly (Th r) (pt i)"
  shows "kingrows V T r u = poly (Th r) (\<beta> u)"
proof -
  have "intp V pt (\<lambda>i. T i r) = Th r"
    by (rule intp_unique[OF finite inj_on_pt]) (use V dT[of r] on in simp_all)
  then show ?thesis by (simp add: kingrows_def)
qed

subsection \<open>The fingerprint of the committed shares\<close>

text \<open>Value 5 of the check post: the blind share plus the combination of the member's shares
  of the rows with the weights \<open>eta\<close> of coin 0; tested for degree \<open>dc\<close>.\<close>

definition fpv :: "('k \<Rightarrow> 'r::finite \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'k \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> 'i \<Rightarrow> 'k \<Rightarrow> gf3329" where
  "fpv \<eta> Bs T i c = Bs i c + (\<Sum>r\<in>UNIV. \<eta> c r * T i r)"

theorem fingerprint_complete:
  fixes Th :: "'r::finite \<Rightarrow> gf3329 poly"
  assumes dT: "\<And>r. degree (Th r) \<le> dc" and dB: "\<And>c. degree (Bh c) \<le> dc"
    and T: "\<And>i r. T i r = poly (Th r) (pt i)" and B: "\<And>i c. Bs i c = poly (Bh c) (pt i)"
  shows "(\<lambda>i. fpv \<eta> Bs T i c) \<in> deg_evals dc pt"
proof -
  let ?p = "Bh c + (\<Sum>r\<in>UNIV. smult (\<eta> c r) (Th r))"
  have "degree (\<Sum>r\<in>UNIV. smult (\<eta> c r) (Th r)) \<le> dc"
    by (rule degree_sum_le) (auto simp add: dT)
  then have "degree ?p \<le> dc" by (rule degree_add_le[OF dB])
  moreover have "(\<lambda>i. fpv \<eta> Bs T i c) = (\<lambda>i. poly ?p (pt i))"
    by (rule ext) (simp add: fpv_def T B poly_sum)
  ultimately show ?thesis unfolding deg_evals_def by blast
qed

theorem fingerprint_degree_caught:
  fixes T :: "'i \<Rightarrow> 'r::finite \<Rightarrow> gf3329" and Bs :: "'i \<Rightarrow> 'k::finite \<Rightarrow> gf3329"
  assumes bad: "(\<lambda>i. T i r0) \<notin> deg_on dc H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set)))
           {\<eta>. \<forall>c. (\<lambda>i. fpv \<eta> Bs T i c) \<in> deg_on dc H pt}
         \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
  unfolding fpv_def
  by (rule degree_check_on_sound[where E = "\<lambda>r i. T i r" and Bl = Bs and ?b0.0 = r0, OF bad])

text \<open>
  \<open>opening_is_authentic\<close> accepts a body for member j if it matches j's commitment and its
  fingerprint is j's posted value 5. With the commitment binding, the body (blind share \<open>bj\<close>,
  shares \<open>tj\<close>) was fixed before coin 0. Once the check has passed, the posted value is the
  value at j's point of the polynomial that the honest members' values lie on, which is
  \<open>Bh c + sum eta (Th r)\<close> when their shares are on the polynomials \<open>Th\<close> and their blind shares
  on \<open>Bh\<close>. So a body whose shares are not on the row polynomials is authentic with probability
  at most \<open>|F|^-K\<close>.
\<close>

theorem authentic_opening_bound:
  fixes bj :: "'k::finite \<Rightarrow> gf3329" and tj :: "'r::finite \<Rightarrow> gf3329"
  assumes bad: "tj r0 \<noteq> poly (Th r0) (pt j)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set)))
           {\<eta>. \<forall>c. bj c + (\<Sum>r\<in>UNIV. \<eta> c r * tj r) = poly (Bh c) (pt j) + (\<Sum>r\<in>UNIV. \<eta> c r * poly (Th r) (pt j))}
         \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
proof -
  let ?e = "\<lambda>r. tj r - poly (Th r) (pt j)"
  let ?eb = "\<lambda>c. bj c - poly (Bh c) (pt j)"
  have eq: "(bj c + (\<Sum>r\<in>UNIV. \<eta> c r * tj r) = poly (Bh c) (pt j) + (\<Sum>r\<in>UNIV. \<eta> c r * poly (Th r) (pt j)))
      \<longleftrightarrow> (?eb c + (\<Sum>r\<in>UNIV. \<eta> c r * ?e r) = 0)" for \<eta> :: "'k \<Rightarrow> 'r \<Rightarrow> gf3329" and c
  proof -
    have "?eb c + (\<Sum>r\<in>UNIV. \<eta> c r * ?e r)
        = (bj c + (\<Sum>r\<in>UNIV. \<eta> c r * tj r)) - (poly (Bh c) (pt j) + (\<Sum>r\<in>UNIV. \<eta> c r * poly (Th r) (pt j)))"
      by (simp add: right_diff_distrib sum_subtractf algebra_simps)
    then show ?thesis by (simp only: right_minus_eq)
  qed
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set)))
          {\<eta>. \<forall>c. ?eb c + (\<Sum>r\<in>UNIV. \<eta> c r * ?e r) = 0} \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
    by (rule linear_test_sound[where e = ?e and ?b0.0 = r0]) (use bad in simp)
  then show ?thesis by (simp only: eq)
qed

subsection \<open>The claim check\<close>

text \<open>
  After the king has posted its rows \<open>claim\<close>, the claim coin gives weights \<open>eta\<close>, and every
  member i that takes part (the set R: \<open>Packed::ready\<close>) posts \<open>chi eta (T i)\<close>, the
  combination of the shares in its opening. \<open>claim_ok\<close> is the test of \<open>claim_accepted\<close> after
  its guard: the posts of R lie on one polynomial of degree \<open>dc\<close> (\<open>opened\<close>), and its slot
  values are the same combination of the posted rows.
\<close>

definition chi :: "('k \<Rightarrow> 'r::finite \<Rightarrow> gf3329) \<Rightarrow> ('r \<Rightarrow> gf3329) \<Rightarrow> 'k \<Rightarrow> gf3329" where
  "chi \<eta> t c = (\<Sum>r\<in>UNIV. \<eta> c r * t r)"

definition claim_ok :: "'i set \<Rightarrow> ('r::finite \<Rightarrow> 'u \<Rightarrow> gf3329) \<Rightarrow> ('k \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'k \<Rightarrow> gf3329) \<Rightarrow> bool" where
  "claim_ok R claim \<eta> post \<longleftrightarrow> (\<forall>c. \<exists>p. degree p \<le> dc \<and> (\<forall>i\<in>R. post i c = poly p (pt i))
       \<and> (\<forall>u. poly p (\<beta> u) = (\<Sum>r\<in>UNIV. \<eta> c r * claim r u)))"

theorem claim_complete:
  fixes Th :: "'r::finite \<Rightarrow> gf3329 poly"
  assumes dT: "\<And>r. degree (Th r) \<le> dc"
    and T: "\<And>i r. i \<in> R \<Longrightarrow> T i r = poly (Th r) (pt i)"
    and post: "\<And>i. i \<in> R \<Longrightarrow> post i = chi \<eta> (T i)"
    and claim: "\<And>r u. claim r u = poly (Th r) (\<beta> u)"
  shows "claim_ok R claim \<eta> post"
  unfolding claim_ok_def
proof
  fix c
  let ?p = "\<Sum>r\<in>UNIV. smult (\<eta> c r) (Th r)"
  have "degree ?p \<le> dc" by (rule degree_sum_le) (auto simp add: dT)
  moreover have "\<forall>i\<in>R. post i c = poly ?p (pt i)" by (simp add: post chi_def T poly_sum)
  moreover have "\<forall>u. poly ?p (\<beta> u) = (\<Sum>r\<in>UNIV. \<eta> c r * claim r u)" by (simp add: poly_sum claim)
  ultimately show "\<exists>p. degree p \<le> dc \<and> (\<forall>i\<in>R. post i c = poly p (pt i)) \<and> (\<forall>u. poly p (\<beta> u) = (\<Sum>r\<in>UNIV. \<eta> c r * claim r u))"
    by blast
qed

text \<open>
  Soundness. H are honest members that take part; their shares are on the row polynomials
  \<open>Th\<close> (which the fingerprint test gives, see above) and they post the combination of their
  shares. The other members of R post anything, after the coin (\<open>post\<close> depends on \<open>eta\<close>). If
  the king's rows differ from the slot values of \<open>Th\<close> anywhere and H has more than \<open>dc\<close>
  members, the claim is confirmed with probability at most \<open>|F|^-K\<close>.
\<close>

theorem claim_sound:
  fixes Th :: "'r::finite \<Rightarrow> gf3329 poly" and post :: "('k::finite \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> 'i \<Rightarrow> 'k \<Rightarrow> gf3329"
  assumes HR: "H \<subseteq> R" and big: "dc < card H"
    and dT: "\<And>r. degree (Th r) \<le> dc"
    and T: "\<And>i r. i \<in> H \<Longrightarrow> T i r = poly (Th r) (pt i)"
    and hon: "\<And>\<eta> i. i \<in> H \<Longrightarrow> post \<eta> i = chi \<eta> (T i)"
    and bad: "claim r0 u0 \<noteq> poly (Th r0) (\<beta> u0)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set)))
           {\<eta>. claim_ok R claim \<eta> (post \<eta>)}
         \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
proof -
  let ?e = "\<lambda>r. poly (Th r) (\<beta> u0) - claim r u0"
  let ?M = "measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set))"
  have sub: "{\<eta>. claim_ok R claim \<eta> (post \<eta>)} \<subseteq> {\<eta>. \<forall>c. (\<lambda>_. 0) c + (\<Sum>r\<in>UNIV. \<eta> c r * ?e r) = 0}"
  proof (intro subsetI CollectI allI)
    fix \<eta> c assume "\<eta> \<in> {\<eta>. claim_ok R claim \<eta> (post \<eta>)}"
    then obtain p where p: "degree p \<le> dc" "\<forall>i\<in>R. post \<eta> i c = poly p (pt i)"
        "\<forall>u. poly p (\<beta> u) = (\<Sum>r\<in>UNIV. \<eta> c r * claim r u)"
      unfolding claim_ok_def by blast
    let ?q = "\<Sum>r\<in>UNIV. smult (\<eta> c r) (Th r)"
    have dq: "degree ?q \<le> dc" by (rule degree_sum_le) (auto simp add: dT)
    have "p = ?q"
    proof (rule poly_eq_on[OF finite inj_on_pt big p(1) dq])
      fix i assume i: "i \<in> H"
      then have "poly p (pt i) = post \<eta> i c" using p(2) HR by auto
      also have "\<dots> = poly ?q (pt i)" by (simp add: hon[OF i] chi_def T[OF i] poly_sum)
      finally show "poly p (pt i) = poly ?q (pt i)" .
    qed
    then have "(\<Sum>r\<in>UNIV. \<eta> c r * poly (Th r) (\<beta> u0)) = (\<Sum>r\<in>UNIV. \<eta> c r * claim r u0)"
      using p(3) by (simp add: poly_sum)
    then show "(\<lambda>_. 0) c + (\<Sum>r\<in>UNIV. \<eta> c r * ?e r) = 0"
      by (simp add: right_diff_distrib sum_subtractf)
  qed
  have "measure ?M {\<eta>. claim_ok R claim \<eta> (post \<eta>)} \<le> measure ?M {\<eta>. \<forall>c. (\<lambda>_. 0) c + (\<Sum>r\<in>UNIV. \<eta> c r * ?e r) = 0}"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
    by (rule linear_test_sound[where e = ?e and ?b0.0 = r0]) (use bad in simp)
  finally show ?thesis .
qed

text \<open>
  The guard of \<open>claim_accepted\<close> (\<open>Packed::enough_take_part\<close>, \<open>opening_quorum\<close>) and the points
  the claim is checked against.

  R are the members that take part (\<open>Packed::ready\<close>: not benched, a round root in \<open>OSend\<close>).
  \<open>bo\<close> are the benched members that posted in \<open>OSend\<close>, and \<open>opost i\<close> is the opening post of
  member i as everyone reads it: authentic (\<open>Val\<close>, with its shares), a post that is not an
  authentic opening (\<open>Junk\<close>), or none (\<open>Silent\<close>). \<open>copen bo opost\<close> are the benched members
  whose authentic opening is on the chain (\<open>Packed::chain_opened\<close>). The claim is taken only
  if more than t members take part and they and the chain openings together are at least
  \<open>t + dc + 1\<close>. The points of the check are the confirmations of R and, for a chain opening,
  the combination of its shares.
\<close>

definition copen :: "'i set \<Rightarrow> ('i \<Rightarrow> ('r \<Rightarrow> gf3329) cpost) \<Rightarrow> 'i set" where
  "copen bo opost = {j \<in> bo. \<exists>v. opost j = Val v}"

definition enough :: "nat \<Rightarrow> 'i set \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> ('r \<Rightarrow> gf3329) cpost) \<Rightarrow> bool" where
  "enough t R bo opost \<longleftrightarrow> t < card R \<and> t + dc + 1 \<le> card R + card (copen bo opost)"

definition cpoint :: "'i set \<Rightarrow> ('i \<Rightarrow> ('r::finite \<Rightarrow> gf3329) cpost) \<Rightarrow> ('k \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> ('k \<Rightarrow> gf3329) cpost)
    \<Rightarrow> 'i \<Rightarrow> 'k \<Rightarrow> gf3329" where
  "cpoint bo opost \<eta> clm i = (if i \<in> copen bo opost then chi \<eta> (cbody (opost i)) else cbody (clm i))"

definition claim_accepted :: "nat \<Rightarrow> 'i set \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> ('r::finite \<Rightarrow> gf3329) cpost) \<Rightarrow> ('r \<Rightarrow> 'u \<Rightarrow> gf3329)
    \<Rightarrow> ('k \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> ('k \<Rightarrow> gf3329) cpost) \<Rightarrow> bool" where
  "claim_accepted t R bo opost claim \<eta> clm \<longleftrightarrow> enough t R bo opost \<and> (\<forall>i\<in>R. \<exists>v. clm i = Val v)
     \<and> claim_ok (R \<union> copen bo opost) claim \<eta> (cpoint bo opost \<eta> clm)"

text \<open>The count behind the guard: of the members that take part at most t are not honest, so
  with \<open>t + dc + 1\<close> points in all, more than \<open>dc\<close> are confirmations of honest members or
  chain openings. Nothing is assumed about honest members that are late.\<close>

lemma opening_quorum:
  fixes R CO Hn :: "'i set"
  assumes en: "t + dc + 1 \<le> card R + card CO" and disj: "R \<inter> CO = {}" and corrupt: "card (R - Hn) \<le> t"
  shows "dc < card ((R \<inter> Hn) \<union> CO)"
proof -
  have "card (R \<inter> Hn \<union> (R - Hn)) = card (R \<inter> Hn) + card (R - Hn)" by (rule card_Un_disjoint) auto
  then have a: "card R = card (R \<inter> Hn) + card (R - Hn)" by (simp only: Int_Diff_Un)
  have b: "card ((R \<inter> Hn) \<union> CO) = card (R \<inter> Hn) + card CO" by (rule card_Un_disjoint) (use disj in auto)
  show ?thesis using a b en corrupt by linarith
qed

theorem claim_accepted_complete:
  fixes Th :: "'r::finite \<Rightarrow> gf3329 poly"
  assumes en: "enough t R bo opost"
    and dT: "\<And>r. degree (Th r) \<le> dc"
    and T: "\<And>i r. i \<in> R \<Longrightarrow> T i r = poly (Th r) (pt i)"
    and post: "\<And>i. i \<in> R \<Longrightarrow> clm i = Val (chi \<eta> (T i))"
    and auth: "\<And>i v r. i \<in> bo \<Longrightarrow> opost i = Val v \<Longrightarrow> v r = poly (Th r) (pt i)"
    and claim: "\<And>r u. claim r u = poly (Th r) (\<beta> u)"
  shows "claim_accepted t R bo opost claim \<eta> clm"
proof -
  let ?CO = "copen bo opost"
  let ?T = "\<lambda>i. if i \<in> ?CO then cbody (opost i) else T i"
  have T': "?T i r = poly (Th r) (pt i)" if "i \<in> R \<union> ?CO" for i r
  proof (cases "i \<in> ?CO")
    case True
    then obtain v where v: "i \<in> bo" "opost i = Val v" by (auto simp add: copen_def)
    show ?thesis using True v(2) auth[OF v, of r] by simp
  next
    case False
    then have "i \<in> R" using that by auto
    then show ?thesis using False T[of i r] by simp
  qed
  have p': "cpoint bo opost \<eta> clm i = chi \<eta> (?T i)" if "i \<in> R \<union> ?CO" for i
  proof (cases "i \<in> ?CO")
    case True
    then show ?thesis by (simp add: cpoint_def)
  next
    case False
    then have "i \<in> R" using that by auto
    then show ?thesis using False post[of i] by (simp add: cpoint_def)
  qed
  have "claim_ok (R \<union> ?CO) claim \<eta> (cpoint bo opost \<eta> clm)"
  proof (rule claim_complete[where T = ?T and Th = Th])
    show "degree (Th r) \<le> dc" for r by (rule dT)
    show "?T i r = poly (Th r) (pt i)" if "i \<in> R \<union> ?CO" for i r using that by (rule T')
    show "cpoint bo opost \<eta> clm i = chi \<eta> (?T i)" if "i \<in> R \<union> ?CO" for i using that by (rule p')
    show "claim r u = poly (Th r) (\<beta> u)" for r u by (rule claim)
  qed
  moreover have "\<forall>i\<in>R. \<exists>v. clm i = Val v" using post by auto
  ultimately show ?thesis using en by (simp add: claim_accepted_def)
qed

text \<open>
  Soundness of \<open>claim_accepted\<close>. \<open>Hn\<close> are the honest members. Assumed: at most t of the
  members that take part are not honest; the honest ones among them hold shares on the row
  polynomials and confirm with the combination of their shares; an authentic opening on the
  chain carries shares on the row polynomials (\<open>authentic_opening_bound\<close>: every one does,
  except with probability \<open>|F|^-K\<close> per corrupted member). The chain openings are posted in
  \<open>OSend\<close> and the king's rows in \<open>KingPost\<close>, both before the claim coin; the other members
  post after it. A claim that is wrong in one place is taken with probability at most
  \<open>|F|^-K\<close>, however many honest members are late.
\<close>

theorem claim_accepted_sound:
  fixes Th :: "'r::finite \<Rightarrow> gf3329 poly"
    and clm :: "('k::finite \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> 'i \<Rightarrow> ('k \<Rightarrow> gf3329) cpost"
  assumes disj: "R \<inter> bo = {}"
    and corrupt: "card (R - Hn) \<le> t"
    and dT: "\<And>r. degree (Th r) \<le> dc"
    and T: "\<And>i r. i \<in> R \<inter> Hn \<Longrightarrow> T i r = poly (Th r) (pt i)"
    and hon: "\<And>\<eta> i. i \<in> R \<inter> Hn \<Longrightarrow> clm \<eta> i = Val (chi \<eta> (T i))"
    and auth: "\<And>i v r. i \<in> bo \<Longrightarrow> opost i = Val v \<Longrightarrow> v r = poly (Th r) (pt i)"
    and bad: "claim r0 u0 \<noteq> poly (Th r0) (\<beta> u0)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set)))
           {\<eta>. claim_accepted t R bo opost claim \<eta> (clm \<eta>)}
         \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
proof (cases "enough t R bo opost")
  case False
  then have "{\<eta>. claim_accepted t R bo opost claim \<eta> (clm \<eta>)} = {}" by (simp add: claim_accepted_def)
  then show ?thesis by simp
next
  case True
  let ?CO = "copen bo opost"
  let ?H = "(R \<inter> Hn) \<union> ?CO"
  let ?T = "\<lambda>i. if i \<in> ?CO then cbody (opost i) else T i"
  let ?post = "\<lambda>\<eta>. cpoint bo opost \<eta> (clm \<eta>)"
  let ?M = "measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'r \<Rightarrow> gf3329) set))"
  have d: "R \<inter> ?CO = {}" using disj by (auto simp add: copen_def)
  have q: "t + dc + 1 \<le> card R + card ?CO" using True by (simp add: enough_def)
  have big: "dc < card ?H" by (rule opening_quorum[OF q d corrupt])
  have sub: "?H \<subseteq> R \<union> ?CO" by auto
  have T': "?T i r = poly (Th r) (pt i)" if "i \<in> ?H" for i r
  proof (cases "i \<in> ?CO")
    case True
    then obtain v where v: "i \<in> bo" "opost i = Val v" by (auto simp add: copen_def)
    show ?thesis using True v(2) auth[OF v, of r] by simp
  next
    case False
    then have "i \<in> R \<inter> Hn" using that by auto
    then show ?thesis using False T[of i r] by simp
  qed
  have hon': "?post \<eta> i = chi \<eta> (?T i)" if "i \<in> ?H" for \<eta> i
  proof (cases "i \<in> ?CO")
    case True
    then show ?thesis by (simp add: cpoint_def)
  next
    case False
    then have "i \<in> R \<inter> Hn" using that by auto
    then have "clm \<eta> i = Val (chi \<eta> (T i))" by (rule hon)
    then show ?thesis using False by (simp add: cpoint_def)
  qed
  have "measure ?M {\<eta>. claim_accepted t R bo opost claim \<eta> (clm \<eta>)}
      \<le> measure ?M {\<eta>. claim_ok (R \<union> ?CO) claim \<eta> (?post \<eta>)}"
    by (rule measure_spmf.finite_measure_mono) (auto simp add: claim_accepted_def)
  also have "\<dots> \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
  proof (rule claim_sound[where H = ?H and T = ?T and Th = Th and post = ?post and ?r0.0 = r0 and ?u0.0 = u0])
    show "?H \<subseteq> R \<union> ?CO" by (rule sub)
    show "dc < card ?H" by (rule big)
    show "degree (Th r) \<le> dc" for r by (rule dT)
    show "?T i r = poly (Th r) (pt i)" if "i \<in> ?H" for i r using that by (rule T')
    show "?post \<eta> i = chi \<eta> (?T i)" if "i \<in> ?H" for \<eta> i using that by (rule hon')
    show "claim r0 u0 \<noteq> poly (Th r0) (\<beta> u0)" by (rule bad)
  qed
  finally show ?thesis .
qed

subsection \<open>The fallback: openings on the chain\<close>

text \<open>
  \<open>chain_open\<close>, on a chain in which the round \<open>ChainOpen\<close> is final. What the chain shows per
  member, in the form the function reads it:
  \<^item> \<open>opost i\<close>: its opening post (of \<open>OSend\<close> for a member of \<open>bo\<close>, of \<open>ChainOpen\<close> for the
    others): authentic with its shares, a post that is not an authentic opening, or nothing;
  \<^item> \<open>coin\<close>: the claim coin, or the members whose reveal does not open their commitment and
    those whose reveal is missing (\<open>CoinFault\<close>);
  \<^item> \<open>clm i\<close>: its claim-check post: a value, a post that is not one, or nothing;
  \<^item> \<open>kpost\<close>: the king's post: rows, a post that is not rows of the right shape, or nothing.
  \<open>ml\<close> lists the members in the order of the plan; the first \<open>dc + 1\<close> authentic openings
  give the rows. If not enough members took part (\<open>enough\<close> is false), the rounds of the claim
  were not run: nobody is judged for them, and the members that are not benched and stayed
  out are benched for later openings.
\<close>

definition valid :: "'i list \<Rightarrow> ('i \<Rightarrow> ('r \<Rightarrow> gf3329) cpost) \<Rightarrow> 'i list" where
  "valid ml opost = filter (\<lambda>i. \<exists>t. opost i = Val t) ml"

definition chain_open :: "'i list \<Rightarrow> nat \<Rightarrow> 'i set \<Rightarrow> 'i set \<Rightarrow> 'i set \<Rightarrow> 'i \<Rightarrow> ('i \<Rightarrow> ('r::finite \<Rightarrow> gf3329) cpost)
    \<Rightarrow> ('i set \<times> 'i set) + ('k \<Rightarrow> 'r \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> ('k \<Rightarrow> gf3329) cpost) \<Rightarrow> ('r \<Rightarrow> 'u \<Rightarrow> gf3329) cpost
    \<Rightarrow> (('r \<Rightarrow> 'u \<Rightarrow> gf3329) \<times> 'i set \<times> 'i set \<times> 'i set) option" where
  "chain_open ml t R benched bo king opost coin clm kpost =
    (let vl = valid ml opost in
     if length vl < dc + 1 then None else
     let tr = kingrows (set (take (dc + 1) vl)) (\<lambda>i. cbody (opost i));
         s0 = {i. opost i = Junk};
         a0 = (- R - bo) \<union> {i. opost i = Silent}
     in if \<not> enough t R bo opost then Some (tr, s0, a0 - s0, ((s0 \<union> a0) \<inter> R) \<union> (- benched - R)) else
     let s1 = (case coin of Inl (wrong, missing) \<Rightarrow> wrong
               | Inr \<eta> \<Rightarrow> {j \<in> set vl \<inter> R. clm j \<noteq> Val (chi \<eta> (cbody (opost j))) \<and> clm j \<noteq> Silent});
         a1 = (case coin of Inl (wrong, missing) \<Rightarrow> missing
               | Inr \<eta> \<Rightarrow> {j \<in> set vl \<inter> R. clm j = Silent});
         s2 = (if kpost = Val tr \<or> kpost = Silent then {} else {king});
         a2 = (if kpost = Silent then {king} else {});
         slashed = s0 \<union> s1 \<union> s2;
         absent = (a0 \<union> a1 \<union> a2) - slashed
     in Some (tr, slashed, absent, (slashed \<union> absent) \<inter> R))"

text \<open>With \<open>dc + 1\<close> authentic openings on the chain whose shares are on the row polynomials,
  the fallback returns the slot values of the rows; with fewer it returns nothing.\<close>

theorem chain_open_value:
  fixes Th :: "'r::finite \<Rightarrow> gf3329 poly"
  assumes ml: "distinct ml"
    and openings: "dc + 1 \<le> length (valid ml opost)"
    and dT: "\<And>r. degree (Th r) \<le> dc"
    and on: "\<And>i v r. opost i = Val v \<Longrightarrow> v r = poly (Th r) (pt i)"
  shows "\<exists>sl ab bn. chain_open ml t R benched bo king opost coin clm kpost = Some ((\<lambda>r u. poly (Th r) (\<beta> u)), sl, ab, bn)"
proof -
  let ?vl = "valid ml opost"
  let ?V = "set (take (dc + 1) ?vl)"
  have d: "distinct (take (dc + 1) ?vl)" using ml by (simp add: valid_def)
  have cV: "card ?V = dc + 1" using distinct_card[OF d] openings by simp
  have onV: "cbody (opost i) r = poly (Th r) (pt i)" if "i \<in> ?V" for i r
  proof -
    have "i \<in> set ?vl" using that by (rule in_set_takeD)
    then obtain v where v: "opost i = Val v" by (auto simp add: valid_def)
    show ?thesis using on[OF v, of r] v by simp
  qed
  have "kingrows ?V (\<lambda>i. cbody (opost i)) r u = poly (Th r) (\<beta> u)" for r u
    by (rule king_post_correct[where T = "\<lambda>i. cbody (opost i)" and Th = Th, OF cV dT]) (rule onV)
  then have kr: "kingrows ?V (\<lambda>i. cbody (opost i)) = (\<lambda>r u. poly (Th r) (\<beta> u))" by (intro ext)
  show ?thesis using openings kr by (auto simp add: chain_open_def Let_def)
qed

lemma chain_open_needs_openings:
  "length (valid ml opost) < dc + 1 \<Longrightarrow> chain_open ml t R benched bo king opost coin clm kpost = None"
  by (simp add: chain_open_def Let_def)

text \<open>
  A member i that did what the honest program does is not listed as slashed: its opening, if
  it is on the chain, is authentic; its coin reveal, if any, opens its commitment; its
  claim-check post, if any, is the combination of the shares in its opening; and if it is the
  king, its post, if any, is the rows the fallback computes (an honest king interpolates
  authentic openings, and all of those are on the row polynomials except with the probability
  of \<open>authentic_opening_bound\<close>). A post that did not reach the chain makes it absent.
\<close>

theorem chain_open_spares_honest:
  assumes res: "chain_open ml t R benched bo king opost coin clm kpost = Some (tr, slashed, absent, bn)"
    and op: "opost i \<noteq> Junk"
    and cn: "\<And>wrong missing. coin = Inl (wrong, missing) \<Longrightarrow> i \<notin> wrong"
    and cl: "\<And>\<eta>. coin = Inr \<eta> \<Longrightarrow> clm i = Val (chi \<eta> (cbody (opost i))) \<or> clm i = Silent"
    and kg: "i = king \<Longrightarrow> kpost = Val tr \<or> kpost = Silent"
  shows "i \<notin> slashed"
proof -
  let ?vl = "valid ml opost"
  have n: "\<not> length ?vl < dc + 1" using res by (auto simp add: chain_open_def Let_def split: if_split_asm)
  let ?tr = "kingrows (set (take (dc + 1) ?vl)) (\<lambda>i. cbody (opost i))"
  have r: "tr = ?tr" using res n by (auto simp add: chain_open_def Let_def split: if_split_asm)
  show ?thesis
  proof (cases "enough t R bo opost")
    case False
    then have "slashed = {i. opost i = Junk}" using res n by (auto simp add: chain_open_def Let_def)
    then show ?thesis using op by simp
  next
    case True
    then have s: "slashed = {i. opost i = Junk}
        \<union> (case coin of Inl (wrong, missing) \<Rightarrow> wrong
            | Inr \<eta> \<Rightarrow> {j \<in> set ?vl \<inter> R. clm j \<noteq> Val (chi \<eta> (cbody (opost j))) \<and> clm j \<noteq> Silent})
        \<union> (if kpost = Val ?tr \<or> kpost = Silent then {} else {king})"
      using res n by (auto simp add: chain_open_def Let_def)
    show ?thesis
    proof (cases coin)
      case (Inl a)
      obtain wrong missing where a: "a = (wrong, missing)" by (cases a)
      show ?thesis using op cn[of wrong missing] kg Inl a r by (auto simp add: s)
    next
      case (Inr \<eta>)
      show ?thesis using op cl[OF Inr] kg Inr r by (auto simp add: s)
    qed
  qed
qed

text \<open>Who is benched for later openings. If enough took part: the members that took part and
  are then listed as slashed or absent, and nobody else, so a member that was late is not
  benched. If too few took part: those, and every member that is not benched already and
  stayed out, late honest members included.\<close>

theorem chain_open_benched:
  assumes res: "chain_open ml t R benched bo king opost coin clm kpost = Some (tr, slashed, absent, bn)"
  shows "slashed \<inter> absent = {}"
    and "enough t R bo opost \<Longrightarrow> bn = (slashed \<union> absent) \<inter> R"
    and "\<not> enough t R bo opost \<Longrightarrow> bn = ((slashed \<union> absent) \<inter> R) \<union> (- benched - R)"
proof -
  have n: "\<not> length (valid ml opost) < dc + 1" using res by (auto simp add: chain_open_def Let_def split: if_split_asm)
  show "slashed \<inter> absent = {}"
    using res n by (cases "enough t R bo opost") (auto simp add: chain_open_def Let_def)
  show "bn = (slashed \<union> absent) \<inter> R" if "enough t R bo opost"
    using res n that by (auto simp add: chain_open_def Let_def)
  show "bn = ((slashed \<union> absent) \<inter> R) \<union> (- benched - R)" if "\<not> enough t R bo opost"
    using res n that by (auto simp add: chain_open_def Let_def)
qed

text \<open>A member that took part and whose posts are all on the chain and right is not benched,
  whether or not enough took part.\<close>

theorem chain_open_present_not_benched:
  assumes res: "chain_open ml t R benched bo king opost coin clm kpost = Some (tr, slashed, absent, bn)"
    and part: "i \<in> R"
    and op: "opost i = Val v"
    and cn: "\<And>wrong missing. coin = Inl (wrong, missing) \<Longrightarrow> i \<notin> wrong \<and> i \<notin> missing"
    and cl: "\<And>\<eta>. coin = Inr \<eta> \<Longrightarrow> clm i = Val (chi \<eta> v)"
    and kg: "i = king \<Longrightarrow> kpost = Val tr"
  shows "i \<notin> bn"
proof -
  let ?vl = "valid ml opost"
  have n: "\<not> length ?vl < dc + 1" using res by (auto simp add: chain_open_def Let_def split: if_split_asm)
  let ?tr = "kingrows (set (take (dc + 1) ?vl)) (\<lambda>i. cbody (opost i))"
  have r: "tr = ?tr" using res n by (auto simp add: chain_open_def Let_def split: if_split_asm)
  show ?thesis
  proof (cases "enough t R bo opost")
    case False
    then have "bn = (({i. opost i = Junk} \<union> ((- R - bo) \<union> {i. opost i = Silent})) \<inter> R) \<union> (- benched - R)"
      using res n by (auto simp add: chain_open_def Let_def)
    then show ?thesis using part op by auto
  next
    case True
    let ?s0 = "{i. opost i = Junk}"
    let ?a0 = "(- R - bo) \<union> {i. opost i = Silent}"
    let ?s1 = "(case coin of Inl (wrong, missing) \<Rightarrow> wrong
            | Inr \<eta> \<Rightarrow> {j \<in> set ?vl \<inter> R. clm j \<noteq> Val (chi \<eta> (cbody (opost j))) \<and> clm j \<noteq> Silent})"
    let ?a1 = "(case coin of Inl (wrong, missing) \<Rightarrow> missing | Inr \<eta> \<Rightarrow> {j \<in> set ?vl \<inter> R. clm j = Silent})"
    let ?s2 = "(if kpost = Val ?tr \<or> kpost = Silent then {} else {king})"
    let ?a2 = "(if kpost = Silent then {king} else {})"
    have b: "bn \<subseteq> ?s0 \<union> ?s1 \<union> ?s2 \<union> (?a0 \<union> ?a1 \<union> ?a2)"
      using res n True by (auto simp add: chain_open_def Let_def split: if_split_asm)
    have 0: "i \<notin> ?s0" "i \<notin> ?a0" using part op by auto
    have 2: "i \<notin> ?s2" "i \<notin> ?a2" using kg r by (auto split: if_split_asm)
    have 1: "i \<notin> ?s1 \<and> i \<notin> ?a1"
    proof (cases coin)
      case (Inl a)
      obtain wrong missing where a: "a = (wrong, missing)" by (cases a)
      show ?thesis using cn[of wrong missing] Inl a by simp
    next
      case (Inr \<eta>)
      show ?thesis using cl[OF Inr] op Inr by simp
    qed
    show ?thesis using b 0 1 2 by blast
  qed
qed

theorem chain_open_stayed_out_benched:
  assumes res: "chain_open ml t R benched bo king opost coin clm kpost = Some (tr, slashed, absent, bn)"
    and few: "\<not> enough t R bo opost" and out: "i \<notin> R" and nb: "i \<notin> benched"
  shows "i \<in> bn"
  using chain_open_benched(3)[OF res few] out nb by simp

theorem chain_open_late_not_benched:
  assumes res: "chain_open ml t R benched bo king opost coin clm kpost = Some (tr, slashed, absent, bn)"
    and en: "enough t R bo opost" and out: "i \<notin> R"
  shows "i \<notin> bn"
  using chain_open_benched(2)[OF res en] out by simp

end

section \<open>An instance\<close>

text \<open>Two members at the points 1 and 2, two slots at 0 and -1 (\<open>slot_points 2\<close>), rows of
  degree 1.\<close>

lemma gf_two_ne_one: "(2 :: gf3329) \<noteq> 1"
proof
  assume "(2 :: gf3329) = 1"
  then have "(1 :: gf3329) + 1 = 1 + 0" by simp
  then have "(1 :: gf3329) = 0" by (simp only: add_left_cancel)
  then show False by simp
qed

interpretation toy_open: packed_open "\<lambda>i :: bool. if i then 2 else 1" "\<lambda>u :: bool. if u then - 1 else 0" 1
  by unfold_locales (auto simp add: inj_on_def gf_two_ne_one gf_two_ne_one[symmetric] split: if_split_asm)

end
