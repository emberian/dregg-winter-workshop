theory Wire_Active
  imports Wire_Errors Core_Active
begin

text \<open>
  From the messages of deviating members to the two kinds of deviation of \<open>Active_Checks\<close>.

  \<^bold>\<open>Deal round\<close> (\<open>Party::deal\<close>, \<open>Party::receive_deals\<close>). \<open>Wire_Errors\<close> reads the rows that the
  members compute from arbitrary messages of the dealers in \<open>A0\<close> as the rows extracted from the
  other dealers plus the error \<open>werr\<close>. Here, for a position p:
  \<^item> \<open>won A0 msg p\<close>: the error at p, on the members outside \<open>A0\<close>, is on a polynomial of degree d.
    Then (\<open>wire_valid_rows\<close>) every member outside \<open>A0\<close> holds, at p, its share of the row of the
    honest dealing \<open>wsh A0 msg qs\<close>. That dealing has the sharings of the dealers in \<open>A0\<close> as they
    are on their tapes (\<open>wsh_A0\<close>) and moves the sharings of the other dealers by a translation
    that depends on the messages and on the tapes of \<open>A0\<close> only (\<open>wsh_inbox\<close>); for fixed
    messages it preserves the distribution of the dealing (\<open>wsh_measure\<close>). These are the
    hypotheses \<open>sh_inv\<close>, \<open>pre_sh\<close>, \<open>act_inj\<close> of \<open>active_checks\<close> for the tape \<open>dmu\<close>, with the
    messages as the deviation: a deviation that is on degree at every position is a choice of
    the deviating dealers' inputs.
  \<^item> otherwise (\<open>wire_invalid_caught\<close>): the first check value as \<open>Party::check\<close> computes it from
    the rows (one blind row per challenge coordinate, plus the combination of the checked
    rows), on the members outside \<open>A0\<close>, is on a polynomial of degree d with probability at most
    \<open>1 / 3329 ^ K\<close> over the challenge, whatever the dealing is. This is hypothesis \<open>sound\<close>.
  \<open>late_dealers_dealt_honestly\<close>: counting among the deviating dealers one that sent the shares
  of its tape changes no row. A member corrupted after the deal round has dealt honestly.

  \<^bold>\<open>Square and announce rounds\<close> (\<open>Party::squares\<close>, \<open>Party::announce\<close>). A member p of the
  collector's basis sends \<open>lag0 p * x_p * x_p + z_p\<close>, where \<open>lag0\<close> is its Lagrange coefficient
  at 0 over the basis and \<open>z_p\<close> the sum, over the other basis members q, of the value of the
  mask stream of the pair, added by the member with the smaller index and subtracted by the
  other (\<open>zmask\<close>). The collector posts the sum of what it received, and takes 0 for a message
  that is missing or malformed. \<open>announce_is_square_plus_error\<close>: for shares on a polynomial X
  of degree d and a basis of more than 2d members, the announced value is \<open>X(0) * X(0)\<close> plus
  the sum, over the deviating basis members, of what they sent minus what the program sends.
  That sum is \<open>yerr\<close> of \<open>Core_Active\<close> (for a deviating collector, \<open>yerr\<close> is what it posts minus
  \<open>X(0) * X(0)\<close>), and \<open>c3_posts_pass_iff\<close> is stated with the announced square in this form.
  The masks are the code's pair streams; no dealt mask O occurs.

  \<^bold>\<open>Check round\<close>: \<open>c1_accept_only_if\<close>, \<open>c3_accept_only_if\<close>, \<open>accepted_only_if_apass\<close> of
  \<open>Core_Active\<close>.

  \<^bold>\<open>A set that grows after the challenge\<close>. The members that bind a check are those honest
  when the check values are posted. If members can be corrupted after the challenge is public
  and before they post, the set of binding positions is chosen with the challenge in view.
  \<open>c1_error_caught_later_sets\<close>: for errors fixed before the challenge and a finite family of
  candidate sets of honest positions, the probability that for some set of the family the
  errors are off degree on it and the check passes on it is at most the size of the family
  times \<open>1 / |F| ^ K\<close>. \<open>late_corruption_second_shot\<close> shows that a factor is needed: with two
  rows wrong at one honest position each, corrupting one of the two positions after the
  challenge passes whenever the challenge of the other row vanishes, for either choice.
\<close>

section \<open>Tools\<close>

lemma poly_upto:
  fixes p :: "'f::field poly"
  assumes "degree p \<le> m"
  shows "poly p x = (\<Sum>l<Suc m. coeff p l * x ^ l)"
proof -
  have "poly p x = (\<Sum>l\<le>degree p. coeff p l * x ^ l)" by (rule poly_altdef)
  also have "\<dots> = (\<Sum>l<Suc m. coeff p l * x ^ l)"
    by (rule sum.mono_neutral_left) (use assms in \<open>auto simp add: coeff_eq_0\<close>)
  finally show ?thesis .
qed

lemma layers_poly:
  fixes a :: "nat \<Rightarrow> 'f::field"
  shows "degree (\<Sum>l<Suc m. monom (a l) l) \<le> m"
    and "poly (\<Sum>l<Suc m. monom (a l) l) x = (\<Sum>l<Suc m. a l * x ^ l)"
proof -
  show "degree (\<Sum>l<Suc m. monom (a l) l) \<le> m"
  proof (rule degree_sum_le)
    show "finite {..<Suc m}" by simp
    fix l assume "l \<in> {..<Suc m}"
    then show "degree (monom (a l) l) \<le> m" using degree_monom_le[of "a l" l] by simp
  qed
  show "poly (\<Sum>l<Suc m. monom (a l) l) x = (\<Sum>l<Suc m. a l * x ^ l)"
    by (simp add: poly_sum poly_monom del: sum.lessThan_Suc)
qed

lemma measure_family_bound:
  fixes p :: "'a spmf"
  assumes fin: "finite I" and each: "\<And>i. i \<in> I \<Longrightarrow> measure (measure_spmf p) {x. P i x} \<le> e"
  shows "measure (measure_spmf p) {x. \<exists>i\<in>I. P i x} \<le> real (card I) * e"
proof -
  have s: "{x. \<exists>i\<in>I. P i x} = (\<Union>i\<in>I. {x. P i x})" by auto
  have "measure (measure_spmf p) {x. \<exists>i\<in>I. P i x} = measure (measure_spmf p) (\<Union>i\<in>I. {x. P i x})"
    by (simp only: s)
  also have "\<dots> \<le> (\<Sum>i\<in>I. measure (measure_spmf p) {x. P i x})"
    by (rule measure_spmf.finite_measure_subadditive_finite[OF fin]) simp
  also have "\<dots> \<le> (\<Sum>i\<in>I. e)" by (rule sum_mono) (rule each)
  also have "\<dots> = real (card I) * e" by simp
  finally show ?thesis .
qed

section \<open>Lagrange coefficients at 0, and masks that cancel\<close>

definition lag0 :: "(nat \<Rightarrow> 'f::field) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> 'f" where
  "lag0 pt Bs p = (\<Prod>q\<in>Bs - {p}. inverse (pt p - pt q) * (0 - pt q))"

lemma lagrange_at_zero:
  fixes pt :: "nat \<Rightarrow> 'f::field" and f :: "'f poly"
  assumes fin: "finite Bs" and inj: "inj_on pt Bs" and deg: "degree f < card Bs"
  shows "(\<Sum>p\<in>Bs. lag0 pt Bs p * poly f (pt p)) = poly f 0"
proof -
  define N where "N p = (\<Prod>q\<in>Bs - {p}. smult (inverse (pt p - pt q)) [:- pt q, 1:])" for p
  define L where "L = (\<Sum>p\<in>Bs. smult (poly f (pt p)) (N p))"
  have Nx: "poly (N p) x = (\<Prod>q\<in>Bs - {p}. inverse (pt p - pt q) * (x - pt q))" for p x
    unfolding N_def poly_prod by (rule prod.cong[OF refl]) (simp add: algebra_simps)
  have dN: "degree (N p) \<le> card Bs - 1" if p: "p \<in> Bs" for p
  proof -
    have "degree (N p) \<le> (\<Sum>q\<in>Bs - {p}. (degree \<circ> (\<lambda>q. smult (inverse (pt p - pt q)) [:- pt q, 1:])) q)"
      unfolding N_def by (rule degree_prod_sum_le) (use fin in simp)
    also have "\<dots> \<le> (\<Sum>q\<in>Bs - {p}. 1)" by (rule sum_mono) simp
    also have "\<dots> = card Bs - 1" using p fin by (simp add: card_Diff_singleton_if)
    finally show ?thesis .
  qed
  have Nat: "poly (N p) (pt p') = (if p' = p then 1 else 0)" if p: "p \<in> Bs" and p': "p' \<in> Bs" for p p'
  proof (cases "p' = p")
    case True
    have "(\<Prod>q\<in>Bs - {p}. inverse (pt p - pt q) * (pt p - pt q)) = (\<Prod>q\<in>Bs - {p}. 1)"
    proof (rule prod.cong[OF refl])
      fix q assume "q \<in> Bs - {p}"
      then have "pt p \<noteq> pt q" using inj p by (auto simp add: inj_on_def)
      then show "inverse (pt p - pt q) * (pt p - pt q) = 1" by simp
    qed
    then show ?thesis using True by (simp add: Nx)
  next
    case False
    have "p' \<in> Bs - {p}" using p' False by simp
    moreover have "inverse (pt p - pt p') * (pt p' - pt p') = 0" by simp
    ultimately have "\<exists>q\<in>Bs - {p}. inverse (pt p - pt q) * (pt p' - pt q) = 0" by blast
    moreover have fd: "finite (Bs - {p})" using fin by simp
    ultimately have "(\<Prod>q\<in>Bs - {p}. inverse (pt p - pt q) * (pt p' - pt q)) = 0"
      using prod_zero_iff[OF fd, of "\<lambda>q. inverse (pt p - pt q) * (pt p' - pt q)"] by blast
    then show ?thesis using False by (simp add: Nx)
  qed
  have dL: "degree L \<le> card Bs - 1"
    unfolding L_def
  proof (rule degree_sum_le[OF fin])
    fix p assume "p \<in> Bs"
    then show "degree (smult (poly f (pt p)) (N p)) \<le> card Bs - 1"
      using degree_smult_le[of "poly f (pt p)" "N p"] dN[of p] by simp
  qed
  have Lat: "poly L (pt p') = poly f (pt p')" if p': "p' \<in> Bs" for p'
  proof -
    have "poly L (pt p') = (\<Sum>p\<in>Bs. if p' = p then poly f (pt p) else 0)"
      unfolding L_def poly_sum by (rule sum.cong[OF refl]) (simp add: Nat[OF _ p'])
    also have "\<dots> = poly f (pt p')" using fin p' by simp
    finally show ?thesis .
  qed
  have Lf: "L = f"
  proof (rule poly_eq_on[OF fin inj, where k = "card Bs - 1"])
    show "card Bs - 1 < card Bs" using deg by simp
    show "degree L \<le> card Bs - 1" by (rule dL)
    show "degree f \<le> card Bs - 1" using deg by simp
    show "poly L (pt i) = poly f (pt i)" if "i \<in> Bs" for i using that by (rule Lat)
  qed
  have "poly L 0 = (\<Sum>p\<in>Bs. poly f (pt p) * (\<Prod>q\<in>Bs - {p}. inverse (pt p - pt q) * (0 - pt q)))"
    unfolding L_def poly_sum by (rule sum.cong[OF refl]) (simp only: poly_smult Nx)
  also have "\<dots> = (\<Sum>p\<in>Bs. lag0 pt Bs p * poly f (pt p))"
    by (rule sum.cong[OF refl]) (simp only: lag0_def mult.commute)
  finally show ?thesis by (simp only: Lf)
qed

text \<open>The share of an additive sharing of zero over the basis that member p adds to its
  square message: \<open>ms p q\<close> is the value of the mask stream of the pair \<open>{p, q}\<close> for the row.\<close>

definition zmask :: "(nat \<Rightarrow> nat \<Rightarrow> gf3329) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> gf3329" where
  "zmask ms Bs p = (\<Sum>q\<in>Bs - {p}. if p < q then ms p q else - ms p q)"

lemma pair_masks_cancel:
  fixes ms :: "nat \<Rightarrow> nat \<Rightarrow> gf3329"
  assumes fin: "finite Bs" and sym: "\<And>a b. ms a b = ms b a"
  shows "(\<Sum>p\<in>Bs. zmask ms Bs p) = 0"
proof -
  define g where "g p q = (if q = p then 0 else if p < q then ms p q else - ms p q)" for p q
  define T where "T = (\<Sum>p\<in>Bs. \<Sum>q\<in>Bs. g p q)"
  have anti: "g p q = - g q p" for p q
  proof (cases "p = q")
    case True then show ?thesis by (simp add: g_def)
  next
    case False
    then consider "p < q" | "q < p" by (meson linorder_neqE_nat)
    then show ?thesis
    proof cases
      case 1 then show ?thesis using False by (simp add: g_def sym[of q p])
    next
      case 2 then show ?thesis using False by (simp add: g_def sym[of q p])
    qed
  qed
  have "T = (\<Sum>q\<in>Bs. \<Sum>p\<in>Bs. g p q)" unfolding T_def by (rule sum.swap)
  also have "\<dots> = (\<Sum>q\<in>Bs. \<Sum>p\<in>Bs. - g q p)" by (intro sum.cong refl) (rule anti)
  also have "\<dots> = - T" by (simp add: T_def sum_negf)
  finally have e: "T = - T" .
  have "T + T = T + (- T)" by (rule arg_cong[where f = "\<lambda>x. T + x", OF e])
  also have "\<dots> = 0" by (rule add.right_inverse)
  finally have tt: "T + T = 0" .
  have "2 * T = T + T" by (rule mult_2)
  then have "2 * T = 0" by (simp only: tt)
  then have "2 = (0 :: gf3329) \<or> T = 0" by (simp only: mult_eq_0_iff)
  with gf_two_nz have T0: "T = 0" by blast
  have "(\<Sum>p\<in>Bs. zmask ms Bs p) = T"
    unfolding T_def
  proof (rule sum.cong[OF refl])
    fix p assume p: "p \<in> Bs"
    have "(\<Sum>q\<in>Bs. g p q) = (\<Sum>q\<in>Bs - {p}. g p q)"
      by (rule sum.mono_neutral_right) (use fin in \<open>auto simp add: g_def\<close>)
    also have "\<dots> = zmask ms Bs p"
      unfolding zmask_def by (rule sum.cong[OF refl]) (simp add: g_def)
    finally show "zmask ms Bs p = (\<Sum>q\<in>Bs. g p q)" by simp
  qed
  with T0 show ?thesis by simp
qed

section \<open>The square and announce rounds as coded\<close>

text \<open>What basis member p sends the collector for one row (\<open>Party::squares\<close>), from its share
  \<open>x p\<close> of the row.\<close>

definition sqmsg :: "(nat \<Rightarrow> gf3329) \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> gf3329) \<Rightarrow> (nat \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> gf3329" where
  "sqmsg pt Bs ms x p = lag0 pt Bs p * (x p * x p) + zmask ms Bs p"

text \<open>What the collector posts (\<open>Party::announce\<close>): the sum over its basis of what it received.
  A member of \<open>Dv\<close> sends \<open>m p\<close> (\<open>None\<close>: nothing, or a body of the wrong length, for which the
  collector adds nothing and raises its complaint flag); another member sends \<open>hs p\<close>.\<close>

definition announced :: "nat set \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> gf3329 option) \<Rightarrow> (nat \<Rightarrow> gf3329) \<Rightarrow> gf3329" where
  "announced Bs Dv m hs = (\<Sum>p\<in>Bs. if p \<in> Dv then (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) else hs p)"

theorem announce_is_square_plus_error:
  fixes X :: "gf3329 poly" and pt :: "nat \<Rightarrow> gf3329"
  assumes fin: "finite Bs" and inj: "inj_on pt Bs" and c: "2 * d < card Bs" and dX: "degree X \<le> d"
    and sym: "\<And>a b. ms a b = ms b a"
  shows "announced Bs Dv m (sqmsg pt Bs ms (\<lambda>p. poly X (pt p)))
       = poly X 0 * poly X 0
         + (\<Sum>p\<in>Bs \<inter> Dv. (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - sqmsg pt Bs ms (\<lambda>p. poly X (pt p)) p)"
proof -
  define h where "h = sqmsg pt Bs ms (\<lambda>p. poly X (pt p))"
  have hon: "(\<Sum>p\<in>Bs. h p) = poly X 0 * poly X 0"
  proof -
    have "degree (X * X) \<le> 2 * d" using degree_mult_le[of X X] dX by simp
    then have dq: "degree (X * X) < card Bs" using c by simp
    have "(\<Sum>p\<in>Bs. h p) = (\<Sum>p\<in>Bs. lag0 pt Bs p * poly (X * X) (pt p)) + (\<Sum>p\<in>Bs. zmask ms Bs p)"
      by (simp add: h_def sqmsg_def sum.distrib)
    also have "\<dots> = poly (X * X) 0 + 0"
      by (simp only: lagrange_at_zero[OF fin inj dq] pair_masks_cancel[OF fin sym])
    finally show ?thesis by simp
  qed
  have e1: "announced Bs Dv m h = (\<Sum>p\<in>Bs. h p + (if p \<in> Dv then (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - h p else 0))"
    unfolding announced_def by (rule sum.cong[OF refl]) simp
  have e2: "(\<Sum>p\<in>Bs. h p + (if p \<in> Dv then (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - h p else 0))
      = (\<Sum>p\<in>Bs. h p) + (\<Sum>p\<in>Bs. if p \<in> Dv then (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - h p else 0)"
    by (rule sum.distrib)
  have e3: "(\<Sum>p\<in>Bs. if p \<in> Dv then (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - h p else 0)
      = (\<Sum>p\<in>Bs \<inter> Dv. (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - h p)"
    by (rule sum.inter_restrict[OF fin, symmetric])
  show ?thesis unfolding h_def[symmetric] by (simp only: e1 e2 e3 hon)
qed

text \<open>A basis member that sent what the program sends adds no error, whether or not it is
  counted among the deviating ones: a member corrupted after the square round.\<close>

corollary announce_no_error:
  fixes X :: "gf3329 poly" and pt :: "nat \<Rightarrow> gf3329"
  assumes "finite Bs" "inj_on pt Bs" "2 * d < card Bs" "degree X \<le> d" "\<And>a b. ms a b = ms b a"
    and hon: "\<And>p. p \<in> Bs \<inter> Dv \<Longrightarrow> m p = Some (sqmsg pt Bs ms (\<lambda>p. poly X (pt p)) p)"
  shows "announced Bs Dv m (sqmsg pt Bs ms (\<lambda>p. poly X (pt p))) = poly X 0 * poly X 0"
proof -
  have "(\<Sum>p\<in>Bs \<inter> Dv. (case m p of Some v \<Rightarrow> v | None \<Rightarrow> 0) - sqmsg pt Bs ms (\<lambda>p. poly X (pt p)) p)
      = (\<Sum>p\<in>Bs \<inter> Dv. 0)"
    by (rule sum.cong[OF refl]) (simp add: hon)
  then show ?thesis by (simp add: announce_is_square_plus_error[OF assms(1-5)])
qed

section \<open>The first check when the binding set is chosen after the challenge\<close>

theorem c1_error_caught_later_sets:
  fixes X :: "'b::finite \<Rightarrow> 'f::{field,finite} poly" and B :: "'k::finite \<Rightarrow> 'f poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> 'f" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> 'f" and \<H> :: "'i set set"
  assumes dX: "\<And>b. degree (X b) \<le> k" and dB: "\<And>c. degree (B c) \<le> k" and fin: "finite \<H>"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<exists>H\<in>\<H>. (\<exists>b0. err b0 \<notin> deg_on k H pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i))) \<in> deg_on k H pt)}
         \<le> real (card \<H>) * (1 / real (CARD('f) ^ CARD('k)))"
proof (rule measure_family_bound[OF fin])
  fix H assume "H \<in> \<H>"
  let ?U = "measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set))"
  show "measure ?U {\<gamma>. (\<exists>b0. err b0 \<notin> deg_on k H pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i))) \<in> deg_on k H pt)}
         \<le> 1 / real (CARD('f) ^ CARD('k))"
  proof (cases "\<exists>b0. err b0 \<notin> deg_on k H pt")
    case True
    then obtain b0 where "err b0 \<notin> deg_on k H pt" ..
    then have "measure ?U {\<gamma>. \<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i))) \<in> deg_on k H pt}
        \<le> 1 / real (CARD('f) ^ CARD('k))"
      by (rule c1_error_caught[OF dX dB])
    then show ?thesis using True by simp
  next
    case False
    then show ?thesis by simp
  qed
qed

lemma unit_off_degree:
  fixes pt :: "'i \<Rightarrow> 'f::field"
  assumes fin: "finite H" and inj: "inj_on pt H" and j: "j \<in> H" and c: "k + 1 < card H"
  shows "(\<lambda>i. if i = j then 1 else 0) \<notin> deg_on k H pt"
proof
  assume "(\<lambda>i. if i = j then 1 else (0 :: 'f)) \<in> deg_on k H pt"
  then obtain p where p: "degree p \<le> k" "\<And>i. i \<in> H \<Longrightarrow> (if i = j then 1 else 0) = poly p (pt i)"
    by (auto simp add: deg_on_def)
  have "p = 0"
  proof (rule poly_eq_on[where H = "H - {j}" and pt = pt and k = k])
    show "finite (H - {j})" using fin by simp
    show "inj_on pt (H - {j})" using inj by (rule inj_on_diff)
    show "k < card (H - {j})" using c j fin by (simp add: card_Diff_singleton_if)
    show "degree p \<le> k" by (rule p(1))
    show "degree (0 :: 'f poly) \<le> k" by simp
    show "poly p (pt i) = poly 0 (pt i)" if "i \<in> H - {j}" for i using p(2)[of i] that by simp
  qed
  then show False using p(2)[OF j] by simp
qed

theorem late_corruption_second_shot:
  fixes pt :: "'i \<Rightarrow> 'f::field" and \<gamma> :: "'k \<Rightarrow> bool \<Rightarrow> 'f"
  assumes fin: "finite H" and inj: "inj_on pt H" and j: "j1 \<in> H" "j2 \<in> H" "j1 \<noteq> j2" and c: "k + 2 < card H"
  defines "err \<equiv> \<lambda>(b :: bool) i. if i = (if b then j1 else j2) then (1 :: 'f) else 0"
  shows "err False \<notin> deg_on k (H - {j1}) pt"
    and "err True \<notin> deg_on k (H - {j2}) pt"
    and "(\<And>c. \<gamma> c False = 0) \<Longrightarrow> (\<lambda>i. \<Sum>b\<in>UNIV. \<gamma> c b * err b i) \<in> deg_on k (H - {j1}) pt"
    and "(\<And>c. \<gamma> c True = 0) \<Longrightarrow> (\<lambda>i. \<Sum>b\<in>UNIV. \<gamma> c b * err b i) \<in> deg_on k (H - {j2}) pt"
proof -
  have j': "j2 \<noteq> j1" using j(3) by simp
  have "(\<lambda>i. if i = j2 then 1 else (0 :: 'f)) \<notin> deg_on k (H - {j1}) pt"
    by (rule unit_off_degree) (use fin inj j j' c in \<open>simp_all add: inj_on_diff card_Diff_singleton_if\<close>)
  then show "err False \<notin> deg_on k (H - {j1}) pt" by (simp add: err_def)
  have "(\<lambda>i. if i = j1 then 1 else (0 :: 'f)) \<notin> deg_on k (H - {j2}) pt"
    by (rule unit_off_degree) (use fin inj j j' c in \<open>simp_all add: inj_on_diff card_Diff_singleton_if\<close>)
  then show "err True \<notin> deg_on k (H - {j2}) pt" by (simp add: err_def)
  show "(\<lambda>i. \<Sum>b\<in>UNIV. \<gamma> c b * err b i) \<in> deg_on k (H - {j1}) pt" if "\<And>c. \<gamma> c False = 0"
    unfolding deg_on_def by (auto simp add: UNIV_bool err_def that intro!: exI[of _ 0])
  show "(\<lambda>i. \<Sum>b\<in>UNIV. \<gamma> c b * err b i) \<in> deg_on k (H - {j2}) pt" if "\<And>c. \<gamma> c True = 0"
    unfolding deg_on_def by (auto simp add: UNIV_bool err_def that intro!: exI[of _ 0])
qed

section \<open>The deal round: messages on degree are a choice of input, others are caught\<close>

context core_dealt
begin

definition won :: "nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> nat \<times> 'ch \<Rightarrow> bool" where
  "won A0 msg p \<longleftrightarrow> (\<lambda>j. werr A0 msg j p) \<in> deg_on d ({..<n} - A0) (\<lambda>j. pts ! j)"

definition wE :: "nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329 poly" where
  "wE A0 msg p = (SOME e. degree e \<le> d \<and> (\<forall>j\<in>{..<n} - A0. werr A0 msg j p = poly e (pts ! j)))"

lemma wE:
  assumes "won A0 msg p"
  shows "degree (wE A0 msg p) \<le> d" "\<And>j. j \<in> {..<n} - A0 \<Longrightarrow> werr A0 msg j p = poly (wE A0 msg p) (pts ! j)"
proof -
  have "\<exists>e. degree e \<le> d \<and> (\<forall>j\<in>{..<n} - A0. werr A0 msg j p = poly e (pts ! j))"
    using assms by (simp add: won_def deg_on_def)
  then have "degree (wE A0 msg p) \<le> d \<and> (\<forall>j\<in>{..<n} - A0. werr A0 msg j p = poly (wE A0 msg p) (pts ! j))"
    unfolding wE_def by (rule someI_ex)
  then show "degree (wE A0 msg p) \<le> d" "\<And>j. j \<in> {..<n} - A0 \<Longrightarrow> werr A0 msg j p = poly (wE A0 msg p) (pts ! j)"
    by simp_all
qed

text \<open>What the tapes of the dealers in \<open>A0\<close> contribute to layer l of the row at p.\<close>

definition aown :: "nat set \<Rightarrow> 'ch dshr list \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "aown A0 qs l p = (\<Sum>i\<in>{..<n} \<inter> A0. pts ! i ^ fst p * lay (qs ! i) l (snd p))"

lemma xl_split: "xl qs l p = hxl A0 qs l p + aown A0 qs l p"
proof -
  have split: "{..<n} = ({..<n} - A0) \<union> ({..<n} \<inter> A0)" by auto
  show ?thesis unfolding xl_def hxl_def aown_def by (subst split, rule sum.union_disjoint) auto
qed

text \<open>The dealing whose rows the honest members hold after messages that are on degree: the
  sharings of the dealers outside \<open>A0\<close> are moved so that the row at p is the honest part plus
  the error polynomial.\<close>

definition Dw :: "nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> 'ch dshr list \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "Dw A0 msg qs l p = coeff (wE A0 msg p) l - aown A0 qs l p"

definition wsh :: "nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> 'ch dshr list \<Rightarrow> 'ch dshr list" where
  "wsh A0 msg qs = gsw A0 qs (Dw A0 msg qs)"

lemma wsh_SD: "wsh A0 msg qs \<in> SD"
  unfolding wsh_def by (rule gsw_SD)

theorem wsh_A0:
  assumes "A0 \<subseteq> {..<n}" "card A0 \<le> d" "qs \<in> SD" "i \<in> A0"
  shows "wsh A0 msg qs ! i = qs ! i"
  unfolding wsh_def using assms by (rule gsw_C)

lemma xl_wsh:
  assumes A0: "A0 \<subseteq> {..<n}" "card A0 \<le> d" and l: "l \<le> d" and p: "fst p < k"
  shows "xl (wsh A0 msg qs) l p = hxl A0 qs l p + coeff (wE A0 msg p) l"
proof -
  obtain j c where pc: "p = (j, c)" by (cases p)
  have j: "j < k" using p by (simp add: pc)
  have "xl (wsh A0 msg qs) l (j, c) = xl qs l (j, c) + Dw A0 msg qs l (j, c)"
    unfolding wsh_def by (rule xl_gsw[OF A0 l j])
  also have "\<dots> = hxl A0 qs l (j, c) + coeff (wE A0 msg (j, c)) l"
    by (simp add: Dw_def xl_split[of qs l "(j, c)" A0])
  finally show ?thesis by (simp add: pc)
qed

theorem wire_valid_rows:
  assumes A0: "A0 \<subseteq> {..<n}" "card A0 \<le> d" and qs: "qs \<in> SD" and p: "fst p < k"
    and on: "won A0 msg p" and j: "j \<in> {..<n} - A0"
  shows "wrow A0 qs msg j p = (\<Sum>l<Suc d. xl (wsh A0 msg qs) l p * (pts ! j) ^ l)"
proof -
  have a: "(\<Sum>l<Suc d. coeff (wE A0 msg p) l * (pts ! j) ^ l) = werr A0 msg j p"
    using poly_upto[OF wE(1)[OF on], of "pts ! j"] wE(2)[OF on j] by (simp del: sum.lessThan_Suc)
  have b: "(\<Sum>l<Suc d. xl (wsh A0 msg qs) l p * (pts ! j) ^ l)
      = (\<Sum>l<Suc d. (hxl A0 qs l p + coeff (wE A0 msg p) l) * (pts ! j) ^ l)"
    by (rule sum.cong[OF refl]) (simp add: xl_wsh[OF A0 _ p])
  have c: "(\<Sum>l<Suc d. (hxl A0 qs l p + coeff (wE A0 msg p) l) * (pts ! j) ^ l)
      = (\<Sum>l<Suc d. hxl A0 qs l p * (pts ! j) ^ l) + (\<Sum>l<Suc d. coeff (wE A0 msg p) l * (pts ! j) ^ l)"
    by (simp add: distrib_right sum.distrib del: sum.lessThan_Suc)
  show ?thesis by (simp only: wire_row[OF qs] b c a)
qed

lemma Dw_cong:
  assumes "\<And>i. i \<in> A0 \<Longrightarrow> i < n \<Longrightarrow> qs' ! i = qs ! i"
  shows "Dw A0 msg qs' = Dw A0 msg qs"
proof (intro ext)
  fix l p
  have "aown A0 qs' l p = aown A0 qs l p"
    unfolding aown_def by (rule sum.cong[OF refl]) (simp add: assms)
  then show "Dw A0 msg qs' l p = Dw A0 msg qs l p" by (simp add: Dw_def)
qed

lemma gsw_undo:
  assumes qs: "qs \<in> SD"
  shows "gsw C (gsw C qs D) (\<lambda>l p. - D l p) = qs"
proof (rule nth_equalityI)
  show "length (gsw C (gsw C qs D) (\<lambda>l p. - D l p)) = length qs" using qs by (simp add: gsw_def SD_def)
  fix i assume "i < length (gsw C (gsw C qs D) (\<lambda>l p. - D l p))"
  then have i: "i < n" by (simp add: gsw_def)
  have "gsw C (gsw C qs D) (\<lambda>l p. - D l p) ! i
      = mk d (\<lambda>l c. lay (gsw C qs D ! i) l c + (\<Sum>j<k. Mv C i j * (- D l (j, c))))"
    using i by (simp add: gsw_def)
  also have "\<dots> = mk d (lay (qs ! i))"
    by (rule mk_cong) (simp add: lay_gsw[OF i] sum_negf fun_eq_iff)
  also have "\<dots> = qs ! i" by (rule mk_lay[OF SD_nth[OF qs i]])
  finally show "gsw C (gsw C qs D) (\<lambda>l p. - D l p) ! i = qs ! i" .
qed

text \<open>For fixed messages the map preserves the distribution of the dealing.\<close>

theorem wsh_measure:
  assumes A0: "A0 \<subseteq> {..<n}" "card A0 \<le> d"
  shows "map_spmf (wsh A0 msg) dmu = dmu"
proof -
  define g where "g qs = gsw A0 qs (\<lambda>l p. - Dw A0 msg qs l p)" for qs
  have gf: "g (wsh A0 msg qs) = qs" if qs: "qs \<in> SD" for qs
  proof -
    have "Dw A0 msg (wsh A0 msg qs) = Dw A0 msg qs"
      by (rule Dw_cong) (rule wsh_A0[OF A0 qs])
    then have "g (wsh A0 msg qs) = gsw A0 (gsw A0 qs (Dw A0 msg qs)) (\<lambda>l p. - Dw A0 msg qs l p)"
      by (simp add: g_def wsh_def)
    then show ?thesis by (simp only: gsw_undo[OF qs])
  qed
  have inj: "inj_on (wsh A0 msg) SD" by (rule inj_on_inverseI[where g = g]) (rule gf)
  have sub: "wsh A0 msg ` SD \<subseteq> SD" by (auto simp add: wsh_SD)
  have "card (wsh A0 msg ` SD) = card SD" by (rule card_image[OF inj])
  then have im: "wsh A0 msg ` SD = SD" by (rule card_subset_eq[OF fin_SD sub])
  show ?thesis unfolding dmu_uniform by (simp add: map_spmf_of_set_inj_on[OF inj] im)
qed

text \<open>What a member holds from a dealer after the map: its share on the tape plus a value that
  is fixed by the messages and the tapes of \<open>A0\<close>. For a dealer in \<open>A0\<close> that value is 0
  (\<open>wsh_A0\<close>).\<close>

theorem wsh_inbox:
  assumes i: "i < n" and qs: "qs \<in> SD"
  shows "ksh pts (wsh A0 msg qs ! i) a c
       = ksh pts (qs ! i) a c + (\<Sum>l<Suc d. (\<Sum>j<k. Mv A0 i j * Dw A0 msg qs l (j, c)) * (pts ! a) ^ l)"
proof -
  have "ksh pts (wsh A0 msg qs ! i) a c = (\<Sum>l<Suc d. lay (wsh A0 msg qs ! i) l c * (pts ! a) ^ l)"
    by (rule ksh_lay[OF SD_nth[OF wsh_SD i]])
  also have "\<dots> = (\<Sum>l<Suc d. (lay (qs ! i) l c + (\<Sum>j<k. Mv A0 i j * Dw A0 msg qs l (j, c))) * (pts ! a) ^ l)"
    by (rule sum.cong[OF refl]) (simp add: wsh_def lay_gsw[OF i])
  also have "\<dots> = (\<Sum>l<Suc d. lay (qs ! i) l c * (pts ! a) ^ l)
      + (\<Sum>l<Suc d. (\<Sum>j<k. Mv A0 i j * Dw A0 msg qs l (j, c)) * (pts ! a) ^ l)"
    by (simp add: distrib_right sum.distrib del: sum.lessThan_Suc)
  finally show ?thesis by (simp only: ksh_lay[OF SD_nth[OF qs i]])
qed

text \<open>A dealer that sent the shares of its tape, counted among the deviating ones or not.\<close>

theorem late_dealers_dealt_honestly:
  assumes "\<And>i j. i \<in> L \<Longrightarrow> i \<notin> A0 \<Longrightarrow> msg i j = Some (ksh pts (qs ! i) j)"
  shows "wrow (A0 \<union> L) qs msg j p = wrow A0 qs msg j p"
  unfolding wrow_def by (rule sum.cong[OF refl]) (auto simp add: got_def assms)

text \<open>
  The first check value on the rows as computed from the messages. \<open>bp c\<close> is the position of
  the blind row of challenge coordinate c and \<open>cp\<close> lists the positions of the rows that the
  check combines (in the code: every row of the first family after the blind). If the error at
  one of them is off degree on the members outside \<open>A0\<close>, their check values are on a
  polynomial of degree d with probability at most \<open>1 / 3329 ^ K\<close>.
\<close>

theorem wire_invalid_caught:
  fixes cp :: "'p::finite \<Rightarrow> nat \<times> 'ch" and bp :: "'kk \<Rightarrow> nat \<times> 'ch"
  assumes qs: "qs \<in> SD" and bad: "\<not> won A0 msg (cp p0)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('kk \<Rightarrow> 'p \<Rightarrow> gf3329) set)))
           {\<gamma>. \<forall>c. (\<lambda>j. wrow A0 qs msg j (bp c) + (\<Sum>p\<in>UNIV. \<gamma> c p * wrow A0 qs msg j (cp p)))
                    \<in> deg_on d ({..<n} - A0) (\<lambda>j. pts ! j)}
         \<le> 1 / real (CARD(gf3329) ^ CARD('kk))"
proof -
  define X where "X p = (\<Sum>l<Suc d. monom (hxl A0 qs l (cp p)) l)" for p :: 'p
  define B where "B c = (\<Sum>l<Suc d. monom (hxl A0 qs l (bp c)) l)" for c :: 'kk
  have dX: "degree (X p) \<le> d" for p unfolding X_def by (rule layers_poly(1))
  have dB: "degree (B c) \<le> d" for c unfolding B_def by (rule layers_poly(1))
  have rX: "wrow A0 qs msg j (cp p) = poly (X p) (pts ! j) + werr A0 msg j (cp p)" for j p
    by (simp only: wire_row[OF qs] X_def layers_poly(2))
  have rB: "wrow A0 qs msg j (bp c) = poly (B c) (pts ! j) + werr A0 msg j (bp c)" for j c
    by (simp only: wire_row[OF qs] B_def layers_poly(2))
  have bad': "(\<lambda>j. werr A0 msg j (cp p0)) \<notin> deg_on d ({..<n} - A0) (\<lambda>j. pts ! j)"
    using bad by (simp add: won_def)
  show ?thesis unfolding rX rB
    by (rule c1_error_caught[where X = X and B = B and err = "\<lambda>p j. werr A0 msg j (cp p)"
          and eb = "\<lambda>j c. werr A0 msg j (bp c)" and ?b0.0 = p0 and pt = "\<lambda>j. pts ! j", OF dX dB bad'])
qed

end

section \<open>Instances\<close>

text \<open>In the toy session with dealers (four members, degree 1): dealer 0 sends every member
  the same constant in each chunk. Its error at a position of row 0 is that constant for every
  member, a polynomial of degree 0, so the deviation is on degree there: an input choice.\<close>

lemma toy_wire_on_degree: "toy_dealt.won {0} (\<lambda>i j. Some (\<lambda>_. 5)) (0, c)"
proof -
  have "{..<4 :: nat} \<inter> {0} = {0}" by auto
  then have e: "toy_dealt.werr {0} (\<lambda>i j. Some (\<lambda>_. 5)) j (0, c) = 5" for j
    by (simp add: toy_dealt.werr_def)
  show ?thesis
    unfolding toy_dealt.won_def deg_on_def by (auto simp add: e intro!: exI[of _ "[:5:]"])
qed

text \<open>Three basis members at the points 1, 2, 3, shares of the polynomial 2 + X (degree 1):
  with honest messages the collector announces 4, the square of 2; if member 1 adds 7 to its
  message the collector announces 11.\<close>

lemma toy_announce:
  fixes ms :: "nat \<Rightarrow> nat \<Rightarrow> gf3329"
  assumes sym: "\<And>a b. ms a b = ms b a"
  defines "pt \<equiv> \<lambda>i. gf_points 4 ! i"
  shows "announced {0, 1, 2} {} m (sqmsg pt {0, 1, 2} ms (\<lambda>p. poly [:2, 1:] (pt p))) = 4"
    and "announced {0, 1, 2} {1} (\<lambda>_. Some (sqmsg pt {0, 1, 2} ms (\<lambda>p. poly [:2, 1:] (pt p)) 1 + 7))
           (sqmsg pt {0, 1, 2} ms (\<lambda>p. poly [:2, 1:] (pt p))) = 11"
proof -
  have d4: "distinct (gf_points 4)" by (rule gf_points(1)) simp
  have l4: "length (gf_points 4) = 4" by (rule gf_points(3)) simp
  have inj: "inj_on pt {0, 1, 2}"
    unfolding pt_def by (rule inj_on_nth[OF d4]) (simp add: l4)
  have c: "2 * 1 < card {0 :: nat, 1, 2}" by simp
  have dX: "degree [:2, 1 :: gf3329:] \<le> 1" by simp
  note e = announce_is_square_plus_error[where Bs = "{0, 1, 2}" and pt = pt and d = 1 and X = "[:2, 1:]" and ms = ms,
      OF _ inj c dX sym]
  show "announced {0, 1, 2} {} m (sqmsg pt {0, 1, 2} ms (\<lambda>p. poly [:2, 1:] (pt p))) = 4"
    by (subst e) simp_all
  have i: "{0, 1, 2} \<inter> {1 :: nat} = {1}" by auto
  show "announced {0, 1, 2} {1} (\<lambda>_. Some (sqmsg pt {0, 1, 2} ms (\<lambda>p. poly [:2, 1:] (pt p)) 1 + 7))
           (sqmsg pt {0, 1, 2} ms (\<lambda>p. poly [:2, 1:] (pt p))) = 11"
    by (subst e) (simp_all add: i)
qed

end
