theory Core_Active
  imports Active_Checks Degree_Check
begin

text \<open>
  Instances of \<open>leak_ext\<close> and \<open>active_checks\<close> on the core session of \<open>Core_Protocol\<close>:
  parties that send wrong messages, against the checks the code runs.

  A set \<open>A0\<close> of parties deviates. \<open>HS\<close> is the set of the other parties, and \<open>ptf j\<close> the
  evaluation point of party j. A deviation is what the wrong messages do to the values that
  the honest parties hold and post, as vectors on \<open>HS\<close>:
  \<^item> \<open>rerr \<delta> j b\<close>: what the deviating dealers added to party j's share of row b. Any vector
    is allowed.
  \<^item> \<open>berr \<delta> j k\<close>: the same for party j's share of the blind of the first check.
  \<^item> \<open>yerr \<delta> b\<close>: what wrong square messages, or a wrong announcement by a collector, added to
    the announced square of row b.
  \<^item> \<open>qerr \<delta> j k\<close>: what was added to party j's share of the blind of the square check.
  \<^item> \<open>zerr \<delta> j w\<close>: what the deviating dealers added to party j's share of row w of the shared
    randomness r.
  The rule \<open>\<Delta>\<close> chooses the deviation from the shares of all rows, of the bit candidates and of
  r, that \<open>A0\<close> received and from the public squares. It does not see the challenges, which are
  drawn afterwards.

  The two checks, on the honest positions (the deviating parties post their own check values
  after they have seen the challenge and the honest values, so only this part of the test
  binds them; see \<open>Degree_Check\<close>):
  \<^item> first check: blind + combination of the rows (bit candidates and rows of r, one
    challenge coordinate each) is on a polynomial of degree d;
  \<^item> square check: blind + combination of (share squared - announced square) is on a
    polynomial of degree 2d with value 0 at 0.
  \<open>apass\<close> states them on the errors alone; \<open>c1_posts_pass_iff\<close> and \<open>c3_posts_pass_iff\<close> say
  that this is the test on the posted values.

  A deviation is valid iff every row error is on a polynomial of degree d over \<open>HS\<close>
  (\<open>rows_ok\<close> for the bit candidates, \<open>zrows_ok\<close> for the rows of r), both blind errors are in
  the tested spaces, and no square is wrong. For the rows of r the honest parties then hold the
  shares of the sharing \<open>azr \<delta> q\<close>, a translate of the tape's sharing of r by the error
  polynomial, constant term included, and r stays uniform (\<open>r_stays_uniform\<close>). For the bit
  candidates the
  honest parties hold the shares of an honest run on the tape \<open>ash \<delta> h\<close>
  (\<open>valid_honest_share\<close>). The error polynomial may have any value at 0: a dealer that
  shifts the secret of a row is covered. Its shift is absorbed as follows. The core session
  holds the rows that were selected, whose secrets are uniform and nonzero. If the deviating
  dealers add a sharing with secret s to a row, the row is selected iff (honest part) + s is
  nonzero, so the honest part g of a selected row has a secret uniform on the field without
  -s (\<open>selected_secret_law\<close>). The tape h of the model is g + s * LA, where LA is the
  polynomial of degree |A0| with value 1 at 0 that vanishes at the points of \<open>A0\<close>: h has
  a uniform nonzero secret, and \<open>A0\<close> holds the same shares of h as of g
  (\<open>deviating_parties_receive\<close>). In these terms the row after the deviation is
  h + (error polynomial - s * LA), a translation of h by a sharing of zero. That the selected
  rows of a session have this law is the statement of \<open>Row_Select\<close>, which is not composed
  with the core session here or anywhere.

  Every other deviation is caught except with probability \<open>1 / 3329 ^ K\<close> (K = CARD('kk)) per
  attempt: an off-degree row by the first check, a wrong square by the square check (this
  needs more than 2d honest parties, assumption \<open>honest_quorum\<close>), a bad blind with certainty.

  What this instance does not contain:
  \<^item> the views of \<open>Full_State\<close> (check values, square messages, blinds): the view here is the
    core view (with the shares of r) and the challenges;
  \<^item> a deviating set that is chosen during the session: \<open>A0\<close> is fixed. A party of \<open>A0\<close> may
    follow the protocol for as long as the rule says (the zero deviation is valid), so
    "deviates from some round on" is covered for parties named in advance, with their state
    given to the adversary from the start. Parties corrupted later are observed and can
    cause aborts;
  \<^item> a rule that depends on other attempts or other slots;
  \<^item> the map from the code's messages to the error vectors: \<open>Wire_Errors\<close> for the deal round,
    \<open>Wire_Active\<close> for the rest.
\<close>

section \<open>A larger set corrupted from the start\<close>

context attempt_keygen
begin

lemma C0_weaken:
  assumes A: "C0 \<subseteq> A" "A \<subseteq> {..<n}" "card A \<le> d"
  shows "attempt_keygen keygen n d share slot_list pgen pub \<mu> view res ok kp ssh opn aux sopn tr A"
proof unfold_locales
  show "view C r = res C (view C' r)" if "C \<subseteq> C'" for C C' r using that by (rule view_res)
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule tr_local)
  show "lossless_spmf \<mu>" by (rule lossless_mu)
  show "A \<subseteq> {..<n}" "card A \<le> d" by (rule A)+
  text \<open>\<open>spost\<close> and \<open>spost'\<close> do not mention the starting set, so the goal is \<open>pre_open_ok\<close> for
    a set that contains A, hence C0.\<close>
  show "map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>)
      = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), spost' C (fst w) (fst (snd w)) (snd (snd w))))
          (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
    if "A \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
    by (rule pre_open_ok) (use that A in auto)
qed

end

section \<open>Translating independent uniform vectors\<close>

lemma iid_translate:
  fixes ts :: "('b::finite \<Rightarrow> 'f::{field,finite}) list"
  assumes l: "length ts = k"
  shows "map_spmf (\<lambda>xs. map2 (\<lambda>c c'. \<lambda>b. c b + c' b) xs ts) (iid k (spmf_of_set UNIV)) = iid k (spmf_of_set UNIV)"
proof -
  let ?U = "spmf_of_set (UNIV :: ('b \<Rightarrow> 'f) set)"
  have inj: "inj (\<lambda>x :: 'b \<Rightarrow> 'f. \<lambda>b. x b + t b)" for t :: "'b \<Rightarrow> 'f"
    by (rule injI) (simp add: fun_eq_iff)
  have "map_spmf (\<lambda>xs. map (\<lambda>i. (\<lambda>x. \<lambda>b. x b + (ts ! i) b) (xs ! i)) [0..<k]) (iid k ?U)
      = map_spmf (\<lambda>ys. map (\<lambda>i. (\<lambda>y. y) (ys ! i)) [0..<k]) (iid k ?U)"
    by (rule iid_map_pos) (simp add: uniform_translate[OF inj])
  moreover have "map_spmf (\<lambda>xs. map2 (\<lambda>c c'. \<lambda>b. c b + c' b) xs ts) (iid k ?U)
      = map_spmf (\<lambda>xs. map (\<lambda>i. (\<lambda>x. \<lambda>b. x b + (ts ! i) b) (xs ! i)) [0..<k]) (iid k ?U)"
  proof (rule map_spmf_cong[OF refl])
    fix xs :: "('b \<Rightarrow> 'f) list" assume "xs \<in> set_spmf (iid k ?U)"
    then have lx: "length xs = k" by (rule set_iid_length)
    show "map2 (\<lambda>c c'. \<lambda>b. c b + c' b) xs ts = map (\<lambda>i. (\<lambda>x. \<lambda>b. x b + (ts ! i) b) (xs ! i)) [0..<k]"
      by (rule nth_equalityI) (simp_all add: lx l)
  qed
  moreover have "map_spmf (\<lambda>ys. map (\<lambda>i. (\<lambda>y. y) (ys ! i)) [0..<k]) (iid k ?U) = iid k ?U"
  proof -
    have "map_spmf (\<lambda>ys. map (\<lambda>i. ys ! i) [0..<k]) (iid k ?U) = map_spmf (\<lambda>ys. ys) (iid k ?U)"
      by (rule map_spmf_cong[OF refl]) (auto dest: set_iid_length simp add: map_nth)
    then show ?thesis by simp
  qed
  ultimately show ?thesis by simp
qed

section \<open>The coefficients of a polynomial as the coefficient list of a sharing\<close>

lemma Poly_coeffs_upto:
  fixes q :: "'f::field poly"
  assumes "degree q \<le> m"
  shows "Poly (map (coeff q) [0..<Suc m]) = q"
proof (rule poly_eqI)
  fix k
  show "coeff (Poly (map (coeff q) [0..<Suc m])) k = coeff q k"
  proof (cases "k < Suc m")
    case True
    then show ?thesis by (simp add: nth_default_def del: upt_Suc)
  next
    case False
    then have "degree q < k" using assms by simp
    then have "coeff q k = 0" by (rule coeff_eq_0)
    then show ?thesis using False by (simp add: nth_default_def del: upt_Suc)
  qed
qed

lemma shamir_eval_poly:
  fixes P :: "'b \<Rightarrow> 'f::field poly"
  assumes d: "degree (P b) \<le> m"
  shows "shamir_eval (\<lambda>b. coeff (P b) 0) (map (\<lambda>i. \<lambda>b. coeff (P b) (Suc i)) [0..<m]) x b = poly (P b) x"
proof -
  have l: "coeff (P b) 0 # map (\<lambda>c. c b) (map (\<lambda>i. \<lambda>b. coeff (P b) (Suc i)) [0..<m]) = map (coeff (P b)) [0..<Suc m]"
    unfolding map_upt_Suc by (simp add: o_def)
  have "shamir_eval (\<lambda>b. coeff (P b) 0) (map (\<lambda>i. \<lambda>b. coeff (P b) (Suc i)) [0..<m]) x b
      = poly (Poly (coeff (P b) 0 # map (\<lambda>c. c b) (map (\<lambda>i. \<lambda>b. coeff (P b) (Suc i)) [0..<m]))) x"
    by (simp only: shamir_eval_def)
  also have "\<dots> = poly (Poly (map (coeff (P b)) [0..<Suc m])) x" by (simp only: l)
  also have "\<dots> = poly (P b) x" by (simp only: Poly_coeffs_upto[OF d])
  finally show ?thesis .
qed

text \<open>The honest part of a selected row whose secret a dealer shifted by s.\<close>

lemma selected_secret_law:
  "map_spmf (\<lambda>x. x - s) (spmf_of_set gf_units) = spmf_of_set {x :: gf3329. x + s \<noteq> 0}"
proof -
  have i: "inj_on (\<lambda>x. x - s) gf_units" by (simp add: inj_on_def)
  have "(\<lambda>x. x - s) ` gf_units = {x. x + s \<noteq> 0}"
  proof (intro equalityI subsetI)
    fix y
    assume "y \<in> (\<lambda>x. x - s) ` gf_units"
    then show "y \<in> {x. x + s \<noteq> 0}" by (auto simp add: gf_units_def)
  next
    fix y
    assume "y \<in> {x. x + s \<noteq> 0}"
    then have "y + s \<in> gf_units" by (simp add: gf_units_def)
    moreover have "y = (y + s) - s" by simp
    ultimately show "y \<in> (\<lambda>x. x - s) ` gf_units" by (rule image_eqI[rotated])
  qed
  then show ?thesis using i by (simp add: map_spmf_of_set_inj_on)
qed

section \<open>The core session with public challenges and deviating parties\<close>

text \<open>A deviation: the errors on the rows of the bit candidates, on the blind of the first
  check, on the announced squares, on the blind of the square check, and on the rows of r.
  What the deviating parties have received when they choose it: their shares of the bit
  candidates, the public squares, and their shares of the rows of r.\<close>

type_synonym ('b, 'kk, 'w) adev =
  "(nat \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> (nat \<Rightarrow> 'kk \<Rightarrow> gf3329) \<times> ('b \<Rightarrow> gf3329) \<times> (nat \<Rightarrow> 'kk \<Rightarrow> gf3329) \<times> (nat \<Rightarrow> 'w \<Rightarrow> gf3329)"

type_synonym ('b, 'w) aprin = "(nat \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('b \<Rightarrow> gf3329) \<times> (nat \<Rightarrow> 'w \<Rightarrow> gf3329)"

locale core_active = core_attempts rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list \<kappa>
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m + 'w::finite \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and \<kappa> :: nat +
  fixes A0 :: "nat set"
    and \<Delta> :: "('b, 'w) aprin \<Rightarrow> ('b, 'kk::finite, 'w) adev"
  assumes A0: "A0 \<subseteq> {..<n}" "card A0 \<le> d"
    and honest_quorum: "2 * d + card A0 < n"
begin

text \<open>The challenges of the first check and of the square check. The first check combines the
  bit candidates and the rows of r under one blind (\<open>Party::check\<close>: every extracted row of the
  first family after the blind), so its challenge has a coordinate for every row of either kind.\<close>

definition ccoin :: "(('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329)) spmf" where
  "ccoin = pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)"

text \<open>The session is the one with the rows of the shared randomness r (\<open>smuz\<close>, \<open>cviewz\<close>). Its
  randomness is a pair: the sharings of the bit candidates, then the sharing of r. A
  deviation acts on both.\<close>

definition cv2 :: "nat set \<Rightarrow> ('b, 'w) zrand \<times> (('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))
    \<Rightarrow> ((gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)) \<times> (('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))" where
  "cv2 C z = (cviewz C (fst z), snd z)"

definition cr2 :: "nat set \<Rightarrow> ((gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)) \<times> (('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))
    \<Rightarrow> ((gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)) \<times> (('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))" where
  "cr2 C v = (cresz C (fst v), snd v)"

text \<open>The honest positions and their points.\<close>

definition HS :: "nat set" where "HS = {..<n} - A0"

definition ptf :: "nat \<Rightarrow> gf3329" where "ptf j = pts ! j"

lemma ptf_nz: "j < n \<Longrightarrow> ptf j \<noteq> 0"
proof -
  assume "j < n"
  then have "j < length pts" by (simp add: gf_points(3)[OF mpc_n_le])
  then have "pts ! j \<in> set pts" by (rule nth_mem)
  then show ?thesis using gf_points(2)[OF mpc_n_le] by (metis ptf_def)
qed

lemma finite_A0: "finite A0" using A0(1) by (rule finite_subset) simp

lemma HS_facts: "finite HS" "inj_on ptf HS" "2 * d < card HS" "\<And>j. j \<in> HS \<Longrightarrow> ptf j \<noteq> 0"
proof -
  show "finite HS" by (simp add: HS_def)
  have "inj_on ((!) pts) ({..<n} - A0)"
    by (rule inj_on_nth[OF gf_points(1)[OF mpc_n_le]]) (simp add: gf_points(3)[OF mpc_n_le])
  then show "inj_on ptf HS" by (simp add: HS_def ptf_def[abs_def])
  have "card HS = n - card A0" unfolding HS_def using A0(1) finite_A0 by (simp add: card_Diff_subset)
  then show "2 * d < card HS" using honest_quorum by simp
  show "ptf j \<noteq> 0" if "j \<in> HS" for j using that by (intro ptf_nz) (simp add: HS_def)
qed

text \<open>The parts of a deviation.\<close>

definition rerr :: "('b, 'kk, 'w) adev \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "rerr \<delta> = fst \<delta>"

definition berr :: "('b, 'kk, 'w) adev \<Rightarrow> nat \<Rightarrow> 'kk \<Rightarrow> gf3329" where
  "berr \<delta> = fst (snd \<delta>)"

definition yerr :: "('b, 'kk, 'w) adev \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "yerr \<delta> = fst (snd (snd \<delta>))"

definition qerr :: "('b, 'kk, 'w) adev \<Rightarrow> nat \<Rightarrow> 'kk \<Rightarrow> gf3329" where
  "qerr \<delta> = fst (snd (snd (snd \<delta>)))"

definition zerr :: "('b, 'kk, 'w) adev \<Rightarrow> nat \<Rightarrow> 'w \<Rightarrow> gf3329" where
  "zerr \<delta> = snd (snd (snd (snd \<delta>)))"

text \<open>The error of a row of the first check, bit candidate or row of r, as a vector over the
  parties.\<close>

definition cerr :: "('b, 'kk, 'w) adev \<Rightarrow> 'b + 'w \<Rightarrow> nat \<Rightarrow> gf3329" where
  "cerr \<delta> c = (\<lambda>j. case c of Inl b \<Rightarrow> rerr \<delta> j b | Inr w \<Rightarrow> zerr \<delta> j w)"

definition rows_ok :: "('b, 'kk, 'w) adev \<Rightarrow> bool" where
  "rows_ok \<delta> \<longleftrightarrow> (\<forall>b. (\<lambda>j. rerr \<delta> j b) \<in> deg_on d HS ptf)"

definition zrows_ok :: "('b, 'kk, 'w) adev \<Rightarrow> bool" where
  "zrows_ok \<delta> \<longleftrightarrow> (\<forall>w. (\<lambda>j. zerr \<delta> j w) \<in> deg_on d HS ptf)"

definition avalid :: "('b, 'kk, 'w) adev \<Rightarrow> bool" where
  "avalid \<delta> \<longleftrightarrow> rows_ok \<delta> \<and> zrows_ok \<delta> \<and> (\<forall>k. (\<lambda>j. berr \<delta> j k) \<in> deg_on d HS ptf) \<and> yerr \<delta> = (\<lambda>_. 0)
      \<and> (\<forall>k. (\<lambda>j. qerr \<delta> j k) \<in> deg0_on (2 * d) HS ptf)"

lemma cerr_ok: "(\<forall>c. cerr \<delta> c \<in> deg_on d HS ptf) \<longleftrightarrow> rows_ok \<delta> \<and> zrows_ok \<delta>"
proof
  assume a: "\<forall>c. cerr \<delta> c \<in> deg_on d HS ptf"
  have "(\<lambda>j. rerr \<delta> j b) \<in> deg_on d HS ptf" for b using a[rule_format, of "Inl b"] by (simp add: cerr_def)
  moreover have "(\<lambda>j. zerr \<delta> j w) \<in> deg_on d HS ptf" for w using a[rule_format, of "Inr w"] by (simp add: cerr_def)
  ultimately show "rows_ok \<delta> \<and> zrows_ok \<delta>" by (simp add: rows_ok_def zrows_ok_def)
next
  assume a: "rows_ok \<delta> \<and> zrows_ok \<delta>"
  show "\<forall>c. cerr \<delta> c \<in> deg_on d HS ptf"
  proof
    fix c
    show "cerr \<delta> c \<in> deg_on d HS ptf"
      using a by (cases c) (simp_all add: cerr_def rows_ok_def zrows_ok_def)
  qed
qed

text \<open>The checks, on the errors and the honest positions.\<close>

definition apass :: "('b, 'kk, 'w) adev
    \<Rightarrow> ('b, 'w) zrand \<Rightarrow> ('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<Rightarrow> bool" where
  "apass \<delta> h \<gamma> \<longleftrightarrow> (\<forall>k. (\<lambda>j. berr \<delta> j k + (\<Sum>b\<in>UNIV. fst \<gamma> k b * cerr \<delta> b j)) \<in> deg_on d HS ptf)
      \<and> (rows_ok \<delta> \<longrightarrow> (\<forall>k. (\<lambda>j. qerr \<delta> j k + (\<Sum>b\<in>UNIV. snd \<gamma> k b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf))"

text \<open>The error polynomial of a row, the polynomial that is 1 at 0 and vanishes on the points
  of \<open>A0\<close>, and the translation of the tape.\<close>

definition rint :: "('b, 'kk, 'w) adev \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "rint \<delta> b = (SOME p. degree p \<le> d \<and> (\<forall>j\<in>HS. rerr \<delta> j b = poly p (ptf j)))"

definition LA :: "gf3329 poly" where
  "LA = (\<Prod>j\<in>A0. [:1, - inverse (ptf j):])"

definition spol :: "('b, 'kk, 'w) adev \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "spol \<delta> b = rint \<delta> b - smult (poly (rint \<delta> b) 0) LA"

definition shc :: "('b, 'kk, 'w) adev \<Rightarrow> ('b \<Rightarrow> gf3329) list" where
  "shc \<delta> = map (\<lambda>i. \<lambda>b. coeff (spol \<delta> b) (Suc i)) [0..<d]"

lemma length_shc: "length (shc \<delta>) = d" by (simp add: shc_def)

definition ash :: "('b, 'kk, 'w) adev
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list" where
  "ash \<delta> h = (fst h, map2 (\<lambda>c c'. \<lambda>b. c b + c' b) (snd h) (shc \<delta>))"

text \<open>The rows of r. Their error polynomial is added to the sharing of r as it is, constant
  term included: r is not selected by a public test, so a shift of its secret needs no
  correction, and a uniform sharing translated by a fixed one is uniform (\<open>azr_rmu\<close>).\<close>

definition zint :: "('b, 'kk, 'w) adev \<Rightarrow> 'w \<Rightarrow> gf3329 poly" where
  "zint \<delta> w = (SOME p. degree p \<le> d \<and> (\<forall>j\<in>HS. zerr \<delta> j w = poly p (ptf j)))"

definition zs0 :: "('b, 'kk, 'w) adev \<Rightarrow> 'w \<Rightarrow> gf3329" where
  "zs0 \<delta> = (\<lambda>w. coeff (zint \<delta> w) 0)"

definition zc :: "('b, 'kk, 'w) adev \<Rightarrow> ('w \<Rightarrow> gf3329) list" where
  "zc \<delta> = map (\<lambda>i. \<lambda>w. coeff (zint \<delta> w) (Suc i)) [0..<d]"

lemma length_zc: "length (zc \<delta>) = d" by (simp add: zc_def)

definition azr :: "('b, 'kk, 'w) adev \<Rightarrow> ('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list \<Rightarrow> ('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list" where
  "azr \<delta> q = ((\<lambda>w. fst q w + zs0 \<delta> w), map2 (\<lambda>c c'. \<lambda>w. c w + c' w) (snd q) (zc \<delta>))"

lemma azr_rmu: "map_spmf (azr \<delta>) rmu = rmu"
proof -
  have a: "azr \<delta> = map_prod (\<lambda>s. \<lambda>w. s w + zs0 \<delta> w) (\<lambda>cs. map2 (\<lambda>c c'. \<lambda>w. c w + c' w) cs (zc \<delta>))"
    by (auto simp add: azr_def fun_eq_iff)
  have s: "map_spmf (\<lambda>s :: 'w \<Rightarrow> gf3329. \<lambda>w. s w + zs0 \<delta> w) (spmf_of_set UNIV) = spmf_of_set UNIV"
    by (rule uniform_translate) (rule injI, simp add: fun_eq_iff)
  show ?thesis unfolding a rmu_def pair_map_spmf[symmetric] by (simp only: s iid_translate[OF length_zc])
qed

lemma ksh_azr:
  assumes l: "length (snd q) = d"
  shows "ksh pts (azr \<delta> q) j = (\<lambda>w. ksh pts q j w + shamir_eval (zs0 \<delta>) (zc \<delta>) (pts ! j) w)"
  using shamir_eval_add[of "snd q" "zc \<delta>" "fst q" "zs0 \<delta>" "pts ! j"] l
  by (simp add: ksh_def azr_def length_zc)

text \<open>The deviation on the randomness of the session with r.\<close>

definition ashz :: "('b, 'kk, 'w) adev
    \<Rightarrow> ('b, 'w) zrand \<Rightarrow> ('b, 'w) zrand" where
  "ashz \<delta> h = (ash \<delta> (fst h), azr \<delta> (snd h))"

text \<open>What the deviating parties have received when they commit: their shares of every row,
  the public squares, and their shares of the rows of r.\<close>

definition apre1 :: "gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "apre1 h = (\<lambda>j. if j \<in> A0 then xsh h j else (\<lambda>_. 0))"

definition apre :: "('b, 'w) zrand \<Rightarrow> ('b, 'w) aprin" where
  "apre h = (apre1 (fst h), (\<lambda>b. sqs (fst (fst h)) ! idx b), (\<lambda>j. if j \<in> A0 then ksh pts (snd h) j else (\<lambda>_. 0)))"

definition aprev :: "((gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)) \<times> (('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))
    \<Rightarrow> ('b, 'w) aprin" where
  "aprev v = ((\<lambda>j. if j \<in> A0 then the (snd (fst (fst v)) j) else (\<lambda>_. 0)), (\<lambda>b. fst (fst (fst v)) ! idx b),
              (\<lambda>j. if j \<in> A0 then the (snd (fst v) j) else (\<lambda>_. 0)))"

definition aact :: "('b, 'kk, 'w) adev \<Rightarrow> ('b, 'w) aprin \<Rightarrow> ('b, 'w) aprin" where
  "aact \<delta> w = ((\<lambda>j. if j \<in> A0 then (\<lambda>b. fst w j b + shamir_eval (\<lambda>_. 0) (shc \<delta>) (pts ! j) b) else fst w j), fst (snd w),
               (\<lambda>j. if j \<in> A0 then (\<lambda>v. snd (snd w) j v + shamir_eval (zs0 \<delta>) (zc \<delta>) (pts ! j) v) else snd (snd w) j))"

lemma fin_on_A0: "finite {f :: nat \<Rightarrow> 'x::finite \<Rightarrow> gf3329. \<forall>j. j \<notin> A0 \<longrightarrow> f j = (\<lambda>_. 0)}"
proof -
  have "{f :: nat \<Rightarrow> 'x \<Rightarrow> gf3329. \<forall>j. j \<notin> A0 \<longrightarrow> f j = (\<lambda>_. 0)}
      \<subseteq> (\<lambda>g. \<lambda>j. if j \<in> A0 then g j else (\<lambda>_. 0)) ` (PiE A0 (\<lambda>_. UNIV :: ('x \<Rightarrow> gf3329) set))"
  proof
    fix f :: "nat \<Rightarrow> 'x \<Rightarrow> gf3329"
    assume "f \<in> {f. \<forall>j. j \<notin> A0 \<longrightarrow> f j = (\<lambda>_. 0)}"
    then have z: "\<And>j. j \<notin> A0 \<Longrightarrow> f j = (\<lambda>_. 0)" by simp
    have "f = (\<lambda>g. \<lambda>j. if j \<in> A0 then g j else (\<lambda>_. 0)) (\<lambda>j. if j \<in> A0 then f j else undefined)"
      by (rule ext) (simp add: z)
    moreover have "(\<lambda>j. if j \<in> A0 then f j else undefined) \<in> PiE A0 (\<lambda>_. UNIV :: ('x \<Rightarrow> gf3329) set)"
      by (simp add: PiE_def extensional_def)
    ultimately show "f \<in> (\<lambda>g. \<lambda>j. if j \<in> A0 then g j else (\<lambda>_. 0)) ` (PiE A0 (\<lambda>_. UNIV :: ('x \<Rightarrow> gf3329) set))"
      by (rule image_eqI)
  qed
  moreover have "finite (PiE A0 (\<lambda>_. UNIV :: ('x \<Rightarrow> gf3329) set))" using finite_A0 by (rule finite_PiE) simp
  ultimately show ?thesis by (meson finite_imageI finite_subset)
qed

text \<open>What the honest parties compute from the values they hold after a deviation: the share
  with its error, the announced squares with theirs, and the bit share from the two. An
  attempt that passes its checks with an error hands these on.\<close>

definition dxs :: "('b, 'kk, 'w) adev
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "dxs \<delta> h j = (\<lambda>b. xsh h j b + rerr \<delta> j b)"

definition dys :: "('b, 'kk, 'w) adev
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> gf3329 list" where
  "dys \<delta> h = map (\<lambda>i. sqs (fst h) ! i + yerr \<delta> (bl ! i)) [0..<length bl]"

definition dbsh :: "('b, 'kk, 'w) adev
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "dbsh \<delta> h j = bof (uof (dys \<delta> h)) (dxs \<delta> h j)"

lemma xsh_ash:
  assumes l: "length (snd h) = d"
  shows "xsh (ash \<delta> h) j = (\<lambda>b. xsh h j b + shamir_eval (\<lambda>_. 0) (shc \<delta>) (pts ! j) b)"
  using shamir_eval_add[of "snd h" "shc \<delta>" "x0 (fst h)" "\<lambda>_. 0" "pts ! j"] l
  by (simp add: xsh_def ash_def length_shc)

end

sublocale core_active \<subseteq> ba: attempt_keygen bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of smuz cviewz cresz "\<lambda>_. True" ckpz csshz copnz caux csopnz ctrz A0 \<kappa>
  by (rule att.C0_weaken) (use A0 in simp_all)

sublocale core_active \<subseteq> cn: leak_ext bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of smuz cviewz cresz "\<lambda>_. True" ckpz csshz copnz caux csopnz ctrz A0 \<kappa>
    "pair_spmf smuz ccoin" cv2 cr2 fst "\<lambda>_. True" ccoin "\<lambda>C v e. (v, e)" "\<lambda>_. True"
proof unfold_locales
  show "cv2 C r' = cr2 C (cv2 C' r')" if "C \<subseteq> C'" for C C' r'
    by (simp add: cv2_def cr2_def att.view_res[OF that])
  show "lossless_spmf (pair_spmf smuz ccoin)" by (simp add: smuz_lossless ccoin_def pair_spmf_alt_def)
  show "map_spmf (\<lambda>r'. (cv2 C r', if True then Some (fst r') else None)) (pair_spmf smuz ccoin)
      = map_spmf (\<lambda>t. ((cviewz C (fst t), snd t), if True \<and> True then Some (fst t) else None)) (pair_spmf smuz ccoin)"
    for C
    by (simp add: cv2_def)
qed

sublocale core_active \<subseteq> ac: active_checks bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of smuz ccoin cv2 cr2 "\<lambda>_. True" "\<lambda>\<pi> r'. ckpz \<pi> (fst r')" "\<lambda>\<pi> r'. csshz \<pi> (fst r')" "\<lambda>\<pi> r'. copnz \<pi> (fst r')" caux
    "\<lambda>C r'. csopnz C (fst r')" ctrz A0 \<kappa>
    apre aprev \<Delta> avalid ashz aact "\<lambda>\<delta>. cv2" cr2
    "\<lambda>\<delta> \<pi> z. ckpz \<pi> (fst z)" "\<lambda>\<delta> \<pi> z j. vjoin (Ls (dbsh \<delta> (fst (fst z)) j), (\<lambda>w. ksh pts (snd (fst z)) j w + zerr \<delta> j w))"
    "\<lambda>\<delta> \<pi> z. map (\<lambda>j. LT \<pi> (dbsh \<delta> (fst (fst z)) j)) [0..<n]"
    apass "1 / real (CARD(gf3329) ^ CARD('kk))"
proof unfold_locales
  show "finite (range apre)"
  proof -
    let ?F1 = "{f :: nat \<Rightarrow> 'b \<Rightarrow> gf3329. \<forall>j. j \<notin> A0 \<longrightarrow> f j = (\<lambda>_. 0)}"
    let ?F3 = "{f :: nat \<Rightarrow> 'w \<Rightarrow> gf3329. \<forall>j. j \<notin> A0 \<longrightarrow> f j = (\<lambda>_. 0)}"
    have f1: "finite ?F1" by (rule fin_on_A0)
    have f3: "finite ?F3" by (rule fin_on_A0)
    have "range apre \<subseteq> ?F1 \<times> (UNIV :: ('b \<Rightarrow> gf3329) set) \<times> ?F3" by (auto simp add: apre_def apre1_def)
    moreover have "finite (?F1 \<times> (UNIV :: ('b \<Rightarrow> gf3329) set) \<times> ?F3)" using f1 f3 by simp
    ultimately show ?thesis by (rule finite_subset)
  qed
  show "aprev (cv2 C (h, \<gamma>)) = apre h" if "A0 \<subseteq> C" for C h \<gamma>
    using that by (auto simp add: aprev_def apre_def apre1_def cv2_def cviewz_def cview_def kview_def fun_eq_iff)
  show "map_spmf (ashz \<delta>) smuz = smuz" for \<delta>
  proof -
    have a: "ash \<delta> = apsnd (\<lambda>Xc. map2 (\<lambda>c c'. \<lambda>b. c b + c' b) Xc (shc \<delta>))"
      by (auto simp add: ash_def fun_eq_iff)
    have b: "map_spmf (ash \<delta>) smu = smu" unfolding a smu_def pair_map_spmf2[symmetric]
      by (simp only: iid_translate[OF length_shc])
    have c: "ashz \<delta> = map_prod (ash \<delta>) (azr \<delta>)" by (auto simp add: ashz_def fun_eq_iff)
    show ?thesis unfolding c smuz_def pair_map_spmf[symmetric] by (simp only: b azr_rmu)
  qed
  show "apre (ashz \<delta> h) = aact \<delta> (apre h)" if "h \<in> set_spmf smuz" for \<delta> h
  proof -
    have "snd (fst h) \<in> set_spmf (iid d (spmf_of_set UNIV))" using that by (auto simp add: smuz_def smu_def)
    then have l: "length (snd (fst h)) = d" by (rule set_iid_length)
    have "snd (snd h) \<in> set_spmf (iid d (spmf_of_set UNIV))" using that by (auto simp add: smuz_def rmu_def)
    then have lz: "length (snd (snd h)) = d" by (rule set_iid_length)
    have F: "fst (ash \<delta> (fst h)) = fst (fst h)" by (simp add: ash_def)
    show ?thesis by (auto simp add: apre_def apre1_def aact_def ashz_def fun_eq_iff xsh_ash[OF l] ksh_azr[OF lz] F)
  qed
  show "inj (aact \<delta>)" for \<delta>
  proof (rule injI)
    fix w w' :: "('b, 'w) aprin"
    assume e: "aact \<delta> w = aact \<delta> w'"
    have s: "fst (snd w) = fst (snd w')" using e by (simp add: aact_def)
    have a: "fst w = fst w'"
    proof (rule ext)
      fix j
      have ej: "fst (aact \<delta> w) j = fst (aact \<delta> w') j" using e by simp
      show "fst w j = fst w' j"
      proof (cases "j \<in> A0")
        case True
        have "(\<lambda>b. fst w j b + shamir_eval (\<lambda>_. 0) (shc \<delta>) (pts ! j) b) = (\<lambda>b. fst w' j b + shamir_eval (\<lambda>_. 0) (shc \<delta>) (pts ! j) b)"
          using ej True by (simp add: aact_def)
        then show ?thesis by (simp add: fun_eq_iff)
      next
        case False
        then show ?thesis using ej by (simp add: aact_def)
      qed
    qed
    have z: "snd (snd w) = snd (snd w')"
    proof (rule ext)
      fix j
      have ej: "snd (snd (aact \<delta> w)) j = snd (snd (aact \<delta> w')) j" using e by simp
      show "snd (snd w) j = snd (snd w') j"
      proof (cases "j \<in> A0")
        case True
        have "(\<lambda>v. snd (snd w) j v + shamir_eval (zs0 \<delta>) (zc \<delta>) (pts ! j) v) = (\<lambda>v. snd (snd w') j v + shamir_eval (zs0 \<delta>) (zc \<delta>) (pts ! j) v)"
          using ej True by (simp add: aact_def)
        then show ?thesis by (simp add: fun_eq_iff)
      next
        case False
        then show ?thesis using ej by (simp add: aact_def)
      qed
    qed
    from a s z show "w = w'" by (simp add: prod_eq_iff)
  qed
  show "cv2 C z = cr2 C (cv2 C' z)" if "C \<subseteq> C'" for C C' z
    by (simp add: cv2_def cr2_def att.view_res[OF that])
  show "measure (measure_spmf ccoin) {\<gamma>. apass \<delta> h \<gamma>} \<le> 1 / real (CARD(gf3329) ^ CARD('kk))" if nv: "\<not> avalid \<delta>" for \<delta> h
  proof -
    let ?e = "1 / real (CARD(gf3329) ^ CARD('kk))"
    let ?U = "spmf_of_set (UNIV :: ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) set)"
    let ?U1 = "spmf_of_set (UNIV :: ('kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329) set)"
    define P1 where "P1 g \<longleftrightarrow> (\<forall>k. (\<lambda>j. berr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * cerr \<delta> b j)) \<in> deg_on d HS ptf)"
      for g :: "'kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329"
    define P3 where "P3 g \<longleftrightarrow> (\<forall>k. (\<lambda>j. qerr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf)"
      for g :: "'kk \<Rightarrow> 'b \<Rightarrow> gf3329"
    have ap: "apass \<delta> h \<gamma> \<longleftrightarrow> P1 (fst \<gamma>) \<and> (rows_ok \<delta> \<longrightarrow> P3 (snd \<gamma>))" for \<gamma>
      by (simp add: apass_def P1_def P3_def)
    have m1: "measure (measure_spmf ccoin) {\<gamma>. P1 (fst \<gamma>)} \<le> measure (measure_spmf ?U1) {g. P1 g}"
      unfolding ccoin_def by (rule pair_fst_bound[where bad = P1])
    have m3: "measure (measure_spmf ccoin) {\<gamma>. P3 (snd \<gamma>)} \<le> measure (measure_spmf ?U) {g. P3 g}"
      unfolding ccoin_def by (rule pair_snd_bound[where bad = P3])
    show ?thesis
    proof (cases "rows_ok \<delta> \<and> zrows_ok \<delta>")
      case False
      then obtain c0 where c0: "cerr \<delta> c0 \<notin> deg_on d HS ptf" using cerr_ok[of \<delta>] by blast
      have "measure (measure_spmf ccoin) {\<gamma>. apass \<delta> h \<gamma>} \<le> measure (measure_spmf ccoin) {\<gamma>. P1 (fst \<gamma>)}"
        by (rule measure_spmf.finite_measure_mono) (auto simp add: ap)
      also have "\<dots> \<le> measure (measure_spmf ?U1) {g. P1 g}" by (rule m1)
      also have "\<dots> \<le> ?e" unfolding P1_def
        by (rule degree_check_on_sound[where E = "cerr \<delta>" and Bl = "berr \<delta>" and ?b0.0 = c0, OF c0])
      finally show ?thesis .
    next
      case rk: True
      have ck: "cerr \<delta> c \<in> deg_on d HS ptf" for c using rk cerr_ok[of \<delta>] by blast
      show ?thesis
      proof (cases "\<forall>k. (\<lambda>j. berr \<delta> j k) \<in> deg_on d HS ptf")
        case False
        then obtain k0 where k0: "(\<lambda>j. berr \<delta> j k0) \<notin> deg_on d HS ptf" by auto
        have "\<not> P1 g" for g
        proof
          assume "P1 g"
          then have a: "(\<lambda>j. berr \<delta> j k0 + (\<Sum>b\<in>UNIV. g k0 b * cerr \<delta> b j)) \<in> deg_on d HS ptf" by (simp add: P1_def)
          have s: "(\<lambda>j. \<Sum>b\<in>UNIV. g k0 b * cerr \<delta> b j) \<in> deg_on d HS ptf"
            by (rule deg_on_lincomb[where f = "cerr \<delta>"]) (rule ck)
          have "(\<lambda>j. (\<Sum>b\<in>UNIV. g k0 b * cerr \<delta> b j) + berr \<delta> j k0) \<in> deg_on d HS ptf"
            using a by (simp add: add.commute)
          then have "(\<lambda>j. berr \<delta> j k0) \<in> deg_on d HS ptf"
            using deg_on_post_iff[OF s, of "\<lambda>j. berr \<delta> j k0"] by simp
          with k0 show False by simp
        qed
        then have e: "{\<gamma>. apass \<delta> h \<gamma>} = {}" by (auto simp add: ap)
        show ?thesis unfolding e by simp
      next
        case bk: True
        show ?thesis
        proof (cases "yerr \<delta> = (\<lambda>_. 0)")
          case False
          then obtain b0 where b0: "yerr \<delta> b0 \<noteq> 0" by (auto simp add: fun_eq_iff)
          have nb: "(\<lambda>j. - yerr \<delta> b0) \<notin> deg0_on (2 * d) HS ptf"
            using b0 by (simp add: const_deg0_on[OF HS_facts(1) HS_facts(2) HS_facts(3)])
          have "measure (measure_spmf ccoin) {\<gamma>. apass \<delta> h \<gamma>} \<le> measure (measure_spmf ccoin) {\<gamma>. P3 (snd \<gamma>)}"
            by (rule measure_spmf.finite_measure_mono) (use rk in \<open>auto simp add: ap\<close>)
          also have "\<dots> \<le> measure (measure_spmf ?U) {g. P3 g}" by (rule m3)
          also have "\<dots> \<le> ?e" unfolding P3_def
            by (rule degree_zero_check_on_sound[where E = "\<lambda>b j. - yerr \<delta> b" and Bl = "qerr \<delta>" and ?b0.0 = b0, OF nb])
          finally show ?thesis .
        next
          case yk: True
          from nv rk bk yk obtain k0 where k0: "(\<lambda>j. qerr \<delta> j k0) \<notin> deg0_on (2 * d) HS ptf"
            by (auto simp add: avalid_def)
          have "\<not> P3 g" for g
          proof
            assume "P3 g"
            then have "(\<lambda>j. qerr \<delta> j k0 + (\<Sum>b\<in>UNIV. g k0 b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf"
              by (simp add: P3_def)
            then have "(\<lambda>j. qerr \<delta> j k0) \<in> deg0_on (2 * d) HS ptf" by (simp add: yk)
            with k0 show False by simp
          qed
          then have e: "{\<gamma>. apass \<delta> h \<gamma>} = {}" using rk by (auto simp add: ap)
          show ?thesis unfolding e by simp
        qed
      qed
    qed
  qed
  show "0 \<le> 1 / real (CARD(gf3329) ^ CARD('kk))" by simp
qed

context core_active
begin

text \<open>
  The core session against parties that deviate before the opening, with adaptive corruptions,
  aborts and erasures. The simulator is that of the exact game: it runs every attempt
  honestly, with the deviation rule applied, and switches to the ideal key at the opening.
\<close>

theorem core_active_secure:
  "ac.rl.real_adv \<sigma> \<A> \<le> real (length slot_list) * cca_adv (release_reduction (ac.ex.sim \<sigma> \<A>))
      + 2 * (real (length slot_list) * (real (Suc \<kappa>) * (1 / real (CARD(gf3329) ^ CARD('kk)))))"
  by (rule ac.active_secure)

theorem core_exact_is_ideal: "ac.ex.real_game b \<sigma> \<A> = release_game b (ac.ex.sim \<sigma> \<A>)"
  by (rule ac.exact_is_ideal)

subsection \<open>What a valid deviation leaves the parties with\<close>

lemma LA_facts: "degree LA \<le> d" "poly LA 0 = 1" "\<And>j. j \<in> A0 \<Longrightarrow> poly LA (ptf j) = 0"
proof -
  have "degree LA \<le> (\<Sum>j\<in>A0. (degree \<circ> (\<lambda>j. [:1, - inverse (ptf j):])) j)"
    unfolding LA_def by (rule degree_prod_sum_le[OF finite_A0])
  also have "\<dots> \<le> (\<Sum>j\<in>A0. 1)" by (rule sum_mono) simp
  also have "\<dots> = card A0" by simp
  finally show "degree LA \<le> d" using A0(2) by simp
  show "poly LA 0 = 1" by (simp add: LA_def poly_prod)
  show "poly LA (ptf j) = 0" if "j \<in> A0" for j
  proof -
    have "ptf j \<noteq> 0" using that A0(1) by (intro ptf_nz) auto
    then have z: "poly [:1, - inverse (ptf j):] (ptf j) = 0" by simp
    have "(\<Prod>i\<in>A0. poly [:1, - inverse (ptf i):] (ptf j)) = 0"
      by (subst prod_zero_iff[OF finite_A0]) (use that z in blast)
    then show ?thesis by (simp add: LA_def poly_prod)
  qed
qed

lemma rint:
  assumes "rows_ok \<delta>"
  shows "degree (rint \<delta> b) \<le> d" "\<And>j. j \<in> HS \<Longrightarrow> rerr \<delta> j b = poly (rint \<delta> b) (ptf j)"
proof -
  have "\<exists>p. degree p \<le> d \<and> (\<forall>j\<in>HS. rerr \<delta> j b = poly p (ptf j))"
    using assms by (simp add: rows_ok_def deg_on_def)
  then have "degree (rint \<delta> b) \<le> d \<and> (\<forall>j\<in>HS. rerr \<delta> j b = poly (rint \<delta> b) (ptf j))"
    unfolding rint_def by (rule someI_ex)
  then show "degree (rint \<delta> b) \<le> d" "\<And>j. j \<in> HS \<Longrightarrow> rerr \<delta> j b = poly (rint \<delta> b) (ptf j)" by simp_all
qed

lemma spol:
  assumes r: "rows_ok \<delta>"
  shows "degree (spol \<delta> b) \<le> d" "coeff (spol \<delta> b) 0 = 0"
proof -
  have "degree (smult (poly (rint \<delta> b) 0) LA) \<le> d"
    using degree_smult_le[of "poly (rint \<delta> b) 0" LA] LA_facts(1) by simp
  then show "degree (spol \<delta> b) \<le> d" unfolding spol_def using rint(1)[OF r] by (intro degree_diff_le)
  have "poly (spol \<delta> b) 0 = 0" by (simp add: spol_def LA_facts(2))
  then show "coeff (spol \<delta> b) 0 = 0" by (simp add: poly_0_coeff_0)
qed

lemma shc_eval:
  assumes r: "rows_ok \<delta>"
  shows "shamir_eval (\<lambda>_. 0) (shc \<delta>) x b = poly (spol \<delta> b) x"
proof -
  have z: "(\<lambda>b. coeff (spol \<delta> b) 0) = (\<lambda>_. 0)" by (simp add: spol(2)[OF r])
  show ?thesis using shamir_eval_poly[of "spol \<delta>" b d x, OF spol(1)[OF r]] by (simp add: shc_def z)
qed

text \<open>The share of party j in the honest part of the rows: the tape without the multiple of LA
  that carries the shift of the secret.\<close>

definition gsh :: "('b, 'kk, 'w) adev
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "gsh \<delta> h j = (\<lambda>b. xsh h j b - poly (rint \<delta> b) 0 * poly LA (ptf j))"

definition gpol :: "('b, 'kk, 'w) adev
    \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "gpol \<delta> h b = Poly (x0 (fst h) b # map (\<lambda>c. c b) (snd h)) - smult (poly (rint \<delta> b) 0) LA"

text \<open>The honest part is a sharing of degree d whose secret is the tape's secret minus the shift.\<close>

lemma gpol:
  assumes l: "length (snd h) = d"
  shows "degree (gpol \<delta> h b) \<le> d" "poly (gpol \<delta> h b) 0 = x0 (fst h) b - poly (rint \<delta> b) 0"
    "gsh \<delta> h j b = poly (gpol \<delta> h b) (ptf j)"
proof -
  have "degree (Poly (x0 (fst h) b # map (\<lambda>c. c b) (snd h))) \<le> length (x0 (fst h) b # map (\<lambda>c. c b) (snd h)) - 1"
    by (rule degree_Poly_less)
  then have a: "degree (Poly (x0 (fst h) b # map (\<lambda>c. c b) (snd h))) \<le> d" using l by simp
  have "degree (smult (poly (rint \<delta> b) 0) LA) \<le> d"
    using degree_smult_le[of "poly (rint \<delta> b) 0" LA] LA_facts(1) by simp
  with a show "degree (gpol \<delta> h b) \<le> d" unfolding gpol_def by (intro degree_diff_le)
  show "poly (gpol \<delta> h b) 0 = x0 (fst h) b - poly (rint \<delta> b) 0" by (simp add: gpol_def LA_facts(2))
  show "gsh \<delta> h j b = poly (gpol \<delta> h b) (ptf j)" by (simp add: gsh_def gpol_def xsh_def shamir_eval_def ptf_def)
qed

text \<open>The deviating parties hold the same shares of the tape and of the honest part: the rule
  is applied to what they received.\<close>

theorem deviating_parties_receive: "j \<in> A0 \<Longrightarrow> gsh \<delta> h j = xsh h j"
  by (simp add: gsh_def LA_facts(3))

text \<open>After a deviation whose row errors are on polynomials of degree d: an honest party holds
  its share of the honest part plus the error it was given, and that is its share in the honest
  run on the tape \<open>ash \<delta> h\<close>. A deviating party holds what it received plus the value of the
  error polynomial at its point. The secrets and the public squares are those of the tape.\<close>

theorem valid_honest_share:
  assumes r: "rows_ok \<delta>" and l: "length (snd h) = d" and j: "j \<in> HS"
  shows "xsh (ash \<delta> h) j = (\<lambda>b. gsh \<delta> h j b + rerr \<delta> j b)"
proof (rule ext)
  fix b
  have "xsh (ash \<delta> h) j b = xsh h j b + poly (spol \<delta> b) (ptf j)"
    by (simp add: xsh_ash[OF l] shc_eval[OF r] ptf_def)
  also have "\<dots> = gsh \<delta> h j b + rerr \<delta> j b"
    by (simp add: spol_def gsh_def rint(2)[OF r j] algebra_simps)
  finally show "xsh (ash \<delta> h) j b = gsh \<delta> h j b + rerr \<delta> j b" .
qed

theorem valid_deviating_share:
  assumes r: "rows_ok \<delta>" and l: "length (snd h) = d" and j: "j \<in> A0"
  shows "xsh (ash \<delta> h) j = (\<lambda>b. xsh h j b + poly (rint \<delta> b) (ptf j))"
proof (rule ext)
  fix b
  have "xsh (ash \<delta> h) j b = xsh h j b + poly (spol \<delta> b) (ptf j)"
    by (simp add: xsh_ash[OF l] shc_eval[OF r] ptf_def)
  also have "\<dots> = xsh h j b + poly (rint \<delta> b) (ptf j)" by (simp add: spol_def LA_facts(3)[OF j])
  finally show "xsh (ash \<delta> h) j b = xsh h j b + poly (rint \<delta> b) (ptf j)" .
qed

theorem valid_secret: "x0 (fst (ash \<delta> h)) = x0 (fst h)" "sqs (fst (ash \<delta> h)) = sqs (fst h)"
  by (simp_all add: ash_def)

text \<open>A party of \<open>A0\<close> that follows the protocol: the zero deviation is valid and leaves every
  share as it is. So the rule may let the parties of \<open>A0\<close> deviate from any round on, or
  not at all.\<close>

definition dev0 :: "('b, 'kk, 'w) adev" where
  "dev0 = ((\<lambda>_ _. 0), (\<lambda>_ _. 0), (\<lambda>_. 0), (\<lambda>_ _. 0), (\<lambda>_ _. 0))"

theorem following_is_valid: "avalid dev0"
  by (simp add: avalid_def rows_ok_def zrows_ok_def rerr_def berr_def yerr_def qerr_def zerr_def dev0_def deg_on_zero deg0_on_zero)

theorem following_changes_nothing:
  assumes l: "length (snd h) = d" and j: "j < n"
  shows "xsh (ash dev0 h) j = xsh h j"
proof -
  have r: "rows_ok dev0" using following_is_valid by (simp add: avalid_def)
  have z: "rint dev0 b = 0" for b
  proof (rule poly_eq_on[OF HS_facts(1) HS_facts(2) _ rint(1)[OF r]])
    show "d < card HS" using HS_facts(3) by simp
    show "degree (0 :: gf3329 poly) \<le> d" by simp
    show "poly (rint dev0 b) (ptf i) = poly 0 (ptf i)" if "i \<in> HS" for i
      using rint(2)[OF r that, of b] by (simp add: rerr_def dev0_def)
  qed
  show ?thesis
  proof (cases "j \<in> A0")
    case True
    then show ?thesis by (simp add: valid_deviating_share[OF r l] z)
  next
    case False
    then have "j \<in> HS" using j by (simp add: HS_def)
    then have "xsh (ash dev0 h) j = (\<lambda>b. gsh dev0 h j b + rerr dev0 j b)" by (rule valid_honest_share[OF r l])
    moreover have "rerr dev0 j b = 0" for b by (simp add: rerr_def dev0_def)
    ultimately show ?thesis by (simp add: gsh_def z)
  qed
qed

subsection \<open>The rows of r after a deviation\<close>

text \<open>
  A deviation whose errors on the rows of r are on polynomials of degree d over \<open>HS\<close> is a
  choice of input: an honest party holds its share of r plus the error it was given, and that
  is its share of the sharing \<open>azr \<delta> q\<close>; a deviating party holds what it received plus the
  value of the error polynomial at its point; the secret r is moved by the value of the error
  polynomial at 0; and \<open>azr \<delta>\<close> maps a uniform sharing to a uniform sharing, so r is as
  uniform after the deviation as before, whatever the deviating parties received. An error
  that is not of this kind is caught by the first check (\<open>ac.sound\<close>, by
  \<open>degree_check_on_sound\<close> over the rows of both kinds).
\<close>

lemma zint:
  assumes "zrows_ok \<delta>"
  shows "degree (zint \<delta> w) \<le> d" "\<And>j. j \<in> HS \<Longrightarrow> zerr \<delta> j w = poly (zint \<delta> w) (ptf j)"
proof -
  have "\<exists>p. degree p \<le> d \<and> (\<forall>j\<in>HS. zerr \<delta> j w = poly p (ptf j))"
    using assms by (simp add: zrows_ok_def deg_on_def)
  then have "degree (zint \<delta> w) \<le> d \<and> (\<forall>j\<in>HS. zerr \<delta> j w = poly (zint \<delta> w) (ptf j))"
    unfolding zint_def by (rule someI_ex)
  then show "degree (zint \<delta> w) \<le> d" "\<And>j. j \<in> HS \<Longrightarrow> zerr \<delta> j w = poly (zint \<delta> w) (ptf j)" by simp_all
qed

lemma zc_eval:
  assumes z: "zrows_ok \<delta>"
  shows "shamir_eval (zs0 \<delta>) (zc \<delta>) x w = poly (zint \<delta> w) x"
  using shamir_eval_poly[of "zint \<delta>" w d x, OF zint(1)[OF z]] by (simp add: zc_def zs0_def)

theorem valid_honest_r_share:
  assumes z: "zrows_ok \<delta>" and l: "length (snd q) = d" and j: "j \<in> HS"
  shows "ksh pts (azr \<delta> q) j = (\<lambda>w. ksh pts q j w + zerr \<delta> j w)"
proof (rule ext)
  fix w
  have "ksh pts (azr \<delta> q) j w = ksh pts q j w + poly (zint \<delta> w) (ptf j)"
    by (simp add: ksh_azr[OF l] zc_eval[OF z] ptf_def)
  also have "\<dots> = ksh pts q j w + zerr \<delta> j w" by (simp only: zint(2)[OF z j])
  finally show "ksh pts (azr \<delta> q) j w = ksh pts q j w + zerr \<delta> j w" .
qed

theorem valid_deviating_r_share:
  assumes z: "zrows_ok \<delta>" and l: "length (snd q) = d"
  shows "ksh pts (azr \<delta> q) j = (\<lambda>w. ksh pts q j w + poly (zint \<delta> w) (ptf j))"
  by (rule ext) (simp add: ksh_azr[OF l] zc_eval[OF z] ptf_def)

theorem valid_r_secret: "fst (azr \<delta> q) = (\<lambda>w. fst q w + poly (zint \<delta> w) 0)"
  by (simp add: azr_def zs0_def poly_0_coeff_0)

theorem r_stays_uniform: "map_spmf (azr \<delta>) rmu = rmu"
  by (rule azr_rmu)

text \<open>The sharing of r as polynomials, and the honest part of a row of the first check:
  for a bit candidate the share of the honest part of the row, for a row of r the share of r.\<close>

definition rpol :: "('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list \<Rightarrow> 'w \<Rightarrow> gf3329 poly" where
  "rpol q w = Poly (fst q w # map (\<lambda>c. c w) (snd q))"

lemma rpol:
  assumes l: "length (snd q) = d"
  shows "degree (rpol q w) \<le> d" "ksh pts q j w = poly (rpol q w) (ptf j)" "poly (rpol q w) 0 = fst q w"
proof -
  have "degree (rpol q w) \<le> length (fst q w # map (\<lambda>c. c w) (snd q)) - 1"
    unfolding rpol_def by (rule degree_Poly_less)
  then show "degree (rpol q w) \<le> d" using l by simp
  show "ksh pts q j w = poly (rpol q w) (ptf j)" by (simp add: ksh_def shamir_eval_def rpol_def ptf_def)
  show "poly (rpol q w) 0 = fst q w" by (simp add: rpol_def)
qed

definition hon :: "('b, 'kk, 'w) adev \<Rightarrow> ('b, 'w) zrand \<Rightarrow> 'b + 'w \<Rightarrow> nat \<Rightarrow> gf3329" where
  "hon \<delta> h c = (\<lambda>j. case c of Inl b \<Rightarrow> gsh \<delta> (fst h) j b | Inr w \<Rightarrow> ksh pts (snd h) j w)"

subsection \<open>The checks on the posted values are the checks on the errors\<close>

text \<open>
  First check. Whatever the tape and the deviation: with any blind sharing \<open>Bp\<close> of degree d,
  the values that the honest parties post (blind share with its error, plus the combination of
  their shares of the honest part with their errors) are on a polynomial of degree d over
  \<open>HS\<close> iff the errors alone are. The left-hand side is the test of the code on the honest
  positions; the right-hand side is the first half of \<open>apass\<close>.
\<close>

theorem c1_posts_pass_iff:
  fixes Bp :: "'kk \<Rightarrow> gf3329 poly" and g :: "'kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329"
  assumes l: "length (snd (fst h)) = d" and lz: "length (snd (snd h)) = d" and dB: "\<And>k. degree (Bp k) \<le> d"
  shows "(\<lambda>j. poly (Bp k) (ptf j) + berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * (hon \<delta> h c j + cerr \<delta> c j))) \<in> deg_on d HS ptf
       \<longleftrightarrow> (\<lambda>j. berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * cerr \<delta> c j)) \<in> deg_on d HS ptf"
proof -
  define X where "X c = (case c of Inl b \<Rightarrow> gpol \<delta> (fst h) b | Inr w \<Rightarrow> rpol (snd h) w)" for c :: "'b + 'w"
  have dX: "degree (X c) \<le> d" for c
    by (cases c) (simp_all add: X_def gpol(1)[OF l] rpol(1)[OF lz])
  have hX: "hon \<delta> h c j = poly (X c) (ptf j)" for c j
    by (cases c) (simp_all add: X_def hon_def gpol(3)[OF l] rpol(2)[OF lz])
  have eq: "(\<lambda>j. poly (Bp k) (ptf j) + berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * (hon \<delta> h c j + cerr \<delta> c j)))
      = (\<lambda>j. (poly (Bp k) (ptf j) + (\<Sum>c\<in>UNIV. g k c * poly (X c) (ptf j))) + (berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * cerr \<delta> c j)))"
    by (simp add: fun_eq_iff distrib_left sum.distrib hX)
  show ?thesis unfolding eq
    by (rule deg_on_post_iff[OF c1_honest_part[where X = X, OF dX dB]])
qed

text \<open>
  Square check. With any vector \<open>B3\<close> in the tested space as the honest part of the blind, the
  values that the honest parties post (blind with its error, plus the combination of their
  share squared minus the announced square, the announced square being the square of the
  row's secret plus \<open>yerr\<close>) are in the tested space iff the errors alone are. The right-hand
  side is the second half of \<open>apass\<close>.
\<close>

theorem c3_posts_pass_iff:
  fixes B3 :: "nat \<Rightarrow> 'kk \<Rightarrow> gf3329" and g :: "'kk \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes l: "length (snd h) = d" and dB: "(\<lambda>j. B3 j k) \<in> deg0_on (2 * d) HS ptf"
  shows "(\<lambda>j. B3 j k + qerr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * (xsh (ash \<delta> h) j b * xsh (ash \<delta> h) j b - (x0 (fst h) b * x0 (fst h) b + yerr \<delta> b))))
           \<in> deg0_on (2 * d) HS ptf
       \<longleftrightarrow> (\<lambda>j. qerr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf"
proof -
  define F where "F b = Poly (x0 (fst h) b # map (\<lambda>c. c b) (snd (ash \<delta> h)))" for b
  have la: "length (snd (ash \<delta> h)) = d" by (simp add: ash_def l length_shc)
  have dF: "degree (F b) \<le> d" for b
  proof -
    have "degree (F b) \<le> length (x0 (fst h) b # map (\<lambda>c. c b) (snd (ash \<delta> h))) - 1"
      unfolding F_def by (rule degree_Poly_less)
    then show ?thesis using la by simp
  qed
  have F0: "poly (F b) 0 = x0 (fst h) b" for b by (simp add: F_def)
  have Fx: "xsh (ash \<delta> h) j b = poly (F b) (ptf j)" for j b
    by (simp add: xsh_def shamir_eval_def F_def ptf_def ash_def)
  have sq: "(\<lambda>j. poly (F b) (ptf j) * poly (F b) (ptf j) - x0 (fst h) b * x0 (fst h) b) \<in> deg0_on (2 * d) HS ptf" for b
    using square_term_deg0[OF dF[of b], of ptf HS] by (simp add: F0)
  have hp: "(\<lambda>j. B3 j k + (\<Sum>b\<in>UNIV. g k b * (poly (F b) (ptf j) * poly (F b) (ptf j) - x0 (fst h) b * x0 (fst h) b)))
      \<in> deg0_on (2 * d) HS ptf"
    by (rule deg0_on_add[OF dB deg0_on_lincomb[where f = "\<lambda>b j. poly (F b) (ptf j) * poly (F b) (ptf j) - x0 (fst h) b * x0 (fst h) b"]])
       (rule sq)
  have su: "(\<Sum>b\<in>UNIV. u b * (a b - (c b + y b))) = (\<Sum>b\<in>UNIV. u b * (a b - c b)) + (\<Sum>b\<in>UNIV. u b * (- y b))"
    for u a c y :: "'b \<Rightarrow> gf3329"
    unfolding sum.distrib[symmetric] by (rule sum.cong) (simp_all add: algebra_simps)
  have eq: "(\<lambda>j. B3 j k + qerr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * (xsh (ash \<delta> h) j b * xsh (ash \<delta> h) j b - (x0 (fst h) b * x0 (fst h) b + yerr \<delta> b))))
      = (\<lambda>j. (B3 j k + (\<Sum>b\<in>UNIV. g k b * (poly (F b) (ptf j) * poly (F b) (ptf j) - x0 (fst h) b * x0 (fst h) b)))
            + (qerr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * (- yerr \<delta> b))))"
    by (simp add: fun_eq_iff Fx su)
  show ?thesis unfolding eq by (rule deg0_on_post_iff[OF hp])
qed

subsection \<open>The posts of the deviating parties in the check round\<close>

text \<open>
  \<open>check_values\<close> accepts a check iff the values posted by all members lie on one polynomial
  (for the square check: of degree 2d with value 0 at 0). The members of \<open>A0\<close> post last, after
  they have read the challenge and the honest values, and post whatever they like: \<open>u\<close> below
  is the posted vector, of which only its values on \<open>HS\<close> are assumed to be computed as
  \<open>Party::check\<close> computes them from what the honest party holds (share of the honest part with
  its error, blind with its error, announced squares with theirs). If \<open>check_values\<close> accepts
  \<open>u\<close>, the test on the errors holds. So no post of a deviating party makes an attempt pass that
  \<open>apass\<close> rejects, and \<open>apass\<close> is the verdict the soundness bound is about.
\<close>

theorem c1_accept_only_if:
  fixes Bp :: "'kk \<Rightarrow> gf3329 poly" and g :: "'kk \<Rightarrow> 'b + 'w \<Rightarrow> gf3329" and u :: "nat \<Rightarrow> gf3329"
  assumes l: "length (snd (fst h)) = d" and lz: "length (snd (snd h)) = d" and dB: "\<And>k. degree (Bp k) \<le> d"
    and acc: "u \<in> deg_evals d ptf"
    and hv: "\<And>j. j \<in> HS \<Longrightarrow> u j = poly (Bp k) (ptf j) + berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * (hon \<delta> h c j + cerr \<delta> c j))"
  shows "(\<lambda>j. berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * cerr \<delta> c j)) \<in> deg_on d HS ptf"
proof -
  have "(\<lambda>j. poly (Bp k) (ptf j) + berr \<delta> j k + (\<Sum>c\<in>UNIV. g k c * (hon \<delta> h c j + cerr \<delta> c j))) \<in> deg_on d HS ptf"
    by (rule posts_pass_only_if_honest_pass[OF acc]) (rule hv)
  with c1_posts_pass_iff[where g = g and k = k and \<delta> = \<delta> and Bp = Bp and h = h, OF l lz dB]
  show ?thesis by (rule iffD1)
qed

theorem c3_accept_only_if:
  fixes B3 :: "nat \<Rightarrow> 'kk \<Rightarrow> gf3329" and g :: "'kk \<Rightarrow> 'b \<Rightarrow> gf3329" and u :: "nat \<Rightarrow> gf3329"
  assumes l: "length (snd h) = d" and dB: "(\<lambda>j. B3 j k) \<in> deg0_on (2 * d) HS ptf"
    and acc: "u \<in> deg_evals0 (2 * d) ptf"
    and hv: "\<And>j. j \<in> HS \<Longrightarrow> u j = B3 j k + qerr \<delta> j k
        + (\<Sum>b\<in>UNIV. g k b * (xsh (ash \<delta> h) j b * xsh (ash \<delta> h) j b - (x0 (fst h) b * x0 (fst h) b + yerr \<delta> b)))"
  shows "(\<lambda>j. qerr \<delta> j k + (\<Sum>b\<in>UNIV. g k b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf"
proof -
  have "(\<lambda>j. B3 j k + qerr \<delta> j k
        + (\<Sum>b\<in>UNIV. g k b * (xsh (ash \<delta> h) j b * xsh (ash \<delta> h) j b - (x0 (fst h) b * x0 (fst h) b + yerr \<delta> b))))
      \<in> deg0_on (2 * d) HS ptf"
    by (rule posts_pass_only_if_honest_pass0[OF acc]) (rule hv)
  with c3_posts_pass_iff[where g = g and k = k and \<delta> = \<delta> and ?B3.0 = B3 and h = h, OF l dB]
  show ?thesis by (rule iffD1)
qed

text \<open>Both checks, every challenge coordinate: an accepted check round gives \<open>apass\<close>.\<close>

theorem accepted_only_if_apass:
  fixes Bp :: "'kk \<Rightarrow> gf3329 poly" and B3 :: "nat \<Rightarrow> 'kk \<Rightarrow> gf3329" and u1 u3 :: "'kk \<Rightarrow> nat \<Rightarrow> gf3329"
  assumes l: "length (snd (fst h)) = d" and lz: "length (snd (snd h)) = d" and dB: "\<And>k. degree (Bp k) \<le> d"
    and d3: "\<And>k. (\<lambda>j. B3 j k) \<in> deg0_on (2 * d) HS ptf"
    and a1: "\<And>k. u1 k \<in> deg_evals d ptf" and a3: "\<And>k. u3 k \<in> deg_evals0 (2 * d) ptf"
    and h1: "\<And>k j. j \<in> HS \<Longrightarrow> u1 k j = poly (Bp k) (ptf j) + berr \<delta> j k
        + (\<Sum>c\<in>UNIV. fst \<gamma> k c * (hon \<delta> h c j + cerr \<delta> c j))"
    and h3: "\<And>k j. j \<in> HS \<Longrightarrow> u3 k j = B3 j k + qerr \<delta> j k
        + (\<Sum>b\<in>UNIV. snd \<gamma> k b * (xsh (ash \<delta> (fst h)) j b * xsh (ash \<delta> (fst h)) j b
              - (x0 (fst (fst h)) b * x0 (fst (fst h)) b + yerr \<delta> b)))"
  shows "apass \<delta> h \<gamma>"
proof -
  have p1: "(\<lambda>j. berr \<delta> j k + (\<Sum>c\<in>UNIV. fst \<gamma> k c * cerr \<delta> c j)) \<in> deg_on d HS ptf" for k
  proof -
    have hv: "u1 k j = poly (Bp k) (ptf j) + berr \<delta> j k + (\<Sum>c\<in>UNIV. fst \<gamma> k c * (hon \<delta> h c j + cerr \<delta> c j))"
      if "j \<in> HS" for j using that by (rule h1)
    show ?thesis
      by (rule c1_accept_only_if[where u = "u1 k" and Bp = Bp and g = "fst \<gamma>" and k = k and \<delta> = \<delta> and h = h, OF l lz dB a1 hv])
  qed
  have p3: "(\<lambda>j. qerr \<delta> j k + (\<Sum>b\<in>UNIV. snd \<gamma> k b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf" for k
  proof -
    have hv: "u3 k j = B3 j k + qerr \<delta> j k
        + (\<Sum>b\<in>UNIV. snd \<gamma> k b * (xsh (ash \<delta> (fst h)) j b * xsh (ash \<delta> (fst h)) j b
              - (x0 (fst (fst h)) b * x0 (fst (fst h)) b + yerr \<delta> b)))"
      if "j \<in> HS" for j using that by (rule h3)
    show ?thesis
      by (rule c3_accept_only_if[where u = "u3 k" and ?B3.0 = B3 and g = "snd \<gamma>" and k = k and \<delta> = \<delta> and h = "fst h", OF l d3 a3 hv])
  qed
  show ?thesis unfolding apass_def
  proof (intro conjI impI allI)
    fix k
    show "(\<lambda>j. berr \<delta> j k + (\<Sum>c\<in>UNIV. fst \<gamma> k c * cerr \<delta> c j)) \<in> deg_on d HS ptf" by (rule p1)
  next
    fix k
    show "(\<lambda>j. qerr \<delta> j k + (\<Sum>b\<in>UNIV. snd \<gamma> k b * (- yerr \<delta> b))) \<in> deg0_on (2 * d) HS ptf" by (rule p3)
  qed
qed

end

section \<open>An instance\<close>

text \<open>
  Seven parties, degree 2, three slots, three attempts per slot, challenges in F^2, the toy
  core. Party 0 deviates, and one more party can be corrupted later. The rule: party 0 adds to
  both rows the sharing 1 + X * (its own share of the second row), which shifts every secret
  by 1 and every honest share by a value that depends on what party 0 received; and if the
  public square of the first row is 1 it also announces every square with 1 added. The first
  part is valid whatever party 0 received (\<open>toy_rule_rows\<close>), so an attempt reaches the
  opening unless the first square is 1; the second part is caught by the square check.
  On the row of r party 0 adds the sharing 3 + X * (its own share of r): a shift of r by 3 and
  a change of every honest share of r, valid for every input (\<open>toy_rule_zrows\<close>).
\<close>

definition toy_rule :: "(bool, unit) aprin \<Rightarrow> (bool, bool, unit) adev" where
  "toy_rule w = ((\<lambda>j b. 1 + gf_points 7 ! j * fst w 0 True), (\<lambda>j k. 0), (\<lambda>b. if fst (snd w) False = 1 then 1 else 0), (\<lambda>j k. 0),
                 (\<lambda>j u. 3 + gf_points 7 ! j * snd (snd w) 0 ()))"

interpretation toy_core7: core_session "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 7 2 "[0, 1, 2 :: nat]"
proof
  show "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v False)" "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v True)"
    "vlinear (\<lambda>s :: unit \<Rightarrow> gf3329. s)"
    by (simp_all add: vlinear_def)
  show "surj (\<lambda>v :: bool \<Rightarrow> gf3329. (\<lambda>_ :: unit. v False, \<lambda>_ :: unit. v True))"
    by (rule surjI[where f="\<lambda>st. \<lambda>b. if b then snd st () else fst st ()"]) (auto simp add: fun_eq_iff)
qed (auto simp add: UNIV_bool)

global_interpretation toy_active: core_active "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 7 2 "[0, 1, 2 :: nat]" 2
  "{0}" toy_rule
  by (intro core_active.intro core_attempts.intro core_active_axioms.intro toy_core7.core_session_axioms) simp_all

text \<open>The row errors of the rule are on a polynomial of degree 1 with value 1 at 0, for every
  input: a secret shift that no check sees. The deviation is valid iff the first square is
  not 1.\<close>

lemma toy_rule_rows: "toy_active.rows_ok (toy_rule w)"
  unfolding toy_active.rows_ok_def toy_active.rerr_def deg_on_def
  by (auto simp add: toy_rule_def toy_active.ptf_def intro!: exI[of _ "[:1, fst w 0 True:]"])

lemma toy_rule_zrows: "toy_active.zrows_ok (toy_rule w)"
  unfolding toy_active.zrows_ok_def toy_active.zerr_def deg_on_def
  by (auto simp add: toy_rule_def toy_active.ptf_def intro!: exI[of _ "[:3, snd (snd w) 0 ():]"])

lemma toy_rule_valid: "toy_active.avalid (toy_rule w) \<longleftrightarrow> fst (snd w) False \<noteq> 1"
proof -
  have z: "(\<lambda>j :: nat. 0 :: gf3329) \<in> deg_on k H pt" "(\<lambda>j :: nat. 0 :: gf3329) \<in> deg0_on k H pt"
    for k and H :: "nat set" and pt :: "nat \<Rightarrow> gf3329"
    unfolding deg_on_def deg0_on_def by (auto intro!: exI[of _ 0])
  have b: "toy_active.berr (toy_rule w) = (\<lambda>j k. 0)" "toy_active.qerr (toy_rule w) = (\<lambda>j k. 0)"
      "toy_active.yerr (toy_rule w) = (\<lambda>b. if fst (snd w) False = 1 then 1 else 0)"
    by (simp_all add: toy_active.berr_def toy_active.qerr_def toy_active.yerr_def toy_rule_def)
  show ?thesis unfolding toy_active.avalid_def b using toy_rule_rows[of w] toy_rule_zrows[of w] by (auto simp add: z fun_eq_iff)
qed

end
