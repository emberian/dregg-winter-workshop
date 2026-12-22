theory Open_Wrong_Posts
  imports Release_Decoder MPC_Adaptive.Core_Protocol
begin

text \<open>
  The opening round with wrong posts.

  In the opening every member posts its share of the public vector, one field element per
  coordinate (\<open>Party::keygen_output\<close>, round \<open>Open\<close>). A member that was corrupted before it
  posted, at any time, posts what the adversary likes, or nothing. \<open>decode_open\<close>
  (\<open>protocol.rs\<close>) takes the posts that are there and well formed, calls
  \<open>decode_columns(xs, degree + 1, [0], cols)\<close> on them and returns the values at 0 and the
  posters it found wrong.

  \<open>open_corrects_wrong_posts\<close>, for any row decoder that satisfies \<open>row_decoder\<close>: if the posts
  at the positions \<open>Hn\<close> are the values of polynomials \<open>T q\<close> of degree below k and
  \<open>k + 2 * (number of other posts) \<le> number of posts\<close>, then \<open>decode_columns\<close> returns \<open>T\<close> and
  names exactly the posts that differ from it, none of them in \<open>Hn\<close>.

  \<open>opening_decodes_to_the_key\<close>, for the core session: if the honest posters \<open>Hp\<close> post their
  shares \<open>ctsh \<rho> r j\<close> and \<open>d + 1 + 2 * (number of other posts) \<le> number of posts\<close>, the decoded
  values at 0 are the public vector of the session's key, \<open>that_of (fst (ckp \<rho> r))\<close>, and no
  honest poster is named. \<open>opening_with_honest_quorum\<close>: this holds with at least \<open>2 * d + 1\<close>
  honest posts and at most d others, which is the code's case (n = 3f + 1 members, degree f,
  at most f of them corrupted or late). So a member corrupted before the opening cannot change
  the opened value: the opening of the model, which is the honest one, is what the code
  computes from the posts.

  As in \<open>Release_Decoder\<close>, the row decoder's locator (Berlekamp-Massey) is a parameter with the
  properties of \<open>row_decoder\<close>; \<open>rd_spec\<close> is an instance.
\<close>

context row_decoder
begin

theorem open_corrects_wrong_posts:
  assumes xs: "distinct xs" and lc: "length cols = length xs" and k: "0 < k"
    and T: "\<And>q. degree (T q) < k"
    and Hn: "Hn \<subseteq> {..<length xs}"
    and hon: "\<And>j q. j \<in> Hn \<Longrightarrow> (cols ! j) q = poly (T q) (xs ! j)"
    and enough: "k + 2 * (length xs - card Hn) \<le> length xs"
  shows "decode_columns rd L xs k cols = Some (T, col_bad xs cols T)" and "col_bad xs cols T \<inter> Hn = {}"
proof -
  have sub: "col_bad xs cols T \<subseteq> {..<length xs} - Hn" using hon by (auto simp add: col_bad_def)
  have fH: "finite Hn" using Hn by (rule finite_subset) simp
  have "card (col_bad xs cols T) \<le> card ({..<length xs} - Hn)" by (rule card_mono[OF _ sub]) simp
  also have "\<dots> = length xs - card Hn" using Hn fH by (simp add: card_Diff_subset)
  finally have "k + 2 * card (col_bad xs cols T) \<le> length xs" using enough by linarith
  then show "decode_columns rd L xs k cols = Some (T, col_bad xs cols T)"
    by (rule decode_columns_complete[OF xs lc k T])
  show "col_bad xs cols T \<inter> Hn = {}" using sub by auto
qed

end

context core_session
begin

text \<open>The sharing of the public vector that the opening posts, as polynomials: coordinate q of
  party j's post is the value of \<open>tpol \<rho> r q\<close> at the point of j.\<close>

definition tpol :: "'rho \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> 'm \<Rightarrow> gf3329 poly" where
  "tpol \<rho> r q = Poly (LT \<rho> (bof (uof (sqs (fst r))) (x0 (fst r))) q
      # map (\<lambda>c. c q) (map (LT \<rho>) (map (\<lambda>c. \<lambda>b. c b * (uof (sqs (fst r)) b / 2)) (snd r))))"

lemma ctsh_tpol: "ctsh \<rho> r j q = poly (tpol \<rho> r q) (pts ! j)"
proof -
  have "ctsh \<rho> r j = shamir_eval (LT \<rho> (bof (uof (sqs (fst r))) (x0 (fst r))))
      (map (LT \<rho>) (map (\<lambda>c. \<lambda>b. c b * (uof (sqs (fst r)) b / 2)) (snd r))) (pts ! j)"
    by (simp only: ctsh_def bsh_def xsh_def bof_shamir shamir_eval_linear[OF lin_LT])
  then show ?thesis by (simp add: tpol_def shamir_eval_def)
qed

lemma degree_tpol: "degree (tpol \<rho> r q) \<le> length (snd r)"
proof -
  have "degree (tpol \<rho> r q) \<le> length (LT \<rho> (bof (uof (sqs (fst r))) (x0 (fst r))) q
      # map (\<lambda>c. c q) (map (LT \<rho>) (map (\<lambda>c. \<lambda>b. c b * (uof (sqs (fst r)) b / 2)) (snd r)))) - 1"
    unfolding tpol_def by (rule degree_Poly_less)
  then show ?thesis by simp
qed

theorem opening_decodes_to_the_key:
  fixes rd :: "gf3329 list \<Rightarrow> nat \<Rightarrow> gf3329 list \<Rightarrow> (gf3329 poly \<times> nat set) option"
    and postf :: "nat \<Rightarrow> 'm \<Rightarrow> gf3329"
  assumes rd: "row_decoder rd"
    and r: "r \<in> set_spmf smu"
    and plist: "distinct plist" "set plist \<subseteq> {..<n}"
    and Hp: "Hp \<subseteq> set plist"
    and hon: "\<And>j. j \<in> Hp \<Longrightarrow> postf j = ctsh \<rho> r j"
    and enough: "Suc d + 2 * (length plist - card Hp) \<le> length plist"
  shows "\<exists>P bad. decode_columns rd L (map ((!) pts) plist) (Suc d) (map postf plist) = Some (P, bad)
           \<and> (\<lambda>q. poly (P q) 0) = that_of (fst (ckp \<rho> r))
           \<and> bad \<inter> {i. i < length plist \<and> plist ! i \<in> Hp} = {}"
proof -
  interpret rdl: row_decoder rd by (rule rd)
  have "snd r \<in> set_spmf (iid d (spmf_of_set UNIV))" using r by (auto simp add: smu_def)
  then have lr: "length (snd r) = d" by (rule set_iid_length)
  have xsr: "fst r \<in> set_spmf (iid (length bl) (spmf_of_set gf_units))" using r by (auto simp add: smu_def)
  note us = units_support[OF xsr]
  define xs where "xs = map ((!) pts) plist"
  define cols where "cols = map postf plist"
  define Hn where "Hn = {i. i < length plist \<and> plist ! i \<in> Hp}"
  have "inj_on ((!) pts) (set plist)"
    by (rule inj_on_nth[OF gf_points(1)[OF mpc_n_le]]) (use plist(2) in \<open>auto simp add: gf_points(3)[OF mpc_n_le]\<close>)
  then have dxs: "distinct xs" by (simp add: xs_def distinct_map plist(1))
  have lc: "length cols = length xs" by (simp add: cols_def xs_def)
  have dT: "degree (tpol \<rho> r q) < Suc d" for q using degree_tpol[of \<rho> r q] lr by simp
  have HnS: "Hn \<subseteq> {..<length xs}" by (auto simp add: Hn_def xs_def)
  have honc: "(cols ! i) q = poly (tpol \<rho> r q) (xs ! i)" if "i \<in> Hn" for i q
    using that by (simp add: Hn_def cols_def xs_def hon ctsh_tpol)
  have cardH: "card Hn = card Hp"
  proof -
    have inj: "inj_on ((!) plist) Hn"
      by (rule inj_onI) (simp add: Hn_def nth_eq_iff_index_eq[OF plist(1)])
    have "(!) plist ` Hn = Hp"
    proof (intro equalityI subsetI)
      fix j assume "j \<in> (!) plist ` Hn" then show "j \<in> Hp" by (auto simp add: Hn_def)
    next
      fix j assume j: "j \<in> Hp"
      then have "j \<in> set plist" using Hp by auto
      then obtain i where "i < length plist" "plist ! i = j" by (auto simp add: in_set_conv_nth)
      then have "i \<in> Hn" "j = plist ! i" using j by (simp_all add: Hn_def)
      then show "j \<in> (!) plist ` Hn" by (rule image_eqI[rotated])
    qed
    then show ?thesis using card_image[OF inj] by simp
  qed
  have enough': "Suc d + 2 * (length xs - card Hn) \<le> length xs" using enough by (simp add: xs_def cardH)
  note oc = rdl.open_corrects_wrong_posts[where xs = xs and cols = cols and k = "Suc d" and T = "tpol \<rho> r" and Hn = Hn,
      OF dxs lc _ dT HnS honc enough']
  have key: "(\<lambda>q. poly (tpol \<rho> r q) 0) = that_of (fst (ckp \<rho> r))"
    by (simp add: tpol_def ckp_def key_of_def enc_that bof_x0[OF us] fun_eq_iff)
  have "decode_columns rd L xs (Suc d) cols = Some (tpol \<rho> r, col_bad xs cols (tpol \<rho> r))" by (rule oc(1)) simp
  moreover have "col_bad xs cols (tpol \<rho> r) \<inter> Hn = {}" by (rule oc(2)) simp
  ultimately show ?thesis using key unfolding xs_def cols_def Hn_def by blast
qed

text \<open>With at least \<open>2 * d + 1\<close> honest posts and at most d others.\<close>

corollary opening_with_honest_quorum:
  fixes rd :: "gf3329 list \<Rightarrow> nat \<Rightarrow> gf3329 list \<Rightarrow> (gf3329 poly \<times> nat set) option"
    and postf :: "nat \<Rightarrow> 'm \<Rightarrow> gf3329"
  assumes rd: "row_decoder rd"
    and r: "r \<in> set_spmf smu"
    and plist: "distinct plist" "set plist \<subseteq> {..<n}"
    and Hp: "Hp \<subseteq> set plist"
    and hon: "\<And>j. j \<in> Hp \<Longrightarrow> postf j = ctsh \<rho> r j"
    and quorum: "2 * d + 1 \<le> card Hp" and others: "length plist \<le> card Hp + d"
  shows "\<exists>P bad. decode_columns rd L (map ((!) pts) plist) (Suc d) (map postf plist) = Some (P, bad)
           \<and> (\<lambda>q. poly (P q) 0) = that_of (fst (ckp \<rho> r))
           \<and> bad \<inter> {i. i < length plist \<and> plist ! i \<in> Hp} = {}"
proof (rule opening_decodes_to_the_key[OF rd r plist Hp hon])
  have "card Hp \<le> card (set plist)" by (rule card_mono[OF _ Hp]) simp
  then have "card Hp \<le> length plist" using distinct_card[OF plist(1)] by simp
  then show "Suc d + 2 * (length plist - card Hp) \<le> length plist" using quorum others by linarith
qed

end

text \<open>The toy core of \<open>Core_Active\<close>'s instance has seven members and degree 2: five honest posts
  and two others decode. Stated for the specified row decoder.\<close>

lemma open_wrong_posts_instance:
  assumes "distinct xs" "length cols = length xs" "\<And>q. degree (T q) < 3" "Hn \<subseteq> {..<length xs}"
    "\<And>j q. j \<in> Hn \<Longrightarrow> (cols ! j) q = poly (T q) (xs ! j)" "length xs = 7" "card Hn = 5"
  shows "decode_columns rd_spec L xs 3 cols = Some (T, col_bad xs cols T)"
  by (rule rd_spec.open_corrects_wrong_posts(1)[OF assms(1,2) _ assms(3,4,5)]) (simp_all add: assms(6,7))

end
