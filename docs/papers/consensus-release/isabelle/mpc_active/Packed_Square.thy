theory Packed_Square
  imports Degree_Check MPC_Adaptive.Share_Through
begin

text \<open>
  The square check of the packed key generation (\<open>crates/pqtr-mpc/src/packed.rs\<close>): all
  relations "shared value squared = public square" are compressed, level by level, into one
  product of three opened sharings (Goyal and Song, "Malicious security comes free in
  honest-majority MPC", ePrint 2020/134: De-Linearization, Dimension-Reduction by
  Extend-Compress, Randomization).

  Conventions of this model.
  \<^item> One field \<open>'k\<close>, the field of challenges (GF(3329^13) in the code). A value of the share
    field (a share of a bit candidate, a member point, a slot point, a Lagrange weight) stands
    here for its image in \<open>'k\<close>: \<open>Ext::from_base\<close>. \<open>Ext::scale\<close>, \<open>dot_base_ext\<close> and
    \<open>Lin::comb\<close> with base-field weights are then multiplications in \<open>'k\<close>, and the second
    factor of the first level, which the code keeps in the base field, is the list of embedded
    shares.
  \<^item> A list that the code reads with \<open>get\<close> and skips where it ends is read here with \<open>nth0\<close>
    (zero where it ends); the two give the same sums.
  \<^item> A coin is a uniform element of \<open>'k\<close> (the code hashes a commit-reveal transcript with
    SHAKE into the challenge: \<open>Ext::sample_shake\<close>, \<open>fold_challenge\<close>, \<open>Pub0::gamma\<close>).
\<close>

section \<open>The Lagrange basis on a list of points\<close>

text \<open>\<open>lagv ps i x\<close> is entry \<open>i\<close> of the row that \<open>sharing::interpolate(ps, [x])\<close> computes
  (prefix and suffix products times the barycentric weight).\<close>

definition lagv :: "'a::field list \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lagv ps i x = (\<Prod>j\<in>{..<length ps} - {i}. (x - ps ! j)) / (\<Prod>j\<in>{..<length ps} - {i}. (ps ! i - ps ! j))"

definition lagp :: "'a::field list \<Rightarrow> nat \<Rightarrow> 'a poly" where
  "lagp ps i = smult (inverse (\<Prod>j\<in>{..<length ps} - {i}. (ps ! i - ps ! j))) (\<Prod>j\<in>{..<length ps} - {i}. [:- (ps ! j), 1:])"

lemma poly_lagp [simp]: "poly (lagp ps i) x = lagv ps i x"
proof -
  have "poly (\<Prod>j\<in>{..<length ps} - {i}. [:- (ps ! j), 1:]) x = (\<Prod>j\<in>{..<length ps} - {i}. (x - ps ! j))"
    unfolding poly_prod by (rule prod.cong) simp_all
  then show ?thesis by (simp add: lagp_def lagv_def divide_inverse)
qed

lemma degree_lagp:
  assumes "i < length ps"
  shows "degree (lagp ps i) \<le> length ps - 1"
proof -
  let ?S = "{..<length ps} - {i}"
  have "degree (\<Prod>j\<in>?S. [:- (ps ! j), 1:]) \<le> (\<Sum>j\<in>?S. degree [:- (ps ! j), 1:])"
    using degree_prod_sum_le[of ?S "\<lambda>j. [:- (ps ! j), 1:]"] by (simp add: o_def)
  also have "\<dots> = card ?S" by simp
  also have "\<dots> = length ps - 1" using assms by simp
  finally have "degree (\<Prod>j\<in>?S. [:- (ps ! j), 1:]) \<le> length ps - 1" .
  then show ?thesis unfolding lagp_def by (rule order_trans[OF degree_smult_le])
qed

lemma lagv_nth:
  assumes "distinct ps" "i < length ps" "j < length ps"
  shows "lagv ps i (ps ! j) = (if i = j then 1 else 0)"
proof (cases "i = j")
  case True
  have "(\<Prod>k\<in>{..<length ps} - {i}. (ps ! i - ps ! k)) \<noteq> 0"
    using assms by (auto simp add: nth_eq_iff_index_eq)
  then show ?thesis using True by (simp add: lagv_def)
next
  case False
  have "\<exists>k\<in>{..<length ps} - {i}. ps ! j - ps ! k = 0"
    using assms False by (intro bexI[of _ j]) auto
  then have "(\<Prod>k\<in>{..<length ps} - {i}. (ps ! j - ps ! k)) = 0" by (intro prod_zero) auto
  then show ?thesis using False by (simp add: lagv_def)
qed

text \<open>Interpolation: a polynomial of degree below the number of points is the combination of
  its values at the points.\<close>

lemma lag_interp:
  fixes p :: "'a::field poly"
  assumes d: "distinct ps" and deg: "degree p < length ps"
  shows "(\<Sum>i<length ps. poly p (ps ! i) * lagv ps i x) = poly p x"
proof -
  let ?n = "length ps"
  define q where "q = (\<Sum>i<?n. smult (poly p (ps ! i)) (lagp ps i)) - p"
  have dq: "degree q \<le> ?n - 1"
    unfolding q_def
  proof (rule degree_diff_le)
    show "degree (\<Sum>i<?n. smult (poly p (ps ! i)) (lagp ps i)) \<le> ?n - 1"
    proof (rule degree_sum_le)
      fix i assume "i \<in> {..<?n}"
      then have "degree (lagp ps i) \<le> ?n - 1" by (intro degree_lagp) simp
      then show "degree (smult (poly p (ps ! i)) (lagp ps i)) \<le> ?n - 1" by (rule order_trans[OF degree_smult_le])
    qed simp
    show "degree p \<le> ?n - 1" using deg by simp
  qed
  have root: "poly q (ps ! j) = 0" if "j < ?n" for j
  proof -
    have "(\<Sum>i<?n. poly p (ps ! i) * lagv ps i (ps ! j)) = (\<Sum>i<?n. if i = j then poly p (ps ! j) else 0)"
      by (rule sum.cong) (use d that in \<open>auto simp add: lagv_nth\<close>)
    also have "\<dots> = poly p (ps ! j)" using that by simp
    finally show ?thesis by (simp add: q_def poly_sum)
  qed
  have "q = 0"
  proof (rule ccontr)
    assume nz: "q \<noteq> 0"
    have "set ps \<subseteq> {x. poly q x = 0}" using root by (auto simp add: in_set_conv_nth)
    then have "card (set ps) \<le> card {x. poly q x = 0}" by (rule card_mono[OF poly_roots_finite[OF nz]])
    also have "\<dots> \<le> degree q" by (rule poly_roots_degree[OF nz])
    finally show False using dq deg distinct_card[OF d] by simp
  qed
  then have "poly q x = 0" by simp
  then show ?thesis by (simp add: q_def poly_sum)
qed

text \<open>The points \<open>1, \<dots>, n\<close> of a level, and \<open>lagrange_at\<close> of \<open>packed.rs\<close>.\<close>

definition pnt :: "nat \<Rightarrow> 'a::field" where
  "pnt m = of_nat (Suc m)"

definition npts :: "nat \<Rightarrow> 'a::field list" where
  "npts n = map pnt [0..<n]"

lemma length_npts [simp]: "length (npts n) = n"
  by (simp add: npts_def)

lemma npts_nth [simp]: "i < n \<Longrightarrow> npts n ! i = pnt i"
  by (simp add: npts_def)

lemma distinct_npts:
  assumes "inj_on (of_nat :: nat \<Rightarrow> 'a::field) {..n}"
  shows "distinct (npts n :: 'a list)"
proof -
  have "inj_on (pnt :: nat \<Rightarrow> 'a) (set [0..<n])"
  proof (rule inj_onI)
    fix x y assume xy: "x \<in> set [0..<n]" "y \<in> set [0..<n]" and eq: "(pnt x :: 'a) = pnt y"
    have "Suc x = Suc y" by (rule inj_onD[OF assms]) (use xy eq in \<open>simp_all add: pnt_def del: of_nat_Suc\<close>)
    then show "x = y" by simp
  qed
  then show ?thesis by (simp add: npts_def distinct_map)
qed

lemma pnt_eq_iff:
  assumes "distinct (npts n :: 'a::field list)" "i < n" "j < n"
  shows "(pnt i :: 'a) = pnt j \<longleftrightarrow> i = j"
  using nth_eq_iff_index_eq[of "npts n :: 'a list" i j] assms by simp

definition lagrange_at :: "nat \<Rightarrow> 'a::field \<Rightarrow> 'a list" where
  "lagrange_at n r = map (\<lambda>i. lagv (npts n) i r) [0..<n]"

lemma length_lagrange_at [simp]: "length (lagrange_at n r) = n"
  by (simp add: lagrange_at_def)

lemma lagrange_at_nth [simp]: "i < n \<Longrightarrow> lagrange_at n r ! i = lagv (npts n) i r"
  by (simp add: lagrange_at_def)

lemma lagv_npts_at:
  assumes "distinct (npts n :: 'a::field list)" "i < n" "j < n"
  shows "lagv (npts n) i (pnt j :: 'a) = (if i = j then 1 else 0)"
  using lagv_nth[of "npts n :: 'a list" i j] assms by simp

lemma npts_interp:
  fixes p :: "'a::field poly"
  assumes "distinct (npts n :: 'a list)" "degree p < n"
  shows "(\<Sum>m<n. poly p (pnt m) * lagrange_at n r ! m) = poly p r"
proof -
  have "(\<Sum>m<n. poly p (pnt m) * lagrange_at n r ! m) = (\<Sum>m<n. poly p (npts n ! m) * lagv (npts n) m r)"
    by (rule sum.cong) simp_all
  also have "\<dots> = (\<Sum>m<length (npts n :: 'a list). poly p (npts n ! m) * lagv (npts n) m r)" by simp
  also have "\<dots> = poly p r" by (rule lag_interp) (use assms in simp_all)
  finally show ?thesis .
qed

lemma sum_group: "(\<Sum>m<g. \<Sum>t<n. f (m * n + t)) = (\<Sum>i<g * n. f (i::nat))"
proof -
  have "(\<Sum>t<n. f (m * n + t)) = sum f {m * n..<m * n + n}" for m
    by (rule sum.reindex_bij_witness[of _ "\<lambda>i. i - m * n" "\<lambda>t. m * n + t"]) auto
  then show ?thesis by (simp add: sum.nat_group)
qed

section \<open>The compression as coded\<close>

text \<open>
  \<open>Level\<close> of \<open>packed.rs\<close>: \<open>l_n_in\<close> pairs enter; they are cut into groups of \<open>l_size\<close>
  consecutive pairs; group \<open>e\<close> (from 1) sits at the point \<open>e\<close>; \<open>l_groups\<close> groups make up
  the claim and there are \<open>l_total\<close> groups in all (the last level has one more, the random
  pair). \<open>gs_shape\<close> is the code's choice of levels for a compression parameter \<open>k\<close> (the code
  takes the least \<open>k\<close> its floating-point root finds with \<open>k ^ levels\<close> at least the number of rows; no statement
  below depends on which \<open>k\<close>).
\<close>

record level =
  l_n_in :: nat
  l_groups :: nat
  l_total :: nat
  l_size :: nat

primrec gs_shape_from :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> level list" where
  "gs_shape_from k 0 n = [\<lparr>l_n_in = n, l_groups = n, l_total = n + 1, l_size = 1\<rparr>]"
| "gs_shape_from k (Suc l) n =
     \<lparr>l_n_in = n, l_groups = k, l_total = k, l_size = (n + k - 1) div k\<rparr> # gs_shape_from k l ((n + k - 1) div k)"

definition gs_shape :: "nat \<Rightarrow> nat \<Rightarrow> level list" where
  "gs_shape k nrows = gs_shape_from k (if nrows < 1000 then 1 else 2) nrows"

definition nth0 :: "'a::zero list \<Rightarrow> nat \<Rightarrow> 'a" where
  "nth0 xs i = (if i < length xs then xs ! i else 0)"

text \<open>\<open>Lin::comb(weights, v, t, size)\<close>.\<close>

definition lcomb :: "'a::comm_ring_1 list \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> 'a" where
  "lcomb w sz v t = (\<Sum>i<length w. w ! i * nth0 v (i * sz + t))"

text \<open>A member's share of the product at the point \<open>e\<close> (\<open>1 \<le> e < 2 * l_total\<close>): the inner
  product of group \<open>e\<close>, or beyond the groups the inner product of the two vectors
  extrapolated to \<open>e\<close> by the rows of \<open>lmat\<close> (\<open>interpolate(1..total, total+1..2 total-1)\<close>).
  This is the body of the loop in \<open>Level::local_products\<close>.\<close>

definition lprod :: "level \<Rightarrow> 'a::field list \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> 'a" where
  "lprod lv a b e = (if e \<le> l_total lv
     then (\<Sum>t<l_size lv. nth0 b ((e - 1) * l_size lv + t) * nth0 a ((e - 1) * l_size lv + t))
     else (\<Sum>t<l_size lv. lcomb (lagrange_at (l_total lv) (of_nat e)) (l_size lv) b t
                        * lcomb (lagrange_at (l_total lv) (of_nat e)) (l_size lv) a t))"

text \<open>The points whose products go through the king, in order: all but \<open>l_groups\<close>.\<close>

definition sent :: "level \<Rightarrow> nat list" where
  "sent lv = filter (\<lambda>e. e \<noteq> l_groups lv) [1..<2 * l_total lv]"

definition local_products :: "level \<Rightarrow> 'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "local_products lv a b = map (lprod lv a b) (sent lv)"

text \<open>\<open>Level::fold\<close>. \<open>h\<close> are the member's shares of the products that went through the king,
  in the order of \<open>sent\<close>; \<open>hval lv z h e\<close> is the code's \<open>hv[e - 1]\<close>: the share for the point
  \<open>e\<close>, where the one for \<open>l_groups\<close> is the claim minus the shares of the groups before it.\<close>

definition hpos :: "level \<Rightarrow> nat \<Rightarrow> nat" where
  "hpos lv e = (if e < l_groups lv then e - 1 else e - 2)"

definition hval :: "level \<Rightarrow> 'a::field \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> 'a" where
  "hval lv z h e = (if e = l_groups lv then z - (\<Sum>m<l_groups lv - 1. nth0 h m) else nth0 h (hpos lv e))"

definition fold_z :: "level \<Rightarrow> 'a::field \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a" where
  "fold_z lv z h r = (\<Sum>m<2 * l_total lv - 1. hval lv z h (Suc m) * lagrange_at (2 * l_total lv - 1) r ! m)"

definition fold_v :: "level \<Rightarrow> 'a::field list \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "fold_v lv a r = map (lcomb (lagrange_at (l_total lv) r) (l_size lv) a) [0..<l_size lv]"

definition fold_level :: "level \<Rightarrow> 'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a list \<times> 'a list \<times> 'a" where
  "fold_level lv a b z h r = (fold_v lv a r, fold_v lv b r, fold_z lv z h r)"

text \<open>\<open>gs_advance\<close> at level 0: the pairs \<open>(gamma_i x_i, x_i)\<close> and the member's value of the
  public right-hand side \<open>sum gamma_i C_i^2\<close>. \<open>x\<close> are its shares of the bit candidates (and
  after them of the random pair), \<open>c\<close> its values of the polynomials \<open>C\<close>.\<close>

definition gs_start :: "'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<times> 'a list \<times> 'a" where
  "gs_start \<gamma> x c = (map2 (*) \<gamma> x, take (length \<gamma>) x, (\<Sum>i<length \<gamma>. \<gamma> ! i * (nth0 c i * nth0 c i)))"

text \<open>\<open>gs_advance\<close> over the levels that follow: fold each level with its coin; on entering the
  last level the random pair \<open>rp\<close> is appended (\<open>level + 1 == pk.levels.len()\<close>). \<open>hs\<close> and \<open>rs\<close>
  hold per level the member's reduced shares and the fold challenge.\<close>

primrec gs_levels :: "level list \<Rightarrow> 'a::field \<times> 'a \<Rightarrow> 'a list list \<Rightarrow> 'a list \<Rightarrow> 'a list \<times> 'a list \<times> 'a \<Rightarrow> 'a list \<times> 'a list \<times> 'a" where
  "gs_levels [] rp hs rs st = st"
| "gs_levels (lv # lvs) rp hs rs st = (case st of (a, b, z) \<Rightarrow>
     (let a' = fold_v lv a (hd rs); b' = fold_v lv b (hd rs); z' = fold_z lv z (hd hs) (hd rs)
      in gs_levels lvs rp (tl hs) (tl rs)
           (if length lvs = 1 then (a' @ [fst rp], b' @ [snd rp], z') else (a', b', z'))))"

text \<open>The messages. \<open>MulSend\<close>: a member of the king's basis sends its local products plus
  its shares of the degree-2D halves of the level's double sharings. \<open>MulReturn\<close>: the king
  reads the slot values of each masked product from the basis (\<open>lv.open\<close>) and sends every
  member the value at its point of their interpolant on the slots (\<open>pk.e\<close>). A member's reduced
  share is that minus its share of the degree-D half (\<open>gs_advance\<close>).\<close>

definition mul_send :: "'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "mul_send lps dbl = map2 (+) lps dbl"

definition king_open :: "'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a list list \<Rightarrow> nat \<Rightarrow> 'a list" where
  "king_open bpts \<beta>s msgs e = map (\<lambda>u. \<Sum>i<length bpts. lagv bpts i (\<beta>s ! u) * nth0 (msgs ! i) e) [0..<length \<beta>s]"

definition king_return :: "'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a" where
  "king_return \<beta>s w x = (\<Sum>u<length \<beta>s. lagv \<beta>s u x * w ! u)"

definition reduced :: "'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "reduced ret dbl = map2 (-) ret dbl"

text \<open>The arm of \<open>check_values\<close> for the values 6, 7, 8: each of the three posted vectors lies
  on one polynomial of degree at most \<open>d\<close> at the points of the members \<open>M\<close> (\<open>opened\<close> returns
  the slot values of that polynomial, and nothing otherwise), and on every slot the first two
  multiply to the third.\<close>

definition on_poly :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'a::field) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> 'a poly \<Rightarrow> bool" where
  "on_poly d M pt v p \<longleftrightarrow> degree p \<le> d \<and> (\<forall>j\<in>M. v j = poly p (pt j))"

definition sq_check :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'a::field) \<Rightarrow> 'a list \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> bool" where
  "sq_check d M pt \<beta>s va vb vc \<longleftrightarrow>
     (\<exists>pa pb pc. on_poly d M pt va pa \<and> on_poly d M pt vb pb \<and> on_poly d M pt vc pc
        \<and> (\<forall>\<beta>\<in>set \<beta>s. poly pa \<beta> * poly pb \<beta> = poly pc \<beta>))"

section \<open>One level on the slots: the polynomial through the groups\<close>

lemma nth0_Nil [simp]: "nth0 [] i = 0"
  by (simp add: nth0_def)

definition fpoly :: "nat \<Rightarrow> nat \<Rightarrow> 'a::field list \<Rightarrow> nat \<Rightarrow> 'a poly" where
  "fpoly n sz v t = (\<Sum>i<n. smult (nth0 v (i * sz + t)) (lagp (npts n) i))"

lemma lcomb_lagrange_at: "lcomb (lagrange_at n r) sz v t = (\<Sum>i<n. lagv (npts n) i r * nth0 v (i * sz + t))"
  unfolding lcomb_def length_lagrange_at by (rule sum.cong) simp_all

lemma poly_fpoly: "poly (fpoly n sz v t) r = lcomb (lagrange_at n r) sz v t"
  by (simp add: fpoly_def poly_sum lcomb_lagrange_at mult.commute)

lemma degree_fpoly: "degree (fpoly n sz v t) \<le> n - 1"
  unfolding fpoly_def
proof (rule degree_sum_le)
  fix i assume "i \<in> {..<n}"
  then have "degree (lagp (npts n :: 'a list) i) \<le> length (npts n :: 'a list) - 1" by (intro degree_lagp) simp
  then have "degree (lagp (npts n :: 'a list) i) \<le> n - 1" by simp
  then show "degree (smult (nth0 v (i * sz + t)) (lagp (npts n) i)) \<le> n - 1" by (rule order_trans[OF degree_smult_le])
qed simp

lemma fpoly_at:
  assumes "distinct (npts n :: 'a::field list)" "i < n"
  shows "poly (fpoly n sz v t) (pnt i :: 'a) = nth0 v (i * sz + t)"
proof -
  have "poly (fpoly n sz v t) (pnt i :: 'a) = (\<Sum>m<n. if m = i then nth0 v (i * sz + t) else 0)"
    unfolding fpoly_def poly_sum
    by (rule sum.cong) (use assms in \<open>auto simp add: lagv_npts_at\<close>)
  also have "\<dots> = nth0 v (i * sz + t)" using assms(2) by simp
  finally show ?thesis .
qed

definition qpoly :: "level \<Rightarrow> 'a::field list \<Rightarrow> 'a list \<Rightarrow> 'a poly" where
  "qpoly lv a b = (\<Sum>t<l_size lv. fpoly (l_total lv) (l_size lv) b t * fpoly (l_total lv) (l_size lv) a t)"

lemma poly_qpoly:
  "poly (qpoly lv a b) r = (\<Sum>t<l_size lv. lcomb (lagrange_at (l_total lv) r) (l_size lv) b t
                                        * lcomb (lagrange_at (l_total lv) r) (l_size lv) a t)"
  by (simp add: qpoly_def poly_sum poly_fpoly)

lemma degree_qpoly: "degree (qpoly lv a b) \<le> 2 * (l_total lv - 1)"
  unfolding qpoly_def
proof (rule degree_sum_le)
  fix t
  have "degree (fpoly (l_total lv) (l_size lv) b t * fpoly (l_total lv) (l_size lv) a t)
      \<le> degree (fpoly (l_total lv) (l_size lv) b t) + degree (fpoly (l_total lv) (l_size lv) a t)"
    by (rule degree_mult_le)
  also have "\<dots> \<le> (l_total lv - 1) + (l_total lv - 1)" by (intro add_mono degree_fpoly)
  finally show "degree (fpoly (l_total lv) (l_size lv) b t * fpoly (l_total lv) (l_size lv) a t) \<le> 2 * (l_total lv - 1)"
    by simp
qed simp

lemma lprod_qpoly:
  assumes "distinct (npts (l_total lv) :: 'a::field list)"
  shows "lprod lv a b (Suc m) = poly (qpoly lv a b) (pnt m :: 'a)"
proof (cases "Suc m \<le> l_total lv")
  case True
  then have m: "m < l_total lv" by simp
  show ?thesis using True by (simp add: lprod_def qpoly_def poly_sum fpoly_at[OF assms m])
next
  case False
  then show ?thesis by (simp add: lprod_def poly_qpoly pnt_def del: of_nat_Suc)
qed

lemma qpoly_groups:
  assumes "distinct (npts (l_total lv) :: 'a::field list)" "g \<le> l_total lv"
  shows "(\<Sum>m<g. poly (qpoly lv a b) (pnt m :: 'a)) = (\<Sum>i<g * l_size lv. nth0 b i * nth0 a i)"
proof -
  have "(\<Sum>m<g. poly (qpoly lv a b) (pnt m :: 'a))
      = (\<Sum>m<g. \<Sum>t<l_size lv. nth0 b (m * l_size lv + t) * nth0 a (m * l_size lv + t))"
    by (rule sum.cong) (use assms in \<open>auto simp add: qpoly_def poly_sum fpoly_at\<close>)
  also have "\<dots> = (\<Sum>i<g * l_size lv. nth0 b i * nth0 a i)" by (rule sum_group)
  finally show ?thesis .
qed

text \<open>If the shares \<open>h\<close> are the values of one polynomial \<open>q\<close> at the points (the one for
  \<open>l_groups\<close> through the claim), the folded claim is \<open>q\<close> at the challenge.\<close>

lemma fold_z_poly:
  fixes q :: "'a::field poly"
  assumes d: "distinct (npts (2 * l_total lv - 1) :: 'a list)"
    and deg: "degree q < 2 * l_total lv - 1"
    and h: "\<And>m. m < 2 * l_total lv - 1 \<Longrightarrow> hval lv z h (Suc m) = poly q (pnt m)"
  shows "fold_z lv z h r = poly q r"
proof -
  have "fold_z lv z h r = (\<Sum>m<2 * l_total lv - 1. poly q (pnt m) * lagrange_at (2 * l_total lv - 1) r ! m)"
    unfolding fold_z_def by (rule sum.cong) (simp_all add: h)
  also have "\<dots> = poly q r" by (rule npts_interp[OF d deg])
  finally show ?thesis .
qed


lemma hval_sum:
  fixes z :: "'a::field"
  assumes "1 \<le> l_groups lv"
  shows "(\<Sum>m<l_groups lv. hval lv z h (Suc m)) = z"
proof -
  obtain g where g: "l_groups lv = Suc g" using assms by (cases "l_groups lv") simp_all
  have "(\<Sum>m<g. hval lv z h (Suc m)) = (\<Sum>m<g. nth0 h m)"
    by (rule sum.cong) (simp_all add: hval_def hpos_def g)
  then show ?thesis by (simp add: g hval_def)
qed

lemma sent_split:
  assumes "1 \<le> l_groups lv" "l_groups lv < 2 * l_total lv"
  shows "sent lv = [1..<l_groups lv] @ [Suc (l_groups lv)..<2 * l_total lv]"
proof -
  let ?g = "l_groups lv" and ?n = "2 * l_total lv"
  have "[1..<?g + (?n - ?g)] = [1..<?g] @ [?g..<?g + (?n - ?g)]" by (rule upt_add_eq_append) (use assms in simp)
  then have "[1..<?n] = [1..<?g] @ [?g..<?n]" using assms by simp
  moreover have "[?g..<?n] = ?g # [Suc ?g..<?n]" using assms by (simp add: upt_conv_Cons)
  ultimately have eq: "[1..<?n] = [1..<?g] @ ?g # [Suc ?g..<?n]" by simp
  show ?thesis unfolding sent_def eq by simp
qed

lemma local_products_at:
  assumes "1 \<le> l_groups lv" "l_groups lv < 2 * l_total lv" "m < 2 * l_total lv - 1" "Suc m \<noteq> l_groups lv"
  shows "nth0 (local_products lv a b) (hpos lv (Suc m)) = lprod lv a b (Suc m)"
proof (cases "Suc m < l_groups lv")
  case True
  then have lt: "m < l_groups lv - 1" "m < l_groups lv - 1 + (2 * l_total lv - Suc (l_groups lv))" using assms by arith+
  have i: "hpos lv (Suc m) = m" using True by (simp add: hpos_def)
  show ?thesis using assms lt unfolding i
    by (simp add: nth0_def local_products_def sent_split nth_append)
next
  case False
  with assms(4) have gt: "l_groups lv < Suc m" by simp
  have i: "hpos lv (Suc m) = (l_groups lv - 1) + (m - l_groups lv)" using gt assms(1) by (simp add: hpos_def)
  have lt: "l_groups lv - 1 + (m - l_groups lv) < l_groups lv - 1 + (2 * l_total lv - Suc (l_groups lv))"
    "\<not> l_groups lv - 1 + (m - l_groups lv) < l_groups lv - 1" "m - l_groups lv < 2 * l_total lv - Suc (l_groups lv)"
    "Suc (l_groups lv) + (m - l_groups lv) = Suc m"
    using gt assms by arith+
  show ?thesis using assms lt unfolding i
    by (simp add: nth0_def local_products_def sent_split nth_append)
qed

section \<open>Completeness of one level, on the values at one point\<close>

text \<open>
  At one evaluation point (a slot, or a member's point when every sharing is a polynomial):
  if the claim \<open>z\<close> is the sum of the products of the pairs of the first \<open>l_groups\<close> groups,
  and the shares \<open>h\<close> are the products at the points, then after the fold the claim is the
  inner product of the folded pairs. The points \<open>1, \<dots>, 2 total - 1\<close> must be distinct in
  the field (\<open>Packed::new\<close> asserts \<open>2 * total < Q\<close>).
\<close>

theorem fold_identity:
  fixes a b :: "'a::field list"
  assumes dn: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..2 * l_total lv}"
    and g: "1 \<le> l_groups lv" "l_groups lv \<le> l_total lv"
    and claim: "z = (\<Sum>i<l_groups lv * l_size lv. nth0 b i * nth0 a i)"
    and h: "\<And>m. m < 2 * l_total lv - 1 \<Longrightarrow> Suc m \<noteq> l_groups lv \<Longrightarrow> nth0 h (hpos lv (Suc m)) = lprod lv a b (Suc m)"
  shows "fold_z lv z h r = (\<Sum>t<l_size lv. nth0 (fold_v lv b r) t * nth0 (fold_v lv a r) t)"
proof -
  let ?n = "2 * l_total lv - 1"
  let ?q = "qpoly lv a b"
  have d1: "distinct (npts (l_total lv) :: 'a list)"
    by (rule distinct_npts) (rule inj_on_subset[OF dn], simp)
  have d2: "distinct (npts ?n :: 'a list)"
    by (rule distinct_npts) (rule inj_on_subset[OF dn], simp)
  have deg: "degree ?q < ?n" using degree_qpoly[of lv a b] g by simp
  have lp: "lprod lv a b (Suc m) = poly ?q (pnt m)" for m by (rule lprod_qpoly[OF d1])
  have hv: "hval lv z h (Suc m) = poly ?q (pnt m)" if m: "m < ?n" for m
  proof (cases "Suc m = l_groups lv")
    case True
    have "(\<Sum>m'<l_groups lv - 1. nth0 h m') = (\<Sum>m'<m. poly ?q (pnt m'))"
    proof (rule sum.cong)
      fix m' assume "m' \<in> {..<m}"
      then have m': "m' < m" by simp
      have "nth0 h (hpos lv (Suc m')) = lprod lv a b (Suc m')" by (rule h) (use m m' True in simp_all)
      moreover have "hpos lv (Suc m') = m'" using m' True by (simp add: hpos_def)
      ultimately show "nth0 h m' = poly ?q (pnt m')" by (simp add: lp)
    qed (use True in simp)
    moreover have "z = (\<Sum>m'<Suc m. poly ?q (pnt m'))"
      unfolding claim True[symmetric] by (rule qpoly_groups[OF d1, symmetric]) (use g True in simp)
    ultimately show ?thesis by (simp add: hval_def True[symmetric])
  next
    case False
    then show ?thesis using h[OF m False] by (simp add: hval_def lp)
  qed
  have "fold_z lv z h r = poly ?q r" by (rule fold_z_poly[OF d2 deg hv])
  also have "\<dots> = (\<Sum>t<l_size lv. nth0 (fold_v lv b r) t * nth0 (fold_v lv a r) t)"
    unfolding poly_qpoly by (rule sum.cong) (simp_all add: fold_v_def nth0_def)
  finally show ?thesis .
qed

section \<open>Sharings as polynomials\<close>

definition evals :: "'a::field poly list \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "evals As x = map (\<lambda>p. poly p x) As"

lemma length_evals [simp]: "length (evals As x) = length As"
  by (simp add: evals_def)

lemma nth0_evals [simp]: "nth0 (evals As x) i = poly (nth0 As i) x"
  by (simp add: nth0_def evals_def)

definition lcombp :: "'a::field list \<Rightarrow> nat \<Rightarrow> 'a poly list \<Rightarrow> nat \<Rightarrow> 'a poly" where
  "lcombp w sz As t = (\<Sum>i<length w. smult (w ! i) (nth0 As (i * sz + t)))"

lemma poly_lcombp: "poly (lcombp w sz As t) x = lcomb w sz (evals As x) t"
  by (simp add: lcombp_def lcomb_def poly_sum)

lemma degree_nth0: "(\<And>p. p \<in> set As \<Longrightarrow> degree p \<le> d) \<Longrightarrow> degree (nth0 As i) \<le> d"
  by (simp add: nth0_def)

lemma degree_lcombp:
  assumes "\<And>p. p \<in> set As \<Longrightarrow> degree p \<le> d"
  shows "degree (lcombp w sz As t) \<le> d"
  unfolding lcombp_def
proof (rule degree_sum_le)
  fix i
  show "degree (smult (w ! i) (nth0 As (i * sz + t))) \<le> d"
    by (rule order_trans[OF degree_smult_le degree_nth0[OF assms]])
qed simp

text \<open>The fold of a list of sharings (\<open>fold_v\<close> at every point at once).\<close>

definition foldp :: "level \<Rightarrow> 'a::field poly list \<Rightarrow> 'a \<Rightarrow> 'a poly list" where
  "foldp lv As r = map (lcombp (lagrange_at (l_total lv) r) (l_size lv) As) [0..<l_size lv]"

lemma length_foldp [simp]: "length (foldp lv As r) = l_size lv"
  by (simp add: foldp_def)

lemma evals_foldp: "evals (foldp lv As r) x = fold_v lv (evals As x) r"
  unfolding foldp_def fold_v_def by (simp add: evals_def[of "map f xs" for f xs] poly_lcombp)

lemma degree_foldp:
  assumes "\<And>p. p \<in> set As \<Longrightarrow> degree p \<le> d" "p \<in> set (foldp lv As r)"
  shows "degree p \<le> d"
  using assms(2) degree_lcombp[OF assms(1)] by (auto simp add: foldp_def)

section \<open>Soundness of one level\<close>

text \<open>
  The state of the analysis: the pairs as polynomials \<open>As\<close>, \<open>Bs\<close> (a member holds their
  values at its point), and the claim as the vector \<open>z\<close> of the members' values. \<open>H\<close> are the
  members that compute as coded, \<open>pt\<close> their points, \<open>\<beta>s\<close> the slot points, \<open>d\<close> the degree
  \<open>D\<close> of the opened sharings.

  \<open>goodp cnt\<close>: the values of the claim on \<open>H\<close> lie on a polynomial of degree at most \<open>d\<close>
  whose slot values are the sums of the products of the first \<open>cnt\<close> pairs.

  \<open>pstep\<close>: one level. The pairs are folded by every member (\<open>fold_v\<close>); the claim is folded
  with reduced shares \<open>h j\<close> that are arbitrary, member by member: whatever the king of the
  level returned, minus the member's share of the double sharing.
\<close>

type_synonym ('i, 'a) pstate = "'a poly list \<times> 'a poly list \<times> ('i \<Rightarrow> 'a)"

definition pstep :: "level \<Rightarrow> ('i, 'a::field) pstate \<Rightarrow> ('i \<Rightarrow> 'a list) \<Rightarrow> 'a \<Rightarrow> ('i, 'a) pstate" where
  "pstep lv S h r = (case S of (As, Bs, z) \<Rightarrow> (foldp lv As r, foldp lv Bs r, \<lambda>j. fold_z lv (z j) (h j) r))"

context
  fixes d :: nat and H :: "'i set" and pt :: "'i \<Rightarrow> 'a::field" and \<beta>s :: "'a list"
begin

definition goodp :: "nat \<Rightarrow> ('i, 'a) pstate \<Rightarrow> bool" where
  "goodp cnt S \<longleftrightarrow> (case S of (As, Bs, z) \<Rightarrow>
     \<exists>Zp. on_poly d H pt z Zp \<and> (\<forall>\<beta>\<in>set \<beta>s. poly Zp \<beta> = (\<Sum>i<cnt. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)))"

theorem level_sound:
  assumes dn: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..2 * l_total lv}"
    and g: "1 \<le> l_groups lv" "l_groups lv \<le> l_total lv"
    and bad: "\<not> goodp (l_groups lv * l_size lv) (As, Bs, z)"
  shows "card {r. goodp (l_size lv) (pstep lv (As, Bs, z) h r)} \<le> 2 * l_total lv - 2"
proof (rule ccontr)
  let ?n = "2 * l_total lv - 1"
  let ?G = "{r. goodp (l_size lv) (pstep lv (As, Bs, z) h r)}"
  assume "\<not> card ?G \<le> 2 * l_total lv - 2"
  then have "?n \<le> card ?G" using g by simp
  then obtain T where T: "T \<subseteq> ?G" "card T = ?n" "finite T"
    using obtain_subset_with_card_n[of ?n ?G] by blast
  obtain rs where rs: "set rs = T" "distinct rs" using finite_distinct_list[OF T(3)] by blast
  have len: "length rs = ?n" using rs T(2) distinct_card[of rs] by simp
  have d1: "distinct (npts (l_total lv) :: 'a list)"
    by (rule distinct_npts) (rule inj_on_subset[OF dn], simp)
  have d2: "distinct (npts ?n :: 'a list)"
    by (rule distinct_npts) (rule inj_on_subset[OF dn], simp)
  let ?P = "\<lambda>k Zp. on_poly d H pt (\<lambda>j. fold_z lv (z j) (h j) (rs ! k)) Zp
          \<and> (\<forall>\<beta>\<in>set \<beta>s. poly Zp \<beta> = (\<Sum>t<l_size lv. poly (nth0 (foldp lv Bs (rs ! k)) t) \<beta> * poly (nth0 (foldp lv As (rs ! k)) t) \<beta>))"
  have ex1: "\<exists>Zp. ?P k Zp" if "k < ?n" for k
  proof -
    have "rs ! k \<in> ?G" using T(1) rs(1) that len nth_mem[of k rs] by auto
    then show ?thesis by (simp add: goodp_def pstep_def)
  qed
  define Zk where "Zk k = (SOME Zp. ?P k Zp)" for k
  have Zk0: "?P k (Zk k)" if "k < ?n" for k unfolding Zk_def by (rule someI_ex) (rule ex1[OF that])
  have Zk: "\<And>k. k < ?n \<Longrightarrow> on_poly d H pt (\<lambda>j. fold_z lv (z j) (h j) (rs ! k)) (Zk k)"
    "\<And>k \<beta>. k < ?n \<Longrightarrow> \<beta> \<in> set \<beta>s \<Longrightarrow> poly (Zk k) \<beta> = (\<Sum>t<l_size lv. poly (nth0 (foldp lv Bs (rs ! k)) t) \<beta> * poly (nth0 (foldp lv As (rs ! k)) t) \<beta>)"
    using Zk0 by blast+
  define Hp where "Hp m = (\<Sum>k<?n. smult (lagv rs k (pnt m)) (Zk k))" for m
  have degH: "degree (Hp m) \<le> d" for m
    unfolding Hp_def
  proof (rule degree_sum_le)
    fix k assume "k \<in> {..<?n}"
    then have "degree (Zk k) \<le> d" using Zk(1)[of k] by (simp add: on_poly_def)
    then show "degree (smult (lagv rs k (pnt m)) (Zk k)) \<le> d" by (rule order_trans[OF degree_smult_le])
  qed simp
  have onH: "poly (Hp m) (pt j) = hval lv (z j) (h j) (Suc m)" if j: "j \<in> H" and m: "m < ?n" for j m
  proof -
    define zq where "zq = (\<Sum>m'<?n. smult (hval lv (z j) (h j) (Suc m')) (lagp (npts ?n) m'))"
    have pz: "poly zq r = fold_z lv (z j) (h j) r" for r
      unfolding zq_def fold_z_def poly_sum by (rule sum.cong) simp_all
    have dz: "degree zq < length rs"
    proof -
      have "degree zq \<le> ?n - 1"
        unfolding zq_def
      proof (rule degree_sum_le)
        fix m' assume "m' \<in> {..<?n}"
        then have "degree (lagp (npts ?n :: 'a list) m') \<le> length (npts ?n :: 'a list) - 1" by (intro degree_lagp) simp
        then have "degree (lagp (npts ?n :: 'a list) m') \<le> ?n - 1" by simp
        then show "degree (smult (hval lv (z j) (h j) (Suc m')) (lagp (npts ?n) m')) \<le> ?n - 1"
          by (rule order_trans[OF degree_smult_le])
      qed simp
      then show ?thesis using len g by simp
    qed
    have "poly (Hp m) (pt j) = (\<Sum>k<?n. poly zq (rs ! k) * lagv rs k (pnt m))"
      unfolding Hp_def poly_sum
    proof (rule sum.cong)
      fix k assume "k \<in> {..<?n}"
      then have "poly (Zk k) (pt j) = fold_z lv (z j) (h j) (rs ! k)" using Zk(1)[of k] j by (simp add: on_poly_def)
      then show "poly (smult (lagv rs k (pnt m)) (Zk k)) (pt j) = poly zq (rs ! k) * lagv rs k (pnt m)" by (simp add: pz)
    qed simp
    also have "\<dots> = poly zq (pnt m)" using lag_interp[OF rs(2) dz, of "pnt m"] len by simp
    also have "\<dots> = (\<Sum>m'<?n. if m' = m then hval lv (z j) (h j) (Suc m) else 0)"
      unfolding zq_def poly_sum by (rule sum.cong) (use d2 m in \<open>auto simp add: lagv_npts_at\<close>)
    also have "\<dots> = hval lv (z j) (h j) (Suc m)" using m by simp
    finally show ?thesis .
  qed
  have slots: "poly (Hp m) \<beta> = poly (qpoly lv (evals As \<beta>) (evals Bs \<beta>)) (pnt m)" if b: "\<beta> \<in> set \<beta>s" for \<beta> m
  proof -
    let ?q = "qpoly lv (evals As \<beta>) (evals Bs \<beta>)"
    have dq: "degree ?q < length rs" using degree_qpoly[of lv "evals As \<beta>" "evals Bs \<beta>"] len g by simp
    have "poly (Hp m) \<beta> = (\<Sum>k<?n. poly ?q (rs ! k) * lagv rs k (pnt m))"
      unfolding Hp_def poly_sum
    proof (rule sum.cong)
      fix k assume "k \<in> {..<?n}"
      then have k: "k < ?n" by simp
      have "poly (Zk k) \<beta> = (\<Sum>t<l_size lv. poly (nth0 (foldp lv Bs (rs ! k)) t) \<beta> * poly (nth0 (foldp lv As (rs ! k)) t) \<beta>)"
        by (rule Zk(2)[OF k b])
      also have "\<dots> = poly ?q (rs ! k)"
        unfolding poly_qpoly by (rule sum.cong) (simp_all add: nth0_def foldp_def poly_lcombp)
      finally show "poly (smult (lagv rs k (pnt m)) (Zk k)) \<beta> = poly ?q (rs ! k) * lagv rs k (pnt m)" by simp
    qed simp
    also have "\<dots> = poly ?q (pnt m)" using lag_interp[OF rs(2) dq, of "pnt m"] len by simp
    finally show ?thesis .
  qed
  define Zp where "Zp = (\<Sum>m<l_groups lv. Hp m)"
  have "degree Zp \<le> d" unfolding Zp_def by (rule degree_sum_le) (simp_all add: degH)
  moreover have "z j = poly Zp (pt j)" if "j \<in> H" for j
  proof -
    have "poly Zp (pt j) = (\<Sum>m<l_groups lv. hval lv (z j) (h j) (Suc m))"
      unfolding Zp_def poly_sum by (rule sum.cong) (use g that in \<open>simp_all add: onH\<close>)
    then show ?thesis by (simp add: hval_sum[OF g(1)])
  qed
  moreover have "poly Zp \<beta> = (\<Sum>i<l_groups lv * l_size lv. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)" if "\<beta> \<in> set \<beta>s" for \<beta>
  proof -
    have "poly Zp \<beta> = (\<Sum>m<l_groups lv. poly (qpoly lv (evals As \<beta>) (evals Bs \<beta>)) (pnt m))"
      unfolding Zp_def poly_sum by (rule sum.cong) (simp_all add: slots[OF that])
    also have "\<dots> = (\<Sum>i<l_groups lv * l_size lv. nth0 (evals Bs \<beta>) i * nth0 (evals As \<beta>) i)"
      by (rule qpoly_groups[OF d1 g(2)])
    finally show ?thesis by simp
  qed
  ultimately have "goodp (l_groups lv * l_size lv) (As, Bs, z)"
    unfolding goodp_def on_poly_def by auto
  with bad show False ..
qed

end

section \<open>All levels\<close>

subsection \<open>A bound for a bind\<close>

lemma bind_bad_bound:
  assumes bnd: "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<notin> B \<Longrightarrow> measure (measure_spmf (f x)) A \<le> \<epsilon>" and eps: "0 \<le> \<epsilon>"
  shows "measure (measure_spmf (p \<bind> f)) A \<le> measure (measure_spmf p) B + \<epsilon>"
proof -
  let ?g = "\<lambda>x. measure (measure_spmf (f x)) A"
  let ?I = "\<lambda>x. indicator B x :: real"
  have v: "(\<lambda>y. y \<in> A) -` {True} = A" by auto
  have iI: "integrable (measure_spmf p) ?I"
    by (rule measure_spmf.integrable_const_bound[where B=1]) auto
  have iE: "integrable (measure_spmf p) (\<lambda>x. \<epsilon>)" by simp
  have mI: "(\<integral>x. ?I x \<partial>measure_spmf p) = measure (measure_spmf p) B" by simp
  have "measure (measure_spmf (p \<bind> f)) A = spmf (map_spmf (\<lambda>y. y \<in> A) (p \<bind> f)) True"
    by (simp only: spmf_map v)
  also have "\<dots> = (\<integral>x. ?g x \<partial>measure_spmf p)"
    by (simp only: map_bind_spmf o_def spmf_bind spmf_map v)
  also have "\<dots> \<le> (\<integral>x. ?I x + \<epsilon> \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) ?g"
      by (rule measure_spmf.integrable_const_bound[where B=1])
         (auto simp add: measure_spmf.subprob_measure_le_1)
    show "integrable (measure_spmf p) (\<lambda>x. ?I x + \<epsilon>)" by (rule Bochner_Integration.integrable_add[OF iI iE])
    show "AE x in measure_spmf p. ?g x \<le> ?I x + \<epsilon>"
      unfolding AE_measure_spmf_iff
    proof
      fix x assume x: "x \<in> set_spmf p"
      show "?g x \<le> ?I x + \<epsilon>"
      proof (cases "x \<in> B")
        case True
        then show ?thesis using measure_spmf.subprob_measure_le_1[of "f x" A] eps by simp
      next
        case False
        then show ?thesis using bnd[OF x False] by simp
      qed
    qed
  qed
  also have "\<dots> = (\<integral>x. ?I x \<partial>measure_spmf p) + (\<integral>x. \<epsilon> \<partial>measure_spmf p)"
    by (rule Bochner_Integration.integral_add[OF iI iE])
  finally have le1: "measure (measure_spmf (p \<bind> f)) A \<le> measure (measure_spmf p) B + (\<integral>x. \<epsilon> \<partial>measure_spmf p)"
    unfolding mI .
  have "(\<integral>x. \<epsilon> \<partial>measure_spmf p) = measure (measure_spmf p) (space (measure_spmf p)) * \<epsilon>"
    by (simp only: lebesgue_integral_const real_scaleR_def)
  with le1 have "measure (measure_spmf (p \<bind> f)) A
      \<le> measure (measure_spmf p) B + measure (measure_spmf p) (space (measure_spmf p)) * \<epsilon>" by simp
  moreover have "measure (measure_spmf p) (space (measure_spmf p)) * \<epsilon> \<le> 1 * \<epsilon>"
    by (rule mult_right_mono[OF measure_spmf.subprob_measure_le_1 eps])
  ultimately show ?thesis by simp
qed

lemma measure_mono_support:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<in> A \<Longrightarrow> x \<in> B"
  shows "measure (measure_spmf p) A \<le> measure (measure_spmf p) B"
  by (rule measure_spmf.finite_measure_mono_AE) (use assms in auto)

subsection \<open>The game\<close>

text \<open>
  \<open>sq_game\<close>: the levels, one after the other. At each level the reduced shares of the members
  are given by \<open>adv\<close>, an arbitrary function of the fold challenges drawn so far (the products
  of a level are fixed before its coin: the round \<open>MulReturn(l)\<close> and its signed roots come
  before the reveals of \<open>Coin(l + 1)\<close>); then the fold challenge is drawn. On entering the
  last level the random pair \<open>rp\<close> is appended. \<open>chain\<close> says that the levels fit: the pairs
  left by a level are covered by the groups of the next, and the claim of the last level is
  exactly about the pairs left by the one before (the random pair is not part of the claim).
\<close>

definition psnoc :: "('i, 'a::field) pstate \<Rightarrow> 'a poly \<times> 'a poly \<Rightarrow> ('i, 'a) pstate" where
  "psnoc S rp = (case S of (As, Bs, z) \<Rightarrow> (As @ [fst rp], Bs @ [snd rp], z))"

definition nxt :: "level \<Rightarrow> nat \<Rightarrow> 'a poly \<times> 'a poly \<Rightarrow> ('i, 'a::field) pstate \<Rightarrow> ('i \<Rightarrow> 'a list) \<Rightarrow> 'a \<Rightarrow> ('i, 'a) pstate" where
  "nxt lv k rp S h r = (if k = 1 then psnoc (pstep lv S h r) rp else pstep lv S h r)"

primrec sq_game :: "level list \<Rightarrow> 'a poly \<times> 'a poly \<Rightarrow> ('a list \<Rightarrow> 'i \<Rightarrow> 'a list) \<Rightarrow> 'a list
    \<Rightarrow> ('i, 'a::{field,finite}) pstate \<Rightarrow> ('i, 'a) pstate spmf" where
  "sq_game [] rp adv hist S = return_spmf S"
| "sq_game (lv # lvs) rp adv hist S = spmf_of_set UNIV \<bind> (\<lambda>r.
     sq_game lvs rp adv (hist @ [r])
       (nxt lv (length lvs) rp S (adv hist) r))"

primrec chain :: "level list \<Rightarrow> bool" where
  "chain [] = True"
| "chain (lv # lvs) = (case lvs of [] \<Rightarrow> True
     | lv' # rest \<Rightarrow> (if rest = [] then l_groups lv' * l_size lv' = l_size lv
                      else l_size lv \<le> l_groups lv' * l_size lv') \<and> chain lvs)"

definition gbound :: "level list \<Rightarrow> nat" where
  "gbound lvs = (\<Sum>lv\<leftarrow>lvs. 2 * l_total lv - 2)"

definition pstart :: "'a::field list \<Rightarrow> 'a poly list \<Rightarrow> ('i \<Rightarrow> 'a list) \<Rightarrow> ('i, 'a) pstate" where
  "pstart \<gamma> Xs c = (map2 smult \<gamma> Xs, take (length \<gamma>) Xs, \<lambda>j. \<Sum>i<length \<gamma>. \<gamma> ! i * (nth0 (c j) i * nth0 (c j) i))"

text \<open>The analysis state is the coded computation at every member that follows the program.\<close>

definition member :: "('i \<Rightarrow> 'a::field) \<Rightarrow> ('i, 'a) pstate \<Rightarrow> 'i \<Rightarrow> 'a list \<times> 'a list \<times> 'a" where
  "member pt S j = (case S of (As, Bs, z) \<Rightarrow> (evals As (pt j), evals Bs (pt j), z j))"

lemma member_pstart:
  "member pt (pstart \<gamma> Xs c) j = gs_start \<gamma> (evals Xs (pt j)) (c j)"
proof -
  have "map (\<lambda>p. poly p x) (map2 smult \<gamma> Xs) = map2 (*) \<gamma> (map (\<lambda>p. poly p x) Xs)" for x
    by (induction \<gamma> Xs rule: list_induct2') simp_all
  then show ?thesis by (simp add: member_def pstart_def gs_start_def evals_def take_map)
qed

lemma member_pstep:
  "member pt (pstep lv (As, Bs, z) h r) j = fold_level lv (evals As (pt j)) (evals Bs (pt j)) (z j) (h j) r"
  by (simp add: member_def pstep_def fold_level_def evals_foldp)

lemma member_psnoc:
  "member pt (psnoc (As, Bs, z) rp) j = (evals As (pt j) @ [poly (fst rp) (pt j)], evals Bs (pt j) @ [poly (snd rp) (pt j)], z j)"
  by (simp add: member_def psnoc_def evals_def)

context
  fixes d :: nat and H :: "'i set" and pt :: "'i \<Rightarrow> 'a::{field,finite}" and \<beta>s :: "'a list"
begin

abbreviation "gd \<equiv> goodp d H pt \<beta>s"

lemma goodp_pad:
  assumes "length As = n" "length Bs = n" "n \<le> cnt"
  shows "gd cnt (As, Bs, z) = gd n (As, Bs, z)"
proof -
  have "(\<Sum>i<cnt. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>) = (\<Sum>i<n. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)" for \<beta>
    by (rule sum.mono_neutral_right) (use assms in \<open>auto simp add: nth0_def\<close>)
  then show ?thesis by (simp add: goodp_def)
qed

lemma goodp_snoc:
  assumes "length As = n" "length Bs = n"
  shows "gd n (psnoc (As, Bs, z) rp) = gd n (As, Bs, z)"
proof -
  have "(\<Sum>i<n. poly (nth0 (Bs @ [snd rp]) i) \<beta> * poly (nth0 (As @ [fst rp]) i) \<beta>)
      = (\<Sum>i<n. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)" for \<beta>
    by (rule sum.cong) (use assms in \<open>simp_all add: nth0_def nth_append\<close>)
  then show ?thesis by (simp add: goodp_def psnoc_def)
qed

text \<open>If the claim that enters the first level is false, the claim that leaves the last level
  is true with probability at most \<open>sum (2 total - 2) / |K|\<close>, whatever the kings return.\<close>

theorem levels_sound:
  fixes S :: "('i, 'a) pstate"
  assumes inj: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..N}"
  shows "\<lbrakk>lvs \<noteq> []; chain lvs; \<forall>lv\<in>set lvs. 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> N;
          \<not> gd (l_groups (hd lvs) * l_size (hd lvs)) S\<rbrakk>
     \<Longrightarrow> measure (measure_spmf (sq_game lvs rp adv hist S)) {S'. gd (l_size (last lvs)) S'}
           \<le> real (gbound lvs) / real CARD('a)"
proof (induction lvs arbitrary: S hist)
  case Nil
  then show ?case by simp
next
  case (Cons lv lvs)
  obtain As Bs z where S: "S = (As, Bs, z)" by (cases S)
  let ?B = "{r. gd (l_size lv) (pstep lv S (adv hist) r)}"
  let ?A = "{S'. gd (l_size (last (lv # lvs))) S'}"
  have lv: "1 \<le> l_groups lv" "l_groups lv \<le> l_total lv" "2 * l_total lv \<le> N" using Cons.prems(3) by simp_all
  have dn: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..2 * l_total lv}" by (rule inj_on_subset[OF inj]) (use lv(3) in simp)
  have nb0: "\<not> gd (l_groups lv * l_size lv) (As, Bs, z)" using Cons.prems(4) S by simp
  have cB: "card ?B \<le> 2 * l_total lv - 2" unfolding S by (rule level_sound[OF dn lv(1,2) nb0])
  have mB: "measure (measure_spmf (spmf_of_set (UNIV :: 'a set))) ?B = real (card ?B) / real CARD('a)"
    by (simp add: measure_spmf_of_set)
  have tail: "measure (measure_spmf (sq_game lvs rp adv (hist @ [r])
        (nxt lv (length lvs) rp S (adv hist) r))) ?A
      \<le> real (gbound lvs) / real CARD('a)" if r: "r \<notin> ?B" for r
  proof (cases "lvs = []")
    case True
    then show ?thesis using r
      by (simp add: gbound_def nxt_def measure_spmf_return_spmf measure_return indicator_def)
  next
    case False
    obtain As' Bs' z' where S': "pstep lv S (adv hist) r = (As', Bs', z')" by (cases "pstep lv S (adv hist) r")
    have len: "length As' = l_size lv" "length Bs' = l_size lv" using S' by (auto simp add: pstep_def S)
    have nb: "\<not> gd (l_size lv) (As', Bs', z')" using r S' by simp
    obtain lv' rest where l: "lvs = lv' # rest" using False by (cases lvs) auto
    have c: "chain lvs" using Cons.prems(2) l by simp
    have w: "\<forall>lv\<in>set lvs. 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> N" using Cons.prems(3) by simp
    have nb': "\<not> gd (l_groups (hd lvs) * l_size (hd lvs))
        (nxt lv (length lvs) rp S (adv hist) r)"
    proof (cases "rest = []")
      case True
      then have eq: "l_groups lv' * l_size lv' = l_size lv" using Cons.prems(2) l by simp
      have "gd (l_size lv) (psnoc (As', Bs', z') rp) = gd (l_size lv) (As', Bs', z')" by (rule goodp_snoc[OF len])
      then show ?thesis using nb True l S' eq by (simp add: nxt_def)
    next
      case False
      then have le: "l_size lv \<le> l_groups lv' * l_size lv'" using Cons.prems(2) l by simp
      have "gd (l_groups lv' * l_size lv') (As', Bs', z') = gd (l_size lv) (As', Bs', z')" by (rule goodp_pad[OF len le])
      then show ?thesis using nb False l S' by (simp add: nxt_def)
    qed
    have "measure (measure_spmf (sq_game lvs rp adv (hist @ [r])
        (nxt lv (length lvs) rp S (adv hist) r))) {S'. gd (l_size (last lvs)) S'}
      \<le> real (gbound lvs) / real CARD('a)"
      by (rule Cons.IH[OF False c w nb'])
    then show ?thesis using False by simp
  qed
  have "measure (measure_spmf (sq_game (lv # lvs) rp adv hist S)) ?A
      \<le> measure (measure_spmf (spmf_of_set (UNIV :: 'a set))) ?B + real (gbound lvs) / real CARD('a)"
    unfolding sq_game.simps
  proof (rule bind_bad_bound)
    fix r :: 'a assume "r \<notin> ?B"
    then show "measure (measure_spmf (sq_game lvs rp adv (hist @ [r])
        (nxt lv (length lvs) rp S (adv hist) r))) ?A
      \<le> real (gbound lvs) / real CARD('a)" by (rule tail)
  qed simp
  also have "\<dots> \<le> real (2 * l_total lv - 2) / real CARD('a) + real (gbound lvs) / real CARD('a)"
    unfolding mB using cB by (simp add: divide_right_mono)
  also have "\<dots> = real (gbound (lv # lvs)) / real CARD('a)" by (simp add: gbound_def add_divide_distrib)
  finally show ?case .
qed

subsection \<open>Coin 0\<close>

text \<open>
  A row is right if the members' values of \<open>C^2\<close> (on \<open>H\<close>) lie on a polynomial of degree at
  most \<open>d\<close> whose slot values are the squares of the slot values of the shared row \<open>X\<close>. If
  some row is not right, the claim that enters the first level is true for at most a fraction
  \<open>1 / |K|\<close> of the weights \<open>gamma\<close>.
\<close>

definition row_ok :: "'a poly \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> bool" where
  "row_ok X cc \<longleftrightarrow> (\<exists>Q. on_poly d H pt (\<lambda>j. cc j * cc j) Q \<and> (\<forall>\<beta>\<in>set \<beta>s. poly Q \<beta> = poly X \<beta> * poly X \<beta>))"

theorem gamma_sound:
  fixes Xs :: "'a poly list" and c :: "'i \<Rightarrow> 'a list"
  assumes len: "length Xs = R" and i0: "i0 < R" and cnt: "R \<le> cnt"
    and bad: "\<not> row_ok (Xs ! i0) (\<lambda>j. nth0 (c j) i0)"
  shows "card {\<gamma>. length \<gamma> = R \<and> gd cnt (pstart \<gamma> Xs c)} * CARD('a) \<le> CARD('a) ^ R"
proof -
  let ?P = "{\<gamma> :: 'a list. length \<gamma> = R \<and> gd cnt (pstart \<gamma> Xs c)}"
  define W where "W \<gamma> Zp \<longleftrightarrow> on_poly d H pt (\<lambda>j. \<Sum>i<R. \<gamma> ! i * (nth0 (c j) i * nth0 (c j) i)) Zp
      \<and> (\<forall>\<beta>\<in>set \<beta>s. poly Zp \<beta> = (\<Sum>i<R. \<gamma> ! i * (poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>)))" for \<gamma> Zp
  have PW: "\<exists>Zp. W \<gamma> Zp" if "\<gamma> \<in> ?P" for \<gamma>
  proof -
    have l: "length \<gamma> = R" using that by simp
    have "(\<Sum>i<cnt. poly (nth0 (take (length \<gamma>) Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)
        = (\<Sum>i<R. \<gamma> ! i * (poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>))" for \<beta>
    proof -
      have "(\<Sum>i<cnt. poly (nth0 (take (length \<gamma>) Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)
          = (\<Sum>i<R. poly (nth0 (take (length \<gamma>) Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)"
        by (rule sum.mono_neutral_right) (use l len cnt in \<open>auto simp add: nth0_def\<close>)
      also have "\<dots> = (\<Sum>i<R. \<gamma> ! i * (poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>))"
        by (rule sum.cong) (use l len in \<open>simp_all add: nth0_def mult_ac\<close>)
      finally show ?thesis .
    qed
    then have "(\<Sum>i<cnt. poly (nth0 (take R Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)
        = (\<Sum>i<R. \<gamma> ! i * (poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>))" for \<beta> by (simp add: l)
    moreover have "gd cnt (pstart \<gamma> Xs c)" using that by simp
    ultimately show ?thesis by (auto simp add: goodp_def pstart_def W_def l)
  qed
  have inj: "inj_on (\<lambda>u. (fst u)[i0 := snd u]) (?P \<times> (UNIV :: 'a set))"
  proof (rule inj_onI)
    fix u v assume u: "u \<in> ?P \<times> (UNIV :: 'a set)" and v: "v \<in> ?P \<times> (UNIV :: 'a set)"
      and eq: "(fst u)[i0 := snd u] = (fst v)[i0 := snd v]"
    obtain \<gamma> x where uu: "u = (\<gamma>, x)" by (cases u)
    obtain \<gamma>' x' where vv: "v = (\<gamma>', x')" by (cases v)
    have l: "length \<gamma> = R" "length \<gamma>' = R" and P: "\<gamma> \<in> ?P" "\<gamma>' \<in> ?P" using u v uu vv by auto
    have e: "\<gamma>[i0 := x] = \<gamma>'[i0 := x']" using eq uu vv by simp
    have xx: "x = x'" using arg_cong[OF e, of "\<lambda>l. l ! i0"] l i0 by simp
    have off: "\<gamma> ! i = \<gamma>' ! i" if "i < R" "i \<noteq> i0" for i using arg_cong[OF e, of "\<lambda>l. l ! i"] that l by simp
    have at: "\<gamma> ! i0 = \<gamma>' ! i0"
    proof (rule ccontr)
      assume ne: "\<gamma> ! i0 \<noteq> \<gamma>' ! i0"
      define \<delta> where "\<delta> = \<gamma> ! i0 - \<gamma>' ! i0"
      have \<delta>: "\<delta> \<noteq> 0" using ne by (simp add: \<delta>_def)
      have cancel: "inverse \<delta> * (\<delta> * X) = X" for X :: 'a using \<delta> by (simp add: mult.assoc[symmetric])
      obtain Zp Zp' where Z: "W \<gamma> Zp" "W \<gamma>' Zp'" using PW[OF P(1)] PW[OF P(2)] by blast
      have dif: "(\<Sum>i<R. \<gamma> ! i * f i) - (\<Sum>i<R. \<gamma>' ! i * f i) = \<delta> * f i0" for f :: "nat \<Rightarrow> 'a"
      proof -
        have "(\<Sum>i<R. \<gamma> ! i * f i) - (\<Sum>i<R. \<gamma>' ! i * f i) = (\<Sum>i<R. (\<gamma> ! i - \<gamma>' ! i) * f i)"
          by (simp add: sum_subtractf left_diff_distrib)
        also have "\<dots> = (\<Sum>i<R. if i = i0 then \<delta> * f i0 else 0)"
          by (rule sum.cong) (auto simp add: off \<delta>_def)
        also have "\<dots> = \<delta> * f i0" using i0 by simp
        finally show ?thesis .
      qed
      let ?Q = "smult (inverse \<delta>) (Zp - Zp')"
      have dZ: "degree Zp \<le> d" "degree Zp' \<le> d" using Z by (simp_all add: W_def on_poly_def)
      have "degree ?Q \<le> d" by (rule order_trans[OF degree_smult_le degree_diff_le[OF dZ]])
      moreover have "nth0 (c j) i0 * nth0 (c j) i0 = poly ?Q (pt j)" if "j \<in> H" for j
      proof -
        have "poly (Zp - Zp') (pt j) = \<delta> * (nth0 (c j) i0 * nth0 (c j) i0)"
          using Z that dif[of "\<lambda>i. nth0 (c j) i * nth0 (c j) i"] by (simp add: W_def on_poly_def)
        then show ?thesis by (simp add: cancel)
      qed
      moreover have "poly ?Q \<beta> = poly (Xs ! i0) \<beta> * poly (Xs ! i0) \<beta>" if "\<beta> \<in> set \<beta>s" for \<beta>
      proof -
        have "poly (Zp - Zp') \<beta> = \<delta> * (poly (Xs ! i0) \<beta> * poly (Xs ! i0) \<beta>)"
          using Z that dif[of "\<lambda>i. poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>"] by (simp add: W_def)
        then show ?thesis by (simp add: cancel)
      qed
      ultimately have "row_ok (Xs ! i0) (\<lambda>j. nth0 (c j) i0)" unfolding row_ok_def on_poly_def by blast
      with bad show False ..
    qed
    have "\<gamma> = \<gamma>'"
    proof (rule nth_equalityI)
      show "length \<gamma> = length \<gamma>'" using l by simp
      show "\<gamma> ! i = \<gamma>' ! i" if "i < length \<gamma>" for i using that l off[of i] at by (cases "i = i0") simp_all
    qed
    then show "u = v" using uu vv xx by simp
  qed
  have "card (?P \<times> (UNIV :: 'a set)) \<le> card {\<gamma> :: 'a list. length \<gamma> = R}"
  proof (rule card_inj_on_le[OF inj])
    show "(\<lambda>u. (fst u)[i0 := snd u]) ` (?P \<times> UNIV) \<subseteq> {\<gamma>. length \<gamma> = R}" by auto
    show "finite {\<gamma> :: 'a list. length \<gamma> = R}" using finite_lists_length_eq[of "UNIV :: 'a set" R] by simp
  qed
  moreover have "card {\<gamma> :: 'a list. length \<gamma> = R} = CARD('a) ^ R"
    using card_lists_length_eq[of "UNIV :: 'a set" R] by simp
  ultimately show ?thesis by (simp add: card_cartesian_product)
qed

subsection \<open>The check\<close>

text \<open>
  \<open>sq_pass M\<close>: some posting by all members \<open>M\<close> that agrees on \<open>H\<close> with the values the program
  computes (\<open>ga[0]\<close>, \<open>gb[0]\<close>, \<open>gz\<close>) passes \<open>sq_check\<close>. The other members post what they like,
  after the challenges and the values of \<open>H\<close> are known.
\<close>

definition sq_pass :: "'i set \<Rightarrow> ('i, 'a) pstate \<Rightarrow> bool" where
  "sq_pass M S \<longleftrightarrow> (case S of (As, Bs, z) \<Rightarrow>
     \<exists>va vb vc. (\<forall>j\<in>H. va j = poly (nth0 As 0) (pt j) \<and> vb j = poly (nth0 Bs 0) (pt j) \<and> vc j = z j)
        \<and> sq_check d M pt \<beta>s va vb vc)"

definition degs :: "('i, 'a) pstate \<Rightarrow> bool" where
  "degs S \<longleftrightarrow> (case S of (As, Bs, z) \<Rightarrow> \<forall>p\<in>set As \<union> set Bs. degree p \<le> d)"

lemma degs_pstep:
  assumes "degs S"
  shows "degs (pstep lv S h r)"
proof -
  obtain As Bs z where S: "S = (As, Bs, z)" by (cases S)
  have a: "\<And>p. p \<in> set As \<Longrightarrow> degree p \<le> d" and b: "\<And>p. p \<in> set Bs \<Longrightarrow> degree p \<le> d"
    using assms S by (auto simp add: degs_def)
  show ?thesis unfolding S degs_def pstep_def using degree_foldp[OF a] degree_foldp[OF b] by auto
qed

lemma degs_nxt:
  assumes "degs S" "degree (fst rp) \<le> d" "degree (snd rp) \<le> d"
  shows "degs (nxt lv k rp S h r)"
proof -
  obtain As' Bs' z' where S': "pstep lv S h r = (As', Bs', z')" by (cases "pstep lv S h r")
  have "degs (As', Bs', z')" using degs_pstep[OF assms(1), of lv h r] S' by simp
  then show ?thesis using assms(2,3) by (auto simp add: nxt_def S' degs_def psnoc_def)
qed

lemma degs_game:
  "S' \<in> set_spmf (sq_game lvs rp adv hist S) \<Longrightarrow> degs S \<Longrightarrow> degree (fst rp) \<le> d \<Longrightarrow> degree (snd rp) \<le> d \<Longrightarrow> degs S'"
proof (induction lvs arbitrary: S hist)
  case Nil
  then show ?case by simp
next
  case (Cons lv lvs)
  from Cons.prems(1) obtain r where r: "S' \<in> set_spmf (sq_game lvs rp adv (hist @ [r]) (nxt lv (length lvs) rp S (adv hist) r))"
    by (auto simp add: set_bind_spmf)
  have "degs (nxt lv (length lvs) rp S (adv hist) r)" by (rule degs_nxt[OF Cons.prems(2,3,4)])
  then show ?case by (rule Cons.IH[OF r _ Cons.prems(3,4)])
qed

lemma degs_pstart:
  assumes "\<And>p. p \<in> set Xs \<Longrightarrow> degree p \<le> d"
  shows "degs (pstart \<gamma> Xs c)"
proof -
  have "degree p \<le> d" if "p \<in> set (map2 smult \<gamma> Xs)" for p
  proof -
    from that obtain g X where gX: "(g, X) \<in> set (zip \<gamma> Xs)" "p = smult g X" by auto
    have "X \<in> set Xs" using gX(1) by (rule set_zip_rightD)
    then show ?thesis using assms[of X] degree_smult_le[of g X] gX(2) by simp
  qed
  moreover have "degree p \<le> d" if "p \<in> set (take (length \<gamma>) Xs)" for p
    using assms in_set_takeD[OF that] by simp
  ultimately show ?thesis by (auto simp add: degs_def pstart_def)
qed

lemma sq_pass_good:
  assumes fin: "finite H" and inj: "inj_on pt H" and c: "d < card H" and HM: "H \<subseteq> M"
    and dg: "degs (As, Bs, z)" and pass: "sq_pass M (As, Bs, z)"
  shows "gd 1 (As, Bs, z)"
proof -
  from pass obtain va vb vc where v0: "\<forall>j\<in>H. va j = poly (nth0 As 0) (pt j) \<and> vb j = poly (nth0 Bs 0) (pt j) \<and> vc j = z j"
    and chk: "sq_check d M pt \<beta>s va vb vc"
    unfolding sq_pass_def prod.case by blast
  from chk obtain pa pb pc where p: "on_poly d M pt va pa" "on_poly d M pt vb pb" "on_poly d M pt vc pc"
    and p4: "\<forall>\<beta>\<in>set \<beta>s. poly pa \<beta> * poly pb \<beta> = poly pc \<beta>"
    unfolding sq_check_def by blast
  have v: "\<And>j. j \<in> H \<Longrightarrow> va j = poly (nth0 As 0) (pt j)"
      "\<And>j. j \<in> H \<Longrightarrow> vb j = poly (nth0 Bs 0) (pt j)" "\<And>j. j \<in> H \<Longrightarrow> vc j = z j"
    using v0 by auto
  have dA: "degree (nth0 As 0) \<le> d" "degree (nth0 Bs 0) \<le> d"
    using dg by (auto simp add: degs_def intro!: degree_nth0)
  have pa: "degree pa \<le> d" "\<And>j. j \<in> M \<Longrightarrow> va j = poly pa (pt j)" using p(1) by (simp_all add: on_poly_def)
  have pb: "degree pb \<le> d" "\<And>j. j \<in> M \<Longrightarrow> vb j = poly pb (pt j)" using p(2) by (simp_all add: on_poly_def)
  have ea: "pa = nth0 As 0"
  proof (rule poly_eq_on[OF fin inj c pa(1) dA(1)])
    fix i assume i: "i \<in> H"
    have m: "i \<in> M" using i HM by blast
    show "poly pa (pt i) = poly (nth0 As 0) (pt i)" using pa(2)[OF m] v(1)[OF i] by simp
  qed
  have eb: "pb = nth0 Bs 0"
  proof (rule poly_eq_on[OF fin inj c pb(1) dA(2)])
    fix i assume i: "i \<in> H"
    have m: "i \<in> M" using i HM by blast
    show "poly pb (pt i) = poly (nth0 Bs 0) (pt i)" using pb(2)[OF m] v(2)[OF i] by simp
  qed
  have pc: "degree pc \<le> d" "\<And>j. j \<in> M \<Longrightarrow> vc j = poly pc (pt j)" using p(3) by (simp_all add: on_poly_def)
  have oz: "on_poly d H pt z pc"
    unfolding on_poly_def
  proof (intro conjI ballI)
    show "degree pc \<le> d" by (rule pc(1))
    fix j assume j: "j \<in> H"
    have m: "j \<in> M" using j HM by blast
    show "z j = poly pc (pt j)" using pc(2)[OF m] v(3)[OF j] by simp
  qed
  have sl: "\<forall>\<beta>\<in>set \<beta>s. poly pc \<beta> = (\<Sum>i<1. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)"
  proof
    fix \<beta> assume b: "\<beta> \<in> set \<beta>s"
    have "poly pa \<beta> * poly pb \<beta> = poly pc \<beta>" using p4 b by blast
    then have "poly (nth0 Bs 0) \<beta> * poly (nth0 As 0) \<beta> = poly pc \<beta>" unfolding ea eb by (simp only: mult.commute)
    then show "poly pc \<beta> = (\<Sum>i<1. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)" by simp
  qed
  show ?thesis unfolding goodp_def prod.case using oz sl by blast
qed

text \<open>The whole check: the weights \<open>gamma\<close> of coin 0, then the levels.\<close>

definition sq_full :: "level list \<Rightarrow> 'a poly \<times> 'a poly \<Rightarrow> ('a list \<Rightarrow> 'a list \<Rightarrow> 'i \<Rightarrow> 'a list) \<Rightarrow> 'a poly list
    \<Rightarrow> ('i \<Rightarrow> 'a list) \<Rightarrow> ('i, 'a) pstate spmf" where
  "sq_full lvs rp adv Xs c = spmf_of_set {\<gamma>. length \<gamma> = length Xs} \<bind> (\<lambda>\<gamma>. sq_game lvs rp (adv \<gamma>) [] (pstart \<gamma> Xs c))"

text \<open>
  Soundness. The rows \<open>Xs\<close> and the random pair are sharings of degree at most \<open>d\<close> (as held by
  the members of \<open>H\<close>, of which there are more than \<open>d\<close>); \<open>c j\<close> are the values of the
  polynomials \<open>C\<close> that member \<open>j\<close> holds. If some row is not right (\<open>row_ok\<close>), then whatever
  the kings return at each level, as a function of the weights and of the earlier fold
  challenges, and whatever the members outside \<open>H\<close> post, the check passes with probability at
  most \<open>(1 + sum over the levels of (2 total - 2)) / |K|\<close>.
\<close>

theorem packed_square_sound:
  assumes inj: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..N}"
    and lvs: "lvs \<noteq> []" "chain lvs" "\<forall>lv\<in>set lvs. 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> N"
    and cover: "length Xs \<le> l_groups (hd lvs) * l_size (hd lvs)" and last1: "l_size (last lvs) = 1"
    and fin: "finite H" and injp: "inj_on pt H" and c: "d < card H" and HM: "H \<subseteq> M"
    and dX: "\<And>p. p \<in> set Xs \<Longrightarrow> degree p \<le> d" and drp: "degree (fst rp) \<le> d" "degree (snd rp) \<le> d"
    and bad: "i0 < length Xs" "\<not> row_ok (Xs ! i0) (\<lambda>j. nth0 (c j) i0)"
  shows "measure (measure_spmf (sq_full lvs rp adv Xs c)) {S'. sq_pass M S'} \<le> (1 + real (gbound lvs)) / real CARD('a)"
proof -
  let ?R = "length Xs" and ?cnt = "l_groups (hd lvs) * l_size (hd lvs)"
  let ?U = "spmf_of_set {\<gamma> :: 'a list. length \<gamma> = ?R}"
  let ?B = "{\<gamma>. gd ?cnt (pstart \<gamma> Xs c)}"
  have cU: "card {\<gamma> :: 'a list. length \<gamma> = ?R} = CARD('a) ^ ?R"
    using card_lists_length_eq[of "UNIV :: 'a set" ?R] by simp
  have gs: "card {\<gamma>. length \<gamma> = ?R \<and> gd ?cnt (pstart \<gamma> Xs c)} * CARD('a) \<le> CARD('a) ^ ?R"
    by (rule gamma_sound[OF refl bad(1) cover bad(2)])
  have eqs: "{\<gamma>. length \<gamma> = ?R} \<inter> ?B = {\<gamma>. length \<gamma> = ?R \<and> gd ?cnt (pstart \<gamma> Xs c)}" by auto
  have "card {\<gamma> :: 'a list. length \<gamma> = ?R} \<noteq> 0" by (simp add: cU)
  then have fne: "finite {\<gamma> :: 'a list. length \<gamma> = ?R}" "{\<gamma> :: 'a list. length \<gamma> = ?R} \<noteq> {}"
    by (auto simp add: card_eq_0_iff)
  have "measure (measure_spmf ?U) ?B
      = real (card ({\<gamma>. length \<gamma> = ?R} \<inter> ?B)) / real (card {\<gamma> :: 'a list. length \<gamma> = ?R})"
    using fne by (simp add: measure_spmf_of_set)
  then have "measure (measure_spmf ?U) ?B
      = real (card {\<gamma>. length \<gamma> = ?R \<and> gd ?cnt (pstart \<gamma> Xs c)}) / real (CARD('a) ^ ?R)"
    unfolding eqs cU .
  also have "\<dots> \<le> 1 / real CARD('a)" by (rule nat_frac_le[OF gs]) simp_all
  finally have mB: "measure (measure_spmf ?U) ?B \<le> 1 / real CARD('a)" .
  have "measure (measure_spmf (sq_full lvs rp adv Xs c)) {S'. sq_pass M S'}
      \<le> measure (measure_spmf (sq_full lvs rp adv Xs c)) {S'. gd 1 S'}"
  proof (rule measure_mono_support)
    fix S' assume s: "S' \<in> set_spmf (sq_full lvs rp adv Xs c)" and p: "S' \<in> {S'. sq_pass M S'}"
    from s obtain \<gamma> where g: "S' \<in> set_spmf (sq_game lvs rp (adv \<gamma>) [] (pstart \<gamma> Xs c))"
      by (auto simp add: sq_full_def set_bind_spmf)
    have dS: "degs S'" by (rule degs_game[OF g degs_pstart[OF dX] drp])
    obtain As Bs z where S': "S' = (As, Bs, z)" by (cases S')
    have "gd 1 (As, Bs, z)" by (rule sq_pass_good[OF fin injp c HM]) (use dS p S' in simp_all)
    then show "S' \<in> {S'. gd 1 S'}" using S' by simp
  qed
  also have "\<dots> \<le> measure (measure_spmf ?U) ?B + real (gbound lvs) / real CARD('a)"
    unfolding sq_full_def
  proof (rule bind_bad_bound)
    fix \<gamma> :: "'a list" assume "\<gamma> \<notin> ?B"
    then have nb: "\<not> gd ?cnt (pstart \<gamma> Xs c)" by simp
    show "measure (measure_spmf (sq_game lvs rp (adv \<gamma>) [] (pstart \<gamma> Xs c))) {S'. gd 1 S'} \<le> real (gbound lvs) / real CARD('a)"
      using levels_sound[OF inj lvs nb, where rp = rp and adv = "adv \<gamma>" and hist = "[]"] last1 by simp
  qed simp
  finally show ?thesis using mB by (simp add: add_divide_distrib)
qed

subsection \<open>Completeness\<close>

text \<open>
  \<open>honest_h\<close>: the reduced shares of a level are sharings of degree at most \<open>d\<close> of the slot
  values of the products (\<open>Hs\<close> in the order of \<open>sent\<close>). \<open>king_reduced\<close> below shows that this
  is what a member computes when the basis and the king follow the program. Then a true claim
  stays true through the level (\<open>level_complete\<close>), so the three opened sharings of a run in
  which every row is right pass the check.
\<close>

definition honest_h :: "level \<Rightarrow> 'a poly list \<Rightarrow> 'a poly list \<Rightarrow> 'a poly list \<Rightarrow> bool" where
  "honest_h lv As Bs Hs \<longleftrightarrow> (\<forall>m<2 * l_total lv - 1. Suc m \<noteq> l_groups lv \<longrightarrow>
      degree (nth0 Hs (hpos lv (Suc m))) \<le> d
      \<and> (\<forall>\<beta>\<in>set \<beta>s. poly (nth0 Hs (hpos lv (Suc m))) \<beta> = lprod lv (evals As \<beta>) (evals Bs \<beta>) (Suc m)))"

theorem level_complete:
  assumes dn: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..2 * l_total lv}" and g: "1 \<le> l_groups lv" "l_groups lv \<le> l_total lv"
    and good: "gd (l_groups lv * l_size lv) (As, Bs, z)" and hh: "honest_h lv As Bs Hs"
  shows "gd (l_size lv) (pstep lv (As, Bs, z) (\<lambda>j. evals Hs (pt j)) r)"
proof -
  from good obtain Zp where Zp: "degree Zp \<le> d" "\<And>j. j \<in> H \<Longrightarrow> z j = poly Zp (pt j)"
    "\<And>\<beta>. \<beta> \<in> set \<beta>s \<Longrightarrow> poly Zp \<beta> = (\<Sum>i<l_groups lv * l_size lv. poly (nth0 Bs i) \<beta> * poly (nth0 As i) \<beta>)"
    by (auto simp add: goodp_def on_poly_def)
  let ?n = "2 * l_total lv - 1"
  define HV where "HV m = (if Suc m = l_groups lv then Zp - (\<Sum>m'<l_groups lv - 1. nth0 Hs m') else nth0 Hs (hpos lv (Suc m)))" for m
  define Zq where "Zq = (\<Sum>m<?n. smult (lagrange_at ?n r ! m) (HV m))"
  have hv: "poly (HV m) x = hval lv (poly Zp x) (evals Hs x) (Suc m)" for m x
    by (simp add: HV_def hval_def poly_sum)
  have pz: "poly Zq x = fold_z lv (poly Zp x) (evals Hs x) r" for x
    by (simp add: Zq_def fold_z_def poly_sum hv mult.commute)
  have dHV: "degree (HV m) \<le> d" if m: "m < ?n" for m
  proof (cases "Suc m = l_groups lv")
    case True
    have "degree (\<Sum>m'<l_groups lv - 1. nth0 Hs m') \<le> d"
    proof (rule degree_sum_le)
      fix m' assume "m' \<in> {..<l_groups lv - 1}"
      then have f: "m' < ?n" "Suc m' \<noteq> l_groups lv" "hpos lv (Suc m') = m'" using g by (auto simp add: hpos_def)
      from hh have "degree (nth0 Hs (hpos lv (Suc m'))) \<le> d" unfolding honest_h_def using f(1,2) by blast
      then show "degree (nth0 Hs m') \<le> d" by (simp add: f(3))
    qed simp
    then show ?thesis using True Zp(1) by (simp add: HV_def degree_diff_le)
  next
    case False
    then show ?thesis using hh m by (auto simp add: HV_def honest_h_def)
  qed
  have dZq: "degree Zq \<le> d"
    unfolding Zq_def
  proof (rule degree_sum_le)
    fix m assume "m \<in> {..<?n}"
    then have "degree (HV m) \<le> d" by (intro dHV) simp
    then show "degree (smult (lagrange_at ?n r ! m) (HV m)) \<le> d" by (rule order_trans[OF degree_smult_le])
  qed simp
  have sl: "poly Zq \<beta> = (\<Sum>t<l_size lv. poly (nth0 (foldp lv Bs r) t) \<beta> * poly (nth0 (foldp lv As r) t) \<beta>)" if b: "\<beta> \<in> set \<beta>s" for \<beta>
  proof -
    have "fold_z lv (poly Zp \<beta>) (evals Hs \<beta>) r
        = (\<Sum>t<l_size lv. nth0 (fold_v lv (evals Bs \<beta>) r) t * nth0 (fold_v lv (evals As \<beta>) r) t)"
    proof (rule fold_identity[OF dn g])
      show "poly Zp \<beta> = (\<Sum>i<l_groups lv * l_size lv. nth0 (evals Bs \<beta>) i * nth0 (evals As \<beta>) i)"
        using Zp(3)[OF b] by simp
      show "nth0 (evals Hs \<beta>) (hpos lv (Suc m)) = lprod lv (evals As \<beta>) (evals Bs \<beta>) (Suc m)"
        if "m < ?n" "Suc m \<noteq> l_groups lv" for m
        using hh that b by (auto simp add: honest_h_def)
    qed
    then show ?thesis by (simp add: pz evals_foldp[symmetric])
  qed
  have "on_poly d H pt (\<lambda>j. fold_z lv (z j) (evals Hs (pt j)) r) Zq"
    using dZq Zp(2) by (simp add: on_poly_def pz)
  then show ?thesis unfolding goodp_def pstep_def using sl by auto
qed

text \<open>A true final claim with sharings of degree at most \<open>d\<close> passes the check when everybody
  posts the values of the program.\<close>

lemma good_passes:
  assumes dg: "degs (As, Bs, z)" and good: "gd 1 (As, Bs, z)" and M: "M = H"
  shows "sq_pass M (As, Bs, z)"
proof -
  from good obtain Zp where Zp: "on_poly d H pt z Zp"
    "\<And>\<beta>. \<beta> \<in> set \<beta>s \<Longrightarrow> poly Zp \<beta> = poly (nth0 Bs 0) \<beta> * poly (nth0 As 0) \<beta>"
    by (auto simp add: goodp_def)
  have dA: "degree (nth0 As 0) \<le> d" "degree (nth0 Bs 0) \<le> d"
    using dg by (auto simp add: degs_def intro!: degree_nth0)
  have chk: "sq_check d M pt \<beta>s (\<lambda>j. poly (nth0 As 0) (pt j)) (\<lambda>j. poly (nth0 Bs 0) (pt j)) z"
    unfolding sq_check_def
    by (intro exI[of _ "nth0 As 0"] exI[of _ "nth0 Bs 0"] exI[of _ Zp])
       (use Zp dA M in \<open>auto simp add: on_poly_def mult.commute\<close>)
  show ?thesis unfolding sq_pass_def prod.case
    by (rule exI[of _ "\<lambda>j. poly (nth0 As 0) (pt j)"], rule exI[of _ "\<lambda>j. poly (nth0 Bs 0) (pt j)"], rule exI[of _ z])
       (simp add: chk)
qed

text \<open>
  An honest run of all levels. \<open>hon\<close>: at every level, whatever the challenges before it, the
  reduced shares of the members of \<open>H\<close> are their shares of sharings of degree at most \<open>d\<close> of
  the slot values of the level's products (\<open>honest_h\<close>). If every row is right, the first
  claim is true for every \<open>gamma\<close> (\<open>start_good\<close>), it stays true through the levels
  (\<open>levels_complete\<close>), and the check passes with certainty (\<open>packed_square_complete\<close>).
\<close>

lemma goodp_cong_H:
  assumes "\<And>j. j \<in> H \<Longrightarrow> z j = z' j"
  shows "gd n (As, Bs, z) = gd n (As, Bs, z')"
proof -
  have "on_poly d H pt z Zp = on_poly d H pt z' Zp" for Zp using assms by (auto simp add: on_poly_def)
  then show ?thesis by (simp add: goodp_def)
qed

lemma pstep_cong_H:
  assumes "\<And>j. j \<in> H \<Longrightarrow> h j = h' j"
  shows "gd n (pstep lv (As, Bs, z) h r) = gd n (pstep lv (As, Bs, z) h' r)"
  unfolding pstep_def prod.case by (rule goodp_cong_H) (simp add: assms)

primrec hon :: "level list \<Rightarrow> 'a poly \<times> 'a poly \<Rightarrow> ('a list \<Rightarrow> 'i \<Rightarrow> 'a list) \<Rightarrow> 'a list \<Rightarrow> ('i, 'a) pstate \<Rightarrow> bool" where
  "hon [] rp adv hist S = True"
| "hon (lv # lvs) rp adv hist S =
     ((\<exists>Hs. honest_h lv (fst S) (fst (snd S)) Hs \<and> (\<forall>j\<in>H. adv hist j = evals Hs (pt j)))
      \<and> (\<forall>r. hon lvs rp adv (hist @ [r]) (nxt lv (length lvs) rp S (adv hist) r)))"

theorem levels_complete:
  fixes S :: "('i, 'a) pstate"
  assumes inj: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..N}"
  shows "\<lbrakk>lvs \<noteq> []; chain lvs; \<forall>lv\<in>set lvs. 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> N;
          gd (l_groups (hd lvs) * l_size (hd lvs)) S; hon lvs rp adv hist S;
          S' \<in> set_spmf (sq_game lvs rp adv hist S)\<rbrakk>
     \<Longrightarrow> gd (l_size (last lvs)) S'"
proof (induction lvs arbitrary: S hist)
  case Nil
  then show ?case by simp
next
  case (Cons lv lvs)
  obtain As Bs z where S: "S = (As, Bs, z)" by (cases S)
  have lv: "1 \<le> l_groups lv" "l_groups lv \<le> l_total lv" "2 * l_total lv \<le> N" using Cons.prems(3) by simp_all
  have dn: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..2 * l_total lv}" by (rule inj_on_subset[OF inj]) (use lv(3) in simp)
  from Cons.prems(5) obtain Hs where Hs: "honest_h lv As Bs Hs" "\<And>j. j \<in> H \<Longrightarrow> adv hist j = evals Hs (pt j)"
    and nx: "\<And>r. hon lvs rp adv (hist @ [r]) (nxt lv (length lvs) rp S (adv hist) r)"
    by (auto simp add: S)
  from Cons.prems(6) obtain r where r: "S' \<in> set_spmf (sq_game lvs rp adv (hist @ [r]) (nxt lv (length lvs) rp S (adv hist) r))"
    by (auto simp add: set_bind_spmf)
  have g0: "gd (l_groups lv * l_size lv) (As, Bs, z)" using Cons.prems(4) S by simp
  have "gd (l_size lv) (pstep lv (As, Bs, z) (\<lambda>j. evals Hs (pt j)) r)"
    by (rule level_complete[OF dn lv(1,2) g0 Hs(1)])
  moreover have "gd (l_size lv) (pstep lv (As, Bs, z) (adv hist) r) = gd (l_size lv) (pstep lv (As, Bs, z) (\<lambda>j. evals Hs (pt j)) r)"
    by (rule pstep_cong_H) (simp add: Hs(2))
  ultimately have st: "gd (l_size lv) (pstep lv S (adv hist) r)" by (simp add: S)
  show ?case
  proof (cases "lvs = []")
    case True
    then show ?thesis using r st by (simp add: nxt_def)
  next
    case False
    obtain As' Bs' z' where S': "pstep lv S (adv hist) r = (As', Bs', z')" by (cases "pstep lv S (adv hist) r")
    have len: "length As' = l_size lv" "length Bs' = l_size lv" using S' by (auto simp add: pstep_def S)
    have gd': "gd (l_size lv) (As', Bs', z')" using st S' by simp
    obtain lv' rest where l: "lvs = lv' # rest" using False by (cases lvs) auto
    have c: "chain lvs" using Cons.prems(2) l by simp
    have w: "\<forall>lv\<in>set lvs. 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> N" using Cons.prems(3) by simp
    have g': "gd (l_groups (hd lvs) * l_size (hd lvs)) (nxt lv (length lvs) rp S (adv hist) r)"
    proof (cases "rest = []")
      case True
      then have eq: "l_groups lv' * l_size lv' = l_size lv" using Cons.prems(2) l by simp
      have "gd (l_size lv) (psnoc (As', Bs', z') rp) = gd (l_size lv) (As', Bs', z')" by (rule goodp_snoc[OF len])
      then show ?thesis using gd' True l S' eq by (simp add: nxt_def)
    next
      case False
      then have le: "l_size lv \<le> l_groups lv' * l_size lv'" using Cons.prems(2) l by simp
      have "gd (l_groups lv' * l_size lv') (As', Bs', z') = gd (l_size lv) (As', Bs', z')" by (rule goodp_pad[OF len le])
      then show ?thesis using gd' False l S' by (simp add: nxt_def)
    qed
    have "gd (l_size (last lvs)) S'" by (rule Cons.IH[OF False c w g' nx r])
    then show ?thesis using False by simp
  qed
qed

lemma start_good:
  assumes len: "length \<gamma> = length Xs" and le: "length Xs \<le> cnt"
    and ok: "\<And>i. i < length Xs \<Longrightarrow> row_ok (Xs ! i) (\<lambda>j. nth0 (c j) i)"
  shows "gd cnt (pstart \<gamma> Xs c)"
proof -
  let ?R = "length Xs"
  define Q where "Q i = (SOME Qp. on_poly d H pt (\<lambda>j. nth0 (c j) i * nth0 (c j) i) Qp
      \<and> (\<forall>\<beta>\<in>set \<beta>s. poly Qp \<beta> = poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>))" for i
  have Q0: "on_poly d H pt (\<lambda>j. nth0 (c j) i * nth0 (c j) i) (Q i)
      \<and> (\<forall>\<beta>\<in>set \<beta>s. poly (Q i) \<beta> = poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>)" if "i < ?R" for i
    unfolding Q_def by (rule someI_ex) (use ok[OF that] in \<open>simp add: row_ok_def\<close>)
  have Q: "\<And>i. i < ?R \<Longrightarrow> degree (Q i) \<le> d"
    "\<And>i j. i < ?R \<Longrightarrow> j \<in> H \<Longrightarrow> nth0 (c j) i * nth0 (c j) i = poly (Q i) (pt j)"
    "\<And>i \<beta>. i < ?R \<Longrightarrow> \<beta> \<in> set \<beta>s \<Longrightarrow> poly (Q i) \<beta> = poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>"
    using Q0 by (auto simp add: on_poly_def)
  define Zp where "Zp = (\<Sum>i<?R. smult (\<gamma> ! i) (Q i))"
  have dZ: "degree Zp \<le> d"
    unfolding Zp_def
  proof (rule degree_sum_le)
    fix i assume "i \<in> {..<?R}"
    then have "degree (Q i) \<le> d" using Q(1)[of i] by simp
    then show "degree (smult (\<gamma> ! i) (Q i)) \<le> d" by (rule order_trans[OF degree_smult_le])
  qed simp
  have onH: "(\<Sum>i<length \<gamma>. \<gamma> ! i * (nth0 (c j) i * nth0 (c j) i)) = poly Zp (pt j)" if "j \<in> H" for j
    unfolding Zp_def poly_sum len by (rule sum.cong) (use Q(2) that in simp_all)
  have sl: "poly Zp \<beta> = (\<Sum>i<cnt. poly (nth0 (take (length \<gamma>) Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)" if b: "\<beta> \<in> set \<beta>s" for \<beta>
  proof -
    have "(\<Sum>i<cnt. poly (nth0 (take (length \<gamma>) Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)
        = (\<Sum>i<?R. poly (nth0 (take (length \<gamma>) Xs) i) \<beta> * poly (nth0 (map2 smult \<gamma> Xs) i) \<beta>)"
      by (rule sum.mono_neutral_right) (use len le in \<open>auto simp add: nth0_def\<close>)
    also have "\<dots> = (\<Sum>i<?R. \<gamma> ! i * (poly (Xs ! i) \<beta> * poly (Xs ! i) \<beta>))"
      by (rule sum.cong) (use len in \<open>simp_all add: nth0_def mult_ac\<close>)
    also have "\<dots> = poly Zp \<beta>"
      unfolding Zp_def poly_sum by (rule sum.cong) (use Q(3) b in simp_all)
    finally show ?thesis by simp
  qed
  show ?thesis unfolding goodp_def pstart_def on_poly_def prod.case
    by (intro exI[of _ Zp]) (use dZ onH sl in auto)
qed

theorem packed_square_complete:
  assumes inj: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..N}"
    and lvs: "lvs \<noteq> []" "chain lvs" "\<forall>lv\<in>set lvs. 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> N"
    and cover: "length Xs \<le> l_groups (hd lvs) * l_size (hd lvs)" and last1: "l_size (last lvs) = 1"
    and dX: "\<And>p. p \<in> set Xs \<Longrightarrow> degree p \<le> d" and drp: "degree (fst rp) \<le> d" "degree (snd rp) \<le> d"
    and ok: "\<And>i. i < length Xs \<Longrightarrow> row_ok (Xs ! i) (\<lambda>j. nth0 (c j) i)"
    and hn: "\<And>\<gamma>. length \<gamma> = length Xs \<Longrightarrow> hon lvs rp (adv \<gamma>) [] (pstart \<gamma> Xs c)"
    and S': "S' \<in> set_spmf (sq_full lvs rp adv Xs c)"
  shows "sq_pass H S'"
proof -
  from S' obtain \<gamma> where \<gamma>: "length \<gamma> = length Xs" and g: "S' \<in> set_spmf (sq_game lvs rp (adv \<gamma>) [] (pstart \<gamma> Xs c))"
    by (auto simp add: sq_full_def set_bind_spmf set_spmf_of_set split: if_splits)
  have g0: "gd (l_groups (hd lvs) * l_size (hd lvs)) (pstart \<gamma> Xs c)" by (rule start_good[OF \<gamma> cover ok])
  have "gd (l_size (last lvs)) S'" by (rule levels_complete[OF inj lvs g0 hn[OF \<gamma>] g])
  then have g1: "gd 1 S'" using last1 by simp
  have dS: "degs S'" by (rule degs_game[OF g degs_pstart[OF dX] drp])
  obtain As Bs z where e: "S' = (As, Bs, z)" by (cases S')
  show ?thesis unfolding e by (rule good_passes[OF _ _ refl]) (use dS g1 e in simp_all)
qed

end

text \<open>What a member computes from the king's message is its share of a sharing of degree at
  most \<open>dd\<close> of the product's slot values, when the basis sends its shares of the masked
  product \<open>LP + M\<close> and the two halves \<open>Dd\<close>, \<open>M\<close> of the double sharing agree on the slots.\<close>

lemma king_reduced:
  fixes LP M Dd :: "'b::field poly"
  assumes db: "distinct bpts" and dLP: "degree (LP + M) < length bpts"
    and ds: "distinct \<beta>s" and l: "length \<beta>s \<le> Suc dd" and dD: "degree Dd \<le> dd"
    and link: "\<And>\<beta>. \<beta> \<in> set \<beta>s \<Longrightarrow> poly M \<beta> = poly Dd \<beta>"
    and msgs: "\<And>i. i < length bpts \<Longrightarrow> nth0 (msgs ! i) e = poly (LP + M) (bpts ! i)"
  shows "\<exists>Hp. degree Hp \<le> dd \<and> (\<forall>x. king_return \<beta>s (king_open bpts \<beta>s msgs e) x - poly Dd x = poly Hp x)
           \<and> (\<forall>\<beta>\<in>set \<beta>s. poly Hp \<beta> = poly LP \<beta>)"
proof -
  let ?w = "king_open bpts \<beta>s msgs e"
  have w: "?w ! u = poly (LP + M) (\<beta>s ! u)" if "u < length \<beta>s" for u
  proof -
    have "?w ! u = (\<Sum>i<length bpts. lagv bpts i (\<beta>s ! u) * nth0 (msgs ! i) e)" using that by (simp add: king_open_def)
    also have "\<dots> = (\<Sum>i<length bpts. poly (LP + M) (bpts ! i) * lagv bpts i (\<beta>s ! u))"
      by (rule sum.cong) (simp_all add: msgs mult.commute)
    also have "\<dots> = poly (LP + M) (\<beta>s ! u)" by (rule lag_interp[OF db dLP])
    finally show ?thesis .
  qed
  define Hp where "Hp = (\<Sum>u<length \<beta>s. smult (?w ! u) (lagp \<beta>s u)) - Dd"
  have "degree (\<Sum>u<length \<beta>s. smult (?w ! u) (lagp \<beta>s u)) \<le> dd"
  proof (rule degree_sum_le)
    fix u assume "u \<in> {..<length \<beta>s}"
    then have "degree (lagp \<beta>s u) \<le> length \<beta>s - 1" by (intro degree_lagp) simp
    then have "degree (lagp \<beta>s u) \<le> dd" using l by simp
    then show "degree (smult (?w ! u) (lagp \<beta>s u)) \<le> dd" by (rule order_trans[OF degree_smult_le])
  qed simp
  then have "degree Hp \<le> dd" unfolding Hp_def using dD by (rule degree_diff_le)
  moreover have "king_return \<beta>s ?w x - poly Dd x = poly Hp x" for x
    by (simp add: Hp_def king_return_def poly_sum mult.commute)
  moreover have "poly Hp \<beta> = poly LP \<beta>" if b: "\<beta> \<in> set \<beta>s" for \<beta>
  proof -
    obtain v where v: "v < length \<beta>s" "\<beta> = \<beta>s ! v" using b by (auto simp add: in_set_conv_nth)
    have "(\<Sum>u<length \<beta>s. ?w ! u * lagv \<beta>s u \<beta>) = (\<Sum>u<length \<beta>s. if u = v then ?w ! v else 0)"
      by (rule sum.cong) (use ds v in \<open>auto simp add: lagv_nth\<close>)
    also have "\<dots> = ?w ! v" using v by simp
    finally have "poly Hp \<beta> = ?w ! v - poly Dd \<beta>" by (simp add: Hp_def poly_sum)
    then show ?thesis using w[OF v(1)] link[OF b] v(2) by simp
  qed
  ultimately show ?thesis by blast
qed

section \<open>What is seen\<close>

text \<open>
  Sharings here are coefficient lists with \<open>pev\<close> of \<open>Share_Through\<close>: a value is a vector over
  the field of the points. Read with the points in the share field and thirteen coordinates
  this is the code's representation of a sharing over the challenge field (thirteen sharings);
  read with one coordinate over the challenge field it allows a factor from that field.

  \<^item> \<open>mask_uniform\<close> (a level's king, \<open>MulSend\<close>): the double sharing has a half \<open>ds\<close> of degree
    \<open>D\<close> (\<open>length \<beta>s + length cs\<close> coefficients: \<open>l\<close> slots, \<open>tau\<close> corrupted points \<open>cs\<close>) and a
    half \<open>ds + Z * rs\<close> with the same slot values. For any product sharing \<open>LP\<close>: the slot values
    of the masked product, the shares of \<open>ds\<close> at \<open>cs\<close>, and the values of the masked product at
    further points \<open>bs\<close> of the basis (as many as \<open>rs\<close> has coefficients) are independent and
    uniform. The masked product has degree \<open>2D\<close> and is fixed by its slot values and its values
    at \<open>bs\<close> (\<open>lag_interp\<close>), so this is all the king sees.
  \<^item> \<open>random_pair_pad\<close> (the opened pair): with a nonzero weight \<open>w\<close> on the random pair, the
    slot values of the opened sharing \<open>W + w * R\<close> and the shares of \<open>R\<close> at \<open>cs\<close> are
    independent and uniform, whatever \<open>W\<close> is. The opened sharing has degree \<open>D\<close> and is fixed by
    its slot values and its values at \<open>cs\<close>, which the holders of \<open>cs\<close> compute themselves.
  \<^item> \<open>rp_weight_zero_iff\<close>: the weight of the random pair at the fold challenge \<open>r\<close> of the last
    level is zero exactly when \<open>r\<close> is one of the points \<open>1, \<dots>, n\<close> of the real pairs.
\<close>

lemma rerand_split:
  fixes bs as :: "'f::{field,finite} list" and z :: "'f \<Rightarrow> 'f" and t0 :: "'f \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes d: "distinct (bs @ as)" and z: "\<And>a. a \<in> set (bs @ as) \<Longrightarrow> z a \<noteq> 0"
  shows "map_spmf (\<lambda>rs. (map (\<lambda>a. \<lambda>m. t0 a m + z a * pev rs a m) bs, map (\<lambda>a. \<lambda>m. t0 a m + z a * pev rs a m) as))
           (iid (length bs + length as) (spmf_of_set UNIV))
       = pair_spmf (iid (length bs) (spmf_of_set UNIV)) (iid (length as) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?k = "length bs + length as"
  let ?g = "\<lambda>rs a. \<lambda>m. t0 a m + z a * pev rs a m"
  have u: "map_spmf (\<lambda>rs. map (?g rs) (bs @ as)) (iid ?k ?U) = iid ?k ?U"
    using rerand_uniform[OF d z, where ?t0.0 = t0] by simp
  have "map_spmf (\<lambda>rs. (map (?g rs) bs, map (?g rs) as)) (iid ?k ?U)
      = map_spmf (\<lambda>vs. (take (length bs) vs, drop (length bs) vs)) (map_spmf (\<lambda>rs. map (?g rs) (bs @ as)) (iid ?k ?U))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>vs. (take (length bs) vs, drop (length bs) vs)) (iid ?k ?U)"
    by (simp only: u)
  also have "\<dots> = bind_spmf (iid (length bs) ?U) (\<lambda>xs. bind_spmf (iid (length as) ?U) (\<lambda>ys.
        return_spmf (take (length bs) (xs @ ys), drop (length bs) (xs @ ys))))"
    unfolding iid_append by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = bind_spmf (iid (length bs) ?U) (\<lambda>xs. bind_spmf (iid (length as) ?U) (\<lambda>ys. return_spmf (xs, ys)))"
    by (rule bind_spmf_cong[OF refl]) (simp add: set_iid_length)
  also have "\<dots> = pair_spmf (iid (length bs) ?U) (iid (length as) ?U)"
    by (simp add: pair_spmf_alt_def)
  finally show ?thesis .
qed

lemma random_pair_pad:
  fixes \<beta>s cs :: "'f::{field,finite} list" and w :: 'f and W :: "'f \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes d: "distinct (\<beta>s @ cs)" and w: "w \<noteq> 0"
  shows "map_spmf (\<lambda>rs. (map (\<lambda>\<beta>. \<lambda>m. W \<beta> m + w * pev rs \<beta> m) \<beta>s, map (pev rs) cs))
           (iid (length \<beta>s + length cs) (spmf_of_set UNIV))
       = pair_spmf (iid (length \<beta>s) (spmf_of_set UNIV)) (iid (length cs) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)))"
proof -
  let ?t0 = "\<lambda>a. if a \<in> set \<beta>s then W a else (\<lambda>m. 0)" and ?z = "\<lambda>a. if a \<in> set \<beta>s then w else 1"
  have dj: "a \<notin> set \<beta>s" if "a \<in> set cs" for a using d that by auto
  have "map_spmf (\<lambda>rs. (map (\<lambda>\<beta>. \<lambda>m. W \<beta> m + w * pev rs \<beta> m) \<beta>s, map (pev rs) cs))
          (iid (length \<beta>s + length cs) (spmf_of_set UNIV))
      = map_spmf (\<lambda>rs. (map (\<lambda>a. \<lambda>m. ?t0 a m + ?z a * pev rs a m) \<beta>s, map (\<lambda>a. \<lambda>m. ?t0 a m + ?z a * pev rs a m) cs))
          (iid (length \<beta>s + length cs) (spmf_of_set UNIV))"
    by (rule map_spmf_cong[OF refl]) (auto simp add: dj)
  also have "\<dots> = pair_spmf (iid (length \<beta>s) (spmf_of_set UNIV)) (iid (length cs) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)))"
    by (rule rerand_split[OF d]) (use w in auto)
  finally show ?thesis .
qed

lemma mask_uniform:
  fixes \<beta>s cs bs :: "'f::{field,finite} list" and Z :: "'f \<Rightarrow> 'f" and LP :: "'f \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes d: "distinct (\<beta>s @ cs)" and db: "distinct bs" and Z: "\<And>b. b \<in> set bs \<Longrightarrow> Z b \<noteq> 0"
  shows "map_spmf (\<lambda>(ds, rs). ((map (\<lambda>\<beta>. \<lambda>m. LP \<beta> m + pev ds \<beta> m) \<beta>s, map (pev ds) cs),
                               map (\<lambda>b. \<lambda>m. LP b m + pev ds b m + Z b * pev rs b m) bs))
           (pair_spmf (iid (length \<beta>s + length cs) (spmf_of_set UNIV)) (iid (length bs) (spmf_of_set UNIV)))
       = pair_spmf (pair_spmf (iid (length \<beta>s) (spmf_of_set UNIV)) (iid (length cs) (spmf_of_set UNIV)))
           (iid (length bs) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?D = "iid (length \<beta>s + length cs) ?U" and ?V = "iid (length bs) ?U"
  let ?AC = "\<lambda>ds. (map (\<lambda>\<beta>. \<lambda>m. LP \<beta> m + pev ds \<beta> m) \<beta>s, map (pev ds) cs)"
  let ?B = "\<lambda>ds rs. map (\<lambda>b. \<lambda>m. LP b m + pev ds b m + Z b * pev rs b m) bs"
  have inner: "map_spmf (?B ds) ?V = ?V" for ds
    by (rule rerand_uniform[OF db Z, where ?t0.0 = "\<lambda>b m. LP b m + pev ds b m"])
  have outer: "map_spmf ?AC ?D = pair_spmf (iid (length \<beta>s) ?U) (iid (length cs) ?U)"
    using random_pair_pad[OF d, where w = 1 and W = LP] by simp
  have "map_spmf (\<lambda>(ds, rs). (?AC ds, ?B ds rs)) (pair_spmf ?D ?V)
      = ?D \<bind> (\<lambda>ds. map_spmf (\<lambda>v. (?AC ds, v)) (map_spmf (?B ds) ?V))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = ?D \<bind> (\<lambda>ds. map_spmf (\<lambda>v. (?AC ds, v)) ?V)" by (simp only: inner)
  also have "\<dots> = map_spmf ?AC ?D \<bind> (\<lambda>ac. map_spmf (\<lambda>v. (ac, v)) ?V)" by (simp add: bind_map_spmf o_def)
  also have "\<dots> = pair_spmf (iid (length \<beta>s) ?U) (iid (length cs) ?U) \<bind> (\<lambda>ac. map_spmf (\<lambda>v. (ac, v)) ?V)"
    by (simp only: outer)
  also have "\<dots> = pair_spmf (pair_spmf (iid (length \<beta>s) ?U) (iid (length cs) ?U)) ?V"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?thesis .
qed

lemma rp_weight_zero_iff:
  fixes r :: "'a::field"
  assumes d: "distinct (npts (Suc n) :: 'a list)"
  shows "lagrange_at (Suc n) r ! n = 0 \<longleftrightarrow> r \<in> pnt ` {..<n}"
proof -
  have S: "{..<Suc n} - {n} = {..<n}" by auto
  have ne: "(pnt n :: 'a) \<noteq> pnt j" if "j < n" for j
    using d that nth_eq_iff_index_eq[of "npts (Suc n) :: 'a list" n j] by simp
  have den: "(\<Prod>j<n. (pnt n - pnt j :: 'a)) \<noteq> 0" using ne by (auto simp add: prod_zero_iff)
  have e1: "(\<Prod>j<n. (r - npts (Suc n) ! j)) = (\<Prod>j<n. (r - pnt j))" by (rule prod.cong) simp_all
  have e2: "(\<Prod>j<n. (pnt n - npts (Suc n) ! j :: 'a)) = (\<Prod>j<n. (pnt n - pnt j))" by (rule prod.cong) simp_all
  have "lagrange_at (Suc n) r ! n = (\<Prod>j<n. (r - pnt j)) / (\<Prod>j<n. (pnt n - pnt j))"
    by (simp add: lagv_def S e1 e2)
  then show ?thesis using den by (auto simp add: prod_zero_iff)
qed

lemma rp_weight_zero_prob:
  assumes d: "distinct (npts (Suc n) :: 'a::{field,finite} list)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: 'a set))) {r. lagrange_at (Suc n) r ! n = 0} \<le> real n / real CARD('a)"
proof -
  have "{r :: 'a. lagrange_at (Suc n) r ! n = 0} = pnt ` {..<n}" using rp_weight_zero_iff[OF d] by auto
  then have "card {r :: 'a. lagrange_at (Suc n) r ! n = 0} \<le> n" using card_image_le[of "{..<n}" "pnt :: nat \<Rightarrow> 'a"] by simp
  then show ?thesis by (simp add: measure_spmf_of_set divide_right_mono)
qed

text \<open>\<open>exposing_challenge\<close> of \<open>packed.rs\<close> (since 615b990): a member posts no check values when
  the challenge of the last level is one of the points of the real pairs (\<open>Packed::fold_exposes\<close>,
  the arm \<open>Round::Check if pk.fold_exposes(..)\<close> of \<open>step\<close>). That is exactly the event that
  the random pair has weight zero.\<close>

definition exposing_challenge :: "nat \<Rightarrow> 'a::field \<Rightarrow> bool" where
  "exposing_challenge tot r \<longleftrightarrow> (\<exists>i\<in>{1..<tot}. r = of_nat i)"

lemma exposing_iff_weight_zero:
  fixes r :: "'a::field"
  assumes d: "distinct (npts (Suc n) :: 'a list)"
  shows "exposing_challenge (Suc n) r \<longleftrightarrow> lagrange_at (Suc n) r ! n = 0"
  unfolding rp_weight_zero_iff[OF d] exposing_challenge_def
proof
  assume "\<exists>i\<in>{1..<Suc n}. r = of_nat i"
  then obtain i where i: "1 \<le> i" "i < Suc n" "r = of_nat i" by auto
  have s: "Suc (i - 1) = i" using i(1) by simp
  have "r = pnt (i - 1)" unfolding pnt_def s by (rule i(3))
  moreover have "i - 1 < n" using i by arith
  ultimately show "r \<in> pnt ` {..<n}" by blast
next
  assume "r \<in> pnt ` {..<n}"
  then obtain j where j: "j < n" "r = pnt j" by auto
  show "\<exists>i\<in>{1..<Suc n}. r = of_nat i"
    by (rule bexI[of _ "Suc j"]) (use j in \<open>simp_all add: pnt_def del: of_nat_Suc\<close>)
qed

lemma exposing_prob:
  assumes d: "distinct (npts (Suc n) :: 'a::{field,finite} list)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: 'a set))) {r. exposing_challenge (Suc n) r} \<le> real n / real CARD('a)"
  unfolding exposing_iff_weight_zero[OF d] by (rule rp_weight_zero_prob[OF d])

section \<open>A wrong claim, followed through one level\<close>

text \<open>The claim enters a level only through the share for the point \<open>l_groups\<close>. So with
  honest products an error \<open>e\<close> in the claim leaves the level as \<open>e\<close> times the Lagrange weight
  of that point at the challenge, and the challenge \<open>2 total\<close>, which is none of the points,
  keeps it.\<close>

lemma fold_z_shift:
  fixes z :: "'a::field"
  assumes g: "1 \<le> l_groups lv" "l_groups lv \<le> 2 * l_total lv - 1"
  shows "fold_z lv (z + e) h r = fold_z lv z h r + e * lagrange_at (2 * l_total lv - 1) r ! (l_groups lv - 1)"
proof -
  let ?n = "2 * l_total lv - 1" and ?L = "lagrange_at (2 * l_total lv - 1) r"
  have gi: "l_groups lv - 1 < ?n" using g by arith
  have hv: "hval lv (z + e) h (Suc m) = hval lv z h (Suc m) + (if m = l_groups lv - 1 then e else 0)" for m
  proof (cases "Suc m = l_groups lv")
    case True
    then have "m = l_groups lv - 1" by simp
    then show ?thesis using True by (simp add: hval_def)
  next
    case False
    then have "m \<noteq> l_groups lv - 1" using g by arith
    then show ?thesis using False by (simp add: hval_def)
  qed
  have "fold_z lv (z + e) h r = (\<Sum>m<?n. hval lv z h (Suc m) * ?L ! m + (if m = l_groups lv - 1 then e * ?L ! m else 0))"
    unfolding fold_z_def by (rule sum.cong) (simp_all add: hv distrib_right)
  also have "\<dots> = (\<Sum>m<?n. hval lv z h (Suc m) * ?L ! m) + (\<Sum>m<?n. if m = l_groups lv - 1 then e * ?L ! m else 0)"
    by (rule sum.distrib)
  also have "\<dots> = fold_z lv z h r + e * ?L ! (l_groups lv - 1)" using gi by (simp add: fold_z_def)
  finally show ?thesis .
qed

theorem wrong_claim_caught:
  fixes a b :: "'a::field list"
  assumes dn: "inj_on (of_nat :: nat \<Rightarrow> 'a) {..2 * l_total lv}"
    and g: "1 \<le> l_groups lv" "l_groups lv \<le> l_total lv"
    and h: "\<And>m. m < 2 * l_total lv - 1 \<Longrightarrow> Suc m \<noteq> l_groups lv \<Longrightarrow> nth0 h (hpos lv (Suc m)) = lprod lv a b (Suc m)"
    and e: "e \<noteq> 0"
  shows "fold_z lv ((\<Sum>i<l_groups lv * l_size lv. nth0 b i * nth0 a i) + e) h (pnt (2 * l_total lv - 1))
       \<noteq> (\<Sum>t<l_size lv. nth0 (fold_v lv b (pnt (2 * l_total lv - 1))) t * nth0 (fold_v lv a (pnt (2 * l_total lv - 1))) t)"
proof -
  let ?n = "2 * l_total lv - 1"
  let ?r = "pnt ?n :: 'a"
  have dS: "distinct (npts (Suc ?n) :: 'a list)" by (rule distinct_npts) (rule inj_on_subset[OF dn], use g in simp)
  have gi: "l_groups lv - 1 < ?n" "l_groups lv \<le> ?n" using g by arith+
  have neq: "?r \<noteq> pnt j" if "j < ?n" for j
    using pnt_eq_iff[OF dS, of ?n j] that by simp
  have dn': "distinct (npts ?n :: 'a list)" by (rule distinct_npts) (rule inj_on_subset[OF dn], simp)
  have num: "(\<Prod>j\<in>{..<?n} - {l_groups lv - 1}. (?r - pnt j)) \<noteq> 0"
    using neq by (auto simp add: prod_zero_iff)
  have den: "(\<Prod>j\<in>{..<?n} - {l_groups lv - 1}. (pnt (l_groups lv - 1) - pnt j :: 'a)) \<noteq> 0"
    using pnt_eq_iff[OF dn' gi(1)] by (auto simp add: prod_zero_iff)
  have e1: "(\<Prod>j\<in>{..<?n} - {l_groups lv - 1}. (?r - npts ?n ! j)) = (\<Prod>j\<in>{..<?n} - {l_groups lv - 1}. (?r - pnt j))"
    by (rule prod.cong) simp_all
  have e2: "(\<Prod>j\<in>{..<?n} - {l_groups lv - 1}. (pnt (l_groups lv - 1) - npts ?n ! j :: 'a))
      = (\<Prod>j\<in>{..<?n} - {l_groups lv - 1}. (pnt (l_groups lv - 1) - pnt j))"
    by (rule prod.cong) simp_all
  have w: "lagrange_at ?n ?r ! (l_groups lv - 1) \<noteq> 0" using gi(1) num den by (simp add: lagv_def e1 e2)
  have "fold_z lv ((\<Sum>i<l_groups lv * l_size lv. nth0 b i * nth0 a i) + e) h ?r
      = (\<Sum>t<l_size lv. nth0 (fold_v lv b ?r) t * nth0 (fold_v lv a ?r) t) + e * lagrange_at ?n ?r ! (l_groups lv - 1)"
    using fold_z_shift[OF g(1) gi(2), where z = "\<Sum>i<l_groups lv * l_size lv. nth0 b i * nth0 a i" and e = e and h = h and r = ?r]
      fold_identity[OF dn g refl h, where r = ?r] by simp
  then show ?thesis using w e by simp
qed

section \<open>The code's shape and field\<close>

lemma rep_gf_of_nat: "rep_gf (of_nat n) = int n mod 3329"
proof (induction n)
  case 0
  show ?case by (simp add: zero_gf3329.rep_eq)
next
  case (Suc n)
  then show ?case by (simp add: plus_gf3329.rep_eq one_gf3329.rep_eq mod_simps add.commute)
qed

lemma inj_of_nat_gf3329: "inj_on (of_nat :: nat \<Rightarrow> gf3329) {..3328}"
proof (rule inj_onI)
  fix x y :: nat assume xy: "x \<in> {..3328}" "y \<in> {..3328}" and eq: "(of_nat x :: gf3329) = of_nat y"
  have "int x mod 3329 = int y mod 3329" using arg_cong[OF eq, of rep_gf] by (simp add: rep_gf_of_nat)
  then have "int (x mod 3329) = int (y mod 3329)" by (simp add: zmod_int)
  then show "x = y" using xy by simp
qed

text \<open>One chunk: 6192 rows, three levels with compression parameter 19.\<close>

lemma gs_shape_6192:
  "gs_shape 19 6192 = [\<lparr>l_n_in = 6192, l_groups = 19, l_total = 19, l_size = 326\<rparr>,
                       \<lparr>l_n_in = 326, l_groups = 19, l_total = 19, l_size = 18\<rparr>,
                       \<lparr>l_n_in = 18, l_groups = 18, l_total = 19, l_size = 1\<rparr>]"
  by (simp add: gs_shape_def numeral_2_eq_2)

lemma gs_shape_6192_fits:
  "chain (gs_shape 19 6192)"
  "\<forall>lv\<in>set (gs_shape 19 6192). 1 \<le> l_groups lv \<and> l_groups lv \<le> l_total lv \<and> 2 * l_total lv \<le> 3328"
  "6192 \<le> l_groups (hd (gs_shape 19 6192)) * l_size (hd (gs_shape 19 6192))"
  "l_size (last (gs_shape 19 6192)) = 1"
  "gbound (gs_shape 19 6192) = 108"
  unfolding gs_shape_6192 by (simp_all add: gbound_def)

lemma square_bound_6192: "(1 + real (gbound (gs_shape 19 6192))) / 3329 ^ 13 < 1 / 2 ^ 145"
  by (simp add: gs_shape_6192_fits(5) divide_simps)

text \<open>The same level as a worked case over GF(3329): one real pair and the random pair, a claim
  that is off by one, honest products; the challenge 4 does not let it through.\<close>

lemma wrong_claim_caught_instance:
  fixes a b :: "gf3329 list"
  shows "fold_z \<lparr>l_n_in = 1, l_groups = 1, l_total = 2, l_size = 1\<rparr> (nth0 b 0 * nth0 a 0 + 1)
           (local_products \<lparr>l_n_in = 1, l_groups = 1, l_total = 2, l_size = 1\<rparr> a b) (pnt 3)
       \<noteq> nth0 (fold_v \<lparr>l_n_in = 1, l_groups = 1, l_total = 2, l_size = 1\<rparr> b (pnt 3)) 0
         * nth0 (fold_v \<lparr>l_n_in = 1, l_groups = 1, l_total = 2, l_size = 1\<rparr> a (pnt 3)) 0"
proof -
  let ?lv = "\<lparr>l_n_in = 1, l_groups = 1, l_total = 2, l_size = 1\<rparr>"
  have dn: "inj_on (of_nat :: nat \<Rightarrow> gf3329) {..2 * l_total ?lv}"
    by (rule inj_on_subset[OF inj_of_nat_gf3329]) simp
  have "fold_z ?lv ((\<Sum>i<l_groups ?lv * l_size ?lv. nth0 b i * nth0 a i) + 1) (local_products ?lv a b) (pnt (2 * l_total ?lv - 1))
      \<noteq> (\<Sum>t<l_size ?lv. nth0 (fold_v ?lv b (pnt (2 * l_total ?lv - 1))) t * nth0 (fold_v ?lv a (pnt (2 * l_total ?lv - 1))) t)"
    by (rule wrong_claim_caught[OF dn]) (simp_all add: local_products_at)
  then show ?thesis by (simp add: numeral_3_eq_3)
qed

end
