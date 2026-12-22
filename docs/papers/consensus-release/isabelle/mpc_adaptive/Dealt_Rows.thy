theory Dealt_Rows
  imports Core_Protocol
begin

text \<open>
  Where the sharings of a session come from. Every dealer i sends each member a share of a
  random polynomial of degree d, one per chunk. A member computes k rows per chunk,
  \<open>row j = \<Sum>i. \<alpha>_i ^ j * (share from dealer i)\<close>, with the Vandermonde matrix
  \<open>M[j, i] = \<alpha>_i ^ j\<close> at the distinct dealer points \<open>\<alpha>_i\<close> (\<open>vandermonde_extractor\<close> and
  \<open>Party::receive_deals\<close> in the code). k is the number of dealers minus the bound on corrupt
  dealers, so at least k dealers are honest.

  Two facts. \<open>vext_uniform\<close>: the k by k Vandermonde matrix at distinct points sends k
  independent uniform values to k independent uniform values. \<open>dealt_secrets_uniform\<close>: the
  secrets of the k extracted rows are uniform and independent of everything a set C of at most
  d members received from k honest dealers, whatever the other dealers contribute, even if
  they choose it after seeing the shares of C.
\<close>

section \<open>The Vandermonde matrix at distinct points\<close>

lemma poly_Poly_sum:
  fixes zs :: "'a::comm_semiring_1 list"
  shows "poly (Poly zs) x = (\<Sum>j<length zs. zs ! j * x ^ j)"
proof (induction zs)
  case Nil
  show ?case by simp
next
  case (Cons z zs)
  have "poly (Poly (z # zs)) x = z + x * (\<Sum>j<length zs. zs ! j * x ^ j)"
    using Cons.IH by simp
  also have "\<dots> = z + (\<Sum>j<length zs. zs ! j * x ^ Suc j)"
    by (simp add: sum_distrib_left mult_ac)
  also have "\<dots> = (\<Sum>j<length (z # zs). (z # zs) ! j * x ^ j)"
    by (simp add: sum.lessThan_Suc_shift o_def del: sum.lessThan_Suc)
  finally show ?case .
qed

text \<open>For each of k distinct points there is a polynomial with k coefficients that is 1 there
  and 0 at the others: the map from coefficients to values is injective (\<open>pev_inj\<close>) on a
  finite set, so it is onto.\<close>

lemma lagrange_coeffs:
  fixes as :: "'f::{field,finite} list"
  assumes d: "distinct as" and i0: "i0 < length as"
  shows "\<exists>cs :: 'f list. length cs = length as
     \<and> (\<forall>i<length as. poly (Poly cs) (as ! i) = (if i = i0 then 1 else 0))"
proof -
  let ?k = "length as"
  let ?f = "\<lambda>cs :: (unit \<Rightarrow> 'f) list. map (pev cs) as"
  let ?A = "{cs :: (unit \<Rightarrow> 'f) list. length cs = ?k}"
  define t :: "(unit \<Rightarrow> 'f) list" where "t = map (\<lambda>i. \<lambda>_. if i = i0 then 1 else 0) [0..<?k]"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: (unit \<Rightarrow> 'f) set" ?k] by simp
  have inj: "inj_on ?f ?A" by (rule pev_inj[OF d refl])
  have sub: "?f ` ?A \<subseteq> ?A" by auto
  have "card (?f ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "?f ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  have "t \<in> ?A" by (simp add: t_def)
  then have "t \<in> ?f ` ?A" by (simp only: img)
  then obtain cs0 where cs0: "length cs0 = ?k" "t = map (pev cs0) as" by auto
  define cs where "cs = map (\<lambda>c. c ()) cs0"
  have lcs: "length cs = ?k" by (simp add: cs_def cs0(1))
  have lag: "poly (Poly cs) (as ! i) = (if i = i0 then 1 else 0)" if i: "i < ?k" for i
  proof -
    have "map (pev cs0) as ! i = t ! i" by (simp only: cs0(2))
    then have "pev cs0 (as ! i) = (\<lambda>_. if i = i0 then 1 else 0)" using i by (simp add: t_def)
    then have "pev cs0 (as ! i) () = (if i = i0 then 1 else 0)" by (simp add: fun_eq_iff)
    then show ?thesis by (simp add: pev_def cs_def)
  qed
  show ?thesis using lcs lag by blast
qed

text \<open>So a vector that the transposed matrix sends to 0 is 0.\<close>

lemma vand_ker:
  fixes as :: "'f::{field,finite} list" and y :: "nat \<Rightarrow> 'f"
  assumes d: "distinct as"
    and z: "\<And>j. j < length as \<Longrightarrow> (\<Sum>i<length as. (as ! i) ^ j * y i) = 0"
    and i0: "i0 < length as"
  shows "y i0 = 0"
proof -
  let ?k = "length as"
  obtain cs :: "'f list" where lcs: "length cs = ?k"
    and lag: "\<And>i. i < ?k \<Longrightarrow> poly (Poly cs) (as ! i) = (if i = i0 then 1 else 0)"
    using lagrange_coeffs[OF d i0] by blast
  have "y i0 = (\<Sum>i<?k. if i = i0 then y i else 0)" using i0 by simp
  also have "\<dots> = (\<Sum>i<?k. poly (Poly cs) (as ! i) * y i)"
    by (rule sum.cong[OF refl]) (simp add: lag)
  also have "\<dots> = (\<Sum>i<?k. \<Sum>j<?k. cs ! j * (as ! i) ^ j * y i)"
    by (simp add: poly_Poly_sum lcs sum_distrib_right)
  also have "\<dots> = (\<Sum>j<?k. \<Sum>i<?k. cs ! j * (as ! i) ^ j * y i)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>j<?k. cs ! j * (\<Sum>i<?k. (as ! i) ^ j * y i))"
    by (simp add: sum_distrib_left mult.assoc)
  also have "\<dots> = 0"
    by (rule sum.neutral) (simp add: z)
  finally show ?thesis .
qed

text \<open>The extraction map on k values, one per honest dealer, each a vector over the chunk
  index \<open>'c\<close>: row j is \<open>\<Sum>i. \<alpha>_i ^ j * x_i\<close>.\<close>

definition vext :: "'f::field list \<Rightarrow> ('c \<Rightarrow> 'f) list \<Rightarrow> ('c \<Rightarrow> 'f) list" where
  "vext as xs = map (\<lambda>j. \<lambda>c. \<Sum>i<length as. (as ! i) ^ j * (xs ! i) c) [0..<length as]"

lemma length_vext [simp]: "length (vext as xs) = length as"
  by (simp add: vext_def)

lemma vext_nth:
  "j < length as \<Longrightarrow> vext as xs ! j = (\<lambda>c. \<Sum>i<length as. (as ! i) ^ j * (xs ! i) c)"
  by (simp add: vext_def)

lemma vext_inj:
  fixes as :: "'f::{field,finite} list"
  assumes d: "distinct as"
  shows "inj_on (vext as) {xs :: ('c \<Rightarrow> 'f) list. length xs = length as}"
proof (rule inj_onI)
  fix xs ys :: "('c \<Rightarrow> 'f) list"
  assume xs: "xs \<in> {xs. length xs = length as}" and ys: "ys \<in> {xs. length xs = length as}"
    and eq: "vext as xs = vext as ys"
  let ?k = "length as"
  have coord: "xs ! i0 = ys ! i0" if i0: "i0 < ?k" for i0
  proof
    fix c
    have z: "(\<Sum>i<?k. (as ! i) ^ j * ((xs ! i) c - (ys ! i) c)) = 0" if j: "j < ?k" for j
    proof -
      have "vext as xs ! j = vext as ys ! j" by (simp only: eq)
      then have "(\<lambda>c. \<Sum>i<?k. (as ! i) ^ j * (xs ! i) c) = (\<lambda>c. \<Sum>i<?k. (as ! i) ^ j * (ys ! i) c)"
        using j by (simp add: vext_nth)
      then have "(\<Sum>i<?k. (as ! i) ^ j * (xs ! i) c) = (\<Sum>i<?k. (as ! i) ^ j * (ys ! i) c)"
        by (rule fun_cong)
      then show ?thesis by (simp add: right_diff_distrib sum_subtractf)
    qed
    have "(xs ! i0) c - (ys ! i0) c = 0"
      using vand_ker[where y = "\<lambda>i. (xs ! i) c - (ys ! i) c", OF d z i0] by simp
    then show "(xs ! i0) c = (ys ! i0) c" by simp
  qed
  show "xs = ys" using xs ys coord by (auto intro: nth_equalityI)
qed

theorem vext_uniform:
  fixes as :: "'f::{field,finite} list"
  assumes "distinct as"
  shows "map_spmf (vext as) (iid (length as) (spmf_of_set UNIV))
       = iid (length as) (spmf_of_set (UNIV :: ('c::finite \<Rightarrow> 'f) set))"
proof -
  let ?A = "{xs :: ('c \<Rightarrow> 'f) list. length xs = length as}"
  have fin: "finite ?A"
    using finite_lists_length_eq[of "UNIV :: ('c \<Rightarrow> 'f) set" "length as"] by simp
  have inj: "inj_on (vext as) ?A" by (rule vext_inj[OF assms])
  have sub: "vext as ` ?A \<subseteq> ?A" by auto
  have "card (vext as ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "vext as ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  show ?thesis unfolding iid_uniform_lists using inj by (simp add: img)
qed

section \<open>The secrets of the extracted rows against rushing dealers\<close>

text \<open>
  \<open>dsh d\<close> is the sharing one honest dealer deals: a uniform secret and d uniform further
  coefficients, one field element per chunk index. \<open>dview xs C Ps\<close> is what the members in C
  hold of the sharings \<open>Ps\<close> of the honest dealers. \<open>oth v j\<close> is the sum of the other dealers'
  contributions to the secret of row j, an arbitrary function of that view. \<open>xsec\<close> are the
  secrets of the k extracted rows.
\<close>

definition dsh :: "nat \<Rightarrow> (('c \<Rightarrow> 'f::finite) \<times> ('c \<Rightarrow> 'f) list) spmf" where
  "dsh d = pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV))"

definition dview :: "'f::field list \<Rightarrow> nat set \<Rightarrow> (('c \<Rightarrow> 'f) \<times> ('c \<Rightarrow> 'f) list) list
    \<Rightarrow> (nat \<Rightarrow> ('c \<Rightarrow> 'f) option) list" where
  "dview xs C Ps = map (kview xs C) Ps"

definition xsec :: "'f::field list \<Rightarrow> ((nat \<Rightarrow> ('c \<Rightarrow> 'f) option) list \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'f) \<Rightarrow> 'f list \<Rightarrow> nat set
    \<Rightarrow> (('c \<Rightarrow> 'f) \<times> ('c \<Rightarrow> 'f) list) list \<Rightarrow> ('c \<Rightarrow> 'f) list" where
  "xsec as oth xs C Ps = map (\<lambda>j. \<lambda>c. (vext as (map fst Ps) ! j) c + oth (dview xs C Ps) j c) [0..<length as]"

lemma dview_map: "dview xs C = map (kview xs C)"
  by (rule ext) (simp add: dview_def)

text \<open>One dealer: what C holds and the secret are independent, and the secret is uniform.
  This is the first two components of \<open>kept_sharing_static\<close>.\<close>

lemma dealt_one:
  fixes xs :: "'f::{field,finite} list"
  assumes ev: "evpts (map ((!) xs) js)" and dj: "distinct js" and C: "C \<subseteq> set js"
  shows "map_spmf (\<lambda>q. (kview xs C q, fst q)) (dsh (length js))
       = pair_spmf (map_spmf (kview xs C) (dsh (length js))) (spmf_of_set (UNIV :: ('c::finite \<Rightarrow> 'f) set))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('c \<Rightarrow> 'f) set)"
  let ?P = "pair_spmf ?U (iid (length js) ?U)"
  have k0: "map_spmf (\<lambda>q. (kview xs C q, fst q, map (ksh xs q) [0..<0])) ?P
      = map_spmf (\<lambda>qq. (kview xs C (fst qq), fst (snd qq),
             map (\<lambda>k. trsh xs js C (ksh xs (fst qq)) (ksh xs (snd qq)) k (ksh xs (snd qq) k)) [0..<0]))
           (pair_spmf ?P ?P)"
    by (rule kept_sharing_static[OF ev dj C])
  have fstP: "map_spmf fst ?P = ?U" by (simp add: lossless_iid lossless_weight_spmfD)
  have "map_spmf (\<lambda>q. (kview xs C q, fst q)) ?P
      = map_spmf (\<lambda>t. (fst t, fst (snd t)))
          (map_spmf (\<lambda>q. (kview xs C q, fst q, map (ksh xs q) [0..<0])) ?P)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>t. (fst t, fst (snd t)))
          (map_spmf (\<lambda>qq. (kview xs C (fst qq), fst (snd qq),
             map (\<lambda>k. trsh xs js C (ksh xs (fst qq)) (ksh xs (snd qq)) k (ksh xs (snd qq) k)) [0..<0]))
           (pair_spmf ?P ?P))"
    by (simp only: k0)
  also have "\<dots> = map_spmf (\<lambda>qq. (kview xs C (fst qq), fst (snd qq))) (pair_spmf ?P ?P)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (map_prod (kview xs C) fst) (pair_spmf ?P ?P)"
    by (rule map_spmf_cong[OF refl]) (simp add: map_prod_def split_beta)
  also have "\<dots> = pair_spmf (map_spmf (kview xs C) ?P) (map_spmf fst ?P)"
    by (rule pair_map_spmf[symmetric])
  also have "\<dots> = pair_spmf (map_spmf (kview xs C) ?P) ?U"
    by (simp only: fstP)
  finally show ?thesis unfolding dsh_def .
qed

text \<open>k dealers: what C holds of all of them, and their k secrets.\<close>

lemma dealt_views_secrets:
  fixes xs :: "'f::{field,finite} list"
  assumes ev: "evpts (map ((!) xs) js)" and dj: "distinct js" and C: "C \<subseteq> set js"
  shows "map_spmf (\<lambda>Ps. (dview xs C Ps, map fst Ps)) (iid k (dsh (length js)))
       = pair_spmf (map_spmf (dview xs C) (iid k (dsh (length js))))
                   (iid k (spmf_of_set (UNIV :: ('c::finite \<Rightarrow> 'f) set)))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('c \<Rightarrow> 'f) set)"
  let ?D = "dsh (length js) :: (('c \<Rightarrow> 'f) \<times> ('c \<Rightarrow> 'f) list) spmf"
  have "map_spmf (\<lambda>Ps. (dview xs C Ps, map fst Ps)) (iid k ?D)
      = map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (map_spmf (map (\<lambda>q. (kview xs C q, fst q))) (iid k ?D))"
    by (simp add: spmf.map_comp o_def dview_def)
  also have "\<dots> = map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid k (map_spmf (\<lambda>q. (kview xs C q, fst q)) ?D))"
    by (simp only: iid_map)
  also have "\<dots> = map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid k (pair_spmf (map_spmf (kview xs C) ?D) ?U))"
    by (simp only: dealt_one[OF ev dj C])
  also have "\<dots> = pair_spmf (iid k (map_spmf (kview xs C) ?D)) (iid k ?U)"
    by (rule iid_pair)
  also have "\<dots> = pair_spmf (map_spmf (map (kview xs C)) (iid k ?D)) (iid k ?U)"
    by (simp only: iid_map)
  also have "\<dots> = pair_spmf (map_spmf (dview xs C) (iid k ?D)) (iid k ?U)"
    by (simp only: dview_map)
  finally show ?thesis .
qed

text \<open>Adding a fixed vector at every position keeps independent uniform values.\<close>

lemma vtr_uniform:
  fixes t :: "nat \<Rightarrow> 'c::finite \<Rightarrow> 'f::{field,finite}"
  shows "map_spmf (\<lambda>zs. map (\<lambda>j. \<lambda>c. (zs ! j) c + t j c) [0..<k]) (iid k (spmf_of_set UNIV))
       = iid k (spmf_of_set UNIV)"
proof -
  let ?U = "spmf_of_set (UNIV :: ('c \<Rightarrow> 'f) set)"
  have tr: "map_spmf (\<lambda>z. \<lambda>c. z c + t j c) ?U = map_spmf (\<lambda>z. z) ?U" for j
  proof -
    have "inj (\<lambda>z :: 'c \<Rightarrow> 'f. \<lambda>c. z c + t j c)" by (rule injI) (simp add: fun_eq_iff)
    then have "map_spmf (\<lambda>z :: 'c \<Rightarrow> 'f. \<lambda>c. z c + t j c) ?U = ?U" by (rule uniform_translate)
    then show ?thesis by simp
  qed
  have "map_spmf (\<lambda>zs. map (\<lambda>j. \<lambda>c. (zs ! j) c + t j c) [0..<k]) (iid k ?U)
      = map_spmf (\<lambda>zs. map (\<lambda>j. zs ! j) [0..<k]) (iid k ?U)"
    by (rule iid_map_pos[where f="\<lambda>j z. \<lambda>c. z c + t j c" and g="\<lambda>j z. z"]) (rule tr)
  also have "\<dots> = map_spmf (\<lambda>zs. zs) (iid k ?U)"
  proof (rule map_spmf_cong[OF refl])
    fix zs assume "zs \<in> set_spmf (iid k ?U)"
    then have "length zs = k" by (rule set_iid_length)
    then show "map (\<lambda>j. zs ! j) [0..<k] = zs" using map_nth[of zs] by simp
  qed
  finally show ?thesis by simp
qed

text \<open>A map of the second component that keeps its law for every value of the first keeps
  the law of an independent pair.\<close>

lemma pair_dep_map:
  assumes "\<And>v. map_spmf (g v) W = W"
  shows "map_spmf (\<lambda>t. (fst t, g (fst t) (snd t))) (pair_spmf V W) = pair_spmf V W"
proof -
  have "map_spmf (\<lambda>t. (fst t, g (fst t) (snd t))) (pair_spmf V W)
      = bind_spmf V (\<lambda>v. bind_spmf W (\<lambda>ss. return_spmf (v, g v ss)))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = bind_spmf V (\<lambda>v. bind_spmf (map_spmf (g v) W) (\<lambda>ss. return_spmf (v, ss)))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf V (\<lambda>v. bind_spmf W (\<lambda>ss. return_spmf (v, ss)))"
    by (simp only: assms)
  also have "\<dots> = pair_spmf V W"
    by (simp add: pair_spmf_alt_def)
  finally show ?thesis .
qed

text \<open>
  \<open>as\<close> are the points of k honest dealers, each dealing an independent uniform sharing of
  degree \<open>length js\<close>; \<open>xs\<close> are the members' points and \<open>js\<close> a list of \<open>length js\<close> members
  that contains the corrupted set C. The secrets of the k extracted rows are uniform and
  independent of what C received from those dealers, for every \<open>oth\<close>.
\<close>

theorem dealt_secrets_uniform:
  fixes xs as :: "'f::{field,finite} list"
  assumes "evpts (map ((!) xs) js)" "distinct js" "C \<subseteq> set js" "distinct as"
  shows "map_spmf (\<lambda>Ps. (dview xs C Ps, xsec as oth xs C Ps)) (iid (length as) (dsh (length js)))
       = pair_spmf (map_spmf (dview xs C) (iid (length as) (dsh (length js))))
                   (iid (length as) (spmf_of_set (UNIV :: ('c::finite \<Rightarrow> 'f) set)))"
proof -
  let ?k = "length as"
  let ?U = "spmf_of_set (UNIV :: ('c \<Rightarrow> 'f) set)"
  let ?W = "iid ?k ?U"
  let ?D = "dsh (length js) :: (('c \<Rightarrow> 'f) \<times> ('c \<Rightarrow> 'f) list) spmf"
  let ?V = "map_spmf (dview xs C) (iid ?k ?D)"
  define G where "G = (\<lambda>(v :: (nat \<Rightarrow> ('c \<Rightarrow> 'f) option) list) (ss :: ('c \<Rightarrow> 'f) list).
      map (\<lambda>j. \<lambda>c. (vext as ss ! j) c + oth v j c) [0..<?k])"
  have Gu: "map_spmf (G v) ?W = ?W" for v
  proof -
    have "map_spmf (G v) ?W
        = map_spmf (\<lambda>zs. map (\<lambda>j. \<lambda>c. (zs ! j) c + oth v j c) [0..<?k]) (map_spmf (vext as) ?W)"
      by (simp add: spmf.map_comp o_def G_def)
    also have "\<dots> = map_spmf (\<lambda>zs. map (\<lambda>j. \<lambda>c. (zs ! j) c + oth v j c) [0..<?k]) ?W"
      by (simp only: vext_uniform[OF assms(4)])
    also have "\<dots> = ?W" by (rule vtr_uniform)
    finally show ?thesis .
  qed
  have vs: "map_spmf (\<lambda>Ps. (dview xs C Ps, map fst Ps)) (iid ?k ?D) = pair_spmf ?V ?W"
    by (rule dealt_views_secrets[OF assms(1) assms(2) assms(3)])
  have "map_spmf (\<lambda>Ps. (dview xs C Ps, xsec as oth xs C Ps)) (iid ?k ?D)
      = map_spmf (\<lambda>t. (fst t, G (fst t) (snd t)))
          (map_spmf (\<lambda>Ps. (dview xs C Ps, map fst Ps)) (iid ?k ?D))"
    by (simp add: spmf.map_comp o_def xsec_def G_def)
  also have "\<dots> = map_spmf (\<lambda>t. (fst t, G (fst t) (snd t))) (pair_spmf ?V ?W)"
    by (simp only: vs)
  also have "\<dots> = pair_spmf ?V ?W"
    by (rule pair_dep_map) (rule Gu)
  finally show ?thesis .
qed

section \<open>The hypotheses hold at a concrete shape\<close>

text \<open>Four members at the points 1..4 of GF(3329), degree 1, the first member corrupted, two
  honest dealers at the points 1 and 2, one chunk.\<close>

lemma dealt_rows_instance_hyps:
  shows "evpts (map ((!) (gf_points 4)) [0])" and "distinct [0::nat]" and "{0::nat} \<subseteq> set [0]"
    and "distinct [1, 2 :: gf3329]"
proof -
  have p: "0 \<notin> set (gf_points 4)" "length (gf_points 4) = 4"
    using gf_points(2,3)[of 4] by simp_all
  show "evpts (map ((!) (gf_points 4)) [0])"
  proof
    show "distinct (map ((!) (gf_points 4)) [0])" by simp
    show "0 \<notin> set (map ((!) (gf_points 4)) [0])"
    proof
      assume "0 \<in> set (map ((!) (gf_points 4)) [0])"
      then have "gf_points 4 ! 0 = 0" by auto
      moreover have "gf_points 4 ! 0 \<in> set (gf_points 4)" by (rule nth_mem) (simp add: p(2))
      ultimately show False using p(1) by simp
    qed
  qed
  show "distinct [0::nat]" by simp
  show "{0::nat} \<subseteq> set [0]" by simp
  show "distinct [1, 2 :: gf3329]"
  proof -
    have "(1 :: gf3329) \<noteq> 1 + 1" by transfer simp
    then show ?thesis by simp
  qed
qed

lemma dealt_rows_instance:
  "map_spmf (\<lambda>Ps. (dview (gf_points 4) {0} Ps, xsec [1, 2 :: gf3329] oth (gf_points 4) {0} Ps))
       (iid (length [1, 2 :: gf3329]) (dsh (length [0::nat])))
   = pair_spmf (map_spmf (dview (gf_points 4) {0}) (iid (length [1, 2 :: gf3329]) (dsh (length [0::nat]))))
               (iid (length [1, 2 :: gf3329]) (spmf_of_set (UNIV :: (unit \<Rightarrow> gf3329) set)))"
  by (rule dealt_secrets_uniform[OF dealt_rows_instance_hyps])

section \<open>At the points and degree of the core session\<close>

text \<open>
  For the session of \<open>Core_Protocol\<close>: n members at the points \<open>pts\<close>, degree d, any set C of at
  most d members. The rows a session draws as one uniform sharing (\<open>smu\<close> for the bit candidates,
  \<open>rmu\<close> for the randomness r) are, in the code, rows extracted from the dealers' sharings. Their
  secrets are uniform and independent of what C received from k honest dealers at the distinct
  points \<open>as\<close>, for every contribution \<open>oth\<close> of the other dealers to those secrets.
\<close>

theorem (in core_session) dealt_rows_secrets_uniform:
  fixes as :: "gf3329 list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and as: "distinct as"
  shows "map_spmf (\<lambda>Ps. (dview pts C Ps, xsec as oth pts C Ps)) (iid (length as) (dsh d))
       = pair_spmf (map_spmf (dview pts C) (iid (length as) (dsh d)))
                   (iid (length as) (spmf_of_set (UNIV :: ('ch::finite \<Rightarrow> gf3329) set)))"
proof -
  note e = padl[OF C mpc_d_less_n]
  have ev: "evpts (map ((!) pts) (padl n d C))"
    by (rule padl_points[OF gf_points(1)[OF mpc_n_le] gf_points(2)[OF mpc_n_le] gf_points(3)[OF mpc_n_le] C mpc_d_less_n])
  show ?thesis using dealt_secrets_uniform[OF ev e(1) e(4) as, of oth] by (simp add: e(3))
qed

end
