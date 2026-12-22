theory Function_Release_View
  imports Function_Release
begin

text \<open>
  The view of a protocol that opens linear forms of shared values (pqtr
  research/function-release: PROOF.md, Lemma M and Theorem V).

  Every value the clearing opens is a linear form, with public coefficients that may depend on
  the values opened before, of sharings made before the batch: a rotated ticket row, a digit's
  units minus the ticket's scalar, a masked excess, a Beaver difference, a sign, a padded fill.
  Part 1 is about the sharings: the joint distribution of the shares that fewer than t members
  hold of every sharing, of every member's post of every opening and of the opened values
  depends on the shared secrets only through the opened values. Part 2 is about the opened
  values: a list of values of which each is a fresh uniform mask plus something that depends
  only on the masks before it is uniform. Part 3 joins them: if the opened values are a fixed
  function of the masked values (the function carries what the ideal outputs determine), two
  inputs with that same function give the same view. Part 4 is the instance for a Beaver
  product whose result is opened.
\<close>

section \<open>Opened linear forms\<close>

context linear_release
begin

text \<open>W sharings, each of a vector over 'm. A linear form has a coefficient for every
  coordinate of every sharing and a constant.\<close>

definition lf :: "(nat \<Rightarrow> 'm::finite \<Rightarrow> 'f) \<times> 'f \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> 'f" where
  "lf ac xs = (\<Sum>w<length xs. \<Sum>m\<in>UNIV. fst ac w m * (xs ! w) m) + snd ac"

text \<open>The schedule \<open>sc\<close> names the next form from the values opened so far.\<close>

fun vals :: "('f list \<Rightarrow> (nat \<Rightarrow> 'm::finite \<Rightarrow> 'f) \<times> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'f list" where
  "vals sc ss 0 = []"
| "vals sc ss (Suc i) = vals sc ss i @ [lf (sc (vals sc ss i)) ss]"

definition shares :: "('m::finite \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "shares ss css j = map (\<lambda>w. oshare (ss ! w) (css ! w) j) [0..<length ss]"

text \<open>The view of the members in C after K openings: their shares of every sharing, every
  member's post of every opening, and the opened values.\<close>

definition lview :: "nat list \<Rightarrow> ('f list \<Rightarrow> (nat \<Rightarrow> 'm::finite \<Rightarrow> 'f) \<times> 'f) \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) list
    \<Rightarrow> ('m \<Rightarrow> 'f) list list \<Rightarrow> ('m \<Rightarrow> 'f) list list \<times> 'f list list \<times> 'f list" where
  "lview C sc K ss css = (map (shares ss css) C,
     map (\<lambda>i. map (\<lambda>j. lf (sc (vals sc ss i)) (shares ss css j)) [0..<n]) [0..<K],
     vals sc ss K)"

definition lcoins :: "nat \<Rightarrow> ('m::finite \<Rightarrow> 'f) list list spmf" where
  "lcoins W = iid W (iid (t - 1) (spmf_of_set UNIV))"

lemma length_vals [simp]: "length (vals sc ss i) = i"
  by (induction i) simp_all

lemma vals_take: "i \<le> K \<Longrightarrow> take i (vals sc ss K) = vals sc ss i"
proof (induction K)
  case 0
  then show ?case by simp
next
  case (Suc K)
  show ?case
  proof (cases "i = Suc K")
    case True
    then show ?thesis by simp
  next
    case False
    then have "i \<le> K" using Suc.prems by simp
    then show ?thesis using Suc.IH by simp
  qed
qed

lemma vals_prefix:
  assumes "vals sc ss' K = vals sc ss K" "i \<le> K"
  shows "vals sc ss' i = vals sc ss i"
  using vals_take[OF assms(2), where sc = sc and ss = ss'] vals_take[OF assms(2), where sc = sc and ss = ss] assms(1)
  by simp

lemma vals_step:
  assumes "vals sc ss' K = vals sc ss K" "i < K"
  shows "lf (sc (vals sc ss i)) ss' = lf (sc (vals sc ss i)) ss"
proof -
  have "vals sc ss' (Suc i) = vals sc ss (Suc i)" by (rule vals_prefix[OF assms(1)]) (use assms(2) in simp)
  moreover have "vals sc ss' i = vals sc ss i" by (rule vals_prefix[OF assms(1)]) (use assms(2) in simp)
  ultimately show ?thesis by simp
qed

lemma lf_moved:
  assumes "length ys = length xs" "\<And>w. w < length xs \<Longrightarrow> ys ! w = (\<lambda>m. (xs ! w) m + d w m * c)"
  shows "lf ac ys = lf ac xs + c * (\<Sum>w<length xs. \<Sum>m\<in>UNIV. fst ac w m * d w m)"
proof -
  have "(\<Sum>w<length ys. \<Sum>m\<in>UNIV. fst ac w m * (ys ! w) m)
      = (\<Sum>w<length xs. (\<Sum>m\<in>UNIV. fst ac w m * (xs ! w) m) + c * (\<Sum>m\<in>UNIV. fst ac w m * d w m))"
    unfolding assms(1)
    by (rule sum.cong[OF refl]) (simp add: assms(2) sum.distrib sum_distrib_left algebra_simps)
  then show ?thesis by (simp add: lf_def sum.distrib sum_distrib_left)
qed

lemma lf_diff:
  assumes "length ys = length xs"
  shows "(\<Sum>w<length xs. \<Sum>m\<in>UNIV. fst ac w m * ((ys ! w) m - (xs ! w) m)) = lf ac ys - lf ac xs"
  by (simp add: lf_def assms sum_subtractf algebra_simps)

text \<open>Part 1. Two lists of secrets with the same opened values give the same view.\<close>

theorem linear_view:
  fixes ss ss' :: "('m::finite \<Rightarrow> 'f) list"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "length ss' = length ss"
    and same: "vals sc ss' K = vals sc ss K"
  shows "map_spmf (lview C sc K ss) (lcoins (length ss)) = map_spmf (lview C sc K ss') (lcoins (length ss'))"
proof -
  let ?W = "length ss" and ?d = "t - 1"
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  have nz: "0 \<notin> set (map pt C)"
  proof
    assume "0 \<in> set (map pt C)"
    then obtain c where c: "c \<in> set C" "pt c = 0" by auto
    then show False using C(1) pt_nz[of c] by auto
  qed
  from vanishing_poly[OF nz] obtain q :: "'f poly"
    where q0: "degree q \<le> length C" "poly q 0 = 1" "\<forall>z\<in>set (map pt C). poly q z = 0" by auto
  have q: "degree q \<le> ?d" "coeff q 0 = 1" "\<And>c. c \<in> set C \<Longrightarrow> poly q (pt c) = 0"
    using q0 C(2) by (auto simp add: poly_0_coeff_0)
  define \<delta> where "\<delta> = (\<lambda>w m. (ss' ! w) m - (ss ! w) m)"
  define T where "T = (\<lambda>css :: ('m \<Rightarrow> 'f) list list. map (\<lambda>(e, cs). move q e cs) (zip (map \<delta> [0..<?W]) css))"
  have inv: "map_spmf T (lcoins ?W) = lcoins ?W"
    using iid_map_each[where F = "move q" and p = "iid ?d ?U" and \<delta>s = "map \<delta> [0..<?W]", OF move_uniform]
    by (simp add: T_def lcoins_def)
  have key: "lview C sc K ss' (T css) = lview C sc K ss css" if c: "css \<in> set_spmf (lcoins ?W)" for css
  proof -
    have cc: "css \<in> set_spmf (iid ?W (iid ?d ?U))" using c by (simp add: lcoins_def)
    have lc: "length css = ?W" using cc by (rule set_iid_length)
    have dc: "length (css ! w) = ?d" if "w < ?W" for w
    proof -
      have "css ! w \<in> set css" using that lc by simp
      then have "css ! w \<in> set_spmf (iid ?d ?U)" by (rule set_iid_mem[OF cc])
      then show ?thesis by (rule set_iid_length)
    qed
    have Tn: "T css ! w = move q (\<delta> w) (css ! w)" if "w < ?W" for w
      using that lc by (simp add: T_def)
    have ss'_eq: "ss' ! w = (\<lambda>m. (ss ! w) m + \<delta> w m)" for w
      by (simp add: \<delta>_def fun_eq_iff)
    have osh: "oshare (ss' ! w) (T css ! w) j = (\<lambda>m. oshare (ss ! w) (css ! w) j m + \<delta> w m * poly q (pt j))"
      if "w < ?W" for w j
    proof -
      have "degree q \<le> length (css ! w)" using q(1) dc[OF that] by simp
      from oshare_move[OF this q(2), of "ss ! w" "\<delta> w" j] show ?thesis
        by (simp only: Tn[OF that] ss'_eq[of w])
    qed
    have shl: "length (shares ss' (T css) j) = length (shares ss css j)" for j
      by (simp add: shares_def len)
    have shn: "shares ss' (T css) j ! w = (\<lambda>m. (shares ss css j ! w) m + \<delta> w m * poly q (pt j))"
      if "w < length (shares ss css j)" for w j
      using that by (simp add: shares_def len osh)
    have a: "shares ss' (T css) c = shares ss css c" if "c \<in> set C" for c
      by (rule nth_equalityI[OF shl]) (simp add: shn shl q(3)[OF that])
    have pst: "lf (sc (vals sc ss' i)) (shares ss' (T css) j) = lf (sc (vals sc ss i)) (shares ss css j)"
      if i: "i < K" for i j
    proof -
      let ?ac = "sc (vals sc ss i)"
      have sl: "length (shares ss css j) = ?W" by (simp add: shares_def)
      have e: "vals sc ss' i = vals sc ss i" by (rule vals_prefix[OF same]) (use i in simp)
      have "lf ?ac (shares ss' (T css) j)
          = lf ?ac (shares ss css j) + poly q (pt j) * (\<Sum>w<length (shares ss css j). \<Sum>m\<in>UNIV. fst ?ac w m * \<delta> w m)"
        by (rule lf_moved[OF shl]) (erule shn)
      also have "(\<Sum>w<length (shares ss css j). \<Sum>m\<in>UNIV. fst ?ac w m * \<delta> w m) = lf ?ac ss' - lf ?ac ss"
        unfolding sl \<delta>_def by (rule lf_diff[OF len])
      also have "lf ?ac ss' - lf ?ac ss = 0" using vals_step[OF same i] by simp
      finally show ?thesis by (simp add: e)
    qed
    have b: "map (\<lambda>i. map (\<lambda>j. lf (sc (vals sc ss' i)) (shares ss' (T css) j)) [0..<n]) [0..<K]
           = map (\<lambda>i. map (\<lambda>j. lf (sc (vals sc ss i)) (shares ss css j)) [0..<n]) [0..<K]"
      by (rule map_cong[OF refl], rule map_cong[OF refl]) (simp add: pst)
    have a': "map (shares ss' (T css)) C = map (shares ss css) C"
      by (rule map_cong[OF refl]) (rule a)
    show ?thesis unfolding lview_def a' b same by (rule refl)
  qed
  have "map_spmf (lview C sc K ss') (lcoins (length ss'))
      = map_spmf (lview C sc K ss') (map_spmf T (lcoins ?W))"
    by (simp only: inv len)
  also have "\<dots> = map_spmf (\<lambda>css. lview C sc K ss' (T css)) (lcoins ?W)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (lview C sc K ss) (lcoins ?W)"
    by (rule map_spmf_cong[OF refl]) (rule key)
  finally show ?thesis by (rule sym)
qed

end

section \<open>Masked values\<close>

text \<open>Value i is the i-th mask plus something that depends on the masks before it only (and on
  whatever \<open>phi\<close> depends on: the inputs, the values opened before). \<open>unmask\<close> recovers the masks
  from the values, one at a time.\<close>

definition mvals :: "(nat \<Rightarrow> 'a list \<Rightarrow> 'a::ab_group_add) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "mvals phi zs = map (\<lambda>i. zs ! i + phi i (take i zs)) [0..<length zs]"

definition unmask :: "(nat \<Rightarrow> 'a list \<Rightarrow> 'a::ab_group_add) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "unmask phi vs = foldl (\<lambda>acc v. acc @ [v - phi (length acc) acc]) [] vs"

lemma mvals_snoc: "mvals phi (zs @ [z]) = mvals phi zs @ [z + phi (length zs) zs]"
proof -
  have "map (\<lambda>i. (zs @ [z]) ! i + phi i (take i (zs @ [z]))) [0..<length zs]
      = map (\<lambda>i. zs ! i + phi i (take i zs)) [0..<length zs]"
    by (rule map_cong[OF refl]) (simp add: nth_append)
  then show ?thesis by (simp add: mvals_def)
qed

lemma unmask_snoc: "unmask phi (vs @ [v]) = unmask phi vs @ [v - phi (length (unmask phi vs)) (unmask phi vs)]"
  by (simp add: unmask_def)

lemma length_mvals [simp]: "length (mvals phi zs) = length zs"
  by (simp add: mvals_def)

lemma length_unmask [simp]: "length (unmask phi vs) = length vs"
proof (induction vs rule: rev_induct)
  case Nil
  show ?case by (simp add: unmask_def)
next
  case (snoc v vs)
  then show ?case by (simp add: unmask_snoc)
qed

lemma unmask_mvals [simp]: "unmask phi (mvals phi zs) = zs"
proof (induction zs rule: rev_induct)
  case Nil
  show ?case by (simp add: mvals_def unmask_def)
next
  case (snoc z zs)
  then show ?case by (simp add: mvals_snoc unmask_snoc)
qed

lemma mvals_unmask [simp]: "mvals phi (unmask phi vs) = vs"
proof (induction vs rule: rev_induct)
  case Nil
  show ?case by (simp add: mvals_def unmask_def)
next
  case (snoc v vs)
  then show ?case by (simp add: mvals_snoc unmask_snoc)
qed

text \<open>Part 2. Masked values of uniform masks are uniform, whatever they mask.\<close>

theorem mvals_uniform:
  "map_spmf (mvals phi) (iid M (spmf_of_set UNIV)) = iid M (spmf_of_set (UNIV :: 'a::{finite,ab_group_add} set))"
proof -
  let ?A = "{zs :: 'a list. length zs = M}"
  have inj: "inj_on (mvals phi) ?A"
    by (rule inj_on_inverseI[where g = "unmask phi"]) simp
  have img: "mvals phi ` ?A = ?A"
  proof (intro equalityI subsetI)
    fix y assume "y \<in> mvals phi ` ?A"
    then show "y \<in> ?A" by auto
  next
    fix y :: "'a list" assume "y \<in> ?A"
    then have "unmask phi y \<in> ?A" "y = mvals phi (unmask phi y)" by simp_all
    then show "y \<in> mvals phi ` ?A" by (rule image_eqI[rotated])
  qed
  show ?thesis unfolding iid_uniform_lists by (simp add: map_spmf_of_set_inj_on[OF inj] img)
qed

lemma unmask_uniform:
  "map_spmf (unmask phi) (iid M (spmf_of_set UNIV)) = iid M (spmf_of_set (UNIV :: 'a::{finite,ab_group_add} set))"
proof -
  let ?p = "iid M (spmf_of_set (UNIV :: 'a set))"
  have "map_spmf (unmask phi) (map_spmf (mvals phi) ?p) = ?p"
    by (simp add: spmf.map_comp o_def)
  then show ?thesis by (simp only: mvals_uniform)
qed

text \<open>What an owner publishes is its order minus the ticket's uniform random order, in a
  finite group: it is uniform whatever the order.\<close>

lemma string_uniform:
  "map_spmf (\<lambda>r. x - r) (spmf_of_set UNIV) = spmf_of_set (UNIV :: 'g::{finite,ab_group_add} set)"
proof -
  have inj: "inj_on (\<lambda>r. x - r) (UNIV :: 'g set)"
  proof (rule inj_onI)
    fix a b :: 'g assume "x - a = x - b"
    then have "x - (x - a) = x - (x - b)" by simp
    then show "a = b" by (simp add: algebra_simps)
  qed
  have "(\<lambda>r. x - r) ` (UNIV :: 'g set) = UNIV"
  proof (intro equalityI subsetI UNIV_I)
    fix y :: 'g
    show "y \<in> (\<lambda>r. x - r) ` UNIV" by (rule image_eqI[where x = "x - y"]) (simp_all add: algebra_simps)
  qed
  then show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj])
qed

section \<open>The view depends only on what the opened values are made of\<close>

context linear_release
begin

text \<open>Part 3. A world is an input with what it makes of the preprocessing: \<open>S u zs\<close> is the list
  of all shared secrets when the public strings are u and the masks are zs, and \<open>phi u\<close> says
  what each mask hides. The hypothesis is the classification of the openings: in both worlds the
  opened values are the same function \<open>asm u\<close> of the masked values. That function is where the
  determined openings sit, so it is equal for two inputs exactly when what determines them (the
  ideal outputs) is. The public strings have the same distribution \<open>D\<close> in both worlds
  (\<open>string_uniform\<close>).\<close>

theorem masked_transcript_view:
  fixes S S' :: "'u \<Rightarrow> 'f list \<Rightarrow> ('m::finite \<Rightarrow> 'f) list"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "\<And>u zs. length (S u zs) = W" "\<And>u zs. length (S' u zs) = W"
    and cl: "\<And>u zs. length zs = M \<Longrightarrow> vals (sc u) (S u zs) K = asm u (mvals (phi u) zs)"
    and cl': "\<And>u zs. length zs = M \<Longrightarrow> vals (sc u) (S' u zs) K = asm u (mvals (phi' u) zs)"
  shows "bind_spmf D (\<lambda>u. bind_spmf (iid M (spmf_of_set UNIV))
           (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S u zs) css)) (lcoins W)))
       = bind_spmf D (\<lambda>u. bind_spmf (iid M (spmf_of_set UNIV))
           (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S' u zs) css)) (lcoins W)))"
proof (rule bind_spmf_cong[OF refl])
  fix u
  let ?Z = "iid M (spmf_of_set (UNIV :: 'f set))"
  define \<tau> where "\<tau> = (\<lambda>zs. unmask (phi' u) (mvals (phi u) zs))"
  have inv: "map_spmf \<tau> ?Z = ?Z"
  proof -
    have "map_spmf \<tau> ?Z = map_spmf (unmask (phi' u)) (map_spmf (mvals (phi u)) ?Z)"
      by (simp add: spmf.map_comp o_def \<tau>_def)
    then show ?thesis by (simp only: mvals_uniform unmask_uniform)
  qed
  have key: "map_spmf (\<lambda>css. (u, lview C (sc u) K (S' u (\<tau> zs)) css)) (lcoins W)
           = map_spmf (\<lambda>css. (u, lview C (sc u) K (S u zs) css)) (lcoins W)"
    if z: "zs \<in> set_spmf ?Z" for zs
  proof -
    have lz: "length zs = M" using z by (rule set_iid_length)
    have lt: "length (\<tau> zs) = M" by (simp add: \<tau>_def lz)
    have same: "vals (sc u) (S' u (\<tau> zs)) K = vals (sc u) (S u zs) K"
      unfolding cl[OF lz] cl'[OF lt] by (simp add: \<tau>_def)
    have "map_spmf (lview C (sc u) K (S u zs)) (lcoins (length (S u zs)))
        = map_spmf (lview C (sc u) K (S' u (\<tau> zs))) (lcoins (length (S' u (\<tau> zs))))"
      by (rule linear_view[OF C _ same]) (simp add: len)
    then have lv: "map_spmf (lview C (sc u) K (S' u (\<tau> zs))) (lcoins W)
        = map_spmf (lview C (sc u) K (S u zs)) (lcoins W)"
      by (simp only: len)
    have "map_spmf (Pair u) (map_spmf (lview C (sc u) K (S' u (\<tau> zs))) (lcoins W))
        = map_spmf (Pair u) (map_spmf (lview C (sc u) K (S u zs)) (lcoins W))"
      by (simp only: lv)
    then show ?thesis by (simp add: spmf.map_comp o_def)
  qed
  have "bind_spmf ?Z (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S' u zs) css)) (lcoins W))
      = bind_spmf (map_spmf \<tau> ?Z) (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S' u zs) css)) (lcoins W))"
    by (simp only: inv)
  also have "\<dots> = bind_spmf ?Z (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S' u (\<tau> zs)) css)) (lcoins W))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?Z (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S u zs) css)) (lcoins W))"
    by (rule bind_spmf_cong[OF refl]) (rule key)
  finally show "bind_spmf ?Z (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S u zs) css)) (lcoins W))
      = bind_spmf ?Z (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C (sc u) K (S' u zs) css)) (lcoins W))"
    by (rule sym)
qed

text \<open>The opened values themselves are the fixed function of uniform values: this is what a
  simulator samples.\<close>

corollary opened_values_simulated:
  assumes "\<And>zs. length zs = M \<Longrightarrow> vals sc (S zs) K = asm (mvals phi zs)"
  shows "map_spmf (\<lambda>zs. vals sc (S zs) K) (iid M (spmf_of_set (UNIV :: 'f set)))
       = map_spmf asm (iid M (spmf_of_set (UNIV :: 'f set)))"
proof -
  let ?Z = "iid M (spmf_of_set (UNIV :: 'f set))"
  have "map_spmf (\<lambda>zs. vals sc (S zs) K) ?Z = map_spmf (\<lambda>zs. asm (mvals phi zs)) ?Z"
  proof (rule map_spmf_cong[OF refl])
    fix zs assume "zs \<in> set_spmf ?Z"
    then have "length zs = M" by (rule set_iid_length)
    then show "vals sc (S zs) K = asm (mvals phi zs)" by (rule assms)
  qed
  also have "\<dots> = map_spmf asm (map_spmf (mvals phi) ?Z)" by (simp add: spmf.map_comp o_def)
  finally show ?thesis by (simp only: mvals_uniform)
qed

section \<open>A Beaver product whose result is opened\<close>

text \<open>
  Part 4, the instance. Five scalar sharings: x, y and a triple a, b, ab. The openings are
  d = x - a, e = y - b, and then the product by the Beaver formula ab + d b + e a + d e, whose
  coefficients are the two values opened before. The masks are -a and -b. The first two opened
  values are masked and the third is determined by the ideal output x y. So the view of fewer
  than t members (their shares of all five sharings, all posts of the three openings, the three
  values) is the same for any two inputs with the same product.
\<close>

definition bsec :: "'f \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> (unit \<Rightarrow> 'f) list" where
  "bsec x y zs = [\<lambda>_. x, \<lambda>_. y, \<lambda>_. - (zs ! 0), \<lambda>_. - (zs ! 1), \<lambda>_. (zs ! 0) * (zs ! 1)]"

definition bform :: "'f list \<Rightarrow> (nat \<Rightarrow> unit \<Rightarrow> 'f) \<times> 'f" where
  "bform vs = (if length vs = 0 then ((\<lambda>w _. if w = 0 then 1 else if w = 2 then - 1 else 0), 0)
     else if length vs = 1 then ((\<lambda>w _. if w = 1 then 1 else if w = 3 then - 1 else 0), 0)
     else ((\<lambda>w _. if w = 4 then 1 else if w = 3 then vs ! 0 else if w = 2 then vs ! 1 else 0), vs ! 0 * vs ! 1))"

lemma lf5:
  "lf ac ([\<lambda>_. v0, \<lambda>_. v1, \<lambda>_. v2, \<lambda>_. v3, \<lambda>_. v4] :: (unit \<Rightarrow> 'f) list)
     = fst ac 0 () * v0 + fst ac 1 () * v1 + fst ac 2 () * v2 + fst ac 3 () * v3 + fst ac 4 () * v4 + snd ac"
  by (simp add: lf_def UNIV_unit eval_nat_numeral lessThan_Suc algebra_simps)

lemma length_bsec [simp]: "length (bsec x y zs) = 5"
  by (simp add: bsec_def)

lemma beaver_vals: "vals bform (bsec x y zs) 3 = [zs ! 0 + x, zs ! 1 + y, x * y]"
proof -
  have 3: "(3::nat) = Suc (Suc (Suc 0))" by simp
  show ?thesis
    unfolding 3 by (simp add: bsec_def lf5 bform_def algebra_simps)
qed

theorem beaver_view:
  assumes C: "set C \<subseteq> {..<n}" "length C < t" and out: "x' * y' = x * y"
  shows "bind_spmf (iid 2 (spmf_of_set UNIV)) (\<lambda>zs. map_spmf (lview C bform 3 (bsec x y zs)) (lcoins 5))
       = bind_spmf (iid 2 (spmf_of_set UNIV)) (\<lambda>zs. map_spmf (lview C bform 3 (bsec x' y' zs)) (lcoins 5))"
proof -
  define asm where "asm = (\<lambda>(u :: unit) (vs :: 'f list). [vs ! 0, vs ! 1, x * y])"
  define phi where "phi = (\<lambda>(u :: unit) (i :: nat) (_ :: 'f list). if i = 0 then x else y)"
  define phi' where "phi' = (\<lambda>(u :: unit) (i :: nat) (_ :: 'f list). if i = 0 then x' else y')"
  have two: "[0..<2] = [0, Suc 0]" by (simp add: numeral_2_eq_2)
  have mv: "mvals (\<lambda>i _. if i = 0 then a else b) zs = [zs ! 0 + a, zs ! 1 + b]"
    if "length zs = 2" for zs :: "'f list" and a b
    using that by (simp add: mvals_def two)
  have cl: "vals bform (bsec x y zs) 3 = asm u (mvals (phi u) zs)" if "length zs = 2" for u zs
    by (simp add: beaver_vals asm_def phi_def mv[OF that])
  have cl': "vals bform (bsec x' y' zs) 3 = asm u (mvals (phi' u) zs)" if "length zs = 2" for u zs
    by (simp add: beaver_vals asm_def phi'_def mv[OF that] out)
  have "bind_spmf (return_spmf ()) (\<lambda>u. bind_spmf (iid 2 (spmf_of_set UNIV))
           (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C bform 3 (bsec x y zs) css)) (lcoins 5)))
       = bind_spmf (return_spmf ()) (\<lambda>u. bind_spmf (iid 2 (spmf_of_set UNIV))
           (\<lambda>zs. map_spmf (\<lambda>css. (u, lview C bform 3 (bsec x' y' zs) css)) (lcoins 5)))"
    by (rule masked_transcript_view[where sc = "\<lambda>_. bform" and S = "\<lambda>_. bsec x y" and S' = "\<lambda>_. bsec x' y'"
          and asm = asm and phi = phi and phi' = phi' and W = 5, OF C])
       (simp_all add: cl cl')
  then have "map_spmf snd (bind_spmf (iid 2 (spmf_of_set UNIV))
           (\<lambda>zs. map_spmf (\<lambda>css. ((), lview C bform 3 (bsec x y zs) css)) (lcoins 5)))
       = map_spmf snd (bind_spmf (iid 2 (spmf_of_set UNIV))
           (\<lambda>zs. map_spmf (\<lambda>css. ((), lview C bform 3 (bsec x' y' zs) css)) (lcoins 5)))"
    by simp
  then show ?thesis by (simp add: map_spmf_bind_spmf o_def spmf.map_comp)
qed

end

end
