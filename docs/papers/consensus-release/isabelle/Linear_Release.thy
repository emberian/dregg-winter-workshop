theory Linear_Release
  imports Formula_Sharing
begin

text \<open>
  Linear release, route M of pqtr-sched (src/linear.rs), in the version whose pad is bound to
  the masked vector and to all KEM ciphertexts of its order, and whose batches refuse a KEM
  ciphertext addressed twice to one member.

  A trader with a vector x publishes y = x + r and shares the mask r among the n members with
  threshold t (a polynomial of degree t-1 per tick, member j at the point \<open>pt j\<close>). For a batch,
  each member adds its shares and releases the sum.

  Part 1 is information-theoretic and holds for every finite field, every n, t, batch size and
  vector length: the masked vectors, every member's sum and all shares of fewer than t
  corrupted members have a joint distribution that depends on the vectors only through their
  sum. The code's test \<open>view_depends_only_on_the_sum\<close> checks this for GF(5), n = 3, t = 2, two
  orders and one corrupted member by enumeration.

  Part 2 is about batches that contain orders made by the adversary. It is deterministic: in
  an accepted batch an honest order's KEM ciphertext is decapsulated by its member exactly
  once, and what the other orders add to a member's sum is computed from decapsulations of
  ciphertexts different from every honest one.
\<close>

section \<open>Shifting a sharing polynomial\<close>

lemma shamir_eval_shift:
  fixes q :: "'f::field poly"
  assumes len: "degree q \<le> length cs"
  shows "shamir_eval (\<lambda>m. r m - \<delta> m * coeff q 0) (map (\<lambda>k. \<lambda>m. (cs ! k) m - \<delta> m * coeff q (Suc k)) [0..<length cs]) x
       = (\<lambda>m. shamir_eval r cs x m - \<delta> m * poly q x)"
proof
  fix m
  let ?cs' = "map (\<lambda>k. \<lambda>m. (cs ! k) m - \<delta> m * coeff q (Suc k)) [0..<length cs]"
  have e: "Poly ((r m - \<delta> m * coeff q 0) # map (\<lambda>c. c m) ?cs') = Poly (r m # map (\<lambda>c. c m) cs) - smult (\<delta> m) q"
  proof (rule poly_eqI)
    fix i
    show "coeff (Poly ((r m - \<delta> m * coeff q 0) # map (\<lambda>c. c m) ?cs')) i
        = coeff (Poly (r m # map (\<lambda>c. c m) cs) - smult (\<delta> m) q) i"
    proof (cases i)
      case 0
      then show ?thesis by simp
    next
      case (Suc k)
      show ?thesis
      proof (cases "k < length cs")
        case True
        then show ?thesis using Suc by (simp add: nth_default_def)
      next
        case False
        then have "coeff q (Suc k) = 0" using len by (intro coeff_eq_0) simp
        then show ?thesis using Suc False by (simp add: nth_default_def)
      qed
    qed
  qed
  have "poly (Poly ((r m - \<delta> m * coeff q 0) # map (\<lambda>c. c m) ?cs')) x
      = poly (Poly (r m # map (\<lambda>c. c m) cs)) x - \<delta> m * poly q x"
    by (simp only: e poly_diff poly_smult)
  then show "shamir_eval (\<lambda>m. r m - \<delta> m * coeff q 0) ?cs' x m = shamir_eval r cs x m - \<delta> m * poly q x"
    by (simp only: shamir_eval_def)
qed

text \<open>A polynomial of degree at most the number of given nonzero points that is 1 at zero and
  vanishes at the points.\<close>

lemma vanishing_poly:
  fixes zs :: "'f::field list"
  assumes "0 \<notin> set zs"
  shows "\<exists>q :: 'f poly. degree q \<le> length zs \<and> poly q 0 = 1 \<and> (\<forall>z\<in>set zs. poly q z = 0)"
  using assms
proof (induction zs)
  case Nil
  show ?case by (intro exI[of _ 1]) simp
next
  case (Cons z zs)
  then obtain q :: "'f poly" where q: "degree q \<le> length zs" "poly q 0 = 1" "\<forall>z\<in>set zs. poly q z = 0"
    by auto
  have z: "z \<noteq> 0" using Cons.prems by auto
  let ?l = "[:1, - inverse z:]"
  have "degree (?l * q) \<le> degree ?l + degree q" by (rule degree_mult_le)
  moreover have "degree ?l \<le> 1" by simp
  ultimately have "degree (?l * q) \<le> Suc (length zs)" using q(1) by linarith
  then have 1: "degree (?l * q) \<le> length (z # zs)" by simp
  have 2: "poly (?l * q) 0 = 1" using q(2) by simp
  have 3: "\<forall>x\<in>set (z # zs). poly (?l * q) x = 0" using q(3) z by auto
  show ?case using 1 2 3 by blast
qed

section \<open>The randomness of one order\<close>

text \<open>A mask and t-1 coefficient vectors, all uniform. \<open>shift q \<delta>\<close> moves the mask by \<open>\<delta>\<close> times
  the constant coefficient of q and the k-th coefficient vector by \<open>\<delta>\<close> times the next
  coefficient of q; it is a bijection, so it preserves the uniform distribution.\<close>

definition order_rand :: "nat \<Rightarrow> (('m::finite \<Rightarrow> 'f::{field,finite}) \<times> ('m \<Rightarrow> 'f) list) spmf" where
  "order_rand d = pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV))"

definition shift :: "'f::field poly \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list" where
  "shift q \<delta> \<omega> = ((\<lambda>m. fst \<omega> m - \<delta> m * coeff q 0),
     map (\<lambda>k. \<lambda>m. (snd \<omega> ! k) m - \<delta> m * coeff q (Suc k)) [0..<length (snd \<omega>)])"

lemma shift_inv: "shift q (\<lambda>m. - \<delta> m) (shift q \<delta> \<omega>) = \<omega>"
proof -
  obtain r cs where \<omega>: "\<omega> = (r, cs)" by (cases \<omega>)
  have "map (\<lambda>k. \<lambda>m. (map (\<lambda>k. \<lambda>m. (cs ! k) m - \<delta> m * coeff q (Suc k)) [0..<length cs] ! k) m - - \<delta> m * coeff q (Suc k)) [0..<length cs] = cs"
    by (rule nth_equalityI) (simp_all add: fun_eq_iff)
  then show ?thesis by (simp add: shift_def \<omega> fun_eq_iff)
qed

lemma length_shift [simp]: "length (snd (shift q \<delta> \<omega>)) = length (snd \<omega>)"
  by (simp add: shift_def)

lemma shift_order_rand:
  "map_spmf (shift q \<delta>) (order_rand d) = (order_rand d :: (('m::finite \<Rightarrow> 'f::{field,finite}) \<times> ('m \<Rightarrow> 'f) list) spmf)"
proof -
  let ?A = "(UNIV :: ('m \<Rightarrow> 'f) set) \<times> {cs :: ('m \<Rightarrow> 'f) list. length cs = d}"
  have fin: "finite {cs :: ('m \<Rightarrow> 'f) list. length cs = d}"
    using finite_lists_length_eq[of "UNIV :: ('m \<Rightarrow> 'f) set" d] by simp
  have U: "(order_rand d :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf) = spmf_of_set ?A"
    by (simp add: order_rand_def iid_uniform_lists pair_spmf_of_set fin)
  have inj: "inj_on (shift q \<delta>) ?A"
    by (rule inj_on_inverseI[where g = "shift q (\<lambda>m. - \<delta> m)"]) (rule shift_inv)
  have img: "shift q \<delta> ` ?A = ?A"
  proof (intro equalityI subsetI)
    fix y assume "y \<in> shift q \<delta> ` ?A"
    then obtain \<omega> where "\<omega> \<in> ?A" "y = shift q \<delta> \<omega>" by auto
    then show "y \<in> ?A" by (cases y) (auto simp add: shift_def)
  next
    fix y :: "('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list" assume y: "y \<in> ?A"
    have "shift q (\<lambda>m. - (- \<delta> m)) (shift q (\<lambda>m. - \<delta> m) y) = y" by (rule shift_inv)
    then have "y = shift q \<delta> (shift q (\<lambda>m. - \<delta> m) y)" by simp
    moreover have "shift q (\<lambda>m. - \<delta> m) y \<in> ?A" using y by (cases y) (auto simp add: shift_def)
    ultimately show "y \<in> shift q \<delta> ` ?A" by (rule image_eqI)
  qed
  show ?thesis unfolding U by (simp add: map_spmf_of_set_inj_on[OF inj] img)
qed

lemma set_order_rand: "\<omega> \<in> set_spmf (order_rand d) \<Longrightarrow> length (snd \<omega>) = d"
  by (auto simp add: order_rand_def dest: set_iid_length)

lemma set_iid_mem: "xs \<in> set_spmf (iid k p) \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<in> set_spmf p"
  by (induction k arbitrary: xs) auto

text \<open>Applying a distribution-preserving map to each of k independent samples, a different
  one at each position, preserves their joint distribution.\<close>

lemma iid_map_each:
  assumes "\<And>\<delta>. map_spmf (F \<delta>) p = p"
  shows "map_spmf (\<lambda>\<omega>s. map (\<lambda>(\<delta>, \<omega>). F \<delta> \<omega>) (zip \<delta>s \<omega>s)) (iid (length \<delta>s) p) = iid (length \<delta>s) p"
proof (induction \<delta>s)
  case Nil
  show ?case by simp
next
  case (Cons \<delta> \<delta>s)
  have "map_spmf (\<lambda>\<omega>s. map (\<lambda>(\<delta>, \<omega>). F \<delta> \<omega>) (zip (\<delta> # \<delta>s) \<omega>s)) (iid (length (\<delta> # \<delta>s)) p)
      = bind_spmf (map_spmf (F \<delta>) p) (\<lambda>x. bind_spmf (map_spmf (\<lambda>\<omega>s. map (\<lambda>(\<delta>, \<omega>). F \<delta> \<omega>) (zip \<delta>s \<omega>s)) (iid (length \<delta>s) p))
          (\<lambda>xs. return_spmf (x # xs)))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = iid (length (\<delta> # \<delta>s)) p"
    unfolding assms Cons.IH by simp
  finally show ?case .
qed

text \<open>Interpolating the values of polynomials of degree below the number of points gives
  their values at zero.\<close>

lemma interp_poly:
  fixes xs :: "'f::field list" and P :: "'m \<Rightarrow> 'f poly"
  assumes "distinct xs" "\<And>m. degree (P m) < length xs"
  shows "interp (map (\<lambda>x. (x, \<lambda>m. poly (P m) x)) xs) = (\<lambda>m. poly (P m) 0)"
proof
  fix m
  define xy where "xy = map (\<lambda>x. (x, poly (P m) x)) xs"
  define L where "L = lagrange_interpolation_poly xy"
  have fst: "map fst xy = xs" by (simp add: xy_def o_def)
  have d: "distinct (map fst xy)" using assms(1) by (simp add: fst)
  have mem: "(x, poly (P m) x) \<in> set xy" if "x \<in> set xs" for x using that by (auto simp add: xy_def)
  have Lx: "poly L x = poly (P m) x" if "x \<in> set xs" for x
    unfolding L_def by (rule lagrange_interpolation_poly[OF d refl mem[OF that]])
  have degL: "degree L \<le> length xs - 1"
    using degree_lagrange_interpolation_poly[of xy] by (simp add: L_def xy_def)
  have "L = P m"
  proof (rule ccontr)
    assume "L \<noteq> P m"
    then have nz: "L - P m \<noteq> 0" by simp
    have "card {x. poly (L - P m) x = 0} \<le> degree (L - P m)" using nz by (rule poly_roots_degree)
    moreover have "degree (L - P m) \<le> length xs - 1"
      using degL assms(2)[of m] by (intro degree_diff_le) auto
    moreover have "set xs \<subseteq> {x. poly (L - P m) x = 0}" using Lx by auto
    then have "card (set xs) \<le> card {x. poly (L - P m) x = 0}"
      using poly_roots_finite[OF nz] by (intro card_mono)
    moreover have "card (set xs) = length xs" using assms(1) by (rule distinct_card)
    moreover have "0 < length xs" using assms(2)[of m] by auto
    ultimately show False by linarith
  qed
  have "map (\<lambda>(x, y). (x, y m)) (map (\<lambda>x. (x, \<lambda>m. poly (P m) x)) xs) = xy"
    by (simp add: xy_def)
  then have "interp (map (\<lambda>x. (x, \<lambda>m. poly (P m) x)) xs) m = poly L 0" by (simp add: interp_def L_def)
  also have "\<dots> = poly (P m) 0" using \<open>L = P m\<close> by simp
  finally show "interp (map (\<lambda>x. (x, \<lambda>m. poly (P m) x)) xs) m = poly (P m) 0" .
qed

section \<open>The view of a batch depends only on the sum\<close>

locale linear_release =
  fixes pt :: "nat \<Rightarrow> 'f::{field,finite}" and n :: nat and t :: nat
  assumes pt_nz: "j < n \<Longrightarrow> pt j \<noteq> 0"
begin

text \<open>Member j's share of an order with randomness \<open>\<omega>\<close> = (mask, coefficients), the masked
  vector, and a member's sum over a batch (\<open>share\<close>, \<open>mask\<close> and \<open>accumulate\<close> in the code).\<close>

definition share :: "('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "share \<omega> j = shamir_eval (fst \<omega>) (snd \<omega>) (pt j)"

definition masked :: "('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list \<Rightarrow> 'm \<Rightarrow> 'f" where
  "masked x \<omega> = (\<lambda>m. x m + fst \<omega> m)"

definition msum :: "(('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "msum \<omega>s j = (\<lambda>m. \<Sum>i<length \<omega>s. share (\<omega>s ! i) j m)"

text \<open>Everything public about a batch with vectors xs, plus everything the corrupted members
  C decrypt: the masked vectors, all n members' sums, and for every order the shares of the
  members in C.\<close>

definition view :: "nat list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list
    \<Rightarrow> ('m \<Rightarrow> 'f) list \<times> ('m \<Rightarrow> 'f) list \<times> ('m \<Rightarrow> 'f) list list" where
  "view C xs \<omega>s = (map (\<lambda>i. masked (xs ! i) (\<omega>s ! i)) [0..<length xs], map (msum \<omega>s) [0..<n],
     map (\<lambda>\<omega>. map (share \<omega>) C) \<omega>s)"

theorem view_depends_only_on_sum:
  fixes xs xs' :: "('m::finite \<Rightarrow> 'f) list"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "length xs' = length xs"
    and sum: "\<And>m. (\<Sum>i<length xs. (xs ! i) m) = (\<Sum>i<length xs. (xs' ! i) m)"
  shows "map_spmf (view C xs) (iid (length xs) (order_rand (t - 1)))
       = map_spmf (view C xs') (iid (length xs') (order_rand (t - 1)))"
proof -
  let ?k = "length xs" and ?d = "t - 1"
  let ?p = "order_rand ?d :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf"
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
  define \<delta> where "\<delta> = (\<lambda>i m. (xs' ! i) m - (xs ! i) m)"
  define T where "T = (\<lambda>\<omega>s :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list.
     map (\<lambda>(d, \<omega>). shift q d \<omega>) (zip (map \<delta> [0..<?k]) \<omega>s))"
  have inv: "map_spmf T (iid ?k ?p) = iid ?k ?p"
    using iid_map_each[where F = "shift q" and p = ?p and \<delta>s = "map \<delta> [0..<?k]", OF shift_order_rand]
    by (simp add: T_def)
  have Tn: "T \<omega>s ! i = shift q (\<delta> i) (\<omega>s ! i)" if "length \<omega>s = ?k" "i < ?k" for \<omega>s i
    using that by (simp add: T_def)
  have Tl: "length (T \<omega>s) = ?k" if "length \<omega>s = ?k" for \<omega>s
    using that by (simp add: T_def)
  have sh: "share (shift q (\<delta> i) \<omega>) j = (\<lambda>m. share \<omega> j m - \<delta> i m * poly q (pt j))"
    if "length (snd \<omega>) = ?d" for \<omega> i j
  proof -
    have "degree q \<le> length (snd \<omega>)" using q(1) that by simp
    from shamir_eval_shift[OF this, where r = "fst \<omega>" and \<delta> = "\<delta> i" and x = "pt j"] show ?thesis
      by (simp add: share_def shift_def)
  qed
  have z: "(\<Sum>i<?k. \<delta> i m) = 0" for m
    using sum[of m] by (simp add: \<delta>_def sum_subtractf)
  have key: "view C xs' (T \<omega>s) = view C xs \<omega>s" if \<omega>s: "\<omega>s \<in> set_spmf (iid ?k ?p)" for \<omega>s
  proof -
    have l: "length \<omega>s = ?k" using \<omega>s by (rule set_iid_length)
    have d: "length (snd (\<omega>s ! i)) = ?d" if "i < ?k" for i
    proof -
      have "\<omega>s ! i \<in> set \<omega>s" using that l by simp
      then have "\<omega>s ! i \<in> set_spmf ?p" by (rule set_iid_mem[OF \<omega>s])
      then show ?thesis by (rule set_order_rand)
    qed
    have a: "map (\<lambda>i. masked (xs' ! i) (T \<omega>s ! i)) [0..<length xs'] = map (\<lambda>i. masked (xs ! i) (\<omega>s ! i)) [0..<?k]"
      unfolding len
      by (rule map_cong[OF refl]) (simp add: Tn l masked_def shift_def \<delta>_def q(2) fun_eq_iff algebra_simps)
    have b: "msum (T \<omega>s) = msum \<omega>s"
    proof (rule ext, rule ext)
      fix j m
      have "msum (T \<omega>s) j m = (\<Sum>i<?k. share (\<omega>s ! i) j m - \<delta> i m * poly q (pt j))"
        unfolding msum_def Tl[OF l] by (rule sum.cong[OF refl]) (simp add: Tn l sh d)
      also have "\<dots> = (\<Sum>i<?k. share (\<omega>s ! i) j m) - (\<Sum>i<?k. \<delta> i m) * poly q (pt j)"
        by (simp add: sum_subtractf sum_distrib_right)
      finally have "msum (T \<omega>s) j m = (\<Sum>i<?k. share (\<omega>s ! i) j m)" by (simp add: z)
      moreover have "msum \<omega>s j m = (\<Sum>i<?k. share (\<omega>s ! i) j m)" by (simp add: msum_def l)
      ultimately show "msum (T \<omega>s) j m = msum \<omega>s j m" by simp
    qed
    have c: "map (\<lambda>\<omega>. map (share \<omega>) C) (T \<omega>s) = map (\<lambda>\<omega>. map (share \<omega>) C) \<omega>s"
    proof (rule nth_equalityI)
      show "length (map (\<lambda>\<omega>. map (share \<omega>) C) (T \<omega>s)) = length (map (\<lambda>\<omega>. map (share \<omega>) C) \<omega>s)"
        by (simp add: Tl l)
      fix i assume "i < length (map (\<lambda>\<omega>. map (share \<omega>) C) (T \<omega>s))"
      then have i: "i < ?k" by (simp add: Tl l)
      have "map (share (T \<omega>s ! i)) C = map (share (\<omega>s ! i)) C"
        by (rule map_cong[OF refl]) (simp add: Tn l i sh d q(3))
      then show "map (\<lambda>\<omega>. map (share \<omega>) C) (T \<omega>s) ! i = map (\<lambda>\<omega>. map (share \<omega>) C) \<omega>s ! i"
        using i by (simp add: Tl l)
    qed
    show ?thesis by (simp add: view_def a b c)
  qed
  have "map_spmf (view C xs') (iid (length xs') ?p) = map_spmf (view C xs') (map_spmf T (iid ?k ?p))"
    by (simp only: inv len)
  also have "\<dots> = map_spmf (\<lambda>\<omega>s. view C xs' (T \<omega>s)) (iid ?k ?p)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (view C xs) (iid ?k ?p)"
    by (rule map_spmf_cong[OF refl]) (rule key)
  finally show ?thesis by simp
qed

text \<open>The sum is what the view gives: the sums of any t members interpolate to the sum of the
  masks (\<open>decode\<close> without wrong sums), and the masked vectors minus that are the sum of the
  vectors (\<open>combine\<close>). So the view determines the sum of the vectors and, by the theorem
  above, nothing else about them.\<close>

definition spoly :: "(('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list \<Rightarrow> 'm \<Rightarrow> 'f poly" where
  "spoly \<omega>s m = (\<Sum>i<length \<omega>s. Poly (fst (\<omega>s ! i) m # map (\<lambda>c. c m) (snd (\<omega>s ! i))))"

lemma msum_poly: "msum \<omega>s j = (\<lambda>m. poly (spoly \<omega>s m) (pt j))"
  by (rule ext) (simp add: msum_def share_def shamir_eval_def spoly_def poly_sum)

theorem masks_recovered:
  assumes js: "distinct js" "inj_on pt (set js)" "length js = t" and t: "1 \<le> t"
    and len: "\<And>\<omega>. \<omega> \<in> set \<omega>s \<Longrightarrow> length (snd \<omega>) = t - 1"
  shows "interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js) = (\<lambda>m. \<Sum>i<length \<omega>s. fst (\<omega>s ! i) m)"
proof -
  have dx: "distinct (map pt js)" using js by (simp add: distinct_map)
  have deg: "degree (spoly \<omega>s m) < length (map pt js)" for m
  proof -
    have "degree (spoly \<omega>s m) \<le> t - 1"
      unfolding spoly_def
    proof (rule degree_sum_le)
      show "finite {..<length \<omega>s}" by simp
      fix i assume "i \<in> {..<length \<omega>s}"
      then have "\<omega>s ! i \<in> set \<omega>s" by simp
      from len[OF this] show "degree (Poly (fst (\<omega>s ! i) m # map (\<lambda>c. c m) (snd (\<omega>s ! i)))) \<le> t - 1"
        using degree_Poly_less[of "fst (\<omega>s ! i) m # map (\<lambda>c. c m) (snd (\<omega>s ! i))"] by simp
    qed
    then show ?thesis using t js(3) by simp
  qed
  have e: "map (\<lambda>j. (pt j, msum \<omega>s j)) js = map (\<lambda>x. (x, \<lambda>m. poly (spoly \<omega>s m) x)) (map pt js)"
    by (simp add: msum_poly o_def)
  have "interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js) = (\<lambda>m. poly (spoly \<omega>s m) 0)"
    unfolding e by (rule interp_poly[where P = "spoly \<omega>s" and xs = "map pt js", OF dx deg])
  also have "\<dots> = (\<lambda>m. \<Sum>i<length \<omega>s. fst (\<omega>s ! i) m)"
    by (simp add: spoly_def poly_sum)
  finally show ?thesis .
qed

corollary sum_recovered:
  assumes js: "distinct js" "inj_on pt (set js)" "length js = t" and t: "1 \<le> t"
    and len: "\<And>\<omega>. \<omega> \<in> set \<omega>s \<Longrightarrow> length (snd \<omega>) = t - 1"
    and k: "length \<omega>s = length xs"
  shows "(\<Sum>i<length xs. masked (xs ! i) (\<omega>s ! i) m) - interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js) m
       = (\<Sum>i<length xs. (xs ! i) m)"
proof -
  have r0: "interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js) = (\<lambda>m. \<Sum>i<length \<omega>s. fst (\<omega>s ! i) m)"
    by (rule masks_recovered[OF js t len])
  have r: "interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js) m = (\<Sum>i<length xs. fst (\<omega>s ! i) m)"
    by (simp only: r0 k)
  show ?thesis unfolding r by (simp add: masked_def sum.distrib)
qed

end

section \<open>Batches with orders made by the adversary\<close>

text \<open>
  An order on the wire is (head, KEM ciphertexts, padded shares): the head is everything up to
  and including the masked vector y (policy header, context digest, y), then one KEM
  ciphertext and one padded share per member. The order digest covers the head and all n KEM
  ciphertexts; member j's pad is keyed by its decapsulated secret, that digest and j.
  \<open>dec\<close> is a member's decapsulation; the member's contribution from an order is what it
  unpads. Unpadding is total here and in the code: the code refuses, on the bytes of the batch
  alone, an order with a word that is not a field element, and here an order is typed.
\<close>

type_synonym ('hd, 'kc, 'w) order = "'hd \<times> 'kc list \<times> 'w list"

locale linear_batch =
  fixes n :: nat
    and digest :: "'hd \<times> 'kc list \<Rightarrow> 'd"
    and pad :: "'k \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> 'v::comm_monoid_add \<Rightarrow> 'w"
    and unpad :: "'k \<Rightarrow> 'd \<Rightarrow> nat \<Rightarrow> 'w \<Rightarrow> 'v"
  assumes unpad_pad: "unpad k h j (pad k h j s) = s"
begin

definition ct :: "('hd, 'kc, 'w) order \<Rightarrow> nat \<Rightarrow> 'kc" where "ct ord j = fst (snd ord) ! j"

definition odig :: "('hd, 'kc, 'w) order \<Rightarrow> 'd" where "odig ord = digest (fst ord, fst (snd ord))"

text \<open>The batch rule (\<open>LinearPolicy::digests\<close>): no KEM ciphertext is addressed to the same
  member by two orders of the batch.\<close>

definition accepts :: "('hd, 'kc, 'w) order list \<Rightarrow> bool" where
  "accepts B \<longleftrightarrow> (\<forall>j<n. distinct (map (\<lambda>ord. ct ord j) B))"

definition contrib :: "('kc \<Rightarrow> 'k) \<Rightarrow> nat \<Rightarrow> ('hd, 'kc, 'w) order \<Rightarrow> 'v" where
  "contrib dec j ord = unpad (dec (ct ord j)) (odig ord) j (snd (snd ord) ! j)"

definition member_sum :: "('kc \<Rightarrow> 'k) \<Rightarrow> nat \<Rightarrow> ('hd, 'kc, 'w) order list \<Rightarrow> 'v" where
  "member_sum dec j B = (\<Sum>i<length B. contrib dec j (B ! i))"

text \<open>An honest order: encapsulations \<open>enc j\<close> = (ciphertext, secret) to the n members, made
  before any pad, and the shares padded under the digest of the head and all ciphertexts
  (\<open>LinearPolicy::seal\<close>).\<close>

definition seal_order :: "'hd \<Rightarrow> (nat \<Rightarrow> 'kc \<times> 'k) \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> ('hd, 'kc, 'w) order" where
  "seal_order head enc sh = (head, map (\<lambda>j. fst (enc j)) [0..<n],
     map (\<lambda>j. pad (snd (enc j)) (digest (head, map (\<lambda>j. fst (enc j)) [0..<n])) j (sh j)) [0..<n])"

lemma contrib_seal:
  assumes "j < n" "dec (fst (enc j)) = snd (enc j)"
  shows "contrib dec j (seal_order head enc sh) = sh j"
  using assms by (simp add: contrib_def seal_order_def ct_def odig_def unpad_pad)

text \<open>Refusal. In an accepted batch a member's KEM ciphertext occurs in one order only. So a
  copy of an order that keeps even one of its KEM ciphertexts in place (for instance a copy
  under another masked vector, or with changed padded shares) cannot be in a batch with it.\<close>

theorem ciphertext_once:
  assumes "accepts B" "j < n" "i < length B" "i' < length B" "ct (B ! i') j = ct (B ! i) j"
  shows "i' = i"
proof -
  have "distinct (map (\<lambda>ord. ct ord j) B)" using assms(1,2) by (simp add: accepts_def)
  then show ?thesis using assms(3-5) by (auto simp add: distinct_conv_nth)
qed

corollary copy_refused:
  assumes "i < length B" "i' < length B" "i' \<noteq> i" "j < n" "ct (B ! i') j = ct (B ! i) j"
  shows "\<not> accepts B"
  using ciphertext_once[of B j i i'] assms by blast

text \<open>Why the batch rule is needed besides the keyed pad: an order that repeats another's head,
  KEM ciphertexts and member j's padded share (changing only other members' padded shares)
  gives member j the same contribution again. The digest cannot tell the two apart; the batch
  rule refuses the pair.\<close>

lemma contrib_copy:
  assumes "fst ord' = fst ord" "fst (snd ord') = fst (snd ord)" "snd (snd ord') ! j = snd (snd ord) ! j"
  shows "contrib dec j ord' = contrib dec j ord"
  using assms by (simp add: contrib_def ct_def odig_def)

text \<open>Binding. The pad of member j in an order is keyed by the order digest. Two orders give
  member j the same pad key only if they agree on the head (so on the masked vector and the
  context) and on all n KEM ciphertexts, or the digest collides on them.\<close>

lemma pad_binding:
  assumes "odig ord = odig ord'"
  shows "(fst ord = fst ord' \<and> fst (snd ord) = fst (snd ord'))
       \<or> ((fst ord, fst (snd ord)) \<noteq> (fst ord', fst (snd ord')) \<and> digest (fst ord, fst (snd ord)) = digest (fst ord', fst (snd ord')))"
  using assms by (auto simp add: odig_def)

text \<open>
  What the adversary's orders add. Let H be the positions of the honest orders in an accepted
  batch. Member j's sum is the honest orders' contributions plus the others', and the others'
  are the same for every decapsulation function that agrees with the member's outside the
  honest orders' ciphertexts for j. So the adversary's part of every sum is computed by a
  decapsulation oracle that never answers on an honest ciphertext: the oracle of the IND-CCA
  game. The IND-CCA step itself, replacing the honest secrets by random ones, is in theories
  Route_M and Route_M_CCA.
\<close>

theorem member_sum_split:
  assumes acc: "accepts B" and j: "j < n" and H: "H \<subseteq> {..<length B}"
    and dec': "\<And>c. c \<notin> (\<lambda>i. ct (B ! i) j) ` H \<Longrightarrow> dec' c = dec c"
  shows "member_sum dec j B = (\<Sum>i\<in>H. contrib dec j (B ! i)) + (\<Sum>i\<in>{..<length B} - H. contrib dec' j (B ! i))"
proof -
  have fin: "finite H" using H by (rule finite_subset) simp
  have out: "contrib dec' j (B ! i) = contrib dec j (B ! i)" if i: "i \<in> {..<length B} - H" for i
  proof -
    have "ct (B ! i) j \<notin> (\<lambda>i. ct (B ! i) j) ` H"
    proof
      assume "ct (B ! i) j \<in> (\<lambda>i. ct (B ! i) j) ` H"
      then obtain i' where i': "i' \<in> H" "ct (B ! i) j = ct (B ! i') j" by auto
      have "i = i'" by (rule ciphertext_once[OF acc j]) (use i i' H in auto)
      then show False using i i' by simp
    qed
    then show ?thesis by (simp add: contrib_def dec')
  qed
  have e1: "member_sum dec j B = (\<Sum>i\<in>H \<union> ({..<length B} - H). contrib dec j (B ! i))"
    using H by (simp add: member_sum_def Un_absorb1)
  have e2: "(\<Sum>i\<in>H \<union> ({..<length B} - H). contrib dec j (B ! i))
      = (\<Sum>i\<in>H. contrib dec j (B ! i)) + (\<Sum>i\<in>{..<length B} - H. contrib dec j (B ! i))"
    by (rule sum.union_disjoint) (use fin in auto)
  have e3: "(\<Sum>i\<in>{..<length B} - H. contrib dec j (B ! i)) = (\<Sum>i\<in>{..<length B} - H. contrib dec' j (B ! i))"
    by (rule sum.cong[OF refl]) (simp add: out)
  show ?thesis unfolding e1 e2 e3 by (rule refl)
qed

text \<open>With honest orders sealed as in the code and decapsulated correctly, the honest part is
  the sum of the honest shares: the quantity \<open>msum\<close> of the first part.\<close>

corollary member_sum_honest:
  assumes acc: "accepts B" and j: "j < n" and H: "H \<subseteq> {..<length B}"
    and hon: "\<And>i. i \<in> H \<Longrightarrow> B ! i = seal_order (heads i) (enc i) (sh i) \<and> dec (fst (enc i j)) = snd (enc i j)"
    and dec': "\<And>c. c \<notin> (\<lambda>i. fst (enc i j)) ` H \<Longrightarrow> dec' c = dec c"
  shows "member_sum dec j B = (\<Sum>i\<in>H. sh i j) + (\<Sum>i\<in>{..<length B} - H. contrib dec' j (B ! i))"
proof -
  have cte: "ct (B ! i) j = fst (enc i j)" if "i \<in> H" for i
    using hon[OF that] j by (simp add: ct_def seal_order_def)
  have img: "(\<lambda>i. ct (B ! i) j) ` H = (\<lambda>i. fst (enc i j)) ` H"
    by (rule image_cong[OF refl]) (rule cte)
  have s: "member_sum dec j B = (\<Sum>i\<in>H. contrib dec j (B ! i)) + (\<Sum>i\<in>{..<length B} - H. contrib dec' j (B ! i))"
    by (rule member_sum_split[OF acc j H]) (rule dec', simp add: img)
  have h: "(\<Sum>i\<in>H. contrib dec j (B ! i)) = (\<Sum>i\<in>H. sh i j)"
    by (rule sum.cong[OF refl]) (use hon j in \<open>simp add: contrib_seal\<close>)
  show ?thesis unfolding s h by (rule refl)
qed

end

end
