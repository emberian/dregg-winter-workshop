theory Shuffle_Protocol
  imports Shuffle_Mixing
begin

text \<open>
  Machine-checked online and algebraic security theorems for the B x B block-permutation
  Shamir shuffle:
  1. Exact permutation correctness and degree-t Shamir linearity of the masked B x B
     block step y_i = x_0 + (\<Sum>_{k \<noteq> 0} ((x_k - x_0) - v_k) Q_{i,k}) + w_i, plus
     last-row sum conservation;
  2. CryptHOL spmf uniformity and online adaptive simulation without erasures (Theorem 3'):
     opened differences e_k = (x_k - x_0) - v_k are uniform and independent of (Q, x), and
     for every coalition T of at most t < n validators, the joint distribution of T's
     preprocessing shares of (Q, v, w) together with ALL n validators' shares of the opened
     difference polynomials [e_k] is independent of (\<pi>, x);
  3. Exact 24-element affine sampler bijection AGL(2, F_2) \<cong> S_4 (B = 4) and rejection
     uniformity;
  4. Optimistic history-hashed Systematic Reed-Solomon reconstruction agreement & soundness
     (Lemma 8 / PROOF.md Lemma 9): unique-decoding agreement, adaptive item-selection attack
     when history digest is omitted, and the three-case history-hashed random-oracle bound;
  5. Accountable carrier eviction bound: at most t fallback reconstructions across any
     number of shuffle layers.
\<close>

section \<open>1. Masked \<open>B \<times> B\<close> Block-Permutation Step & Shamir Simulation (Theorem 3')\<close>

primrec iid_spmf :: "nat \<Rightarrow> 'a spmf \<Rightarrow> 'a list spmf" where
  "iid_spmf 0 q = return_spmf []"
| "iid_spmf (Suc k) q = do { x \<leftarrow> q; xs \<leftarrow> iid_spmf k q; return_spmf (x # xs) }"

lemma iid_spmf_uniform_lists:
  "iid_spmf k (spmf_of_set (UNIV :: 'a::finite set)) = spmf_of_set {zs. length zs = k}"
proof (induction k)
  case 0
  have "{zs :: 'a list. length zs = 0} = {[]}" by auto
  then show ?case by (simp add: spmf_of_set_singleton)
next
  case (Suc k)
  have img: "(\<lambda>(z, zs). z # zs) ` (UNIV \<times> {zs :: 'a list. length zs = k}) = {zs. length zs = Suc k}"
    by (auto simp: image_iff length_Suc_conv)
  have inj: "inj_on (\<lambda>(z :: 'a, zs). z # zs) (UNIV \<times> {zs. length zs = k})"
    by (auto simp: inj_on_def)
  have fin: "finite {zs :: 'a list. length zs = k}"
    using finite_lists_length_eq[of "UNIV :: 'a set" k] by simp
  have pair_eq: "pair_spmf (spmf_of_set (UNIV::'a set)) (spmf_of_set {zs :: 'a list. length zs = k}) =
                 spmf_of_set (UNIV \<times> {zs :: 'a list. length zs = k})"
    using fin by (intro spmf_eqI) (auto simp: spmf_of_set indicator_def card_cartesian_product)
  have "iid_spmf (Suc k) (spmf_of_set (UNIV :: 'a set)) =
        map_spmf (\<lambda>(z, zs). z # zs) (pair_spmf (spmf_of_set UNIV) (spmf_of_set {zs :: 'a list. length zs = k}))"
    by (simp add: Suc.IH pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = spmf_of_set {zs. length zs = Suc k}"
    using fin inj by (simp add: pair_eq map_spmf_of_set_inj_on img)
  finally show ?case .
qed

definition perm_mat :: "('b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> 'b \<Rightarrow> 'f::ring_1" where
  "perm_mat \<pi> i k = (if \<pi> i = k then 1 else 0)"

definition block_diff :: "'b \<Rightarrow> ('b \<Rightarrow> 'l \<Rightarrow> 'f::ab_group_add) \<Rightarrow> ('b \<Rightarrow> 'l \<Rightarrow> 'f) \<Rightarrow> 'b \<Rightarrow> 'l \<Rightarrow> 'f" where
  "block_diff b0 x v k l = (x k l - x b0 l) - v k l"

definition block_prod_mask :: "'b::finite \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> 'l \<Rightarrow> 'f::comm_ring_1) \<Rightarrow> 'b \<Rightarrow> 'l \<Rightarrow> 'f" where
  "block_prod_mask b0 \<pi> v i l = (\<Sum>k \<in> UNIV - {b0}. perm_mat \<pi> i k * v k l)"

definition block_step_out ::
  "'b::finite \<Rightarrow> ('b \<Rightarrow> 'l \<Rightarrow> 'f::comm_ring_1) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> 'f) \<Rightarrow> ('b \<Rightarrow> 'l \<Rightarrow> 'f) \<Rightarrow> ('b \<Rightarrow> 'l \<Rightarrow> 'f) \<Rightarrow> 'b \<Rightarrow> 'l \<Rightarrow> 'f" where
  "block_step_out b0 x0_fn Q e w i l = x0_fn b0 l + (\<Sum>k \<in> UNIV - {b0}. e k l * Q i k) + w i l"

theorem block_step_permutes_exact:
  fixes \<pi> :: "'b::finite \<Rightarrow> 'b" and x v :: "'b \<Rightarrow> 'l \<Rightarrow> 'f::comm_ring_1"
  shows "block_step_out b0 x (perm_mat \<pi>) (block_diff b0 x v) (block_prod_mask b0 \<pi> v) i l = x (\<pi> i) l"
proof -
  have "(\<Sum>k \<in> UNIV - {b0}. block_diff b0 x v k l * perm_mat \<pi> i k) + block_prod_mask b0 \<pi> v i l =
        (\<Sum>k \<in> UNIV - {b0}. (x k l - x b0 l) * perm_mat \<pi> i k)"
    unfolding block_diff_def block_prod_mask_def
    by (simp add: sum.distrib[symmetric] algebra_simps)
  also have "\<dots> = (\<Sum>k \<in> UNIV - {b0}. if k = \<pi> i then x k l - x b0 l else 0)"
    unfolding perm_mat_def by (intro sum.cong refl) auto
  also have "\<dots> = (if \<pi> i = b0 then 0 else x (\<pi> i) l - x b0 l)"
    by simp
  finally show ?thesis
    unfolding block_step_out_def by (simp add: add.assoc)
qed

theorem block_step_last_row_conservation:
  fixes b0 b_last :: "'b::finite" and l :: 'l
    and \<pi> :: "'b \<Rightarrow> 'b" and x v :: "'b \<Rightarrow> 'l \<Rightarrow> 'f::comm_ring_1"
  assumes bij_\<pi>: "bij \<pi>"
  defines "y \<equiv> block_step_out b0 x (perm_mat \<pi>) (block_diff b0 x v) (block_prod_mask b0 \<pi> v)"
  shows "y b_last l = (\<Sum>k\<in>UNIV. x k l) - (\<Sum>i\<in>UNIV - {b_last}. y i l)"
proof -
  have "(\<Sum>i\<in>UNIV. y i l) = (\<Sum>i\<in>UNIV. x (\<pi> i) l)"
    unfolding y_def by (simp add: block_step_permutes_exact)
  also have "\<dots> = (\<Sum>k\<in>UNIV. x k l)"
    using sum.reindex_bij_betw[OF bij_\<pi>, of "\<lambda>k. x k l"] by simp
  finally have "y b_last l + (\<Sum>i\<in>UNIV - {b_last}. y i l) = (\<Sum>k\<in>UNIV. x k l)"
    by (simp add: sum.remove[of UNIV b_last])
  then show ?thesis by (simp add: algebra_simps)
qed

subsection \<open>Shamir Degree-\<open>t\<close> Linearity & Online Simulation Without Erasures\<close>

definition shamir_poly :: "'f::field \<Rightarrow> 'f list \<Rightarrow> 'f poly" where
  "shamir_poly s cs = Poly (s # cs)"

definition shamir_vec_eval :: "('m \<Rightarrow> 'f::field) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> 'f \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "shamir_vec_eval s cs \<alpha> = (\<lambda>m. poly (shamir_poly (s m) (map (\<lambda>c. c m) cs)) \<alpha>)"

lemma shamir_poly_at_zero [simp]: "poly (shamir_poly s cs) 0 = s"
  unfolding shamir_poly_def by simp

lemma degree_shamir_poly: "degree (shamir_poly s cs) \<le> length cs"
proof (rule degree_le, intro allI impI)
  fix i assume "length cs < i"
  then obtain j where "i = Suc j" "length cs \<le> j" by (cases i) auto
  then show "coeff (shamir_poly s cs) i = 0"
    unfolding shamir_poly_def by (simp add: coeff_pCons nth_default_def)
qed

lemma degree_sum_le:
  assumes "finite A" and "\<And>a. a \<in> A \<Longrightarrow> degree (f a) \<le> d"
  shows "degree (\<Sum>a\<in>A. f a) \<le> d"
  using assms by (induction A rule: finite_induct) (auto intro: degree_add_le)

theorem block_step_shamir_linearity:
  fixes b0 i :: "'b::finite" and l :: 'l and t :: nat
    and \<pi> :: "'b \<Rightarrow> 'b"
    and x v :: "'b \<Rightarrow> 'l \<Rightarrow> 'f::field"
    and cx cv :: "'b \<Rightarrow> 'l \<Rightarrow> 'f list"
    and cQ :: "'b \<Rightarrow> 'b \<Rightarrow> 'f list"
    and cw :: "'b \<Rightarrow> 'l \<Rightarrow> 'f list"
  assumes deg_x0: "length (cx b0 l) \<le> t"
    and deg_Q: "\<And>k. k \<in> UNIV - {b0} \<Longrightarrow> length (cQ i k) \<le> t"
    and deg_w: "length (cw i l) \<le> t"
  defines "e \<equiv> block_diff b0 x v"
  defines "Px0 \<equiv> shamir_poly (x b0 l) (cx b0 l)"
  defines "PQ \<equiv> (\<lambda>k. shamir_poly (perm_mat \<pi> i k) (cQ i k))"
  defines "Pw \<equiv> shamir_poly (block_prod_mask b0 \<pi> v i l) (cw i l)"
  defines "Py \<equiv> Px0 + (\<Sum>k \<in> UNIV - {b0}. smult (e k l) (PQ k)) + Pw"
  shows "degree Py \<le> t"
    and "poly Py 0 = x (\<pi> i) l"
    and "\<And>\<alpha>. poly Py \<alpha> = poly Px0 \<alpha> + (\<Sum>k \<in> UNIV - {b0}. e k l * poly (PQ k) \<alpha>) + poly Pw \<alpha>"
proof -
  have d0: "degree Px0 \<le> t"
    using deg_x0 degree_shamir_poly[of "x b0 l" "cx b0 l"] unfolding Px0_def by linarith
  have dw: "degree Pw \<le> t"
    using deg_w degree_shamir_poly[of "block_prod_mask b0 \<pi> v i l" "cw i l"] unfolding Pw_def by linarith
  have d_sum: "degree (\<Sum>k \<in> UNIV - {b0}. smult (e k l) (PQ k)) \<le> t"
  proof (rule degree_sum_le)
    show "finite (UNIV - {b0} :: 'b set)" by simp
    fix k assume k: "k \<in> UNIV - {b0}"
    have "degree (PQ k) \<le> t"
      using deg_Q[OF k] degree_shamir_poly[of "perm_mat \<pi> i k" "cQ i k"] unfolding PQ_def by linarith
    then show "degree (smult (e k l) (PQ k)) \<le> t"
      using degree_smult_le[of "e k l" "PQ k"] by linarith
  qed
  show "degree Py \<le> t"
    unfolding Py_def by (intro degree_add_le d0 d_sum dw)
  show "poly Py 0 = x (\<pi> i) l"
    unfolding Py_def Px0_def PQ_def Pw_def e_def
    using block_step_permutes_exact[of b0 x \<pi> v i l]
    by (simp add: poly_sum block_step_out_def)
  show "poly Py \<alpha> = poly Px0 \<alpha> + (\<Sum>k \<in> UNIV - {b0}. e k l * poly (PQ k) \<alpha>) + poly Pw \<alpha>" for \<alpha>
    unfolding Py_def by (simp add: poly_sum)
qed

theorem opened_differences_uniform_independent:
  fixes x :: "'b::finite \<Rightarrow> 'l::finite \<Rightarrow> 'f::{field,finite}"
  shows "map_spmf (\<lambda>v. restrict (block_diff b0 x v) (UNIV - {b0}))
           (spmf_of_set (UNIV :: ('b \<Rightarrow> 'l \<Rightarrow> 'f) set)) =
         spmf_of_set (PiE (UNIV - {b0}) (\<lambda>_. (UNIV :: ('l \<Rightarrow> 'f) set)))"
proof -
  let ?Dom = "UNIV - {b0} :: 'b set"
  let ?Target = "PiE ?Dom (\<lambda>_. (UNIV :: ('l \<Rightarrow> 'f) set))"
  let ?Split = "UNIV \<times> ?Target :: (('l \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'l \<Rightarrow> 'f)) set"
  have bij_split: "bij_betw (\<lambda>v :: 'b \<Rightarrow> 'l \<Rightarrow> 'f. (v b0, restrict v ?Dom)) UNIV ?Split"
    apply (rule bij_betwI[where g = "\<lambda>(v0, vr) k. if k = b0 then v0 else vr k"])
  proof goal_cases
    case 1 show ?case by (auto simp: restrict_def PiE_def extensional_def)
  next
    case 2 show ?case by auto
  next
    case (3 v) show ?case by (auto simp: fun_eq_iff restrict_def)
  next
    case (4 p) then show ?case by (auto simp: prod_eq_iff fun_eq_iff restrict_def PiE_def extensional_def)
  qed
  have bij_shift: "bij_betw (\<lambda>vr :: 'b \<Rightarrow> 'l \<Rightarrow> 'f. \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l)) ?Target ?Target"
    apply (rule bij_betwI[where g = "\<lambda>e. \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - e k l)"])
  proof goal_cases
    case 1 show ?case by (auto simp: PiE_def)
  next
    case 2 show ?case by (auto simp: PiE_def)
  next
    case (3 vr) then show ?case by (auto simp: fun_eq_iff restrict_def PiE_def extensional_def algebra_simps)
  next
    case (4 e) then show ?case by (auto simp: fun_eq_iff restrict_def PiE_def extensional_def algebra_simps)
  qed
  have finT: "finite ?Target" by (intro finite_PiE) simp_all
  have step_split: "map_spmf (\<lambda>v. (v b0, restrict v ?Dom)) (spmf_of_set (UNIV :: ('b \<Rightarrow> 'l \<Rightarrow> 'f) set)) =
                    spmf_of_set ?Split"
    using bij_split by (simp add: map_spmf_of_set_inj_on bij_betw_def)
  have p_eq: "spmf_of_set ?Split = pair_spmf (spmf_of_set (UNIV :: ('l \<Rightarrow> 'f) set)) (spmf_of_set ?Target)"
  proof (rule spmf_eqI)
    fix p :: "('l \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'l \<Rightarrow> 'f)"
    obtain a b where [simp]: "p = (a, b)" by (cases p)
    show "spmf (spmf_of_set ?Split) p = spmf (pair_spmf (spmf_of_set (UNIV :: ('l \<Rightarrow> 'f) set)) (spmf_of_set ?Target)) p"
      using finT by (simp add: spmf_of_set indicator_def card_cartesian_product)
  qed
  have fn_eq: "(\<lambda>v. restrict (block_diff b0 x v) ?Dom) =
               (\<lambda>(v0, vr). \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l)) \<circ> (\<lambda>v. (v b0, restrict v ?Dom))"
  proof (rule ext, rule ext)
    fix v k
    show "restrict (block_diff b0 x v) ?Dom k =
          ((\<lambda>(v0, vr). \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l)) \<circ> (\<lambda>v. (v b0, restrict v ?Dom))) v k"
      by (auto simp: o_def block_diff_def restrict_def)
  qed
  have "map_spmf (\<lambda>v. restrict (block_diff b0 x v) ?Dom) (spmf_of_set (UNIV :: ('b \<Rightarrow> 'l \<Rightarrow> 'f) set)) =
        map_spmf (\<lambda>(v0, vr). \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l))
          (map_spmf (\<lambda>v. (v b0, restrict v ?Dom)) (spmf_of_set UNIV))"
    by (simp only: fn_eq spmf.map_comp)
  also have "\<dots> = map_spmf (\<lambda>(v0, vr). \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l))
                    (pair_spmf (spmf_of_set (UNIV :: ('l \<Rightarrow> 'f) set)) (spmf_of_set ?Target))"
    by (simp only: step_split p_eq)
  also have "\<dots> = map_spmf (\<lambda>vr. \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l)) (spmf_of_set ?Target)"
  proof -
    have eq_f: "(\<lambda>(v0, vr). \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l)) =
                (\<lambda>vr. \<lambda>k\<in>?Dom. (\<lambda>l. (x k l - x b0 l) - vr k l)) \<circ> snd"
      by (auto simp: o_def)
    show ?thesis by (simp only: eq_f spmf.map_comp[symmetric]) simp
  qed
  also have "\<dots> = spmf_of_set ?Target"
    using bij_shift by (simp add: map_spmf_of_set_inj_on bij_betw_def)
  finally show ?thesis .
qed

lemma shamir_eval_bijection:
  fixes ps :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes ps: "distinct ps" "0 \<notin> set ps" "length ps = t"
  shows "bij_betw (\<lambda>cs. map (shamir_vec_eval s cs) ps)
           {cs :: ('m \<Rightarrow> 'f) list. length cs = t}
           {sh :: ('m \<Rightarrow> 'f) list. length sh = t}"
proof -
  let ?A = "{cs :: ('m \<Rightarrow> 'f) list. length cs = t}"
  have finA: "finite ?A"
    using finite_lists_length_eq[of "UNIV :: ('m \<Rightarrow> 'f) set" t] by simp
  have inj: "inj_on (\<lambda>cs. map (shamir_vec_eval s cs) ps) ?A"
  proof (rule inj_onI)
    fix cs cs' :: "('m \<Rightarrow> 'f) list"
    assume cs: "cs \<in> ?A" and cs': "cs' \<in> ?A"
      and eq: "map (shamir_vec_eval s cs) ps = map (shamir_vec_eval s cs') ps"
    have coord: "cs ! r = cs' ! r" if "r < t" for r
    proof
      fix m
      define q where "q = shamir_poly (s m) (map (\<lambda>c. c m) cs) - shamir_poly (s m) (map (\<lambda>c. c m) cs')"
      have roots: "insert 0 (set ps) \<subseteq> {z. poly q z = 0}"
      proof
        fix z assume "z \<in> insert 0 (set ps)"
        then show "z \<in> {z. poly q z = 0}"
        proof
          assume "z = 0" then show ?thesis by (simp add: q_def)
        next
          assume "z \<in> set ps"
          then obtain i where "i < length ps" "ps ! i = z" by (auto simp: in_set_conv_nth)
          then have "shamir_vec_eval s cs z m = shamir_vec_eval s cs' z m"
            using eq by (metis nth_map)
          then show ?thesis by (simp add: q_def shamir_vec_eval_def)
        qed
      qed
      have "q = 0"
      proof (rule ccontr)
        assume q0: "q \<noteq> 0"
        have "Suc t = card (insert 0 (set ps))" using ps by (simp add: distinct_card)
        also have "\<dots> \<le> card {z. poly q z = 0}"
          using roots poly_roots_finite[OF q0] by (rule card_mono[rotated])
        also have "\<dots> \<le> degree q" by (rule poly_roots_degree[OF q0])
        also have "\<dots> \<le> t"
          using degree_shamir_poly[of "s m" "map (\<lambda>c. c m) cs"]
                degree_shamir_poly[of "s m" "map (\<lambda>c. c m) cs'"] cs cs'
          unfolding q_def by (auto intro: degree_diff_le)
        finally show False by simp
      qed
      then have "coeff (shamir_poly (s m) (map (\<lambda>c. c m) cs)) (Suc r) =
                 coeff (shamir_poly (s m) (map (\<lambda>c. c m) cs')) (Suc r)"
        by (simp add: q_def)
      then show "(cs ! r) m = (cs' ! r) m"
        using that cs cs' unfolding shamir_poly_def by (simp add: nth_default_def)
    qed
    show "cs = cs'" using cs cs' coord by (auto intro: nth_equalityI)
  qed
  have sub: "(\<lambda>cs. map (shamir_vec_eval s cs) ps) ` ?A \<subseteq> ?A" using ps by auto
  have "card ((\<lambda>cs. map (shamir_vec_eval s cs) ps) ` ?A) = card ?A"
    using inj by (rule card_image)
  then have "(\<lambda>cs. map (shamir_vec_eval s cs) ps) ` ?A = ?A"
    using sub finA by (simp add: card_subset_eq)
  with inj show ?thesis by (simp add: bij_betw_def)
qed

lemma shamir_coalition_shares_uniform:
  fixes ps :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes ps: "distinct ps" "0 \<notin> set ps" "length ps = t"
  shows "map_spmf (\<lambda>cs. map (shamir_vec_eval s cs) ps)
           (spmf_of_set {cs :: ('m \<Rightarrow> 'f) list. length cs = t}) =
         spmf_of_set {sh :: ('m \<Rightarrow> 'f) list. length sh = t}"
  using shamir_eval_bijection[OF ps, of s]
  by (simp add: map_spmf_of_set_inj_on bij_betw_def)

text \<open>
  Lagrange reconstruction from \<open>0\<close> and \<open>t\<close> coalition points \<open>ps\<close>: any degree-\<open>\<le> t\<close> sharing
  polynomial's evaluation at all \<open>n\<close> committee points \<open>all_pts\<close> is a deterministic function
  of its secret at \<open>0\<close> and its \<open>t\<close> evaluations at \<open>ps\<close>. Hence the entire joint online view
  of any adaptive coalition \<open>T\<close> of size \<open>t\<close> (without erasures!) — \<open>T\<close>'s shares of \<open>Q, v, w, x\<close>
  plus all \<open>n\<close> shares of every opened difference \<open>[e_k]\<close> — has a distribution completely
  independent of \<open>(\<pi>, x)\<close>!
\<close>

definition interp_from_secret_and_T ::
  "'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> 'f \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "interp_from_secret_and_T ps e0 sh_T \<alpha> =
     (\<lambda>m. poly (lagrange_interpolation_poly (zip (0 # ps) (e0 m # map (\<lambda>s. s m) sh_T))) \<alpha>)"

lemma interp_recovers_shamir_vec_eval:
  fixes ps :: "'f::field list" and s :: "'m \<Rightarrow> 'f"
  assumes ps: "distinct ps" "0 \<notin> set ps" "length ps = t"
    and cs_len: "length cs = t"
  shows "interp_from_secret_and_T ps s (map (shamir_vec_eval s cs) ps) \<alpha> = shamir_vec_eval s cs \<alpha>"
proof
  fix m
  let ?P = "shamir_poly (s m) (map (\<lambda>c. c m) cs)"
  let ?xs_ys = "zip (0 # ps) (s m # map (\<lambda>sh. sh m) (map (shamir_vec_eval s cs) ps))"
  let ?L = "lagrange_interpolation_poly ?xs_ys"
  have fst_eq: "map fst ?xs_ys = 0 # ps"
    using ps by simp
  have dist_0ps: "distinct (map fst ?xs_ys)"
    using ps fst_eq by simp
  have deg_L: "degree ?L \<le> t"
  proof -
    have "degree ?L \<le> length ?xs_ys - 1"
      by (rule degree_lagrange_interpolation_poly)
    then show ?thesis using ps by simp
  qed
  have deg_P: "degree ?P \<le> t"
    using degree_shamir_poly[of "s m" "map (\<lambda>c. c m) cs"] cs_len by simp
  have agree_0ps: "poly ?L z = poly ?P z" if "z \<in> set (0 # ps)" for z
  proof -
    have "(z, poly ?P z) \<in> set ?xs_ys"
      using that ps by (auto simp: in_set_zip in_set_conv_nth shamir_vec_eval_def)
    then show ?thesis using lagrange_interpolation_poly[OF dist_0ps] by blast
  qed
  have "?L = ?P"
  proof (rule ccontr)
    assume ne: "?L \<noteq> ?P"
    then have nz: "?L - ?P \<noteq> 0" by simp
    have "Suc t = card (set (0 # ps))" using ps by (simp add: distinct_card)
    also have "\<dots> \<le> card {z. poly (?L - ?P) z = 0}"
      using agree_0ps poly_roots_finite[OF nz] by (intro card_mono) auto
    also have "\<dots> \<le> degree (?L - ?P)" by (rule poly_roots_degree[OF nz])
    also have "\<dots> \<le> t" using deg_L deg_P by (auto intro: degree_diff_le)
    finally show False by simp
  qed
  then show "interp_from_secret_and_T ps s (map (shamir_vec_eval s cs) ps) \<alpha> m = shamir_vec_eval s cs \<alpha> m"
    unfolding interp_from_secret_and_T_def shamir_vec_eval_def by simp
qed

definition real_block_layer_view ::
  "'b::finite \<Rightarrow> 'f::{field,finite} list \<Rightarrow> 'f list \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> 'l::finite \<Rightarrow> 'f) \<Rightarrow>
   ((('b \<times> 'l \<Rightarrow> 'f) list) \<times> ((('b \<times> 'b \<Rightarrow> 'f) list)) \<times> ((('b \<times> 'l \<Rightarrow> 'f) list)) \<times> ((('b \<times> 'l \<Rightarrow> 'f) list)) \<times>
    ('f \<Rightarrow> 'b \<Rightarrow> 'l \<Rightarrow> 'f)) spmf" where
  "real_block_layer_view b0 ps all_pts \<pi> x =
     bind_spmf (spmf_of_set (UNIV :: ('b \<Rightarrow> 'l \<Rightarrow> 'f) set)) (\<lambda>v.
     bind_spmf (spmf_of_set {cs :: ('b \<times> 'l \<Rightarrow> 'f) list. length cs = length ps}) (\<lambda>cx.
     bind_spmf (spmf_of_set {cs :: ('b \<times> 'b \<Rightarrow> 'f) list. length cs = length ps}) (\<lambda>cQ.
     bind_spmf (spmf_of_set {cs :: ('b \<times> 'l \<Rightarrow> 'f) list. length cs = length ps}) (\<lambda>cv.
     bind_spmf (spmf_of_set {cs :: ('b \<times> 'l \<Rightarrow> 'f) list. length cs = length ps}) (\<lambda>cw.
       let sx = (\<lambda>(k, l). x k l);
           sQ = (\<lambda>(i, k). perm_mat \<pi> i k);
           sv = (\<lambda>(k, l). v k l);
           sw = (\<lambda>(i, l). block_prod_mask b0 \<pi> v i l);
           sh_x = map (shamir_vec_eval sx cx) ps;
           sh_Q = map (shamir_vec_eval sQ cQ) ps;
           sh_v = map (shamir_vec_eval sv cv) ps;
           sh_w = map (shamir_vec_eval sw cw) ps;
           opened_e = (\<lambda>\<alpha>. \<lambda>k\<in>UNIV - {b0}. \<lambda>l.
             if \<alpha> \<in> set all_pts then
               shamir_vec_eval sx cx \<alpha> (k, l) - shamir_vec_eval sx cx \<alpha> (b0, l) - shamir_vec_eval sv cv \<alpha> (k, l)
             else 0)
       in return_spmf (sh_x, sh_Q, sh_v, sh_w, opened_e))))))"

definition sim_block_layer_view ::
  "'b::finite \<Rightarrow> 'f::{field,finite} list \<Rightarrow> 'f list \<Rightarrow>
   ((('b \<times> 'l::finite \<Rightarrow> 'f) list) \<times> ((('b \<times> 'b \<Rightarrow> 'f) list)) \<times> ((('b \<times> 'l \<Rightarrow> 'f) list)) \<times> ((('b \<times> 'l \<Rightarrow> 'f) list)) \<times>
    ('f \<Rightarrow> 'b \<Rightarrow> 'l \<Rightarrow> 'f)) spmf" where
  "sim_block_layer_view b0 ps all_pts =
     bind_spmf (spmf_of_set (PiE (UNIV - {b0}) (\<lambda>_. (UNIV :: ('l \<Rightarrow> 'f) set)))) (\<lambda>e.
     bind_spmf (spmf_of_set {sh :: ('b \<times> 'l \<Rightarrow> 'f) list. length sh = length ps}) (\<lambda>sh_x.
     bind_spmf (spmf_of_set {sh :: ('b \<times> 'b \<Rightarrow> 'f) list. length sh = length ps}) (\<lambda>sh_Q.
     bind_spmf (spmf_of_set {sh :: ('b \<times> 'l \<Rightarrow> 'f) list. length sh = length ps}) (\<lambda>sh_v.
     bind_spmf (spmf_of_set {sh :: ('b \<times> 'l \<Rightarrow> 'f) list. length sh = length ps}) (\<lambda>sh_w.
       let e_flat = (\<lambda>(k, l). if k = b0 then 0 else e k l);
           sh_e = map2 (\<lambda>sx_p sv_p (k, l). sx_p (k, l) - sx_p (b0, l) - sv_p (k, l)) sh_x sh_v;
           opened_e = (\<lambda>\<alpha>. \<lambda>k\<in>UNIV - {b0}. \<lambda>l.
             if \<alpha> \<in> set all_pts then interp_from_secret_and_T ps e_flat sh_e \<alpha> (k, l) else 0)
       in return_spmf (sh_x, sh_Q, sh_v, sh_w, opened_e))))))"

theorem theorem_3_prime_block_layer_adaptive_sim:
  fixes \<pi> :: "'b::finite \<Rightarrow> 'b" and x :: "'b \<Rightarrow> 'l::finite \<Rightarrow> 'f::{field,finite}"
  assumes ps: "distinct ps" "0 \<notin> set ps"
  shows "real_block_layer_view b0 ps all_pts \<pi> x = sim_block_layer_view b0 ps all_pts"
proof -
  let ?t = "length ps"
  have map_eval_eq:
    "interp_from_secret_and_T ps
       (\<lambda>(k, l). if k = b0 then 0 else block_diff b0 x v k l)
       (map2 (\<lambda>sx_p sv_p (k, l). sx_p (k, l) - sx_p (b0, l) - sv_p (k, l))
         (map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps)
         (map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps)) \<alpha> (k, l) =
     shamir_vec_eval (\<lambda>(k, l). x k l) cx \<alpha> (k, l) -
     shamir_vec_eval (\<lambda>(k, l). x k l) cx \<alpha> (b0, l) -
     shamir_vec_eval (\<lambda>(k, l). v k l) cv \<alpha> (k, l)"
    if cx_l: "length cx = ?t" and cv_l: "length cv = ?t" and k_ne: "k \<in> UNIV - {b0}"
    for v cx cv \<alpha> k l
  proof -
    define se :: "'b \<times> 'l \<Rightarrow> 'f" where "se = (\<lambda>(k', l'). if k' = b0 then 0 else block_diff b0 x v k' l')"
    define ce :: "('b \<times> 'l \<Rightarrow> 'f) list" where
      "ce = map2 (\<lambda>cx_r cv_r (k', l'). if k' = b0 then 0 else cx_r (k', l') - cx_r (b0, l') - cv_r (k', l')) cx cv"
    have ce_len: "length ce = ?t" using cx_l cv_l unfolding ce_def by simp
    have poly_diff: "shamir_poly (se (k', l')) (map (\<lambda>c. c (k', l')) ce) =
                     shamir_poly (x k' l') (map (\<lambda>c. c (k', l')) cx) -
                     shamir_poly (x b0 l') (map (\<lambda>c. c (b0, l')) cx) -
                     shamir_poly (v k' l') (map (\<lambda>c. c (k', l')) cv)"
      if "k' \<in> UNIV - {b0}" for k' l'
    proof (rule poly_eqI)
      fix n
      show "coeff (shamir_poly (se (k', l')) (map (\<lambda>c. c (k', l')) ce)) n =
            coeff (shamir_poly (x k' l') (map (\<lambda>c. c (k', l')) cx) -
                   shamir_poly (x b0 l') (map (\<lambda>c. c (b0, l')) cx) -
                   shamir_poly (v k' l') (map (\<lambda>c. c (k', l')) cv)) n"
        using that cx_l cv_l unfolding shamir_poly_def se_def ce_def block_diff_def
        by (cases n) (auto simp: nth_default_def)
    qed
    have poly_b0: "shamir_poly (se (b0, l')) (map (\<lambda>c. c (b0, l')) ce) = 0" for l'
    proof (rule poly_eqI)
      fix n
      show "coeff (shamir_poly (se (b0, l')) (map (\<lambda>c. c (b0, l')) ce)) n = coeff 0 n"
        unfolding shamir_poly_def se_def ce_def
        by (cases n) (auto simp: coeff_pCons nth_default_def split: prod.splits)
    qed
    have sh_eq_ce:
      "map2 (\<lambda>sx_p sv_p (k', l'). if k' = b0 then 0 else sx_p (k', l') - sx_p (b0, l') - sv_p (k', l'))
         (map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps)
         (map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps) =
       map (shamir_vec_eval se ce) ps"
      using poly_diff poly_b0
      by (intro nth_equalityI) (auto simp: shamir_vec_eval_def)
    have map_kl: "map (\<lambda>s. s (k, l))
                    (map2 (\<lambda>sx_p sv_p (k', l'). sx_p (k', l') - sx_p (b0, l') - sv_p (k', l'))
                      (map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps)
                      (map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps)) =
                  map (\<lambda>s. s (k, l)) (map (shamir_vec_eval se ce) ps)"
    proof -
      have "map (\<lambda>s. s (k, l))
              (map2 (\<lambda>sx_p sv_p (k', l'). sx_p (k', l') - sx_p (b0, l') - sv_p (k', l'))
                (map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps)
                (map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps)) =
            map (\<lambda>s. s (k, l))
              (map2 (\<lambda>sx_p sv_p (k', l'). if k' = b0 then 0 else sx_p (k', l') - sx_p (b0, l') - sv_p (k', l'))
                (map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps)
                (map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps))"
        using k_ne by (intro nth_equalityI) auto
      also have "\<dots> = map (\<lambda>s. s (k, l)) (map (shamir_vec_eval se ce) ps)"
        by (simp only: sh_eq_ce)
      finally show ?thesis .
    qed
    have "interp_from_secret_and_T ps se
            (map2 (\<lambda>sx_p sv_p (k', l'). sx_p (k', l') - sx_p (b0, l') - sv_p (k', l'))
              (map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps)
              (map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps)) \<alpha> (k, l) =
          interp_from_secret_and_T ps se (map (shamir_vec_eval se ce) ps) \<alpha> (k, l)"
      unfolding interp_from_secret_and_T_def by (simp only: map_kl)
    also have "\<dots> = shamir_vec_eval se ce \<alpha> (k, l)"
      using interp_recovers_shamir_vec_eval[OF ps refl ce_len, of se \<alpha>] by simp
    also have "\<dots> = shamir_vec_eval (\<lambda>(k, l). x k l) cx \<alpha> (k, l) -
                    shamir_vec_eval (\<lambda>(k, l). x k l) cx \<alpha> (b0, l) -
                    shamir_vec_eval (\<lambda>(k, l). v k l) cv \<alpha> (k, l)"
      using poly_diff[OF k_ne, of l] unfolding shamir_vec_eval_def by simp
    finally show ?thesis unfolding se_def .
  qed

  let ?U_x = "spmf_of_set {cs :: ('b \<times> 'l \<Rightarrow> 'f) list. length cs = ?t}"
  let ?U_Q = "spmf_of_set {cs :: ('b \<times> 'b \<Rightarrow> 'f) list. length cs = ?t}"
  have fin_Ux: "finite {cs :: ('b \<times> 'l \<Rightarrow> 'f) list. length cs = ?t}"
    using finite_lists_length_eq[of "UNIV :: ('b \<times> 'l \<Rightarrow> 'f) set" ?t] by simp
  have e_flat_eq: "(\<lambda>(k, l). if k = b0 then 0 else restrict (block_diff b0 x v) (UNIV - {b0}) k l) =
                   (\<lambda>(k, l). if k = b0 then 0 else block_diff b0 x v k l)" for v
    by (auto simp: restrict_def)
  have "real_block_layer_view b0 ps all_pts \<pi> x =
          bind_spmf (spmf_of_set (UNIV :: ('b \<Rightarrow> 'l \<Rightarrow> 'f) set)) (\<lambda>v.
            let e = restrict (block_diff b0 x v) (UNIV - {b0}) in
            bind_spmf (map_spmf (\<lambda>cx. map (shamir_vec_eval (\<lambda>(k, l). x k l) cx) ps) ?U_x) (\<lambda>sh_x.
            bind_spmf (map_spmf (\<lambda>cQ. map (shamir_vec_eval (\<lambda>(i, k). perm_mat \<pi> i k) cQ) ps) ?U_Q) (\<lambda>sh_Q.
            bind_spmf (map_spmf (\<lambda>cv. map (shamir_vec_eval (\<lambda>(k, l). v k l) cv) ps) ?U_x) (\<lambda>sh_v.
            bind_spmf (map_spmf (\<lambda>cw. map (shamir_vec_eval (\<lambda>(i, l). block_prod_mask b0 \<pi> v i l) cw) ps) ?U_x) (\<lambda>sh_w.
              let e_flat = (\<lambda>(k, l). if k = b0 then 0 else e k l);
                  sh_e = map2 (\<lambda>sx_p sv_p (k, l). sx_p (k, l) - sx_p (b0, l) - sv_p (k, l)) sh_x sh_v;
                  opened_e = (\<lambda>\<alpha>. \<lambda>k\<in>UNIV - {b0}. \<lambda>l.
                    if \<alpha> \<in> set all_pts then interp_from_secret_and_T ps e_flat sh_e \<alpha> (k, l) else 0)
              in return_spmf (sh_x, sh_Q, sh_v, sh_w, opened_e))))))"
    unfolding real_block_layer_view_def Let_def
    apply (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    apply (intro bind_spmf_cong[OF refl])
    apply (auto simp: fin_Ux fun_eq_iff restrict_def)
    apply (subst e_flat_eq)
    apply (simp add: map_eval_eq)
    done
  also have "\<dots> =
          bind_spmf (spmf_of_set (UNIV :: ('b \<Rightarrow> 'l \<Rightarrow> 'f) set)) (\<lambda>v.
            let e = restrict (block_diff b0 x v) (UNIV - {b0}) in
            bind_spmf ?U_x (\<lambda>sh_x.
            bind_spmf ?U_Q (\<lambda>sh_Q.
            bind_spmf ?U_x (\<lambda>sh_v.
            bind_spmf ?U_x (\<lambda>sh_w.
              let e_flat = (\<lambda>(k, l). if k = b0 then 0 else e k l);
                  sh_e = map2 (\<lambda>sx_p sv_p (k, l). sx_p (k, l) - sx_p (b0, l) - sv_p (k, l)) sh_x sh_v;
                  opened_e = (\<lambda>\<alpha>. \<lambda>k\<in>UNIV - {b0}. \<lambda>l.
                    if \<alpha> \<in> set all_pts then interp_from_secret_and_T ps e_flat sh_e \<alpha> (k, l) else 0)
              in return_spmf (sh_x, sh_Q, sh_v, sh_w, opened_e))))))"
    using shamir_coalition_shares_uniform[OF ps refl, where 'm = "'b \<times> 'l"]
          shamir_coalition_shares_uniform[OF ps refl, where 'm = "'b \<times> 'b"]
    by simp
  also have "\<dots> = sim_block_layer_view b0 ps all_pts"
    unfolding sim_block_layer_view_def
    using opened_differences_uniform_independent[of b0 x, symmetric]
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc Let_def)
  finally show ?thesis .
qed

section \<open>2. Exact 24-Element Affine Sampler Bijection \<open>AGL(2, \<mathbb>\<^sub>F\<^sub>2) \<cong> S\<^sub>4\<close> (\<open>B = 4\<close>)\<close>

type_synonym f2_pt = "bit \<times> bit"
type_synonym f2_mat2 = "bit \<times> bit \<times> bit \<times> bit"

definition det2_f2 :: "f2_mat2 \<Rightarrow> bit" where
  "det2_f2 A = (case A of (a11, a12, a21, a22) \<Rightarrow> a11 * a22 + a12 * a21)"

definition affine2_f2 :: "f2_mat2 \<Rightarrow> f2_pt \<Rightarrow> f2_pt \<Rightarrow> f2_pt" where
  "affine2_f2 A c x =
     (case (A, c, x) of ((a11, a12, a21, a22), (c1, c2), (x1, x2)) \<Rightarrow>
        (a11 * x1 + a21 * x2 + c1, a12 * x1 + a22 * x2 + c2))"

definition GL2_F2 :: "f2_mat2 set" where
  "GL2_F2 = {A. det2_f2 A = 1}"

definition AGL2_F2 :: "(f2_mat2 \<times> f2_pt) set" where
  "AGL2_F2 = GL2_F2 \<times> UNIV"

lemma UNIV_bit: "(UNIV :: bit set) = {0, 1}"
  by (auto intro: bit_induct)

lemma UNIV_f2_pt: "(UNIV :: f2_pt set) = {(0, 0), (1, 0), (0, 1), (1, 1)}"
  by (auto simp: UNIV_bit)

lemma card_bit [simp]: "CARD(bit) = 2"
  by (simp add: UNIV_bit)

lemma card_f2_pt [simp]: "CARD(f2_pt) = 4"
  by simp

lemma card_GL2_F2: "card GL2_F2 = 6"
proof -
  have eq: "GL2_F2 = {(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)}"
  proof
    show "GL2_F2 \<subseteq> {(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)}"
    proof
      fix A :: f2_mat2 assume "A \<in> GL2_F2"
      obtain a11 a12 a21 a22 where [simp]: "A = (a11, a12, a21, a22)" by (cases A) auto
      from \<open>A \<in> GL2_F2\<close> show "A \<in> {(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)}"
        unfolding GL2_F2_def det2_f2_def
        by (cases a11; cases a12; cases a21; cases a22) auto
    qed
    show "{(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)} \<subseteq> GL2_F2"
      unfolding GL2_F2_def det2_f2_def by auto
  qed
  show ?thesis by (simp add: eq)
qed

lemma card_AGL2_F2: "card AGL2_F2 = 24"
  unfolding AGL2_F2_def by (simp add: card_cartesian_product card_GL2_F2)

lemma affine2_f2_apply:
  "affine2_f2 (a11, a12, a21, a22) (c1, c2) (x1, x2) =
     (a11 * x1 + a21 * x2 + c1, a12 * x1 + a22 * x2 + c2)"
  unfolding affine2_f2_def by (simp only: prod.case)

lemma f2_det_inj:
  fixes a11 a12 a21 a22 x1 x2 y1 y2 :: bit
  assumes "a11 * a22 + a12 * a21 = 1"
    and "a11 * x1 + a21 * x2 = a11 * y1 + a21 * y2"
    and "a12 * x1 + a22 * x2 = a12 * y1 + a22 * y2"
  shows "x1 = y1 \<and> x2 = y2"
  using assms
  by (cases a11; cases a12; cases a21; cases a22; cases x1; cases x2; cases y1; cases y2; simp)

lemma f2_affine_row_determined:
  fixes a a' b b' c d :: bit
  assumes "a * 0 + a' * 0 + c = b * 0 + b' * 0 + d"
    and "a * 1 + a' * 0 + c = b * 1 + b' * 0 + d"
    and "a * 0 + a' * 1 + c = b * 0 + b' * 1 + d"
  shows "a = b \<and> a' = b' \<and> c = d"
  using assms
  by (cases a; cases a'; cases b; cases b'; cases c; cases d; simp)

theorem agl2_f2_bijection_S4:
  "bij_betw (\<lambda>(A, c). affine2_f2 A c) AGL2_F2 {\<pi> :: f2_pt \<Rightarrow> f2_pt. bij \<pi>}"
proof -
  let ?S4 = "{\<pi> :: f2_pt \<Rightarrow> f2_pt. bij \<pi>}"
  have fin_f2_pt: "finite (UNIV :: f2_pt set)" by (simp add: UNIV_f2_pt)
  have fin_fun: "finite (UNIV :: (f2_pt \<Rightarrow> f2_pt) set)"
  proof -
    have eq: "(UNIV :: (f2_pt \<Rightarrow> f2_pt) set) = PiE UNIV (\<lambda>_. UNIV)" by (auto simp: PiE_def)
    show ?thesis unfolding eq by (intro finite_PiE fin_f2_pt)
  qed
  have fin_S4: "finite ?S4" by (rule finite_subset[OF subset_UNIV fin_fun])
  have eq_perm: "?S4 = {\<pi> :: f2_pt \<Rightarrow> f2_pt. \<pi> permutes UNIV}"
    by (auto simp: permutes_def bij_iff)
  have card_S4: "card ?S4 = 24"
    unfolding eq_perm using card_permutations[of "UNIV :: f2_pt set" 4] fin_f2_pt
    by (simp add: fact_numeral)
  have bij_aff: "bij (affine2_f2 (a11, a12, a21, a22) (c1, c2))"
    if in_GL: "(a11, a12, a21, a22) \<in> GL2_F2" for a11 a12 a21 a22 c1 c2
  proof -
    from in_GL have d1: "a11 * a22 + a12 * a21 = 1" unfolding GL2_F2_def det2_f2_def by simp
    let ?f = "affine2_f2 (a11, a12, a21, a22) (c1, c2)"
    have bit_cancel: "u + c = v + c \<Longrightarrow> u = v" for u v c :: bit
      by (cases u; cases v; cases c) simp_all
    have "inj ?f"
    proof (rule injI)
      fix x y assume "?f x = ?f y"
      obtain x1 x2 y1 y2 where xy: "x = (x1, x2)" "y = (y1, y2)" by (cases x; cases y)
      from \<open>?f x = ?f y\<close> have "a11 * x1 + a21 * x2 + c1 = a11 * y1 + a21 * y2 + c1"
                          and "a12 * x1 + a22 * x2 + c2 = a12 * y1 + a22 * y2 + c2"
        unfolding xy affine2_f2_def by simp_all
      then have eq1: "a11 * x1 + a21 * x2 = a11 * y1 + a21 * y2"
            and eq2: "a12 * x1 + a22 * x2 = a12 * y1 + a22 * y2"
        by (blast intro: bit_cancel)+
      from f2_det_inj[OF d1 eq1 eq2] show "x = y" unfolding xy by simp
    qed
    then have inj_f: "inj ?f" .
    then have "surj ?f" by (rule finite_UNIV_inj_surj[OF fin_f2_pt])
    with inj_f show ?thesis by (rule bijI)
  qed
  have into_S4: "(\<lambda>(A, c). affine2_f2 A c) ` AGL2_F2 \<subseteq> ?S4"
  proof
    fix g assume "g \<in> (\<lambda>(A, c). affine2_f2 A c) ` AGL2_F2"
    then obtain A c where Ac: "(A, c) \<in> AGL2_F2" and g: "g = affine2_f2 A c" by auto
    obtain a11 a12 a21 a22 where A: "A = (a11, a12, a21, a22)" by (cases A rule: prod_cases4)
    obtain c1 c2 where c: "c = (c1, c2)" by (cases c)
    from Ac have "(a11, a12, a21, a22) \<in> GL2_F2" unfolding AGL2_F2_def A by simp
    from bij_aff[OF this, of c1 c2] show "g \<in> ?S4" unfolding g A c by simp
  qed
  have inj_agl: "inj_on (\<lambda>(A, c). affine2_f2 A c) AGL2_F2"
  proof (rule inj_onI)
    fix p q :: "f2_mat2 \<times> f2_pt"
    assume eq: "(case p of (A, c) \<Rightarrow> affine2_f2 A c) = (case q of (A, c) \<Rightarrow> affine2_f2 A c)"
    obtain a11 a12 a21 a22 c1 c2 where p_eq: "p = ((a11, a12, a21, a22), (c1, c2))"
      by (cases p; cases "fst p"; cases "snd p") auto
    obtain b11 b12 b21 b22 d1 d2 where q_eq: "q = ((b11, b12, b21, b22), (d1, d2))"
      by (cases q; cases "fst q"; cases "snd q") auto
    have e00: "affine2_f2 (a11, a12, a21, a22) (c1, c2) (0, 0) = affine2_f2 (b11, b12, b21, b22) (d1, d2) (0, 0)"
     and e10: "affine2_f2 (a11, a12, a21, a22) (c1, c2) (1, 0) = affine2_f2 (b11, b12, b21, b22) (d1, d2) (1, 0)"
     and e01: "affine2_f2 (a11, a12, a21, a22) (c1, c2) (0, 1) = affine2_f2 (b11, b12, b21, b22) (d1, d2) (0, 1)"
      using eq unfolding p_eq q_eq by (metis case_prod_conv)+
    have r00: "a11 * 0 + a21 * 0 + c1 = b11 * 0 + b21 * 0 + d1 \<and> a12 * 0 + a22 * 0 + c2 = b12 * 0 + b22 * 0 + d2"
      using e00 unfolding affine2_f2_apply prod.inject .
    have r10: "a11 * 1 + a21 * 0 + c1 = b11 * 1 + b21 * 0 + d1 \<and> a12 * 1 + a22 * 0 + c2 = b12 * 1 + b22 * 0 + d2"
      using e10 unfolding affine2_f2_apply prod.inject .
    have r01: "a11 * 0 + a21 * 1 + c1 = b11 * 0 + b21 * 1 + d1 \<and> a12 * 0 + a22 * 1 + c2 = b12 * 0 + b22 * 1 + d2"
      using e01 unfolding affine2_f2_apply prod.inject .
    from f2_affine_row_determined[OF conjunct1[OF r00] conjunct1[OF r10] conjunct1[OF r01]]
         f2_affine_row_determined[OF conjunct2[OF r00] conjunct2[OF r10] conjunct2[OF r01]]
    show "p = q" unfolding p_eq q_eq by simp
  qed
  have "card ((\<lambda>(A, c). affine2_f2 A c) ` AGL2_F2) = card ?S4"
    using card_image[OF inj_agl] card_AGL2_F2 card_S4 by simp
  then have "(\<lambda>(A, c). affine2_f2 A c) ` AGL2_F2 = ?S4"
    using into_S4 fin_S4 by (simp add: card_subset_eq)
  with inj_agl show ?thesis by (simp add: bij_betw_def)
qed

theorem agl2_rejection_uniform_S4:
  "map_spmf (\<lambda>(A, c). affine2_f2 A c) (spmf_of_set AGL2_F2) =
   spmf_of_set {\<pi> :: f2_pt \<Rightarrow> f2_pt. bij \<pi>}"
  using agl2_f2_bijection_S4
  by (simp add: map_spmf_of_set_inj_on bij_betw_def)

theorem agl2_bilinear_indicator_exact:
  fixes u w :: bit
  shows "(u + u * w = 1) \<longleftrightarrow> ((u, w) = (1, 0))"
    and "(w + u * w = 1) \<longleftrightarrow> ((u, w) = (0, 1))"
    and "(u * w = 1) \<longleftrightarrow> ((u, w) = (1, 1))"
    and "(1 + u + w + u * w = 1) \<longleftrightarrow> ((u, w) = (0, 0))"
  by (cases u; cases w; simp)+

section \<open>3. Optimistic History-Hashed \<open>Systematic\<close> RS Reconstruction (Lemma 8 / Lemma 9(b))\<close>

text \<open>
  Part (a): Unique-decoding agreement for inner degree-\<open>\<le> t\<close> sharings (threshold \<open>2t + 1\<close>)
  and outer degree-\<open>< (n - 2t)\<close> codewords (threshold \<open>n - t\<close>) when at most \<open>t\<close> of \<open>n > 3t\<close>
  validators are corrupt.
\<close>

theorem rs_unique_decoding_agreement:
  fixes pts :: "nat \<Rightarrow> 'f::field" and P Q :: "'f poly"
  assumes inj_pts: "inj_on pts V"
    and fin_V: "finite V"
    and corrupt_sub: "C \<subseteq> V"
    and corrupt_le: "card C \<le> t"
    and deg_P: "degree P \<le> d"
    and deg_Q: "degree Q \<le> d"
    and honest_P: "\<And>i. i \<in> V - C \<Longrightarrow> post i = poly P (pts i)"
    and agree_sub: "S \<subseteq> V"
    and agree_card: "d + 1 + t \<le> card S"
    and agree_Q: "\<And>i. i \<in> S \<Longrightarrow> post i = poly Q (pts i)"
  shows "Q = P"
proof -
  let ?H = "S - C"
  have finS: "finite S" and finC: "finite C"
    using agree_sub corrupt_sub fin_V by (meson finite_subset)+
  have "card S \<le> card (?H \<union> C)"
    using finS finC by (intro card_mono) auto
  also have "\<dots> \<le> card ?H + card C"
    by (rule card_Un_le)
  finally have card_H: "d + 1 \<le> card ?H"
    using agree_card corrupt_le by linarith
  have eq_on_H: "poly Q x = poly P x" if "x \<in> pts ` ?H" for x
  proof -
    from that obtain i where i: "i \<in> S" "i \<notin> C" "x = pts i" by auto
    with agree_sub honest_P[of i] agree_Q[of i] show ?thesis by auto
  qed
  have inj_H: "inj_on pts ?H"
    using inj_pts agree_sub by (meson Diff_subset inj_on_subset subset_trans)
  have card_ptsH: "d + 1 \<le> card (pts ` ?H)"
    using card_image[OF inj_H] card_H by simp
  show "Q = P"
  proof (rule ccontr)
    assume "Q \<noteq> P"
    then have nz: "Q - P \<noteq> 0" by simp
    have "d + 1 \<le> card (pts ` ?H)" using card_ptsH .
    also have "\<dots> \<le> card {x. poly (Q - P) x = 0}"
      using eq_on_H poly_roots_finite[OF nz] by (intro card_mono) auto
    also have "\<dots> \<le> degree (Q - P)" by (rule poly_roots_degree[OF nz])
    also have "\<dots> \<le> d" using deg_Q deg_P by (auto intro: degree_diff_le)
    finally show False by simp
  qed
qed

text \<open>
  Part (b.1): Honest-share pinning in Step 3 of \<open>Systematic\<close> reconstruction.
  When \<open>2t + 1\<close> posts carrying hash tag \<open>h\<close> lie on a degree-\<open>\<le> t\<close> polynomial \<open>R_r\<close>
  whose constant term \<open>poly R_r 0\<close> equals \<open>\<Sum>k c(r, k) * e'(k)\<close>, at least \<open>t + 1\<close> honest
  validators posted their true evaluations of \<open>\<Sum>k c(r, k) * [e_k]\<close> for \<open>c = G(h)\<close>, forcing
  \<open>\<Sum>k c(r, k) * (e'(k) - e(k)) = 0\<close> in every repetition \<open>r\<close>!
\<close>

theorem systematic_check_pins_linear_eq:
  fixes pts :: "nat \<Rightarrow> 'f::field"
    and E_poly :: "'k::finite \<Rightarrow> 'f poly"
    and e' :: "'k \<Rightarrow> 'f"
    and c :: "'r \<Rightarrow> 'k \<Rightarrow> 'f"
    and R :: "'r \<Rightarrow> 'f poly"
  assumes inj_pts: "inj_on pts V"
    and fin_V: "finite V"
    and pts_nz: "\<And>i. i \<in> V \<Longrightarrow> pts i \<noteq> 0"
    and corrupt_sub: "C \<subseteq> V" and corrupt_le: "card C \<le> t"
    and deg_E: "\<And>k. degree (E_poly k) \<le> t"
    and deg_R: "\<And>r. degree (R r) \<le> t"
    and honest_post: "\<And>i r. \<lbrakk>i \<in> V - C; tag_of i = h\<rbrakk> \<Longrightarrow>
          chi_post i r = (\<Sum>k\<in>UNIV. c r k * poly (E_poly k) (pts i))"
    and S_sub: "S \<subseteq> V" and S_card: "2 * t + 1 \<le> card S"
    and S_tag: "\<And>i. i \<in> S \<Longrightarrow> tag_of i = h"
    and S_on_R: "\<And>i r. i \<in> S \<Longrightarrow> chi_post i r = poly (R r) (pts i)"
    and R_const: "\<And>r. poly (R r) 0 = (\<Sum>k\<in>UNIV. c r k * e' k)"
  shows "\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - poly (E_poly k) 0)) = 0"
proof
  fix r
  let ?True_R = "\<Sum>k\<in>(UNIV::'k set). smult (c r k) (E_poly k)"
  have deg_True: "degree ?True_R \<le> t"
  proof (rule degree_sum_le)
    show "finite (UNIV :: 'k set)" by simp
    fix k show "degree (smult (c r k) (E_poly k)) \<le> t"
      using deg_E[of k] degree_smult_le[of "c r k" "E_poly k"] by linarith
  qed
  have "R r = ?True_R"
  proof (rule rs_unique_decoding_agreement[where pts = pts and V = V and C = C and t = t and d = t
                                             and post = "\<lambda>i. if i \<in> S then chi_post i r else (\<Sum>k\<in>UNIV. c r k * poly (E_poly k) (pts i))"
                                             and S = S])
    show "inj_on pts V" "finite V" "C \<subseteq> V" "card C \<le> t" "degree ?True_R \<le> t" "degree (R r) \<le> t" "S \<subseteq> V"
      using inj_pts fin_V corrupt_sub corrupt_le deg_True deg_R S_sub by simp_all
    show "t + 1 + t \<le> card S" using S_card by simp
    show "(if i \<in> S then chi_post i r else (\<Sum>k\<in>UNIV. c r k * poly (E_poly k) (pts i))) = poly ?True_R (pts i)"
      if "i \<in> V - C" for i
      using that honest_post[of i r] S_tag[of i] by (simp add: poly_sum)
    show "(if i \<in> S then chi_post i r else (\<Sum>k\<in>UNIV. c r k * poly (E_poly k) (pts i))) = poly (R r) (pts i)"
      if "i \<in> S" for i
      using that S_on_R[of i r] by simp
  qed
  then have "poly (R r) 0 = poly ?True_R 0" by simp
  then have "(\<Sum>k\<in>UNIV. c r k * e' k) = (\<Sum>k\<in>UNIV. c r k * poly (E_poly k) 0)"
    using R_const[of r] by (simp add: poly_sum)
  then show "(\<Sum>k\<in>UNIV. c r k * (e' k - poly (E_poly k) 0)) = 0"
    by (simp add: right_diff_distrib sum_subtractf)
qed

text \<open>
  Part (b.2): Why the history digest \<open>a_q\<close> cannot be omitted!
  If the hash covered only \<open>(session, round, e')\<close> without earlier accepted openings, corrupt
  senders could fix \<open>e'\<close> and query \<open>c\<close> before choosing items \<open>e \<noteq> e'\<close> in the kernel of \<open>c\<close>.
  Whenever the item vector has more coordinates than the check repetitions (\<open>CARD('r) < CARD('k)\<close>),
  by the pigeonhole principle on \<open>'f^'k \<rightarrow> 'f^'r\<close> there ALWAYS exists \<open>e \<noteq> e'\<close> passing all checks
  with probability 1!
\<close>

lemma card_fun_pow:
  "CARD('a::finite \<Rightarrow> 'b::finite) = CARD('b) ^ CARD('a)"
  by (simp add: card_fun)

theorem unhashed_history_attack_exists:
  fixes c :: "'r::finite \<Rightarrow> 'k::finite \<Rightarrow> 'f::{field,finite}" and e' :: "'k \<Rightarrow> 'f"
  assumes dim_gt: "CARD('r) < CARD('k)"
  shows "\<exists>e. e \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - e k)) = 0)"
proof -
  let ?L = "\<lambda>u :: 'k \<Rightarrow> 'f. (\<lambda>r :: 'r. \<Sum>k\<in>UNIV. c r k * u k)"
  have f_ge2: "2 \<le> CARD('f)"
  proof -
    have "2 = card {0::'f, 1}" by simp
    also have "\<dots> \<le> CARD('f)" by (rule card_mono) simp_all
    finally show ?thesis .
  qed
  have "CARD('r \<Rightarrow> 'f) < CARD('k \<Rightarrow> 'f)"
    using dim_gt f_ge2 by (simp add: card_fun_pow power_strict_increasing)
  then have "\<not> inj ?L"
    using card_inj_on_le[of ?L UNIV UNIV] by auto
  then obtain u v where uv: "u \<noteq> v" "?L u = ?L v" unfolding inj_def by blast
  define e where "e = (\<lambda>k. e' k - (u k - v k))"
  have "e \<noteq> e'"
  proof
    assume "e = e'"
    then have "u k = v k" for k
      using fun_cong[OF \<open>e = e'\<close>, of k] unfolding e_def by simp
    then show False using uv(1) by auto
  qed
  moreover have "(\<Sum>k\<in>UNIV. c r k * (e' k - e k)) = 0" for r
    using fun_cong[OF uv(2), of r] unfolding e_def
    by (simp add: right_diff_distrib sum_subtractf)
  ultimately show ?thesis by blast
qed

text \<open>
  Part (b.3): Single-query check soundness for BOTH uniform linear checks (\<open>\<le> 1 / |F|^\<rho>\<close>)
  and the implementation's two-level \<open>Combine\<close> row-by-column tensor check (\<open>\<le> (2 / |F|)^\<rho>\<close>).
\<close>

theorem uniform_linear_check_sound:
  fixes \<Delta> :: "'k::finite \<Rightarrow> 'f::{field,finite}"
  assumes nz: "\<Delta> k0 \<noteq> 0"
  shows "measure_pmf.prob (pmf_of_set (UNIV :: ('r::finite \<Rightarrow> 'k \<Rightarrow> 'f) set))
           {c. \<forall>r. (\<Sum>k\<in>UNIV. c r k * \<Delta> k) = 0} =
         1 / real (CARD('f) ^ CARD('r))"
proof -
  let ?Row = "{g :: 'k \<Rightarrow> 'f. (\<Sum>k\<in>UNIV. g k * \<Delta> k) = 0}"
  have bij_row: "bij_betw (\<lambda>g :: 'k \<Rightarrow> 'f. restrict g (UNIV - {k0})) ?Row (PiE (UNIV - {k0}) (\<lambda>_. UNIV))"
  proof (rule bij_betwI[where g = "\<lambda>h k. if k = k0 then - (\<Sum>j\<in>UNIV - {k0}. h j * \<Delta> j) / \<Delta> k0 else h k"])
    show "(\<lambda>g :: 'k \<Rightarrow> 'f. restrict g (UNIV - {k0})) \<in> ?Row \<rightarrow> PiE (UNIV - {k0}) (\<lambda>_. UNIV)"
      by (auto simp: PiE_def)
    show "(\<lambda>h k. if k = k0 then - (\<Sum>j\<in>UNIV - {k0}. h j * \<Delta> j) / \<Delta> k0 else h k) \<in> PiE (UNIV - {k0}) (\<lambda>_. UNIV) \<rightarrow> ?Row"
    proof
      fix h :: "'k \<Rightarrow> 'f"
      have s: "(\<Sum>j\<in>UNIV - {k0}. (if j = k0 then - (\<Sum>j\<in>UNIV - {k0}. h j * \<Delta> j) / \<Delta> k0 else h j) * \<Delta> j) =
               (\<Sum>j\<in>UNIV - {k0}. h j * \<Delta> j)"
        by (intro sum.cong refl) simp
      show "(\<lambda>k. if k = k0 then - (\<Sum>j\<in>UNIV - {k0}. h j * \<Delta> j) / \<Delta> k0 else h k) \<in> ?Row"
        using nz by (simp add: sum.remove[of UNIV k0] s field_simps)
    qed
    fix g assume "g \<in> ?Row"
    then have "g k0 * \<Delta> k0 + (\<Sum>j\<in>UNIV - {k0}. g j * \<Delta> j) = 0"
      by (simp add: sum.remove[of UNIV k0])
    then have gk0: "g k0 = - (\<Sum>j\<in>UNIV - {k0}. g j * \<Delta> j) / \<Delta> k0"
      using nz by (simp add: field_simps eq_neg_iff_add_eq_0)
    have s_g: "(\<Sum>j\<in>UNIV - {k0}. restrict g (UNIV - {k0}) j * \<Delta> j) = (\<Sum>j\<in>UNIV - {k0}. g j * \<Delta> j)"
      by (intro sum.cong refl) simp
    show "(\<lambda>k. if k = k0 then - (\<Sum>j\<in>UNIV - {k0}. restrict g (UNIV - {k0}) j * \<Delta> j) / \<Delta> k0
                else restrict g (UNIV - {k0}) k) = g"
      using gk0 s_g by (auto simp: fun_eq_iff restrict_def)
  next
    fix h :: "'k \<Rightarrow> 'f" assume "h \<in> PiE (UNIV - {k0}) (\<lambda>_. (UNIV :: 'f set))"
    then show "restrict (\<lambda>k. if k = k0 then - (\<Sum>j\<in>UNIV - {k0}. h j * \<Delta> j) / \<Delta> k0 else h k) (UNIV - {k0}) = h"
      by (auto simp: fun_eq_iff restrict_def PiE_def extensional_def)
  qed
  have card_Row: "card ?Row * CARD('f) = CARD('f) ^ CARD('k)"
  proof -
    have k_pos: "0 < CARD('k)" by simp
    have "card ?Row = CARD('f) ^ (CARD('k) - 1)"
      using bij_betw_same_card[OF bij_row] by (simp add: card_PiE)
    then show ?thesis using k_pos by (cases "CARD('k)") (auto simp: power_Suc2)
  qed
  let ?All = "{c :: 'r \<Rightarrow> 'k \<Rightarrow> 'f. \<forall>r. (\<Sum>k\<in>UNIV. c r k * \<Delta> k) = 0}"
  have eq_Pi: "?All = PiE UNIV (\<lambda>_::'r. ?Row)" by (auto simp: PiE_def)
  have "card ?All * CARD('f) ^ CARD('r) = (card ?Row * CARD('f)) ^ CARD('r)"
    unfolding eq_Pi by (simp add: card_PiE power_mult_distrib)
  also have "\<dots> = (CARD('f) ^ CARD('k)) ^ CARD('r)"
    by (simp only: card_Row)
  also have "\<dots> = CARD('r \<Rightarrow> 'k \<Rightarrow> 'f)"
    by (simp add: card_fun_pow power_mult[symmetric] mult.commute)
  finally have eq_All: "card ?All * CARD('f) ^ CARD('r) = CARD('r \<Rightarrow> 'k \<Rightarrow> 'f)" .
  from arg_cong[OF eq_All, of real]
  have "real (card ?All) * real (CARD('f) ^ CARD('r)) = real CARD('r \<Rightarrow> 'k \<Rightarrow> 'f)"
    by simp
  then have card_All: "real (card ?All) / real CARD('r \<Rightarrow> 'k \<Rightarrow> 'f) = 1 / real (CARD('f) ^ CARD('r))"
    by (simp add: field_simps)
  show ?thesis
    by (simp add: measure_pmf_of_set card_All)
qed

theorem two_level_combine_check_sound:
  fixes \<Delta> :: "'row::finite \<Rightarrow> 'col::finite \<Rightarrow> 'f::{field,finite}"
  assumes nz: "\<Delta> i0 j0 \<noteq> 0"
  shows "measure_pmf.prob (pmf_of_set (UNIV :: ('r::finite \<Rightarrow> ('row \<Rightarrow> 'f) \<times> ('col \<Rightarrow> 'f)) set))
           {ab. \<forall>r. (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. fst (ab r) i * \<Delta> i j * snd (ab r) j) = 0} \<le>
         (2 / real CARD('f)) ^ CARD('r)"
proof -
  let ?F = "CARD('f)"
  let ?Pair = "{(a :: 'row \<Rightarrow> 'f, b :: 'col \<Rightarrow> 'f). (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. a i * \<Delta> i j * b j) = 0}"
  let ?ZeroVec = "{a :: 'row \<Rightarrow> 'f. (\<Sum>i\<in>UNIV. a i * \<Delta> i j0) = 0}"
  have card_ZV: "card ?ZeroVec * ?F = ?F ^ CARD('row)"
  proof -
    have "measure_pmf.prob (pmf_of_set (UNIV :: (unit \<Rightarrow> 'row \<Rightarrow> 'f) set))
            {c. \<forall>u. (\<Sum>i\<in>UNIV. c u i * \<Delta> i j0) = 0} = 1 / real (?F ^ CARD(unit))"
      using uniform_linear_check_sound[where \<Delta> = "\<lambda>i. \<Delta> i j0" and 'r = unit, OF nz] .
    moreover have "bij_betw (\<lambda>c :: unit \<Rightarrow> 'row \<Rightarrow> 'f. c ())
                     {c. \<forall>u. (\<Sum>i\<in>UNIV. c u i * \<Delta> i j0) = 0} ?ZeroVec"
      by (rule bij_betwI[where g = "\<lambda>a _. a"]) auto
    ultimately have "real (card ?ZeroVec) / real (?F ^ CARD('row)) = 1 / real ?F"
      by (simp add: measure_pmf_of_set bij_betw_same_card card_fun_pow)
    then have "real (card ?ZeroVec * ?F) = real (?F ^ CARD('row))"
      by (simp add: field_simps)
    then show ?thesis by (simp only: of_nat_eq_iff)
  qed
  have b_card_le: "card {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0} * ?F = ?F ^ CARD('col)"
    if a_nz: "a \<notin> ?ZeroVec" for a
  proof -
    let ?v = "\<lambda>j. (\<Sum>i\<in>UNIV. a i * \<Delta> i j)"
    have v_nz: "?v j0 \<noteq> 0" using a_nz by simp
    have "measure_pmf.prob (pmf_of_set (UNIV :: (unit \<Rightarrow> 'col \<Rightarrow> 'f) set))
            {c. \<forall>u. (\<Sum>j\<in>UNIV. c u j * ?v j) = 0} = 1 / real (?F ^ CARD(unit))"
      using uniform_linear_check_sound[where \<Delta> = ?v and 'r = unit, OF v_nz] .
    moreover have "bij_betw (\<lambda>c :: unit \<Rightarrow> 'col \<Rightarrow> 'f. c ())
                     {c. \<forall>u. (\<Sum>j\<in>UNIV. c u j * ?v j) = 0}
                     {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. ?v j * b j) = 0}"
      by (rule bij_betwI[where g = "\<lambda>b _. b"]) (auto simp: mult.commute)
    ultimately have "real (card {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. ?v j * b j) = 0}) / real (?F ^ CARD('col)) = 1 / real ?F"
      by (simp add: measure_pmf_of_set bij_betw_same_card card_fun_pow)
    then have "real (card {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. ?v j * b j) = 0} * ?F) = real (?F ^ CARD('col))"
      by (simp add: field_simps)
    then show ?thesis by (simp only: of_nat_eq_iff)
  qed
  have pair_eq: "?Pair = (SIGMA a:?ZeroVec. {b. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) \<union>
                         (SIGMA a:(UNIV - ?ZeroVec). {b. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0})"
  proof -
    have rw: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. a i * \<Delta> i j * b j) = (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j)"
      for a :: "'row \<Rightarrow> 'f" and b :: "'col \<Rightarrow> 'f"
      by (subst sum.swap) (simp add: sum_distrib_right mult.assoc)
    show ?thesis by (auto simp: rw)
  qed
  have "card ?Pair * ?F \<le> card ?ZeroVec * (?F ^ CARD('col) * ?F) + card (UNIV - ?ZeroVec) * (?F ^ CARD('col))"
  proof -
    have c1: "card (SIGMA a:?ZeroVec. {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) \<le>
              card ?ZeroVec * (?F ^ CARD('col))"
    proof -
      have "card (SIGMA a:?ZeroVec. {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) \<le>
            card (?ZeroVec \<times> (UNIV :: ('col \<Rightarrow> 'f) set))"
        by (rule card_mono) auto
      then show ?thesis by (simp add: card_cartesian_product card_fun_pow)
    qed
    have c2: "card (SIGMA a:(UNIV - ?ZeroVec). {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) * ?F =
              card (UNIV - ?ZeroVec) * (?F ^ CARD('col))"
      using b_card_le by (simp add: card_SigmaI sum_distrib_right)
    have u: "card ?Pair \<le>
             card (SIGMA a:?ZeroVec. {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) +
             card (SIGMA a:(UNIV - ?ZeroVec). {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0})"
      unfolding pair_eq by (rule card_Un_le)
    have "card ?Pair * ?F \<le>
          card (SIGMA a:?ZeroVec. {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) * ?F +
          card (SIGMA a:(UNIV - ?ZeroVec). {b :: 'col \<Rightarrow> 'f. (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. a i * \<Delta> i j) * b j) = 0}) * ?F"
      using mult_le_mono1[OF u, of ?F] by (simp add: add_mult_distrib)
    also have "\<dots> \<le> card ?ZeroVec * (?F ^ CARD('col) * ?F) + card (UNIV - ?ZeroVec) * (?F ^ CARD('col))"
      using mult_le_mono1[OF c1, of ?F] c2 by (simp add: mult.assoc)
    finally show ?thesis .
  qed
  also have "\<dots> \<le> 2 * (?F ^ CARD('row) * ?F ^ CARD('col))"
  proof -
    have t1: "card ?ZeroVec * (?F ^ CARD('col) * ?F) = ?F ^ CARD('row) * ?F ^ CARD('col)"
    proof -
      have "card ?ZeroVec * (?F ^ CARD('col) * ?F) = (card ?ZeroVec * ?F) * ?F ^ CARD('col)"
        by (simp add: ac_simps)
      also have "\<dots> = ?F ^ CARD('row) * ?F ^ CARD('col)"
        by (simp only: card_ZV)
      finally show ?thesis .
    qed
    have t2: "card (UNIV - ?ZeroVec) * ?F ^ CARD('col) \<le> ?F ^ CARD('row) * ?F ^ CARD('col)"
    proof (rule mult_le_mono1)
      show "card (UNIV - ?ZeroVec) \<le> ?F ^ CARD('row)"
        using card_mono[of "UNIV :: ('row \<Rightarrow> 'f) set" "UNIV - ?ZeroVec"] by (simp add: card_fun_pow)
    qed
    from t1 t2 show ?thesis by linarith
  qed
  finally have le_Pair: "card ?Pair * ?F \<le> 2 * (?F ^ CARD('row) * ?F ^ CARD('col))" .
  have "real (card ?Pair * ?F) \<le> real (2 * (?F ^ CARD('row) * ?F ^ CARD('col)))"
    using le_Pair by (simp only: of_nat_le_iff)
  then have "real (card ?Pair) * real ?F \<le> 2 * real (?F ^ CARD('row) * ?F ^ CARD('col))"
    by simp
  then have one_rep: "real (card ?Pair) / real (CARD(('row \<Rightarrow> 'f) \<times> ('col \<Rightarrow> 'f))) \<le> 2 / real ?F"
    by (simp add: card_cartesian_product card_fun_pow field_simps)

  let ?All = "{ab :: 'r \<Rightarrow> ('row \<Rightarrow> 'f) \<times> ('col \<Rightarrow> 'f).
                \<forall>r. (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. fst (ab r) i * \<Delta> i j * snd (ab r) j) = 0}"
  have all_Pi: "?All = PiE UNIV (\<lambda>_::'r. ?Pair)"
  proof
    show "?All \<subseteq> PiE UNIV (\<lambda>_::'r. ?Pair)"
    proof
      fix ab assume "ab \<in> ?All"
      show "ab \<in> PiE UNIV (\<lambda>_::'r. ?Pair)"
      proof (auto simp: PiE_def Pi_def)
        fix r a b assume ab_r: "ab r = (a, b)"
        from \<open>ab \<in> ?All\<close> have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. fst (ab r) i * \<Delta> i j * snd (ab r) j) = 0" by simp
        then show "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. a i * \<Delta> i j * b j) = 0" by (simp add: ab_r)
      qed
    qed
    show "PiE UNIV (\<lambda>_::'r. ?Pair) \<subseteq> ?All"
    proof
      fix ab assume ab_in: "ab \<in> PiE UNIV (\<lambda>_::'r. ?Pair)"
      have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. fst (ab r) i * \<Delta> i j * snd (ab r) j) = 0" for r
      proof -
        from ab_in have "ab r \<in> ?Pair" by (auto simp: PiE_def Pi_def)
        then show ?thesis by (cases "ab r") simp
      qed
      then show "ab \<in> ?All" by simp
    qed
  qed
  have "measure_pmf.prob (pmf_of_set (UNIV :: ('r \<Rightarrow> ('row \<Rightarrow> 'f) \<times> ('col \<Rightarrow> 'f)) set)) ?All =
        (real (card ?Pair) / real (CARD(('row \<Rightarrow> 'f) \<times> ('col \<Rightarrow> 'f)))) ^ CARD('r)"
    unfolding all_Pi by (simp add: measure_pmf_of_set card_PiE card_fun_pow power_divide)
  also have "\<dots> \<le> (2 / real ?F) ^ CARD('r)"
    using one_rep by (intro power_mono) simp_all
  finally show ?thesis .
qed

text \<open>
  Part (b.4): The Three-Case History-Hashed Soundness Theorem (Lemma 8 / PROOF.md Lemma 9(b)).
  Models all \<open>q\<close> oracle queries across:
  - Case 1 (post-close query for round \<open>\<iota>\<close>): true vector \<open>e_\<iota>\<close> is already determined when
    uniform check coefficients \<open>c\<close> are sampled \<open>\<Longrightarrow>\<close> false-accept prob \<open>\<le> 1 / |F|^\<rho>\<close>;
  - Case 2 (pre-close query for round \<open>\<iota> \<le> 1\<close>, beacon or Layer 1): check coefficients \<open>c\<close>
    are sampled independently of the unrevealed uniform Layer-1 mask \<open>v_1\<close>, so \<open>e_1 = d_1 - v_1\<close>
    is uniform and independent of \<open>(e', c)\<close> \<open>\<Longrightarrow>\<close> false-accept prob \<open>\<le> 1 / |F|^\<rho>\<close>;
  - Case 3 (pre-close query for round \<open>\<iota> \<ge> 2\<close> with digest \<open>a'\<close>): requires \<open>a'\<close> to equal
    the runtime history digest \<open>a_\<iota> = chain_hash e_1\<close> (where \<open>chain_hash\<close> is injective on its
    random-oracle outputs off collisions, or uniform in \<open>'h::finite\<close> given uniform \<open>e_1\<close>),
    so a pre-close fixed \<open>a'\<close> hits \<open>a_\<iota>\<close> with prob \<open>\<le> 1 / |H| + 1 / |V_1|\<close>.
  Union-bounding over \<open>q\<close> queries plus \<open>q\<^sup>2 / |H|\<close> hash collision error proves the full bound!
\<close>

datatype ('h, 'k, 'f) ro_query =
  PostClose (q_round: nat) (q_cand: "'k \<Rightarrow> 'f")
| PreCloseEarly (q_round: nat) (q_cand: "'k \<Rightarrow> 'f")
| PreCloseLate (q_digest: 'h) (q_round: nat) (q_cand: "'k \<Rightarrow> 'f")

lemma prob_bind_pmf_finite:
  fixes M :: "'a::finite pmf" and N :: "'a \<Rightarrow> 'b pmf"
  shows "measure_pmf.prob (bind_pmf M N) X =
         measure_pmf.expectation M (\<lambda>x. measure_pmf.prob (N x) X)"
proof -
  have "ennreal (measure_pmf.prob (bind_pmf M N) X) = emeasure (bind_pmf M N) X"
    by (simp add: measure_pmf.emeasure_eq_measure)
  also have "\<dots> = (\<integral>\<^sup>+x. emeasure (N x) X \<partial>M)"
    by (simp add: emeasure_bind_pmf)
  also have "\<dots> = (\<integral>\<^sup>+x. ennreal (measure_pmf.prob (N x) X) \<partial>M)"
    by (simp add: measure_pmf.emeasure_eq_measure)
  also have "\<dots> = ennreal (measure_pmf.expectation M (\<lambda>x. measure_pmf.prob (N x) X))"
    by (simp add: nn_integral_eq_integral integrable_measure_pmf_finite)
  finally show ?thesis
    by (simp add: integral_nonneg)
qed

lemma prob_pair_pmf_finite:
  fixes P :: "'a::finite pmf" and Q :: "'b::finite pmf"
  shows "measure_pmf.prob (pair_pmf P Q) X =
         measure_pmf.expectation P (\<lambda>x. measure_pmf.prob Q {y. (x, y) \<in> X})"
proof -
  have p_eq: "pair_pmf P Q = bind_pmf P (\<lambda>x. map_pmf (Pair x) Q)"
    by (simp add: pair_pmf_def map_pmf_def)
  show ?thesis
    unfolding p_eq
    by (simp add: prob_bind_pmf_finite measure_map_pmf vimage_def)
qed

lemma case2_uniform_target_check_sound:
  fixes d1 e' :: "'k::finite \<Rightarrow> 'f::{field,finite}"
  shows "measure_pmf.prob
           (pair_pmf (pmf_of_set (UNIV :: ('r::finite \<Rightarrow> 'k \<Rightarrow> 'f) set))
                     (pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set)))
           {(c, v1). (\<lambda>k. d1 k - v1 k) \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - (d1 k - v1 k))) = 0)} \<le>
         1 / real (CARD('f) ^ CARD('r))"
proof -
  let ?C_pmf = "pmf_of_set (UNIV :: ('r \<Rightarrow> 'k \<Rightarrow> 'f) set)"
  let ?V_pmf = "pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set)"
  let ?Bad = "{(c, v1). (\<lambda>k. d1 k - v1 k) \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - (d1 k - v1 k))) = 0)}"
  have cond_le: "measure_pmf.prob ?C_pmf {c. (\<lambda>k. d1 k - v1 k) \<noteq> e' \<and>
                   (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - (d1 k - v1 k))) = 0)} \<le>
                 1 / real (CARD('f) ^ CARD('r))" for v1
  proof (cases "(\<lambda>k. d1 k - v1 k) = e'")
    case True then show ?thesis by simp
  next
    case False
    then obtain k0 where "d1 k0 - v1 k0 \<noteq> e' k0" by (auto simp: fun_eq_iff)
    then have nz_k0: "e' k0 - (d1 k0 - v1 k0) \<noteq> 0" by auto
    from uniform_linear_check_sound[where \<Delta> = "\<lambda>k. e' k - (d1 k - v1 k)" and 'r = 'r, OF nz_k0] False
    show ?thesis by simp
  qed
  have set_swap: "(\<lambda>(x, y). (y, x)) -` ?Bad =
                  {(v1, c). (\<lambda>k. d1 k - v1 k) \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - (d1 k - v1 k))) = 0)}"
    by auto
  have "measure_pmf.prob (pair_pmf ?C_pmf ?V_pmf) ?Bad =
        measure_pmf.prob (pair_pmf ?V_pmf ?C_pmf) ((\<lambda>(x, y). (y, x)) -` ?Bad)"
    by (subst pair_commute_pmf) (rule measure_map_pmf)
  also have "\<dots> = measure_pmf.expectation ?V_pmf (\<lambda>v1. measure_pmf.prob ?C_pmf
          {c. (\<lambda>k. d1 k - v1 k) \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - (d1 k - v1 k))) = 0)})"
    unfolding set_swap by (simp add: prob_pair_pmf_finite)
  also have "\<dots> \<le> measure_pmf.expectation ?V_pmf (\<lambda>_. 1 / real (CARD('f) ^ CARD('r)))"
    using cond_le by (intro integral_mono_AE AE_pmfI integrable_measure_pmf_finite) simp_all
  also have "\<dots> = 1 / real (CARD('f) ^ CARD('r))" by simp
  finally show ?thesis .
qed

lemma case3_preclose_digest_hit_bound:
  fixes a' :: "'h::finite" and d1 :: "'k::finite \<Rightarrow> 'f::{field,finite}"
  shows "measure_pmf.prob
           (pair_pmf (pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set))
                     (pmf_of_set (UNIV :: (('k \<Rightarrow> 'f) \<Rightarrow> 'h) set)))
           {(v1, H'). H' (\<lambda>k. d1 k - v1 k) = a'} =
         1 / real CARD('h)"
proof -
  let ?V = "pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set)"
  let ?RO = "pmf_of_set (UNIV :: (('k \<Rightarrow> 'f) \<Rightarrow> 'h) set)"
  have fiber_prob: "measure_pmf.prob ?RO {H'. H' e1 = a'} = 1 / real CARD('h)" for e1
  proof -
    let ?Hit = "{H' :: ('k \<Rightarrow> 'f) \<Rightarrow> 'h. H' e1 = a'}"
    have bij_hit: "bij_betw (\<lambda>H' :: ('k \<Rightarrow> 'f) \<Rightarrow> 'h. restrict H' (UNIV - {e1}))
                     ?Hit (PiE (UNIV - {e1}) (\<lambda>_. UNIV))"
      by (rule bij_betwI[where g = "\<lambda>f x. if x = e1 then a' else f x"])
         (auto intro!: ext simp: restrict_def PiE_def extensional_def)
    have "card ?Hit * CARD('h) = CARD(('k \<Rightarrow> 'f) \<Rightarrow> 'h)"
    proof -
      have pos: "0 < CARD('k \<Rightarrow> 'f)"
        by (simp add: card_fun_pow)
      have "card ?Hit = CARD('h) ^ (CARD('k \<Rightarrow> 'f) - 1)"
        using bij_betw_same_card[OF bij_hit] by (simp add: card_PiE)
      then have "card ?Hit * CARD('h) = CARD('h) ^ CARD('k \<Rightarrow> 'f)"
        using pos by (cases "CARD('k \<Rightarrow> 'f)") (auto simp: power_Suc2)
      also have "\<dots> = CARD(('k \<Rightarrow> 'f) \<Rightarrow> 'h)"
        by (simp add: card_fun_pow)
      finally show ?thesis .
    qed
    from arg_cong[OF this, of real] have "real (card ?Hit) * real CARD('h) = real CARD(('k \<Rightarrow> 'f) \<Rightarrow> 'h)"
      by simp
    then show ?thesis by (simp add: measure_pmf_of_set field_simps)
  qed
  have "measure_pmf.prob (pair_pmf ?V ?RO) {(v1, H'). H' (\<lambda>k. d1 k - v1 k) = a'} =
        measure_pmf.expectation ?V (\<lambda>v1. measure_pmf.prob ?RO {H'. H' (\<lambda>k. d1 k - v1 k) = a'})"
    by (simp add: prob_pair_pmf_finite)
  also have "\<dots> = 1 / real CARD('h)" by (simp add: fiber_prob)
  finally show ?thesis .
qed

definition ro_query_bad ::
  "'r::finite itself \<Rightarrow> (nat \<Rightarrow> ('k::finite \<Rightarrow> 'f::{field,finite})) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow>
   ('h::finite, 'k, 'f) ro_query \<Rightarrow> real" where
  "ro_query_bad _ true_e d1 q =
     (case q of
       PostClose \<iota> e' \<Rightarrow>
         measure_pmf.prob (pmf_of_set (UNIV :: ('r \<Rightarrow> 'k \<Rightarrow> 'f) set))
           {c. true_e \<iota> \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - true_e \<iota> k)) = 0)}
     | PreCloseEarly \<iota> e' \<Rightarrow>
         measure_pmf.prob
           (pair_pmf (pmf_of_set (UNIV :: ('r \<Rightarrow> 'k \<Rightarrow> 'f) set))
                     (pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set)))
           {(c, v1). (\<lambda>k. d1 k - v1 k) \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - (d1 k - v1 k))) = 0)}
     | PreCloseLate a' \<iota> e' \<Rightarrow>
         measure_pmf.prob
           (pair_pmf (pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set))
                     (pmf_of_set (UNIV :: (('k \<Rightarrow> 'f) \<Rightarrow> 'h) set)))
           {(v1, H'). H' (\<lambda>k. d1 k - v1 k) = a'})"

theorem lemma_8_history_hashed_three_cases_bound:
  fixes rep_ty :: "'r::finite itself"
    and qs :: "('h::finite, 'k::finite, 'f::{field,finite}) ro_query list"
    and true_e :: "nat \<Rightarrow> ('k \<Rightarrow> 'f)"
    and d1 :: "'k \<Rightarrow> 'f"
    and p_coll :: real
  assumes coll_le: "p_coll \<le> real ((length qs)\<^sup>2) / real CARD('h)"
  shows "p_coll + (\<Sum>q\<leftarrow>qs. ro_query_bad rep_ty true_e d1 q) \<le>
         real (length qs) / real (CARD('f) ^ CARD('r)) +
         real (length qs) / real CARD('h) +
         real ((length qs)\<^sup>2) / real CARD('h)"
proof -
  have nn1: "0 \<le> 1 / real (CARD('f) ^ CARD('r))" and nn2: "0 \<le> 1 / real CARD('h)" by simp_all
  have each_q: "ro_query_bad rep_ty true_e d1 q \<le> 1 / real (CARD('f) ^ CARD('r)) + 1 / real CARD('h)"
    for q :: "('h, 'k, 'f) ro_query"
  proof (cases q)
    case (PostClose \<iota> e')
    have le1: "measure_pmf.prob (pmf_of_set (UNIV :: ('r \<Rightarrow> 'k \<Rightarrow> 'f) set))
            {c. true_e \<iota> \<noteq> e' \<and> (\<forall>r. (\<Sum>k\<in>UNIV. c r k * (e' k - true_e \<iota> k)) = 0)} \<le>
          1 / real (CARD('f) ^ CARD('r))"
    proof (cases "true_e \<iota> = e'")
      case True then show ?thesis by simp
    next
      case False
      then obtain k0 where "true_e \<iota> k0 \<noteq> e' k0" by (auto simp: fun_eq_iff)
      then have nz_k0: "e' k0 - true_e \<iota> k0 \<noteq> 0" by auto
      from uniform_linear_check_sound[where \<Delta> = "\<lambda>k. e' k - true_e \<iota> k" and 'r = 'r, OF nz_k0] False
      show ?thesis by simp
    qed
    have le1': "ro_query_bad rep_ty true_e d1 q \<le> 1 / real (CARD('f) ^ CARD('r))"
      using PostClose le1 unfolding ro_query_bad_def by simp
    from le1' nn2 show ?thesis by linarith
  next
    case (PreCloseEarly \<iota> e')
    have le2: "ro_query_bad rep_ty true_e d1 q \<le> 1 / real (CARD('f) ^ CARD('r))"
      using PreCloseEarly case2_uniform_target_check_sound[where 'r = 'r, of d1 e']
      unfolding ro_query_bad_def by simp
    from le2 nn2 show ?thesis by linarith
  next
    case (PreCloseLate a' \<iota> e')
    have hit: "measure_pmf.prob
                 (pair_pmf (pmf_of_set (UNIV :: ('k \<Rightarrow> 'f) set))
                           (pmf_of_set (UNIV :: (('k \<Rightarrow> 'f) \<Rightarrow> 'h) set)))
                 {(v1, H'). H' (\<lambda>k. d1 k - v1 k) = a'} =
               1 / real CARD('h)"
      by (rule case3_preclose_digest_hit_bound)
    have eq3: "ro_query_bad rep_ty true_e d1 q = 1 / real CARD('h)"
      using PreCloseLate hit unfolding ro_query_bad_def by simp
    from eq3 nn1 show ?thesis by linarith
  qed
  have "(\<Sum>q\<leftarrow>qs. ro_query_bad rep_ty true_e d1 q) \<le> (\<Sum>q\<leftarrow>qs. 1 / real (CARD('f) ^ CARD('r)) + 1 / real CARD('h))"
    by (rule sum_list_mono) (rule each_q)
  also have "\<dots> = real (length qs) * (1 / real (CARD('f) ^ CARD('r)) + 1 / real CARD('h))"
    by (rule sum_list_triv)
  also have "\<dots> = real (length qs) / real (CARD('f) ^ CARD('r)) + real (length qs) / real CARD('h)"
    by (simp add: distrib_left)
  finally show ?thesis using coll_le by linarith
qed

section \<open>4. Accountable Carrier Eviction Bound (\<open>\<le> t\<close> Total Fallbacks Across Any Schedule)\<close>

record 'v eviction_step =
  step_carriers :: "'v set"
  delivered_ok  :: "'v \<Rightarrow> bool"
  fell_back     :: bool

locale carrier_eviction_committee =
  fixes V C :: "'v set"
    and n t :: nat
  assumes fin_V: "finite V"
    and card_V: "card V = n"
    and C_sub: "C \<subseteq> V"
    and card_C: "card C \<le> t"
    and bft_3t: "3 * t < n"
begin

definition outer_dim :: nat where
  "outer_dim = n - 2 * t"

definition valid_opening_step :: "'v set \<Rightarrow> 'v eviction_step \<Rightarrow> bool" where
  "valid_opening_step E st \<longleftrightarrow>
     step_carriers st \<subseteq> V - E \<and>
     card (step_carriers st) = outer_dim \<and>
     (\<forall>p \<in> V - C. delivered_ok st p) \<and>
     (fell_back st \<longrightarrow> (\<exists>k \<in> step_carriers st. \<not> delivered_ok st k))"

definition next_evicted :: "'v set \<Rightarrow> 'v eviction_step \<Rightarrow> 'v set" where
  "next_evicted E st =
     (if fell_back st then E \<union> {k \<in> step_carriers st. \<not> delivered_ok st k} else E)"

fun run_evictions :: "'v set \<Rightarrow> 'v eviction_step list \<Rightarrow> 'v set" where
  "run_evictions E [] = E"
| "run_evictions E (st # sts) = run_evictions (next_evicted E st) sts"

fun valid_schedule :: "'v set \<Rightarrow> 'v eviction_step list \<Rightarrow> bool" where
  "valid_schedule E [] \<longleftrightarrow> True"
| "valid_schedule E (st # sts) \<longleftrightarrow> valid_opening_step E st \<and> valid_schedule (next_evicted E st) sts"

definition fallback_count :: "'v eviction_step list \<Rightarrow> nat" where
  "fallback_count sts = length (filter fell_back sts)"

theorem active_pool_always_has_carriers:
  assumes E_sub_C: "E \<subseteq> C"
  shows "outer_dim \<le> card (V - E)"
    and "\<exists>K \<subseteq> V - E. card K = outer_dim"
proof -
  have finC: "finite C" using finite_subset[OF C_sub fin_V] .
  have finE: "finite E" using finite_subset[OF E_sub_C finC] .
  have E_sub_V: "E \<subseteq> V" using E_sub_C C_sub by blast
  have c_VE: "n - t \<le> card (V - E)"
    using card_Diff_subset[OF finE E_sub_V] card_mono[OF finC E_sub_C] card_C card_V by linarith
  show le_out: "outer_dim \<le> card (V - E)"
    using c_VE bft_3t unfolding outer_dim_def by linarith
  obtain K where "K \<subseteq> V - E" "card K = outer_dim"
    by (rule obtain_subset_with_card_n[OF le_out])
  then show "\<exists>K \<subseteq> V - E. card K = outer_dim" by blast
qed

theorem eviction_never_evicts_honest:
  assumes "E \<subseteq> C" "valid_schedule E sts"
  shows "run_evictions E sts \<subseteq> C"
  using assms
proof (induction sts arbitrary: E)
  case Nil then show ?case by simp
next
  case (Cons st sts)
  have "next_evicted E st \<subseteq> C"
    using Cons.prems unfolding valid_schedule.simps valid_opening_step_def next_evicted_def by auto
  then show ?case using Cons.IH Cons.prems(2) by simp
qed

lemma fallback_strictly_grows_evicted:
  assumes E_sub_C: "E \<subseteq> C" and val: "valid_opening_step E st" and fb: "fell_back st"
  shows "Suc (card E) \<le> card (next_evicted E st)"
proof -
  have finC: "finite C" using finite_subset[OF C_sub fin_V] .
  have finE: "finite E" using finite_subset[OF E_sub_C finC] .
  obtain k where k: "k \<in> step_carriers st" "\<not> delivered_ok st k"
    using val fb unfolding valid_opening_step_def by blast
  have k_notin_E: "k \<notin> E" and k_in_C: "k \<in> C"
    using k val unfolding valid_opening_step_def by auto
  have sub_next: "insert k E \<subseteq> next_evicted E st"
    using k fb unfolding next_evicted_def by auto
  have fin_next: "finite (next_evicted E st)"
    using val fin_V finE unfolding valid_opening_step_def next_evicted_def
    by (auto intro: finite_subset[of _ V])
  have "Suc (card E) = card (insert k E)" using finE k_notin_E by simp
  also have "\<dots> \<le> card (next_evicted E st)"
    by (rule card_mono[OF fin_next sub_next])
  finally show ?thesis .
qed

lemma fallback_count_plus_evicted:
  assumes "E \<subseteq> C" "valid_schedule E sts"
  shows "card E + fallback_count sts \<le> card (run_evictions E sts)"
  using assms
proof (induction sts arbitrary: E)
  case Nil then show ?case by (simp add: fallback_count_def)
next
  case (Cons st sts)
  have val_st: "valid_opening_step E st" and val_rest: "valid_schedule (next_evicted E st) sts"
    using Cons.prems(2) by auto
  have next_sub: "next_evicted E st \<subseteq> C"
    using Cons.prems(1) val_st unfolding valid_opening_step_def next_evicted_def by auto
  have ih: "card (next_evicted E st) + fallback_count sts \<le> card (run_evictions (next_evicted E st) sts)"
    by (rule Cons.IH[OF next_sub val_rest])
  show ?case
  proof (cases "fell_back st")
    case True
    from fallback_strictly_grows_evicted[OF Cons.prems(1) val_st True] ih True
    show ?thesis by (simp add: fallback_count_def)
  next
    case False
    with ih show ?thesis by (simp add: next_evicted_def fallback_count_def)
  qed
qed

theorem accountable_carrier_eviction_bound:
  assumes "valid_schedule {} sts"
  shows "fallback_count sts \<le> card C"
    and "fallback_count sts \<le> t"
    and "run_evictions {} sts \<subseteq> C"
proof -
  show sub_C: "run_evictions {} sts \<subseteq> C"
    by (rule eviction_never_evicts_honest[OF empty_subsetI assms])
  have finC: "finite C" using C_sub fin_V by (meson finite_subset)
  have "fallback_count sts \<le> card (run_evictions {} sts)"
    using fallback_count_plus_evicted[OF empty_subsetI assms] by simp
  also have "\<dots> \<le> card C"
    by (rule card_mono[OF finC sub_C])
  finally show "fallback_count sts \<le> card C" .
  also have "\<dots> \<le> t" using card_C .
  finally show "fallback_count sts \<le> t" .
qed

end

subsection \<open>Non-Vacuous Kernel Instance of \<open>carrier_eviction_committee\<close> (\<open>n = 100, t = 33\<close>)\<close>

interpretation bo_100_committee: carrier_eviction_committee "{..<100::nat}" "{..<33::nat}" 100 33
  by unfold_locales auto

lemma bo_100_committee_non_vacuous:
  "bo_100_committee.outer_dim = 34"
  "bo_100_committee.valid_schedule {}
     [\<lparr>step_carriers = {0..<34}, delivered_ok = (\<lambda>p. p \<noteq> 0), fell_back = True\<rparr>,
      \<lparr>step_carriers = {1..<35}, delivered_ok = (\<lambda>_. True), fell_back = False\<rparr>]"
  by (auto simp: bo_100_committee.outer_dim_def bo_100_committee.valid_opening_step_def
                 bo_100_committee.next_evicted_def)

lemmas map_spmf_of_set_inj_on = SPMF.map_spmf_of_set_inj_on

ML \<open>
  val protocol_check_thms =
    [("block_step_permutes_exact", @{thm block_step_permutes_exact}),
     ("block_step_last_row_conservation", @{thm block_step_last_row_conservation}),
     ("block_step_shamir_linearity_deg", @{thm block_step_shamir_linearity(1)}),
     ("block_step_shamir_linearity_sec", @{thm block_step_shamir_linearity(2)}),
     ("opened_differences_uniform_independent", @{thm opened_differences_uniform_independent}),
     ("theorem_3_prime_block_layer_adaptive_sim", @{thm theorem_3_prime_block_layer_adaptive_sim}),
     ("agl2_f2_bijection_S4", @{thm agl2_f2_bijection_S4}),
     ("agl2_rejection_uniform_S4", @{thm agl2_rejection_uniform_S4}),
     ("agl2_bilinear_indicator_exact", @{thm agl2_bilinear_indicator_exact(1)}),
     ("rs_unique_decoding_agreement", @{thm rs_unique_decoding_agreement}),
     ("systematic_check_pins_linear_eq", @{thm systematic_check_pins_linear_eq}),
     ("unhashed_history_attack_exists", @{thm unhashed_history_attack_exists}),
     ("uniform_linear_check_sound", @{thm uniform_linear_check_sound}),
     ("two_level_combine_check_sound", @{thm two_level_combine_check_sound}),
     ("lemma_8_history_hashed_three_cases_bound", @{thm lemma_8_history_hashed_three_cases_bound}),
     ("accountable_carrier_eviction_bound", @{thm carrier_eviction_committee.accountable_carrier_eviction_bound(2)}),
     ("bo_100_committee_bound", @{thm bo_100_committee.accountable_carrier_eviction_bound(2)})];
  val oracles = Thm_Deps.all_oracles (map snd protocol_check_thms);
  val _ = if null oracles then ()
    else error ("CHECK: oracle found in Shuffle_Protocol: " ^ commas (map (fn ((n, _), _) => n) oracles));
  val _ = warning ("CHECK Shuffle_Protocol oracles: " ^ string_of_int (length oracles));
\<close>

end
