theory Shamir
  imports Threshold_Release "HOL-Computational_Algebra.Polynomial"
begin

text \<open>
  Shamir sharing of a secret vector s :: 'm \<Rightarrow> 'f over a finite field 'f, one independent
  random polynomial of degree at most d per coordinate. Party i receives the evaluation at the
  nonzero point xs ! i. The coefficient list cs holds d random vectors; coordinate m of the
  polynomial is s m + (cs!0) m x + ... + (cs!(d-1)) m x^d.
\<close>

definition shamir_eval :: "('m \<Rightarrow> 'f::field) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> 'f \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "shamir_eval s cs x = (\<lambda>m. poly (Poly (s m # map (\<lambda>c. c m) cs)) x)"

definition shamir_share :: "'f list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f::field) \<Rightarrow> ('m \<Rightarrow> 'f) list spmf" where
  "shamir_share xs d s = map_spmf (\<lambda>cs. map (shamir_eval s cs) xs) (iid d (spmf_of_set UNIV))"

lemma degree_Poly_less: "degree (Poly zs) \<le> length zs - 1"
  by (rule degree_le) (auto simp add: nth_default_def)

lemma lossless_iid: "lossless_spmf q \<Longrightarrow> lossless_spmf (iid k q)"
  by (induction k) auto

lemma iid_uniform_lists:
  "iid k (spmf_of_set (UNIV :: 'a::finite set)) = spmf_of_set {zs. length zs = k}"
proof (induction k)
  case 0
  have "{zs :: 'a list. length zs = 0} = {[]}" by auto
  then show ?case by (simp add: spmf_of_set_singleton)
next
  case (Suc k)
  have img: "(\<lambda>(z, zs). z # zs) ` (UNIV \<times> {zs :: 'a list. length zs = k}) = {zs. length zs = Suc k}"
    by (auto simp add: image_iff length_Suc_conv)
  have inj: "inj_on (\<lambda>(z :: 'a, zs). z # zs) (UNIV \<times> {zs. length zs = k})" by (auto simp add: inj_on_def)
  have fin: "finite {zs :: 'a list. length zs = k}"
    using finite_lists_length_eq[of "UNIV :: 'a set" k] by simp
  have "iid (Suc k) (spmf_of_set (UNIV :: 'a set))
      = map_spmf (\<lambda>(z, zs). z # zs) (pair_spmf (spmf_of_set UNIV) (spmf_of_set {zs :: 'a list. length zs = k}))"
    by (simp add: Suc.IH pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = spmf_of_set {zs. length zs = Suc k}"
    using fin by (simp add: pair_spmf_of_set inj img)
  finally show ?case .
qed

lemma iid_take:
  assumes "k \<le> j" "lossless_spmf q"
  shows "map_spmf (take k) (iid j q) = iid k q"
  using assms(1)
proof (induction j arbitrary: k)
  case 0 then show ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases k)
    case 0
    then show ?thesis using assms(2)
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_const lossless_weight_spmfD lossless_iid)
  next
    case (Suc k')
    with Suc.prems have kj: "k' \<le> j" by simp
    have "map_spmf (take k) (iid (Suc j) q) = q \<bind> (\<lambda>y. map_spmf (Cons y) (map_spmf (take k') (iid j q)))"
      using Suc by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = q \<bind> (\<lambda>y. map_spmf (Cons y) (iid k' q))" using Suc.IH[OF kj] by simp
    also have "\<dots> = iid k q" using Suc by (simp add: map_spmf_conv_bind_spmf)
    finally show ?thesis .
  qed
qed

text \<open>The key fact: for d distinct nonzero points, the evaluations of the d random coefficient
  vectors are a bijection onto all d-tuples, because a nonzero polynomial of degree at most d
  has at most d roots and 0 is one more root of the difference.\<close>

lemma shamir_eval_inj:
  fixes ps :: "'f::field list"
  assumes ps: "distinct ps" "0 \<notin> set ps" "length ps = d"
  shows "inj_on (\<lambda>cs. map (shamir_eval s cs) ps) {cs :: ('m \<Rightarrow> 'f) list. length cs = d}"
proof (rule inj_onI)
  fix cs cs' :: "('m \<Rightarrow> 'f) list"
  assume cs: "cs \<in> {cs. length cs = d}" and cs': "cs' \<in> {cs. length cs = d}"
    and eq: "map (shamir_eval s cs) ps = map (shamir_eval s cs') ps"
  have coord: "cs ! l = cs' ! l" if "l < d" for l
  proof
    fix m
    define q where "q = Poly (s m # map (\<lambda>c. c m) cs) - Poly (s m # map (\<lambda>c. c m) cs')"
    have roots: "insert 0 (set ps) \<subseteq> {x. poly q x = 0}"
    proof
      fix x assume "x \<in> insert 0 (set ps)"
      then show "x \<in> {x. poly q x = 0}"
      proof
        assume "x = 0" then show ?thesis by (simp add: q_def)
      next
        assume "x \<in> set ps"
        then obtain i where "i < length ps" "ps ! i = x" by (auto simp add: in_set_conv_nth)
        then have "shamir_eval s cs x = shamir_eval s cs' x" using eq by (metis nth_map)
        then have "shamir_eval s cs x m = shamir_eval s cs' x m" by simp
        then show ?thesis by (simp add: q_def shamir_eval_def)
      qed
    qed
    have "q = 0"
    proof (rule ccontr)
      assume "q \<noteq> 0"
      then have "card {x. poly q x = 0} \<le> degree q" by (rule poly_roots_degree)
      moreover have "degree q \<le> d"
      proof -
        have "degree (Poly (s m # map (\<lambda>c. c m) cs)) \<le> d" "degree (Poly (s m # map (\<lambda>c. c m) cs')) \<le> d"
          using degree_Poly_less[of "s m # map (\<lambda>c. c m) cs"] degree_Poly_less[of "s m # map (\<lambda>c. c m) cs'"] cs cs' by auto
        then show ?thesis unfolding q_def using degree_diff_le by blast
      qed
      moreover have "card (insert 0 (set ps)) = Suc d" using ps by (simp add: distinct_card)
      moreover have "card (insert 0 (set ps)) \<le> card {x. poly q x = 0}"
        using roots poly_roots_finite[OF \<open>q \<noteq> 0\<close>] by (rule card_mono[rotated])
      ultimately show False by simp
    qed
    then have "Poly (s m # map (\<lambda>c. c m) cs) = Poly (s m # map (\<lambda>c. c m) cs')" by (simp add: q_def)
    then have "coeff (Poly (s m # map (\<lambda>c. c m) cs)) (Suc l) = coeff (Poly (s m # map (\<lambda>c. c m) cs')) (Suc l)" by simp
    then show "(cs ! l) m = (cs' ! l) m" using that cs cs' by (simp add: nth_default_def)
  qed
  show "cs = cs'" using cs cs' coord by (auto intro: nth_equalityI)
qed

lemma points_uniform:
  fixes ps :: "'f::{field,finite} list"
  assumes ps: "distinct ps" "0 \<notin> set ps" "length ps = d"
  shows "map_spmf (\<lambda>cs. map (shamir_eval s cs) ps) (iid d (spmf_of_set UNIV))
         = iid d (spmf_of_set (UNIV :: ('m::finite \<Rightarrow> 'f) set))"
proof -
  let ?f = "\<lambda>cs. map (shamir_eval s cs) ps"
  let ?A = "{cs :: ('m \<Rightarrow> 'f) list. length cs = d}"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: ('m \<Rightarrow> 'f) set" d] by simp
  have inj: "inj_on ?f ?A" using shamir_eval_inj[OF ps] .
  have sub: "?f ` ?A \<subseteq> ?A" using ps by auto
  have "card (?f ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "?f ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  show ?thesis unfolding iid_uniform_lists using inj by (simp add: img)
qed

text \<open>Any at most d distinct parties' shares are independent uniform vectors, whatever the secret.\<close>

theorem shamir_shares_uniform:
  fixes xs :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes xs: "distinct xs" "0 \<notin> set xs" "length xs = n" and dn: "d < n"
    and js: "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s) = iid (length js) (spmf_of_set UNIV)"
proof -
  obtain rest where rest: "distinct (js @ rest)" "set (js @ rest) \<subseteq> {..<n}" "length (js @ rest) = d"
  proof -
    define avail where "avail = sorted_list_of_set ({..<n} - set js)"
    have av: "distinct avail" "set avail = {..<n} - set js" "length avail = n - length js"
      using js by (simp_all add: avail_def distinct_card[symmetric] card_Diff_subset)
    define rest where "rest = take (d - length js) avail"
    have "distinct (js @ rest)" using js av by (auto simp add: rest_def dest: in_set_takeD)
    moreover have "set (js @ rest) \<subseteq> {..<n}" using js av by (auto simp add: rest_def dest: in_set_takeD)
    moreover have "length (js @ rest) = d" using js av dn by (simp add: rest_def)
    ultimately show ?thesis by (rule that)
  qed
  define js' where "js' = js @ rest"
  define ps where "ps = map ((!) xs) js'"
  have ps: "distinct ps" "0 \<notin> set ps" "length ps = d"
  proof -
    show "distinct ps" using rest xs unfolding ps_def js'_def
      by (auto simp add: distinct_map inj_on_def nth_eq_iff_index_eq subset_iff)
    show "0 \<notin> set ps"
    proof
      assume "0 \<in> set ps"
      then obtain i where i: "i \<in> set js'" "xs ! i = 0" by (auto simp add: ps_def)
      have "i < length xs" using i(1) rest xs by (auto simp add: js'_def)
      then have "xs ! i \<in> set xs" by (rule nth_mem)
      then show False using i(2) xs by simp
    qed
    show "length ps = d" using rest by (simp add: ps_def js'_def)
  qed
  have all: "map_spmf (\<lambda>sh. map ((!) sh) js') (shamir_share xs d s) = iid d (spmf_of_set UNIV)"
  proof -
    have "map_spmf (\<lambda>sh. map ((!) sh) js') (shamir_share xs d s)
        = map_spmf (\<lambda>cs. map (shamir_eval s cs) ps) (iid d (spmf_of_set UNIV))"
      using rest xs unfolding shamir_share_def spmf.map_comp ps_def js'_def
      by (intro map_spmf_cong refl) (auto simp add: subset_iff)
    also have "\<dots> = iid d (spmf_of_set UNIV)" by (rule points_uniform[OF ps])
    finally show ?thesis .
  qed
  have "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s)
      = map_spmf (take (length js)) (map_spmf (\<lambda>sh. map ((!) sh) js') (shamir_share xs d s))"
    by (simp add: spmf.map_comp o_def js'_def)
  also have "\<dots> = iid (length js) (spmf_of_set UNIV)"
    unfolding all by (rule iid_take) (use js in simp_all)
  finally show ?thesis .
qed

lemma lossless_shamir_share: "lossless_spmf (shamir_share xs d (s :: 'm::finite \<Rightarrow> 'f::{field,finite}))"
proof -
  have "finite (UNIV :: ('m \<Rightarrow> 'f) set)" by simp
  then show ?thesis by (simp add: shamir_share_def lossless_spmf_of_set lossless_iid)
qed

section \<open>The release theorem for Shamir sharing\<close>

text \<open>The assumption names carry the prefix \<open>sh_\<close> so that they do not clash with those of
  @{locale threshold_release} when an instance is interpreted globally.\<close>

locale shamir_release =
  fixes keygen :: "('ek \<times> ('m::finite \<Rightarrow> 'f::{field,finite})) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and xs :: "'f list"
    and slot_list :: "'slot list"
  assumes sh_distinct_slots: "distinct slot_list"
    and sh_slots_nonempty: "slot_list \<noteq> []"
    and sh_d_less_n: "d < n"
    and sh_lossless_keygen: "lossless_spmf keygen"
    and points: "distinct xs" "0 \<notin> set xs" "length xs = n"

sublocale shamir_release \<subseteq> threshold_release keygen encaps decaps kem_key_gen n d "shamir_share xs d" slot_list
proof
  show "distinct slot_list" "slot_list \<noteq> []" "lossless_spmf keygen"
    by (simp_all add: sh_distinct_slots sh_slots_nonempty sh_lossless_keygen)
  show "lossless_spmf (shamir_share xs d dk)" for dk :: "'m \<Rightarrow> 'f"
    by (rule lossless_shamir_share)
  show "finite (UNIV :: ('m \<Rightarrow> 'f) set)" by simp
  show "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d dk) = iid (length js) (spmf_of_set UNIV)"
    if "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d" for js and dk :: "'m \<Rightarrow> 'f"
    by (rule shamir_shares_uniform) (use points sh_d_less_n that in auto)
qed

context shamir_release
begin

text \<open>The release theorem, for Shamir sharing over a finite field.\<close>

theorem shamir_release_secure:
  "release_adv \<A> \<le> length slot_list * cca_adv (release_reduction \<A>)"
  by (rule release_secure)

lemma shamir_share_length: "sh \<in> set_spmf (shamir_share xs d dk) \<Longrightarrow> length sh = n"
  using points by (auto simp add: shamir_share_def)

end

section \<open>Two vectors as one\<close>

text \<open>
  A pair of vectors over the index types \<open>'m\<close> and \<open>'w\<close> is one vector over \<open>'m + 'w\<close>. The shared
  secret of a key is the pair of the secret vector and the randomness r behind the
  implicit-rejection value; a share of it is a share of both, coordinate by coordinate.
\<close>

definition vjoin :: "('m \<Rightarrow> 'f) \<times> ('w \<Rightarrow> 'f) \<Rightarrow> ('m + 'w \<Rightarrow> 'f)" where
  "vjoin sr = case_sum (fst sr) (snd sr)"

definition vsplit :: "('m + 'w \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) \<times> ('w \<Rightarrow> 'f)" where
  "vsplit v = (\<lambda>i. v (Inl i), \<lambda>i. v (Inr i))"

lemma vsplit_vjoin [simp]: "vsplit (vjoin sr) = sr"
  by (simp add: vsplit_def vjoin_def)

lemma vjoin_vsplit [simp]: "vjoin (vsplit v) = v"
  by (auto simp add: vjoin_def vsplit_def fun_eq_iff split: sum.split)

lemma vjoin_Inl [simp]: "vjoin sr (Inl i) = fst sr i" and vjoin_Inr [simp]: "vjoin sr (Inr j) = snd sr j"
  by (simp_all add: vjoin_def)

lemma bij_vjoin: "bij vjoin"
  by (rule bij_betwI[where g=vsplit]) simp_all

text \<open>A sharing of the joined vector is the two sharings joined share by share.\<close>

lemma shamir_eval_vjoin:
  fixes s :: "'m \<Rightarrow> 'f::field" and r :: "'w \<Rightarrow> 'f"
  assumes "length cs = length ds"
  shows "shamir_eval (vjoin (s, r)) (map vjoin (zip cs ds)) x = vjoin (shamir_eval s cs x, shamir_eval r ds x)"
proof (rule ext)
  fix i :: "'m + 'w"
  have l: "map ((\<lambda>c. c (Inl a)) \<circ> vjoin) (zip cs ds) = map (\<lambda>c. c a) cs" for a :: 'm
    using assms by (intro nth_equalityI) simp_all
  have r: "map ((\<lambda>c. c (Inr b)) \<circ> vjoin) (zip cs ds) = map (\<lambda>c. c b) ds" for b :: 'w
    using assms by (intro nth_equalityI) simp_all
  show "shamir_eval (vjoin (s, r)) (map vjoin (zip cs ds)) x i = vjoin (shamir_eval s cs x, shamir_eval r ds x) i"
    by (cases i) (simp_all add: shamir_eval_def l r)
qed

end
